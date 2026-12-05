module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Linear Function Approximation Definitions and Basic API

Core definitions and elementary API for linear function approximation in mean-field control from
Sections 2.1 and 3 of Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function
Approximations in Mean-Field Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Signed half-$\ell^1$ distance and simplex projection**: `halfL1Dist`,
  `pmfTvDist_eq_halfL1Dist`, `probSimplex`, `isCompact_probSimplex`, `probSimplex_nonempty`,
  `simplexProjFun`, `simplexProj`, `halfL1Dist_simplexProj_le`, `simplexProj_toReal_eq_self`.
- **Least-squares and coordinated `(x,u)`-indexed regression (`\label{learned_set}`,
  `\label{lin_fit1}`, `\label{lin_fit2}`, `\label{coor_learn}`)**: `lsCoeff`, `lsKernelMatrix`,
  `posTrainingIdx`, `posTrainingSeq`, `posTrainingSet`, `coordDesignMatrix`, `coordCostVec`,
  `coordKernelMatrix`, `coordLsCoeff`, `coordLsKernel`.
- **Feature Gram matrix & $L^2(P)$ regression (`\label{lin_least_square}`)**: `gramMatrix`,
  `isHermitian_gramMatrix`, `integrable_feature_mul`, `minGramEigenvalue`, `IsL2Minimizer`.
- **Discretization basis and bin averages (`\label{disc_model}`, `\label{quant_coef}`)**:
  `discBasis`, `discCostAvg`, `discKernelAvg`, `discKernelPMF`, `sum_discKernelAvg_eq_one`.
-/

public section

namespace Papers.arxiv_2408_00991

open scoped BigOperators ENNReal Matrix
open Function MeasureTheory

section SignedDistanceAndProjection

/-- Normalized half-$\ell^1$ distance $\frac{1}{2} \sum_{j \in X} |p(j) - q(j)|$ on signed
real-valued functions over a finite type `X`. -/
noncomputable def halfL1Dist {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : X, |p j - q j|

/-- Unfolding identity for `halfL1Dist`. -/
lemma halfL1Dist_def {X : Type*} [Fintype X] (p q : X → ℝ) :
    halfL1Dist p q = (1 / 2 : ℝ) * ∑ j : X, |p j - q j| := (rfl)

/-- `halfL1Dist` is nonnegative. -/
lemma halfL1Dist_nonneg {X : Type*} [Fintype X] (p q : X → ℝ) : 0 ≤ halfL1Dist p q := by
  rw [halfL1Dist_def]; positivity

/-- `halfL1Dist` from any function to itself is zero. -/
@[simp, grind =]
lemma halfL1Dist_self {X : Type*} [Fintype X] (p : X → ℝ) : halfL1Dist p p = 0 := by
  simp [halfL1Dist_def]

/-- `halfL1Dist` is symmetric. -/
lemma halfL1Dist_comm {X : Type*} [Fintype X] (p q : X → ℝ) :
    halfL1Dist p q = halfL1Dist q p := by
  simp only [halfL1Dist_def, abs_sub_comm]

/-- Triangle inequality for `halfL1Dist`. -/
lemma halfL1Dist_triangle {X : Type*} [Fintype X] (p q r : X → ℝ) :
    halfL1Dist p r ≤ halfL1Dist p q + halfL1Dist q r := by
  simp only [halfL1Dist_def, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ abs_sub_le (p j) (q j) (r j)) (by norm_num)

/-- `halfL1Dist p q = 0` if and only if `p = q`. -/
lemma halfL1Dist_eq_zero_iff {X : Type*} [Fintype X] {p q : X → ℝ} :
    halfL1Dist p q = 0 ↔ p = q := by
  rw [halfL1Dist_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _]
  simp [sub_eq_zero, funext_iff]

/-- Twice `halfL1Dist` equals the unnormalized $\ell^1$ sum. -/
lemma two_mul_halfL1Dist {X : Type*} [Fintype X] (p q : X → ℝ) :
    2 * halfL1Dist p q = ∑ j : X, |p j - q j| := by
  rw [halfL1Dist_def]; ring

/-- On two `PMF`s, `pmfTvDist` equals `halfL1Dist` of their real-valued mass functions. -/
lemma pmfTvDist_eq_halfL1Dist {X : Type*} [Fintype X] (μ ν : PMF X) :
    pmfTvDist μ ν = halfL1Dist (fun j ↦ (μ j).toReal) (fun j ↦ (ν j).toReal) := by
  rw [pmfTvDist_def, halfL1Dist_def]

/-- The finite-dimensional probability simplex `{p : X → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}`.
-/
def probSimplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

/-- Unfolding identity for `probSimplex`. -/
lemma probSimplex_def (X : Type*) [Fintype X] :
    probSimplex X = {p : X → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1} := (rfl)

/-- Membership characterization for `probSimplex`. -/
@[simp]
lemma mem_probSimplex_iff {X : Type*} [Fintype X] {p : X → ℝ} :
    p ∈ probSimplex X ↔ (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 := Iff.rfl

/-- The probability simplex `probSimplex X` is compact in `X → ℝ`. -/
lemma isCompact_probSimplex {X : Type*} [Fintype X] : IsCompact (probSimplex X) := by
  have hclosed : IsClosed (probSimplex X) := by
    rw [show probSimplex X = (⋂ j : X, {p : X → ℝ | 0 ≤ p j}) ∩ {p : X → ℝ | ∑ j, p j = 1} by
      ext p; simp [probSimplex_def]]
    exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const)
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed
    fun p hp j _ ↦ ⟨hp.1 j, hp.2 ▸ Finset.single_le_sum (fun k _ ↦ hp.1 k) (Finset.mem_univ j)⟩

/-- On any nonempty finite type `X`, `probSimplex X` is nonempty. -/
lemma probSimplex_nonempty (X : Type*) [Fintype X] [Nonempty X] : (probSimplex X).Nonempty := by
  classical
  refine ⟨fun j ↦ if j = Classical.arbitrary X then (1 : ℝ) else 0,
    fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩

/-- The real-valued mass function of any `PMF X` belongs to `probSimplex X`. -/
lemma toReal_mem_probSimplex {X : Type*} [Fintype X] (μ : PMF X) :
    (fun j ↦ (μ j).toReal) ∈ probSimplex X :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, μ.sum_toReal_eq_one⟩

private lemma exists_simplexProj_min_aux {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ) :
    ∃ pStar ∈ probSimplex X, IsMinOn (fun p ↦ halfL1Dist p v) (probSimplex X) pStar := by
  refine isCompact_probSimplex.exists_isMinOn (probSimplex_nonempty X) ?_
  have hcont : Continuous (fun p : X → ℝ ↦ (1 / 2 : ℝ) * ∑ j : X, |p j - v j|) :=
    continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).sub continuous_const).abs)
  simpa [halfL1Dist_def] using hcont.continuousOn

/-- Canonical projection weight function in `probSimplex X` minimizing `halfL1Dist · v`. -/
noncomputable def simplexProjFun {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ) : X → ℝ :=
  (exists_simplexProj_min_aux v).choose

private lemma simplexProj_sum_ofReal {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ) :
    ∑ j : X, ENNReal.ofReal (simplexProjFun v j) = 1 := by
  have hp : simplexProjFun v ∈ probSimplex X := (exists_simplexProj_min_aux v).choose_spec.1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp.1 j), hp.2, ENNReal.ofReal_one]

/-- Projection of `v : X → ℝ` onto the probability simplex (`PMF X`), minimizing normalized
half-$\ell^1$ distance `p ↦ halfL1Dist p v`. -/
noncomputable def simplexProj {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ) : PMF X :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (simplexProjFun v j)) (simplexProj_sum_ofReal v)

/-- Pointwise real probability mass of `simplexProj v`. -/
@[simp]
lemma toReal_simplexProj_apply {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ) (j : X) :
    (simplexProj v j).toReal = simplexProjFun v j := by
  have hp : simplexProjFun v ∈ probSimplex X := (exists_simplexProj_min_aux v).choose_spec.1
  rw [simplexProj, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 j)]

/-- Projection optimality: `simplexProj v` achieves the minimum `halfL1Dist` to `v` among all
`μ : PMF X`. -/
theorem halfL1Dist_simplexProj_le {X : Type*} [Fintype X] [Nonempty X] (v : X → ℝ) (μ : PMF X) :
    halfL1Dist (fun j ↦ (simplexProj v j).toReal) v ≤
      halfL1Dist (fun j ↦ (μ j).toReal) v := by
  rw [show (fun j ↦ (simplexProj v j).toReal) = simplexProjFun v from
    funext (toReal_simplexProj_apply v)]
  exact (exists_simplexProj_min_aux v).choose_spec.2 (toReal_mem_probSimplex μ)

/-- Projecting a valid `PMF` recovers it identically. -/
@[simp]
lemma simplexProj_toReal_eq_self {X : Type*} [Fintype X] [Nonempty X] (μ : PMF X) :
    simplexProj (fun j ↦ (μ j).toReal) = μ := by
  have hle := halfL1Dist_simplexProj_le (fun j ↦ (μ j).toReal) μ
  rw [halfL1Dist_self] at hle
  exact (pmfTvDist_eq_zero_iff _ _).mp (by
    rw [pmfTvDist_eq_halfL1Dist]
    exact le_antisymm hle (halfL1Dist_nonneg _ _))

end SignedDistanceAndProjection

section LeastSquaresAndCoordinatedData

/-- Ordinary least-squares coefficient vector `(Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b) ∈ Fin d → ℝ`. -/
noncomputable def lsCoeff {M_x d : ℕ} (A : Matrix (Fin M_x) (Fin d) ℝ) (b : Fin M_x → ℝ) :
    Fin d → ℝ :=
  (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)

/-- Unfolding identity for `lsCoeff`. -/
lemma lsCoeff_def {M_x d : ℕ} (A : Matrix (Fin M_x) (Fin d) ℝ) (b : Fin M_x → ℝ) :
    lsCoeff A b = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b) := (rfl)

/-- Least-squares kernel matrix `(Aᵀ * A)⁻¹ * Aᵀ * D` of shape `(Fin d) × X`. -/
noncomputable def lsKernelMatrix {M_x d : ℕ} {X : Type*} (A : Matrix (Fin M_x) (Fin d) ℝ)
    (D : Matrix (Fin M_x) X ℝ) : Matrix (Fin d) X ℝ :=
  (Aᵀ * A)⁻¹ * Aᵀ * D

/-- Unfolding identity for `lsKernelMatrix`. -/
lemma lsKernelMatrix_def {M_x d : ℕ} {X : Type*} (A : Matrix (Fin M_x) (Fin d) ℝ)
    (D : Matrix (Fin M_x) X ℝ) :
    lsKernelMatrix A D = (Aᵀ * A)⁻¹ * Aᵀ * D := (rfl)

/-- Column `j` of `lsKernelMatrix A D` equals `lsCoeff A` applied to column `j` of `D`. -/
lemma lsKernelMatrix_col_eq_lsCoeff {M_x d : ℕ} {X : Type*} (A : Matrix (Fin M_x) (Fin d) ℝ)
    (D : Matrix (Fin M_x) X ℝ) (j : X) :
    (fun i ↦ lsKernelMatrix A D i j) = lsCoeff A (fun r ↦ D r j) := by
  ext i
  simp only [lsKernelMatrix_def, lsCoeff_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Finset.mul_sum, mul_assoc]

/-- Indices `i : Fin M` of training distributions assigning positive mass `(TSeq i x).toReal > 0`
to state `x`. -/
@[expose] def posTrainingIdx {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X) : Type _ :=
  {i : Fin M // 0 < (TSeq i x).toReal}

/-- Unfolding identity for `posTrainingIdx`. -/
lemma posTrainingIdx_def {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X) :
    posTrainingIdx TSeq x = {i : Fin M // 0 < (TSeq i x).toReal} := (rfl)

/-- Canonical `Fintype` instance on `posTrainingIdx TSeq x`. -/
noncomputable instance instFintypePosTrainingIdx {X : Type*} {M : ℕ}
    (TSeq : Fin M → PMF X) (x : X) : Fintype (posTrainingIdx TSeq x) :=
  @Subtype.fintype (Fin M) (fun i ↦ 0 < (TSeq i x).toReal) (fun _ ↦ Classical.propDecidable _) _

/-- Cardinality of `posTrainingIdx TSeq x` as the filtered `Finset.card` on `Fin M`. -/
lemma card_posTrainingIdx_eq {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X)
    [DecidablePred fun i : Fin M ↦ 0 < (TSeq i x).toReal] :
    Fintype.card (posTrainingIdx TSeq x) =
      (Finset.univ.filter fun i : Fin M ↦ 0 < (TSeq i x).toReal).card := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.refl _)

/-- Finite sequence `Fin M_x → PMF X` enumerating the training measures in `TSeq` assigning
positive probability to `x`, where `M_x = Fintype.card (posTrainingIdx TSeq x)`. -/
noncomputable def posTrainingSeq {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X) :
    Fin (Fintype.card (posTrainingIdx TSeq x)) → PMF X :=
  fun k ↦ TSeq (Subtype.val ((Fintype.equivFin (posTrainingIdx TSeq x)).symm k))

/-- Unfolding identity for `posTrainingSeq`. -/
lemma posTrainingSeq_def {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X) :
    posTrainingSeq TSeq x =
      fun k ↦ TSeq (Subtype.val ((Fintype.equivFin (posTrainingIdx TSeq x)).symm k)) := (rfl)

/-- Every term of `posTrainingSeq TSeq x` assigns positive mass to `x`. -/
lemma posTrainingSeq_pos {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X)
    (k : Fin (Fintype.card (posTrainingIdx TSeq x))) :
    0 < (posTrainingSeq TSeq x k x).toReal :=
  Subtype.property ((Fintype.equivFin (posTrainingIdx TSeq x)).symm k)

/-- Set of training measures in `TSeq` assigning positive probability to state `x`. -/
def posTrainingSet {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X) : Set (PMF X) :=
  {μ | (∃ i, TSeq i = μ) ∧ 0 < (μ x).toReal}

/-- Unfolding identity for `posTrainingSet`. -/
lemma posTrainingSet_def {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X) :
    posTrainingSet TSeq x = {μ | (∃ i, TSeq i = μ) ∧ 0 < (μ x).toReal} := (rfl)

/-- Membership characterization for `posTrainingSet`. -/
@[simp]
lemma mem_posTrainingSet_iff {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X) (μ : PMF X) :
    μ ∈ posTrainingSet TSeq x ↔ (∃ i, TSeq i = μ) ∧ 0 < (μ x).toReal := Iff.rfl

/-- Every term of `posTrainingSeq TSeq x` lies in `posTrainingSet TSeq x`. -/
lemma posTrainingSeq_mem {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X)
    (k : Fin (Fintype.card (posTrainingIdx TSeq x))) :
    posTrainingSeq TSeq x k ∈ posTrainingSet TSeq x :=
  ⟨⟨_, rfl⟩, posTrainingSeq_pos TSeq x k⟩

/-- The range of `posTrainingSeq TSeq x` equals `posTrainingSet TSeq x`. -/
lemma range_posTrainingSeq {X : Type*} {M : ℕ} (TSeq : Fin M → PMF X) (x : X) :
    Set.range (posTrainingSeq TSeq x) = posTrainingSet TSeq x := by
  ext μ
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩; exact posTrainingSeq_mem TSeq x k
  · rintro ⟨⟨i, hi⟩, hpos⟩
    let idx : posTrainingIdx TSeq x := ⟨i, hi ▸ hpos⟩
    refine ⟨Fintype.equivFin (posTrainingIdx TSeq x) idx, ?_⟩
    rw [posTrainingSeq_def]
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact hi

/-- Coordinated `(x, u)`-indexed design matrix with rows `Φ x u (μTrain i)`. -/
def coordDesignMatrix {X U : Type*} {M_x d : ℕ} (Φ : X → U → PMF X → Fin d → ℝ)
    (μTrain : Fin M_x → PMF X) (x : X) (u : U) : Matrix (Fin M_x) (Fin d) ℝ :=
  Matrix.of fun i k ↦ Φ x u (μTrain i) k

/-- Unfolding identity for `coordDesignMatrix`. -/
lemma coordDesignMatrix_def {X U : Type*} {M_x d : ℕ} (Φ : X → U → PMF X → Fin d → ℝ)
    (μTrain : Fin M_x → PMF X) (x : X) (u : U) :
    coordDesignMatrix Φ μTrain x u = Matrix.of fun i k ↦ Φ x u (μTrain i) k := (rfl)

/-- Entrywise evaluation of `coordDesignMatrix`. -/
@[simp]
lemma coordDesignMatrix_apply {X U : Type*} {M_x d : ℕ} (Φ : X → U → PMF X → Fin d → ℝ)
    (μTrain : Fin M_x → PMF X) (x : X) (u : U) (i : Fin M_x) (k : Fin d) :
    coordDesignMatrix Φ μTrain x u i k = Φ x u (μTrain i) k := (rfl)

/-- Coordinated `(x, u)`-indexed cost vector `i ↦ c x u (μTrain i)`. -/
def coordCostVec {X U : Type*} {M_x : ℕ} (c : X → U → PMF X → ℝ)
    (μTrain : Fin M_x → PMF X) (x : X) (u : U) : Fin M_x → ℝ :=
  fun i ↦ c x u (μTrain i)

/-- Unfolding identity for `coordCostVec`. -/
lemma coordCostVec_def {X U : Type*} {M_x : ℕ} (c : X → U → PMF X → ℝ)
    (μTrain : Fin M_x → PMF X) (x : X) (u : U) :
    coordCostVec c μTrain x u = fun i ↦ c x u (μTrain i) := (rfl)

/-- Pointwise evaluation of `coordCostVec`. -/
@[simp]
lemma coordCostVec_apply {X U : Type*} {M_x : ℕ} (c : X → U → PMF X → ℝ)
    (μTrain : Fin M_x → PMF X) (x : X) (u : U) (i : Fin M_x) :
    coordCostVec c μTrain x u i = c x u (μTrain i) := (rfl)

/-- Coordinated `(x, u)`-indexed transition kernel matrix with entries
`(T x u (μTrain i) j).toReal`. -/
noncomputable def coordKernelMatrix {X U : Type*} {M_x : ℕ} (T : X → U → PMF X → PMF X)
    (μTrain : Fin M_x → PMF X) (x : X) (u : U) : Matrix (Fin M_x) X ℝ :=
  Matrix.of fun i j ↦ (T x u (μTrain i) j).toReal

/-- Unfolding identity for `coordKernelMatrix`. -/
lemma coordKernelMatrix_def {X U : Type*} {M_x : ℕ} (T : X → U → PMF X → PMF X)
    (μTrain : Fin M_x → PMF X) (x : X) (u : U) :
    coordKernelMatrix T μTrain x u = Matrix.of fun i j ↦ (T x u (μTrain i) j).toReal := (rfl)

/-- Entrywise evaluation of `coordKernelMatrix`. -/
@[simp]
lemma coordKernelMatrix_apply {X U : Type*} {M_x : ℕ} (T : X → U → PMF X → PMF X)
    (μTrain : Fin M_x → PMF X) (x : X) (u : U) (i : Fin M_x) (j : X) :
    coordKernelMatrix T μTrain x u i j = (T x u (μTrain i) j).toReal := (rfl)

/-- Coordinated least-squares cost parameter vector `θ_{(x, u)}` on training sequence `μTrain`.
-/
noncomputable def coordLsCoeff {X U : Type*} {M_x d : ℕ} (Φ : X → U → PMF X → Fin d → ℝ)
    (c : X → U → PMF X → ℝ) (μTrain : Fin M_x → PMF X) (x : X) (u : U) : Fin d → ℝ :=
  lsCoeff (coordDesignMatrix Φ μTrain x u) (coordCostVec c μTrain x u)

/-- Unfolding identity for `coordLsCoeff`. -/
lemma coordLsCoeff_def {X U : Type*} {M_x d : ℕ} (Φ : X → U → PMF X → Fin d → ℝ)
    (c : X → U → PMF X → ℝ) (μTrain : Fin M_x → PMF X) (x : X) (u : U) :
    coordLsCoeff Φ c μTrain x u =
      lsCoeff (coordDesignMatrix Φ μTrain x u) (coordCostVec c μTrain x u) := (rfl)

/-- Coordinated least-squares transition matrix `Q_{(x, u)}` on training sequence `μTrain`. -/
noncomputable def coordLsKernel {X U : Type*} {M_x d : ℕ} (Φ : X → U → PMF X → Fin d → ℝ)
    (T : X → U → PMF X → PMF X) (μTrain : Fin M_x → PMF X) (x : X) (u : U) :
    Matrix (Fin d) X ℝ :=
  lsKernelMatrix (coordDesignMatrix Φ μTrain x u) (coordKernelMatrix T μTrain x u)

/-- Unfolding identity for `coordLsKernel`. -/
lemma coordLsKernel_def {X U : Type*} {M_x d : ℕ} (Φ : X → U → PMF X → Fin d → ℝ)
    (T : X → U → PMF X → PMF X) (μTrain : Fin M_x → PMF X) (x : X) (u : U) :
    coordLsKernel Φ T μTrain x u =
      lsKernelMatrix (coordDesignMatrix Φ μTrain x u) (coordKernelMatrix T μTrain x u) := (rfl)

/-- Column `j` of `coordLsKernel` equals `coordLsCoeff` for the `j`-th transition coordinate. -/
lemma coordLsKernel_col_eq_coordLsCoeff {X U : Type*} {M_x d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (T : X → U → PMF X → PMF X)
    (μTrain : Fin M_x → PMF X) (x : X) (u : U) (j : X) :
    (fun k ↦ coordLsKernel Φ T μTrain x u k j) =
      coordLsCoeff Φ (fun x' u' μ ↦ (T x' u' μ j).toReal) μTrain x u := by
  rw [coordLsKernel_def, coordLsCoeff_def, lsKernelMatrix_col_eq_lsCoeff]
  rfl

end LeastSquaresAndCoordinatedData

section GramMatrixAndL2Regression

/-- Feature Gram matrix `G_{i, j} = ∫ s, φ s i * φ s j ∂P`. -/
noncomputable def gramMatrix {S : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (φ : S → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ s, φ s i * φ s j ∂P

/-- Unfolding identity for `gramMatrix`. -/
lemma gramMatrix_def {S : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (φ : S → Fin d → ℝ) :
    gramMatrix P φ = Matrix.of fun i j ↦ ∫ s, φ s i * φ s j ∂P := (rfl)

/-- `gramMatrix P φ` is symmetric (`Matrix.IsHermitian`). -/
lemma isHermitian_gramMatrix {S : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (φ : S → Fin d → ℝ) : (gramMatrix P φ).IsHermitian := by
  ext i j; simp [gramMatrix_def, mul_comm]

/-- Uniformly bounded measurable features on a finite-measure space have pairwise integrable
products. -/
lemma integrable_feature_mul {S : Type*} [MeasurableSpace S] {P : Measure S} [IsFiniteMeasure P]
    {d : ℕ} {φ : S → Fin d → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∀ s k, |φ s k| ≤ 1)
    (i j : Fin d) : Integrable (fun s ↦ φ s i * φ s j) P := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun s ↦ ?_)
  · exact (((measurable_pi_apply i).comp hφ_meas).mul
      ((measurable_pi_apply j).comp hφ_meas)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    calc |φ s i| * |φ s j| ≤ 1 * 1 :=
          mul_le_mul (hφ_bdd s i) (hφ_bdd s j) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Minimum eigenvalue of `gramMatrix P φ` for `0 < d`. -/
noncomputable def minGramEigenvalue {S : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (hd : 0 < d) (φ : S → Fin d → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    (isHermitian_gramMatrix P φ).eigenvalues

/-- Unfolding identity for `minGramEigenvalue`. -/
lemma minGramEigenvalue_def {S : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ} (hd : 0 < d)
    (φ : S → Fin d → ℝ) :
    minGramEigenvalue P hd φ =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (isHermitian_gramMatrix P φ).eigenvalues := (rfl)

/-- Predicate asserting that `θStar : Fin d → ℝ` minimizes the `L^2(P)` regression loss
`θ ↦ ∫ s, (f s - ∑ k, φ s k * θ k) ^ 2 ∂P`. -/
def IsL2Minimizer {S : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (φ : S → Fin d → ℝ) (f : S → ℝ) (θStar : Fin d → ℝ) : Prop :=
  ∀ θ : Fin d → ℝ,
    ∫ s, (f s - ∑ k, φ s k * θStar k) ^ 2 ∂P ≤ ∫ s, (f s - ∑ k, φ s k * θ k) ^ 2 ∂P

/-- Unfolding identity for `IsL2Minimizer`. -/
lemma isL2Minimizer_def {S : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (φ : S → Fin d → ℝ) (f : S → ℝ) (θStar : Fin d → ℝ) :
    IsL2Minimizer P φ f θStar =
      (∀ θ : Fin d → ℝ,
        ∫ s, (f s - ∑ k, φ s k * θStar k) ^ 2 ∂P ≤ ∫ s, (f s - ∑ k, φ s k * θ k) ^ 2 ∂P) :=
  (rfl)

end GramMatrixAndL2Regression

section DiscretizationDefs

/-- Indicator basis function on a partition `{B i}` of `S`. -/
noncomputable def discBasis {S : Type*} {d : ℕ} (B : Fin d → Set S) (s : S) (i : Fin d) : ℝ :=
  (B i).indicator (fun _ ↦ (1 : ℝ)) s

/-- Unfolding identity for `discBasis`. -/
lemma discBasis_def {S : Type*} {d : ℕ} (B : Fin d → Set S) (s : S) (i : Fin d) :
    discBasis B s i = (B i).indicator (fun _ ↦ (1 : ℝ)) s := (rfl)

/-- `discBasis B s i = 1` when `s ∈ B i`. -/
@[simp]
lemma discBasis_of_mem {S : Type*} {d : ℕ} {B : Fin d → Set S} {s : S} {i : Fin d}
    (hs : s ∈ B i) : discBasis B s i = 1 :=
  Set.indicator_of_mem hs _

/-- `discBasis B s i = 0` when `s ∉ B i`. -/
@[simp]
lemma discBasis_of_notMem {S : Type*} {d : ℕ} {B : Fin d → Set S} {s : S} {i : Fin d}
    (hs : s ∉ B i) : discBasis B s i = 0 :=
  Set.indicator_of_notMem hs _

/-- `discBasis` satisfies `|discBasis B s i| ≤ 1`. -/
lemma abs_discBasis_le_one {S : Type*} {d : ℕ} (B : Fin d → Set S) (s : S) (i : Fin d) :
    |discBasis B s i| ≤ 1 := by
  by_cases hs : s ∈ B i <;> simp [hs]

/-- Measurability of `discBasis B` when each bin `B i` is measurable. -/
lemma measurable_discBasis {S : Type*} [MeasurableSpace S] {d : ℕ} {B : Fin d → Set S}
    (hB_meas : ∀ i, MeasurableSet (B i)) : Measurable (discBasis B) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simpa [discBasis_def] using measurable_const.indicator (hB_meas i)

/-- On a disjoint family of bins, `∑ i, discBasis B s i * a i = a i₀` whenever `s ∈ B i₀`. -/
lemma sum_discBasis_mul_eq_of_mem {S : Type*} {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) {s : S} {i₀ : Fin d} (hs : s ∈ B i₀) (a : Fin d → ℝ) :
    ∑ i : Fin d, discBasis B s i * a i = a i₀ := by
  rw [Finset.sum_eq_single i₀]
  · rw [discBasis_of_mem hs, one_mul]
  · intro i _ hi
    rw [discBasis_of_notMem (fun hsi ↦ (hB_disj hi).notMem_of_mem_left hsi hs), zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i₀)).elim

/-- On a covering partition, the indicator basis vectors sum to `1` at every point. -/
lemma sum_discBasis_eq_one {S : Type*} {d : ℕ} {B : Fin d → Set S}
    (hB_disj : Pairwise (Disjoint on B)) (hB_union : ⋃ i, B i = Set.univ) (s : S) :
    ∑ i : Fin d, discBasis B s i = 1 := by
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hB_union ▸ Set.mem_univ s)
  simpa using sum_discBasis_mul_eq_of_mem hB_disj hi₀ (fun _ ↦ 1)

/-- Bin-averaged cost coefficient `(∫ s in B i, c s ∂P) / (P (B i)).toReal`. -/
noncomputable def discCostAvg {S : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (B : Fin d → Set S) (c : S → ℝ) (i : Fin d) : ℝ :=
  (∫ s in B i, c s ∂P) / (P (B i)).toReal

/-- Unfolding identity for `discCostAvg`. -/
lemma discCostAvg_def {S : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (B : Fin d → Set S) (c : S → ℝ) (i : Fin d) :
    discCostAvg P B c i = (∫ s in B i, c s ∂P) / (P (B i)).toReal := (rfl)

/-- Bin-averaged transition kernel entry `(∫ s in B i, (T s j).toReal ∂P) / (P (B i)).toReal`.
-/
noncomputable def discKernelAvg {S X : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (B : Fin d → Set S) (T : S → PMF X) (i : Fin d) (j : X) : ℝ :=
  (∫ s in B i, (T s j).toReal ∂P) / (P (B i)).toReal

/-- Unfolding identity for `discKernelAvg`. -/
lemma discKernelAvg_def {S X : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (B : Fin d → Set S) (T : S → PMF X) (i : Fin d) (j : X) :
    discKernelAvg P B T i j = (∫ s in B i, (T s j).toReal ∂P) / (P (B i)).toReal := (rfl)

/-- Every entry of `discKernelAvg` is nonnegative. -/
lemma discKernelAvg_nonneg {S X : Type*} [MeasurableSpace S] (P : Measure S) {d : ℕ}
    (B : Fin d → Set S) (T : S → PMF X) (i : Fin d) (j : X) :
    0 ≤ discKernelAvg P B T i j := by
  rw [discKernelAvg_def]
  exact div_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
    ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg

/-- Measurable transition kernel coordinates on a finite state space are integrable against any
finite measure. -/
lemma integrable_pmf_coord {S X : Type*} [MeasurableSpace S] [Finite X]
    {P : Measure S} [IsFiniteMeasure P] {T : S → PMF X}
    (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal)) (j : X) :
    Integrable (fun s ↦ (T s j).toReal) P := by
  have := Fintype.ofFinite X
  refine Integrable.of_bound (hT_meas j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans_eq
    (T s).sum_toReal_eq_one

/-- On a bin with positive probability, `discKernelAvg P B T i` sums to `1` over `j : X`. -/
theorem sum_discKernelAvg_eq_one {S X : Type*} [MeasurableSpace S] [Fintype X]
    {P : Measure S} [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    {T : S → PMF X} (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal))
    {i : Fin d} (hB_pos : 0 < (P (B i)).toReal) :
    ∑ j : X, discKernelAvg P B T i j = 1 := by
  calc
    ∑ j : X, discKernelAvg P B T i j
        = (∑ j : X, ∫ s in B i, (T s j).toReal ∂P) / (P (B i)).toReal := by
          simp only [discKernelAvg_def, ← Finset.sum_div]
    _ = (∫ s in B i, ∑ j : X, (T s j).toReal ∂P) / (P (B i)).toReal := by
          rw [← integral_finsetSum _ fun j _ ↦ (integrable_pmf_coord hT_meas j).integrableOn]
    _ = (∫ _ in B i, (1 : ℝ) ∂P) / (P (B i)).toReal := by simp only [(T _).sum_toReal_eq_one]
    _ = (P (B i)).toReal / (P (B i)).toReal := by simp [Measure.real]
    _ = 1 := div_self hB_pos.ne'

/-- Extended nonnegative sum identity justifying `discKernelPMF`. -/
lemma discKernelAvg_sum_ofReal {S X : Type*} [MeasurableSpace S] [Fintype X]
    {P : Measure S} [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    {T : S → PMF X} (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal))
    {i : Fin d} (hB_pos : 0 < (P (B i)).toReal) :
    ∑ j : X, ENNReal.ofReal (discKernelAvg P B T i j) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ discKernelAvg_nonneg P B T i j),
    sum_discKernelAvg_eq_one hT_meas hB_pos, ENNReal.ofReal_one]

/-- The bin-averaged transition distribution on bin `i` bundled as a genuine `PMF X`. -/
noncomputable def discKernelPMF {S X : Type*} [MeasurableSpace S] [Fintype X]
    {P : Measure S} [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    {T : S → PMF X} (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal))
    {i : Fin d} (hB_pos : 0 < (P (B i)).toReal) : PMF X :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (discKernelAvg P B T i j))
    (discKernelAvg_sum_ofReal hT_meas hB_pos)

/-- Evaluating `discKernelPMF` recovers `discKernelAvg`. -/
@[simp]
lemma toReal_discKernelPMF_apply {S X : Type*} [MeasurableSpace S] [Fintype X]
    {P : Measure S} [IsFiniteMeasure P] {d : ℕ} {B : Fin d → Set S}
    {T : S → PMF X} (hT_meas : ∀ j, Measurable (fun s ↦ (T s j).toReal))
    {i : Fin d} (hB_pos : 0 < (P (B i)).toReal) (j : X) :
    (discKernelPMF hT_meas hB_pos j).toReal = discKernelAvg P B T i j := by
  rw [discKernelPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (discKernelAvg_nonneg P B T i j)]

end DiscretizationDefs

end Papers.arxiv_2408_00991

end
