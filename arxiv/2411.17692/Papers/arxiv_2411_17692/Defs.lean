module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinhao Fan, Shreesh P Mysore, "Quantifying
   information stored in synaptic connections rather than in firing activities of neural
   networks", arXiv:2411.17692 (v1), https://arxiv.org/abs/2411.17692v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.LogNormal
public import Mathlib.Probability.Independence.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hebbian Synaptic Ensembles and Fenton–Wilkinson Approximation Parameters

Model definitions and closed-form moment-matching parameter expressions for dense Hebbian synaptic
connectivity storing independent multivariate log-normal data patterns under standard Lean axioms,
following Section 2 and Section 5.2 of Xinhao Fan and Shreesh P Mysore, *Quantifying information
stored in synaptic connections rather than in firing activities of neural networks*
(`arXiv:2411.17692v1`).

## Main declarations

- `Papers.arxiv_2411_17692.IsLogNormalPatternEnsemble`: family of mutually independent
  multivariate log-normal data patterns `x^k` (`manuscript.tex:101–105`).
- `Papers.arxiv_2411_17692.hebbianWeight`, `hebbianWeightExcept`, `patternPairVec`,
  `hebbianEnsemble`, `hebbianEnsembleExcept`: Hebbian synaptic weights and ensembles together with
  their leave-one-pattern-out counterparts (`manuscript.tex:109–112, 166–170, 246, 282, 329`).
- `Papers.arxiv_2411_17692.pairLogVar`, `crossLogCov`, `weightM1`, `weightM2`,
  `weightM1Except`, `weightM2Except`, `fwLogMean`, `fwLogVar`, `fwLogStd`, `fwLogMeanExcept`,
  `fwLogVarExcept`, `fwLogStdExcept`: single-synapse Fenton–Wilkinson moment-matching parameters
  (`manuscript.tex:151–163, 168–171, 633–647, 694–701`).
- `Papers.arxiv_2411_17692.weightCovParam`, `fwLogCov`, `weightCovParamExcept`, `fwLogCovExcept`,
  `fwEnsembleMean`, `fwEnsembleCov`, `fwEnsembleMeanExcept`, `fwEnsembleCovExcept`: pairwise and
  multi-synapse Fenton–Wilkinson mean vectors and covariance matrices
  (`manuscript.tex:198–242, 250–266, 283–352, 816–845, 870–886`).
- `Papers.arxiv_2411_17692.fwMutualInfoSingle`, `fwMutualInfoPair`, `fwMutualInfoEnsemble`:
  closed-form analytical mutual-information approximations for singletons, pairs, and arbitrary
  `n`-tuples of synaptic connections (`manuscript.tex:175–182, 272–278, 357–362`).

## Source correspondence

- Equations , , ,
  , , ,
  , , , and
  Section  of `manuscript.tex`
  (`arXiv:2411.17692v1`).

## Formalization Notes

In `manuscript.tex:699`, the leave-one-out variance display `M_{2/l}` writes `\sum_{k=1}^N`
rather than `\sum_{k \neq l}^N`; `weightM2Except` implements the intended leave-one-out sum
specified in `manuscript.tex:171`.
-/

@[expose] public section

namespace Papers.arxiv_2411_17692

open MeasureTheory ProbabilityTheory Real PaperLib PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### 1. Multivariate log-normal pattern ensembles and Hebbian weights -/

/-- A family `X : κ → Ω → EuclideanSpace ℝ ι` of mutually independent `ι`-dimensional multivariate
log-normal data patterns on `(Ω, P)` with logarithmic mean vectors `μ k` and positive-semidefinite
logarithmic covariance matrices `S k`. -/
def IsLogNormalPatternEnsemble {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) (X : κ → Ω → EuclideanSpace ℝ ι)
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) : Prop :=
  iIndepFun X P ∧ (∀ k, (S k).PosSemidef) ∧
    ∀ k, HasLaw (X k) (TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)) P

/-- Definitional unfolding of `IsLogNormalPatternEnsemble`. -/
theorem isLogNormalPatternEnsemble_def {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (P : Measure Ω) (X : κ → Ω → EuclideanSpace ℝ ι)
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    IsLogNormalPatternEnsemble P X μ S ↔
      iIndepFun X P ∧ (∀ k, (S k).PosSemidef) ∧
        ∀ k, HasLaw (X k) (TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)) P :=
  Iff.rfl

@[simp, grind =]
theorem isLogNormalPatternEnsemble_iff {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ} :
    IsLogNormalPatternEnsemble P X μ S ↔
      iIndepFun X P ∧ (∀ k, (S k).PosSemidef) ∧
        ∀ k, HasLaw (X k) (TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)) P :=
  Iff.rfl

/-- Mutual independence projection of `IsLogNormalPatternEnsemble`. -/
theorem IsLogNormalPatternEnsemble.iIndepFun {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (h : IsLogNormalPatternEnsemble P X μ S) : ProbabilityTheory.iIndepFun X P := h.1

/-- Positive-semidefiniteness projection of `IsLogNormalPatternEnsemble`. -/
theorem IsLogNormalPatternEnsemble.posSemidef {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (h : IsLogNormalPatternEnsemble P X μ S) (k : κ) : (S k).PosSemidef := h.2.1 k

/-- Marginal log-normal law projection of `IsLogNormalPatternEnsemble`. -/
theorem IsLogNormalPatternEnsemble.hasLaw {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (h : IsLogNormalPatternEnsemble P X μ S) (k : κ) :
    HasLaw (X k) (TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)) P := h.2.2 k

/-- Almost-everywhere measurability of each pattern `X k` under `IsLogNormalPatternEnsemble`. -/
theorem IsLogNormalPatternEnsemble.aemeasurable {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (h : IsLogNormalPatternEnsemble P X μ S) (k : κ) : AEMeasurable (X k) P :=
  (h.hasLaw k).aemeasurable

/-- Almost-sure strict positivity of every coordinate of `X k` under
`IsLogNormalPatternEnsemble`. -/
theorem IsLogNormalPatternEnsemble.ae_pos {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (h : IsLogNormalPatternEnsemble P X μ S) (k : κ) : ∀ᵐ ω ∂P, ∀ i, 0 < X k ω i :=
  ((hasLaw_multivariateLogNormalMeasure_iff.mp (h.hasLaw k)).2).1

/-- Logarithmic Gaussian law `coordLog ∘ X k ~ N(μ k, S k)` under `IsLogNormalPatternEnsemble`. -/
theorem IsLogNormalPatternEnsemble.hasLaw_coordLog {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (h : IsLogNormalPatternEnsemble P X μ S) (k : κ) :
    HasLaw (fun ω ↦ EuclideanSpace.coordLog (X k ω)) (multivariateGaussian (μ k) (S k)) P :=
  ((hasLaw_multivariateLogNormalMeasure_iff.mp (h.hasLaw k)).2).2

/-- Characterization of `IsLogNormalPatternEnsemble` directly in terms of positive-orthant support
and logarithmic multivariate Gaussian marginals `ln(x^k) ~ N(μ^k, S^k)`. -/
theorem isLogNormalPatternEnsemble_iff_coordLog {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ} :
    IsLogNormalPatternEnsemble P X μ S ↔
      iIndepFun X P ∧ (∀ k, (S k).PosSemidef) ∧
        (∀ k, AEMeasurable (X k) P ∧ (∀ᵐ ω ∂P, ∀ i, 0 < X k ω i) ∧
          HasLaw (fun ω ↦ EuclideanSpace.coordLog (X k ω))
            (multivariateGaussian (μ k) (S k)) P) := by
  simp_rw [isLogNormalPatternEnsemble_iff, hasLaw_multivariateLogNormalMeasure_iff]

/-- Hebbian synaptic connection weight `w_{ij} = ∑_k x^k_i x^k_j` between neurons `i` and `j`. -/
noncomputable def hebbianWeight {κ ι Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (i j : ι) (ω : Ω) : ℝ :=
  ∑ k : κ, X k ω i * X k ω j

/-- Definitional unfolding of `hebbianWeight`. -/
theorem hebbianWeight_def {κ ι Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (i j : ι) :
    hebbianWeight X i j = fun ω ↦ ∑ k : κ, X k ω i * X k ω j := rfl

@[simp, grind =]
theorem hebbianWeight_apply {κ ι Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (i j : ι) (ω : Ω) :
    hebbianWeight X i j ω = ∑ k : κ, X k ω i * X k ω j := rfl

/-- Symmetry of undirected Hebbian synaptic weights: `w_{ij} = w_{ji}`. -/
theorem hebbianWeight_comm {κ ι Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (i j : ι) (ω : Ω) :
    hebbianWeight X i j ω = hebbianWeight X j i ω :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Leave-one-out Hebbian synaptic weight `w_{ij/l} = ∑_{k ≠ l} x^k_i x^k_j` excluding pattern
`l`. -/
noncomputable def hebbianWeightExcept {κ ι Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (l : κ) (i j : ι) (ω : Ω) : ℝ := by
  classical exact ∑ k ∈ Finset.univ.erase l, X k ω i * X k ω j

/-- Definitional unfolding of `hebbianWeightExcept` over `Finset.univ.erase l`. -/
theorem hebbianWeightExcept_def {κ ι Ω : Type*} [Fintype κ] [DecidableEq κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (l : κ) (i j : ι) :
    hebbianWeightExcept X l i j = fun ω ↦ ∑ k ∈ Finset.univ.erase l, X k ω i * X k ω j := by
  funext ω; unfold hebbianWeightExcept; convert rfl

@[simp, grind =]
theorem hebbianWeightExcept_apply {κ ι Ω : Type*} [Fintype κ] [DecidableEq κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (l : κ) (i j : ι) (ω : Ω) :
    hebbianWeightExcept X l i j ω = ∑ k ∈ Finset.univ.erase l, X k ω i * X k ω j :=
  congrFun (hebbianWeightExcept_def X l i j) ω

/-- Symmetry of leave-one-out Hebbian weights: `w_{ij/l} = w_{ji/l}`. -/
theorem hebbianWeightExcept_comm {κ ι Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (l : κ) (i j : ι) (ω : Ω) :
    hebbianWeightExcept X l i j ω = hebbianWeightExcept X l j i ω := by
  classical simp only [hebbianWeightExcept_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Additive decomposition `w_{ij} = w_{ij/l} + x^l_i x^l_j` isolating pattern `l`. -/
theorem hebbianWeight_eq_except_add {κ ι Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (l : κ) (i j : ι) (ω : Ω) :
    hebbianWeight X i j ω = hebbianWeightExcept X l i j ω + X l ω i * X l ω j := by
  classical
  rw [hebbianWeight_apply, hebbianWeightExcept_apply, add_comm]
  exact (Finset.add_sum_erase Finset.univ (fun k ↦ X k ω i * X k ω j) (Finset.mem_univ l)).symm

/-- Pairwise product vector `(x_{i(r)} x_{j(r)})_{r ∈ η}` of a single pattern `x` across a synaptic
ensemble `conn : η → ι × ι`. -/
noncomputable def patternPairVec {ι η : Type*}
    (x : EuclideanSpace ℝ ι) (conn : η → ι × ι) : EuclideanSpace ℝ η :=
  WithLp.toLp 2 fun r ↦ x (conn r).1 * x (conn r).2

/-- Definitional unfolding of `patternPairVec`. -/
theorem patternPairVec_def {ι η : Type*} (x : EuclideanSpace ℝ ι) (conn : η → ι × ι) :
    patternPairVec x conn = WithLp.toLp 2 fun r ↦ x (conn r).1 * x (conn r).2 := rfl

@[simp, grind =]
theorem patternPairVec_apply {ι η : Type*}
    (x : EuclideanSpace ℝ ι) (conn : η → ι × ι) (r : η) :
    patternPairVec x conn r = x (conn r).1 * x (conn r).2 := rfl

/-- Synaptic weight ensemble vector `w = (w_{i(r), j(r)})_{r ∈ η}` in `EuclideanSpace ℝ η`. -/
noncomputable def hebbianEnsemble {κ ι η Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (conn : η → ι × ι) (ω : Ω) : EuclideanSpace ℝ η :=
  WithLp.toLp 2 fun r ↦ hebbianWeight X (conn r).1 (conn r).2 ω

/-- Definitional unfolding of `hebbianEnsemble`. -/
theorem hebbianEnsemble_def {κ ι η Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (conn : η → ι × ι) :
    hebbianEnsemble X conn =
      fun ω ↦ WithLp.toLp 2 fun r ↦ hebbianWeight X (conn r).1 (conn r).2 ω := rfl

@[simp, grind =]
theorem hebbianEnsemble_apply {κ ι η Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (conn : η → ι × ι) (ω : Ω) (r : η) :
    hebbianEnsemble X conn ω r = hebbianWeight X (conn r).1 (conn r).2 ω := rfl

/-- Leave-one-out synaptic weight ensemble vector `w_{/l} = (w_{i(r), j(r)/l})_{r ∈ η}`. -/
noncomputable def hebbianEnsembleExcept {κ ι η Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (l : κ) (conn : η → ι × ι) (ω : Ω) : EuclideanSpace ℝ η :=
  WithLp.toLp 2 fun r ↦ hebbianWeightExcept X l (conn r).1 (conn r).2 ω

/-- Definitional unfolding of `hebbianEnsembleExcept`. -/
theorem hebbianEnsembleExcept_def {κ ι η Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (l : κ) (conn : η → ι × ι) :
    hebbianEnsembleExcept X l conn =
      fun ω ↦ WithLp.toLp 2 fun r ↦ hebbianWeightExcept X l (conn r).1 (conn r).2 ω := rfl

@[simp, grind =]
theorem hebbianEnsembleExcept_apply {κ ι η Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (l : κ) (conn : η → ι × ι) (ω : Ω) (r : η) :
    hebbianEnsembleExcept X l conn ω r = hebbianWeightExcept X l (conn r).1 (conn r).2 ω := rfl

/-- Vector shift decomposition `w = w_{/l} + patternPairVec (x^l) conn`. -/
theorem hebbianEnsemble_eq_except_add {κ ι η Ω : Type*} [Fintype κ]
    (X : κ → Ω → EuclideanSpace ℝ ι) (l : κ) (conn : η → ι × ι) (ω : Ω) :
    hebbianEnsemble X conn ω =
      hebbianEnsembleExcept X l conn ω + patternPairVec (X l ω) conn := by
  ext r
  rw [PiLp.add_apply, hebbianEnsemble_apply, hebbianEnsembleExcept_apply, patternPairVec_apply,
    hebbianWeight_eq_except_add]

/-! ### 2. Fenton–Wilkinson closed-form moment-matching parameters -/

/-- Logarithmic variance `S_{ii} + S_{jj} + 2 S_{ij}` of `ln(x_i x_j)` for covariance matrix `S`. -/
def pairLogVar {ι : Type*} (S : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  S i i + S j j + 2 * S i j

/-- Definitional unfolding of `pairLogVar`. -/
theorem pairLogVar_def {ι : Type*} (S : Matrix ι ι ℝ) (i j : ι) :
    pairLogVar S i j = S i i + S j j + 2 * S i j := rfl

/-- For symmetric `S`, `pairLogVar S i j = pairLogVar S j i`. -/
theorem pairLogVar_comm {ι : Type*} {S : Matrix ι ι ℝ} (hS : S.IsSymm) (i j : ι) :
    pairLogVar S i j = pairLogVar S j i := by
  rw [pairLogVar_def, pairLogVar_def, hS.apply i j]; ring

/-- For positive-semidefinite `S`, `pairLogVar S i j` is nonnegative. -/
theorem pairLogVar_nonneg {ι : Type*} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    0 ≤ pairLogVar S i j := by
  have hsub : (S.submatrix ![i, j] ![i, j]).PosSemidef := hS.submatrix ![i, j]
  have hnn := hsub.dotProduct_mulVec_nonneg ![1, 1]
  have hsymm : S j i = S i j := by simpa using hS.isHermitian.apply i j
  have heq : star (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (S.submatrix ![i, j] ![i, j] *ᵥ ![1, 1]) =
      pairLogVar S i j := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pairLogVar_def, hsymm]
    ring
  rwa [heq] at hnn

/-- Cross-pair logarithmic covariance sum `S_{im} + S_{in} + S_{jm} + S_{jn}` over
`{i, j} × {m, n}`. -/
def crossLogCov {ι : Type*} (S : Matrix ι ι ℝ) (i j m n : ι) : ℝ :=
  S i m + S i n + S j m + S j n

/-- Definitional unfolding of `crossLogCov`. -/
theorem crossLogCov_def {ι : Type*} (S : Matrix ι ι ℝ) (i j m n : ι) :
    crossLogCov S i j m n = S i m + S i n + S j m + S j n := rfl

/-- On the diagonal `(m, n) = (i, j)` of a symmetric matrix `S`, `crossLogCov` reduces to
`pairLogVar`. -/
theorem crossLogCov_self_of_isSymm {ι : Type*} {S : Matrix ι ι ℝ} (hS : S.IsSymm) (i j : ι) :
    crossLogCov S i j i j = pairLogVar S i j := by
  rw [crossLogCov_def, pairLogVar_def, hS.apply j i]; ring

/-- Symmetry of `crossLogCov` under swapping `(i, j)` and `(m, n)` for symmetric `S`. -/
theorem crossLogCov_comm_of_isSymm {ι : Type*} {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (i j m n : ι) : crossLogCov S i j m n = crossLogCov S m n i j := by
  rw [crossLogCov_def, crossLogCov_def, hS.apply m i, hS.apply m j, hS.apply n i, hS.apply n j]
  ring

/-- Closed-form first moment `M_1 = E[w_{ij}]` (`manuscript.tex:157–159, 633–636`). -/
noncomputable def weightM1 {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) : ℝ :=
  ∑ k : κ, Real.exp (μ k i + μ k j + pairLogVar (S k) i j / 2)

/-- Definitional unfolding of `weightM1`. -/
theorem weightM1_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) :
    weightM1 μ S i j = ∑ k : κ, Real.exp (μ k i + μ k j + pairLogVar (S k) i j / 2) := rfl

/-- Strict positivity of `weightM1` when at least one pattern is present (`[Nonempty κ]`). -/
theorem weightM1_pos {κ ι : Type*} [Fintype κ] [Nonempty κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) :
    0 < weightM1 μ S i j :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Closed-form variance `M_2 = Var[w_{ij}]` (`manuscript.tex:160–162, 637–640`). -/
noncomputable def weightM2 {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) : ℝ :=
  ∑ k : κ, (Real.exp (pairLogVar (S k) i j) - 1) *
    Real.exp (2 * (μ k i + μ k j) + pairLogVar (S k) i j)

/-- Definitional unfolding of `weightM2`. -/
theorem weightM2_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) :
    weightM2 μ S i j = ∑ k : κ, (Real.exp (pairLogVar (S k) i j) - 1) *
      Real.exp (2 * (μ k i + μ k j) + pairLogVar (S k) i j) := rfl

/-- Leave-one-out first moment `M_{1/l} = E[w_{ij/l}]` (`manuscript.tex:171, 697–698`). -/
noncomputable def weightM1Except {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) : ℝ := by
  classical exact ∑ k ∈ Finset.univ.erase l, Real.exp (μ k i + μ k j + pairLogVar (S k) i j / 2)

@[simp]
theorem weightM1Except_eq_sum_erase {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) :
    weightM1Except μ S l i j =
      ∑ k ∈ Finset.univ.erase l, Real.exp (μ k i + μ k j + pairLogVar (S k) i j / 2) := by
  unfold weightM1Except; convert rfl

/-- Leave-one-out variance `M_{2/l} = Var[w_{ij/l}]` (`manuscript.tex:171`). -/
noncomputable def weightM2Except {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) : ℝ := by
  classical
  exact ∑ k ∈ Finset.univ.erase l, (Real.exp (pairLogVar (S k) i j) - 1) *
    Real.exp (2 * (μ k i + μ k j) + pairLogVar (S k) i j)

@[simp]
theorem weightM2Except_eq_sum_erase {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) :
    weightM2Except μ S l i j =
      ∑ k ∈ Finset.univ.erase l, (Real.exp (pairLogVar (S k) i j) - 1) *
        Real.exp (2 * (μ k i + μ k j) + pairLogVar (S k) i j) := by
  unfold weightM2Except; convert rfl

/-- Fenton–Wilkinson logarithmic variance parameter `σ_{w_{ij}}^2 = ln(1 + M_2 / M_1^2)`
(`manuscript.tex:152, 646`). -/
noncomputable def fwLogVar {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) : ℝ :=
  Real.log (1 + weightM2 μ S i j / (weightM1 μ S i j) ^ 2)

/-- Definitional unfolding of `fwLogVar`. -/
theorem fwLogVar_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) :
    fwLogVar μ S i j = Real.log (1 + weightM2 μ S i j / (weightM1 μ S i j) ^ 2) := rfl

/-- Fenton–Wilkinson logarithmic standard deviation `σ_{w_{ij}} = √(σ_{w_{ij}}^2)`. -/
noncomputable def fwLogStd {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) : ℝ :=
  Real.sqrt (fwLogVar μ S i j)

/-- Definitional unfolding of `fwLogStd`. -/
theorem fwLogStd_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) :
    fwLogStd μ S i j = Real.sqrt (fwLogVar μ S i j) := rfl

/-- Fenton–Wilkinson logarithmic mean parameter `μ_{w_{ij}} = ln M_1 - (1/2) ln(1 + M_2 / M_1^2)`
(`manuscript.tex:152, 645`). -/
noncomputable def fwLogMean {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) : ℝ :=
  Real.log (weightM1 μ S i j) - 2⁻¹ * Real.log (1 + weightM2 μ S i j / (weightM1 μ S i j) ^ 2)

/-- Definitional unfolding of `fwLogMean`. -/
theorem fwLogMean_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι) :
    fwLogMean μ S i j =
      Real.log (weightM1 μ S i j) -
        2⁻¹ * Real.log (1 + weightM2 μ S i j / (weightM1 μ S i j) ^ 2) := rfl

/-- Leave-one-out Fenton–Wilkinson logarithmic variance `σ_{w_{ij/l}}^2`
(`manuscript.tex:696`). -/
noncomputable def fwLogVarExcept {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) : ℝ :=
  Real.log (1 + weightM2Except μ S l i j / (weightM1Except μ S l i j) ^ 2)

/-- Definitional unfolding of `fwLogVarExcept`. -/
theorem fwLogVarExcept_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) :
    fwLogVarExcept μ S l i j =
      Real.log (1 + weightM2Except μ S l i j / (weightM1Except μ S l i j) ^ 2) := rfl

/-- Leave-one-out Fenton–Wilkinson logarithmic standard deviation `σ_{w_{ij/l}}`. -/
noncomputable def fwLogStdExcept {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) : ℝ :=
  Real.sqrt (fwLogVarExcept μ S l i j)

/-- Definitional unfolding of `fwLogStdExcept`. -/
theorem fwLogStdExcept_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) :
    fwLogStdExcept μ S l i j = Real.sqrt (fwLogVarExcept μ S l i j) := rfl

/-- Leave-one-out Fenton–Wilkinson logarithmic mean `μ_{w_{ij/l}}` (`manuscript.tex:695`). -/
noncomputable def fwLogMeanExcept {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) : ℝ :=
  Real.log (weightM1Except μ S l i j) -
    2⁻¹ * Real.log (1 + weightM2Except μ S l i j / (weightM1Except μ S l i j) ^ 2)

/-- Definitional unfolding of `fwLogMeanExcept`. -/
theorem fwLogMeanExcept_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) :
    fwLogMeanExcept μ S l i j =
      Real.log (weightM1Except μ S l i j) -
        2⁻¹ * Real.log (1 + weightM2Except μ S l i j / (weightM1Except μ S l i j) ^ 2) := rfl

/-- Closed-form covariance parameter `Cov[w_{ij}, w_{mn}]` (`manuscript.tex:816–825`). -/
noncomputable def weightCovParam {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j m n : ι) : ℝ :=
  ∑ k : κ, Real.exp ((μ k i + μ k j + μ k m + μ k n) +
      ((S k) i i + (S k) j j + (S k) m m + (S k) n n) / 2 + ((S k) i j + (S k) m n)) *
    (Real.exp (crossLogCov (S k) i j m n) - 1)

/-- Definitional unfolding of `weightCovParam`. -/
theorem weightCovParam_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j m n : ι) :
    weightCovParam μ S i j m n =
      ∑ k : κ, Real.exp ((μ k i + μ k j + μ k m + μ k n) +
          ((S k) i i + (S k) j j + (S k) m m + (S k) n n) / 2 + ((S k) i j + (S k) m n)) *
        (Real.exp (crossLogCov (S k) i j m n) - 1) := rfl

/-- Fenton–Wilkinson logarithmic covariance `σ_{w_{ij, mn}}` between `ln w_{ij}` and `ln w_{mn}`
as stated in Proposition 2.1 (`manuscript.tex:220–236, 829–844`). -/
noncomputable def fwLogCov {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j m n : ι) : ℝ :=
  Real.log (1 + weightCovParam μ S i j m n /
    ∑ k : κ, ∑ g : κ, Real.exp ((μ k i + μ k j) + (μ g m + μ g n) +
      ((S k) i i + (S k) j j) / 2 + ((S g) m m + (S g) n n) / 2 + (S k) i j + (S g) m n))

/-- Definitional unfolding of `fwLogCov`. -/
theorem fwLogCov_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j m n : ι) :
    fwLogCov μ S i j m n =
      Real.log (1 + weightCovParam μ S i j m n /
        ∑ k : κ, ∑ g : κ, Real.exp ((μ k i + μ k j) + (μ g m + μ g n) +
          ((S k) i i + (S k) j j) / 2 + ((S g) m m + (S g) n n) / 2 +
            (S k) i j + (S g) m n)) := rfl

/-- Factored form `fwLogCov = ln(1 + weightCovParam / (weightM1 i j * weightM1 m n))`. -/
theorem fwLogCov_eq_log_one_add_div {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j m n : ι) :
    fwLogCov μ S i j m n =
      Real.log (1 + weightCovParam μ S i j m n / (weightM1 μ S i j * weightM1 μ S m n)) := by
  rw [fwLogCov_def, weightM1_def, weightM1_def, Finset.sum_mul_sum]
  congr 3; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Real.exp_add]; congr 1; simp [pairLogVar_def]; ring

/-- Diagonal consistency: `fwLogCov μ S i j i j = fwLogVar μ S i j` when each `S k` is symmetric. -/
theorem fwLogCov_self {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).IsSymm) (i j : ι) :
    fwLogCov μ S i j i j = fwLogVar μ S i j := by
  rw [fwLogCov_eq_log_one_add_div, fwLogVar_def, sq]
  congr 3; rw [weightCovParam_def, weightM2_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [crossLogCov_self_of_isSymm (hS k) i j, mul_comm]; congr 2; simp [pairLogVar_def]; ring

/-- Symmetry of `fwLogCov` under swapping `(i, j)` and `(m, n)` when each `S k` is symmetric. -/
theorem fwLogCov_symm {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).IsSymm) (i j m n : ι) :
    fwLogCov μ S i j m n = fwLogCov μ S m n i j := by
  rw [fwLogCov_eq_log_one_add_div, fwLogCov_eq_log_one_add_div, mul_comm (weightM1 μ S i j)]
  congr 3; rw [weightCovParam_def, weightCovParam_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [crossLogCov_comm_of_isSymm (hS k) i j m n]; congr 2; ring

/-- Leave-one-out covariance parameter `Cov[w_{ij/l}, w_{mn/l}]`. -/
noncomputable def weightCovParamExcept {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j m n : ι) : ℝ := by
  classical
  exact ∑ k ∈ Finset.univ.erase l, Real.exp ((μ k i + μ k j + μ k m + μ k n) +
      ((S k) i i + (S k) j j + (S k) m m + (S k) n n) / 2 + ((S k) i j + (S k) m n)) *
    (Real.exp (crossLogCov (S k) i j m n) - 1)

@[simp]
theorem weightCovParamExcept_eq_sum_erase {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j m n : ι) :
    weightCovParamExcept μ S l i j m n =
      ∑ k ∈ Finset.univ.erase l, Real.exp ((μ k i + μ k j + μ k m + μ k n) +
          ((S k) i i + (S k) j j + (S k) m m + (S k) n n) / 2 + ((S k) i j + (S k) m n)) *
        (Real.exp (crossLogCov (S k) i j m n) - 1) := by
  unfold weightCovParamExcept; convert rfl

/-- Leave-one-out Fenton–Wilkinson logarithmic covariance `σ_{w_{ij, mn/l}}`
(`manuscript.tex:870–885`). -/
noncomputable def fwLogCovExcept {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j m n : ι) : ℝ := by
  classical
  exact Real.log (1 + weightCovParamExcept μ S l i j m n /
    ∑ k ∈ Finset.univ.erase l, ∑ g ∈ Finset.univ.erase l,
      Real.exp ((μ k i + μ k j) + (μ g m + μ g n) +
        ((S k) i i + (S k) j j) / 2 + ((S g) m m + (S g) n n) / 2 + (S k) i j + (S g) m n))

/-- Factored form of `fwLogCovExcept` in terms of `weightM1Except`. -/
theorem fwLogCovExcept_eq_log_one_add_div {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j m n : ι) :
    fwLogCovExcept μ S l i j m n =
      Real.log (1 + weightCovParamExcept μ S l i j m n /
        (weightM1Except μ S l i j * weightM1Except μ S l m n)) := by
  classical
  unfold fwLogCovExcept
  rw [weightM1Except_eq_sum_erase, weightM1Except_eq_sum_erase, Finset.sum_mul_sum]
  congr 3; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Real.exp_add]; congr 1; simp [pairLogVar_def]; ring

/-- Diagonal consistency for `fwLogCovExcept`. -/
theorem fwLogCovExcept_self {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).IsSymm)
    (l : κ) (i j : ι) :
    fwLogCovExcept μ S l i j i j = fwLogVarExcept μ S l i j := by
  classical
  rw [fwLogCovExcept_eq_log_one_add_div, fwLogVarExcept_def, sq]
  congr 3; rw [weightCovParamExcept_eq_sum_erase, weightM2Except_eq_sum_erase]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [crossLogCov_self_of_isSymm (hS k) i j, mul_comm]; congr 2; simp [pairLogVar_def]; ring

/-- Symmetry of `fwLogCovExcept` under swapping `(i, j)` and `(m, n)`. -/
theorem fwLogCovExcept_symm {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).IsSymm)
    (l : κ) (i j m n : ι) :
    fwLogCovExcept μ S l i j m n = fwLogCovExcept μ S l m n i j := by
  classical
  rw [fwLogCovExcept_eq_log_one_add_div, fwLogCovExcept_eq_log_one_add_div,
    mul_comm (weightM1Except μ S l i j)]
  congr 3; rw [weightCovParamExcept_eq_sum_erase, weightCovParamExcept_eq_sum_erase]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [crossLogCov_comm_of_isSymm (hS k) i j m n]; congr 2; ring

/-! ### 3. Ensemble Fenton–Wilkinson matrices and analytical mutual information -/

/-- Fenton–Wilkinson logarithmic mean vector `μ_w` for an ensemble `conn : η → ι × ι`
(`manuscript.tex:292–297`). -/
noncomputable def fwEnsembleMean {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (conn : η → ι × ι) :
    EuclideanSpace ℝ η :=
  WithLp.toLp 2 fun r ↦ fwLogMean μ S (conn r).1 (conn r).2

/-- Definitional unfolding of `fwEnsembleMean`. -/
theorem fwEnsembleMean_def {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (conn : η → ι × ι) :
    fwEnsembleMean μ S conn = WithLp.toLp 2 fun r ↦ fwLogMean μ S (conn r).1 (conn r).2 := rfl

@[simp, grind =]
theorem fwEnsembleMean_apply {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (conn : η → ι × ι) (r : η) :
    fwEnsembleMean μ S conn r = fwLogMean μ S (conn r).1 (conn r).2 := rfl

/-- Fenton–Wilkinson logarithmic covariance matrix `Σ_w` for an ensemble `conn : η → ι × ι`
(`manuscript.tex:298–305`). -/
noncomputable def fwEnsembleCov {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (conn : η → ι × ι) :
    Matrix η η ℝ :=
  Matrix.of fun r s ↦ fwLogCov μ S (conn r).1 (conn r).2 (conn s).1 (conn s).2

/-- Definitional unfolding of `fwEnsembleCov`. -/
theorem fwEnsembleCov_def {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (conn : η → ι × ι) :
    fwEnsembleCov μ S conn =
      Matrix.of fun r s ↦ fwLogCov μ S (conn r).1 (conn r).2 (conn s).1 (conn s).2 := rfl

@[simp, grind =]
theorem fwEnsembleCov_apply {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (conn : η → ι × ι) (r s : η) :
    fwEnsembleCov μ S conn r s = fwLogCov μ S (conn r).1 (conn r).2 (conn s).1 (conn s).2 := rfl

/-- Leave-one-out Fenton–Wilkinson logarithmic mean vector `μ_{w_{/l}}`
(`manuscript.tex:339–344`). -/
noncomputable def fwEnsembleMeanExcept {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (conn : η → ι × ι) :
    EuclideanSpace ℝ η :=
  WithLp.toLp 2 fun r ↦ fwLogMeanExcept μ S l (conn r).1 (conn r).2

/-- Definitional unfolding of `fwEnsembleMeanExcept`. -/
theorem fwEnsembleMeanExcept_def {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (conn : η → ι × ι) :
    fwEnsembleMeanExcept μ S l conn =
      WithLp.toLp 2 fun r ↦ fwLogMeanExcept μ S l (conn r).1 (conn r).2 := rfl

@[simp, grind =]
theorem fwEnsembleMeanExcept_apply {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (conn : η → ι × ι) (r : η) :
    fwEnsembleMeanExcept μ S l conn r = fwLogMeanExcept μ S l (conn r).1 (conn r).2 := rfl

/-- Leave-one-out Fenton–Wilkinson logarithmic covariance matrix `Σ_{w_{/l}}`
(`manuscript.tex:345–350`). -/
noncomputable def fwEnsembleCovExcept {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (conn : η → ι × ι) :
    Matrix η η ℝ :=
  Matrix.of fun r s ↦ fwLogCovExcept μ S l (conn r).1 (conn r).2 (conn s).1 (conn s).2

/-- Definitional unfolding of `fwEnsembleCovExcept`. -/
theorem fwEnsembleCovExcept_def {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (conn : η → ι × ι) :
    fwEnsembleCovExcept μ S l conn =
      Matrix.of fun r s ↦ fwLogCovExcept μ S l (conn r).1 (conn r).2 (conn s).1 (conn s).2 := rfl

@[simp, grind =]
theorem fwEnsembleCovExcept_apply {κ ι η : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (conn : η → ι × ι) (r s : η) :
    fwEnsembleCovExcept μ S l conn r s =
      fwLogCovExcept μ S l (conn r).1 (conn r).2 (conn s).1 (conn s).2 := rfl

/-- Analytical Fenton–Wilkinson mutual-information approximation (in nats) for a single synaptic
connection `w_{ij}` and data pattern `x^l` (Proposition 1.2, `manuscript.tex:178, 657`). -/
noncomputable def fwMutualInfoSingle {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) : ℝ :=
  (fwLogMean μ S i j - fwLogMeanExcept μ S l i j) +
    (Real.log (fwLogStd μ S i j) - Real.log (fwLogStdExcept μ S l i j))

/-- Definitional unfolding of `fwMutualInfoSingle`. -/
theorem fwMutualInfoSingle_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) :
    fwMutualInfoSingle μ S l i j =
      (fwLogMean μ S i j - fwLogMeanExcept μ S l i j) +
        (Real.log (fwLogStd μ S i j) - Real.log (fwLogStdExcept μ S l i j)) := rfl

/-- Analytical Fenton–Wilkinson mutual-information approximation (in nats) for a pair of synaptic
connections `(w_{ij}, w_{mn})` and data pattern `x^l` (Proposition 2.2,
`manuscript.tex:275, 853`). -/
noncomputable def fwMutualInfoPair {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j m n : ι) : ℝ :=
  (fwLogMean μ S i j + fwLogMean μ S m n - fwLogMeanExcept μ S l i j - fwLogMeanExcept μ S l m n) +
    2⁻¹ * Real.log (fwEnsembleCov μ S ![(i, j), (m, n)]).det -
    2⁻¹ * Real.log (fwEnsembleCovExcept μ S l ![(i, j), (m, n)]).det

/-- Definitional unfolding of `fwMutualInfoPair`. -/
theorem fwMutualInfoPair_def {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j m n : ι) :
    fwMutualInfoPair μ S l i j m n =
      (fwLogMean μ S i j + fwLogMean μ S m n -
        fwLogMeanExcept μ S l i j - fwLogMeanExcept μ S l m n) +
        2⁻¹ * Real.log (fwEnsembleCov μ S ![(i, j), (m, n)]).det -
        2⁻¹ * Real.log (fwEnsembleCovExcept μ S l ![(i, j), (m, n)]).det := rfl

/-- Analytical Fenton–Wilkinson mutual-information approximation (in nats) for an arbitrary finite
ensemble `conn : η → ι × ι` of synaptic connections and data pattern `x^l`
(Proposition 3, `manuscript.tex:360, 901`). -/
noncomputable def fwMutualInfoEnsemble {κ ι η : Type*} [Fintype κ] [Fintype η] [DecidableEq η]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (conn : η → ι × ι) : ℝ :=
  (∑ r : η, (fwLogMean μ S (conn r).1 (conn r).2 - fwLogMeanExcept μ S l (conn r).1 (conn r).2)) +
    2⁻¹ * Real.log (fwEnsembleCov μ S conn).det -
    2⁻¹ * Real.log (fwEnsembleCovExcept μ S l conn).det

/-- Definitional unfolding of `fwMutualInfoEnsemble`. -/
theorem fwMutualInfoEnsemble_def {κ ι η : Type*} [Fintype κ] [Fintype η] [DecidableEq η]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (conn : η → ι × ι) :
    fwMutualInfoEnsemble μ S l conn =
      (∑ r : η,
        (fwLogMean μ S (conn r).1 (conn r).2 - fwLogMeanExcept μ S l (conn r).1 (conn r).2)) +
        2⁻¹ * Real.log (fwEnsembleCov μ S conn).det -
        2⁻¹ * Real.log (fwEnsembleCovExcept μ S l conn).det := rfl

/-- Specializing `fwMutualInfoEnsemble` to `Fin 2` recovers `fwMutualInfoPair`. -/
theorem fwMutualInfoEnsemble_fin2_eq_pair {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (l : κ) (i j m n : ι) :
    fwMutualInfoEnsemble μ S l ![(i, j), (m, n)] = fwMutualInfoPair μ S l i j m n := by
  rw [fwMutualInfoEnsemble_def, fwMutualInfoPair_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Specializing `fwMutualInfoEnsemble` to `Fin 1` recovers `fwMutualInfoSingle` whenever
`0 < fwLogVar μ S i j`, `0 < fwLogVarExcept μ S l i j`, and each `S k` is symmetric. -/
theorem fwMutualInfoEnsemble_fin1_eq_single {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).IsSymm)
    (l : κ) (i j : ι) (hv : 0 < fwLogVar μ S i j) (hvEx : 0 < fwLogVarExcept μ S l i j) :
    fwMutualInfoEnsemble μ S l (fun _ : Fin 1 ↦ (i, j)) = fwMutualInfoSingle μ S l i j := by
  rw [fwMutualInfoEnsemble_def, fwMutualInfoSingle_def, Fin.sum_univ_one, Matrix.det_fin_one,
    Matrix.det_fin_one, fwEnsembleCov_apply, fwEnsembleCovExcept_apply, fwLogCov_self μ hS,
    fwLogCovExcept_self μ hS, fwLogStd_def, fwLogStdExcept_def, Real.log_sqrt hv.le,
    Real.log_sqrt hvEx.le]
  ring

end Papers.arxiv_2411_17692
