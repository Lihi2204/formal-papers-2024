module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01977.Assumptions
public import Papers.arxiv_2404_01977.OlsEstimationRate
public import Papers.arxiv_2404_01977.PopulationCLT
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Network Sandwich Covariance Consistency and Asymptotic Positive Definiteness

Formalization of the truncated network sandwich covariance estimator `\label{sigma_est}`, its
entrywise consistency toward $n^{-1} X_n^{\mathsf{T}} \Sigma_n X_n$ in probability, and its
asymptotic positive definiteness from Jing Lei, Kehui Chen, and Haeun Moon, "Least Squares
Inference for Data with Network Dependency" (`arXiv:2404.01977v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2404_01977.sandwichMatrix`,
  `Papers.arxiv_2404_01977.sandwichMatrix_isSymm`,
  `Papers.arxiv_2404_01977.measurable_sandwichMatrix_apply`,
  `Papers.arxiv_2404_01977.measurable_sandwichMatrix`: truncated residual sandwich estimator
  $\widehat{X^{\mathsf{T}} \Sigma X}_{rs} =
  \sum_{i=1}^n \sum_{j : d(i, j) \le m} x_{ir} x_{js} \hat{\epsilon}_i \hat{\epsilon}_j$,
  symmetry under network distance symmetry, and measurability.
- `Papers.arxiv_2404_01977.tendstoInMeasure_inv_nat_smul_sandwichMatrix_sub`: entrywise
  consistency $n^{-1} \widehat{X_n^{\mathsf{T}} \Sigma_n X_n} -
  n^{-1} X_n^{\mathsf{T}} \Sigma_n X_n \to_P 0$ along $m_n = C \log n$.
- `Papers.arxiv_2404_01977.tendsto_measureReal_not_posDef_sandwichMatrix`: asymptotic positive
  definiteness of $\widehat{X_n^{\mathsf{T}} \Sigma_n X_n}$ with probability tending to $1$.

## Source correspondence

From `OLSnetwork.tex` (`arXiv:2404.01977v1`), Section 2 and
Appendix A.2:

- `\label{sigma_est}`: `sandwichMatrix`, `sandwichMatrix_isSymm`, `measurable_sandwichMatrix`.
- Appendix A.2:
  `tendstoInMeasure_inv_nat_smul_sandwichMatrix_sub`,
  `tendsto_measureReal_not_posDef_sandwichMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_01977

/-! ### 1. Sandwich Estimator Definition, Symmetry, and Measurability -/

section SandwichDefinitions

/-- Network sandwich variance estimator at truncation radius `m`:
$\widehat{X^{\mathsf{T}} \Sigma X}_{rs} =
\sum_{i=1}^n \sum_{j : d(i,j) \le m} x_{ir} x_{js} \hat{\epsilon}_i \hat{\epsilon}_j$,
where $\hat{\epsilon} = Y - X \hat{\beta}$ is the vector of OLS residuals. -/
noncomputable def sandwichMatrix {p : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (n : ℕ) (m : ℝ≥0∞) (ω : Ω n) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r s ↦
    ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
      X n i r * X n j s *
        ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) i *
        ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) j

lemma sandwichMatrix_def {p : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (n : ℕ) (m : ℝ≥0∞) (ω : Ω n) :
    sandwichMatrix d X Y n m ω =
      Matrix.of fun r s ↦
        ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
          X n i r * X n j s *
            ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) i *
            ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) j := rfl

@[simp, grind =]
theorem sandwichMatrix_apply {p : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (n : ℕ) (m : ℝ≥0∞) (ω : Ω n) (r s : Fin p) :
    sandwichMatrix d X Y n m ω r s =
      ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
        X n i r * X n j s *
          ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) i *
          ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) j := rfl

/-- Symmetry of `sandwichMatrix` whenever the distance function `d n` is symmetric. -/
theorem sandwichMatrix_isSymm {p : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (n : ℕ) (hd : ∀ i j, d n i j = d n j i)
    (m : ℝ≥0∞) (ω : Ω n) :
    (sandwichMatrix d X Y n m ω).IsSymm := by
  ext r s
  simp only [Matrix.transpose_apply, sandwichMatrix_apply]
  simp_rw [neighborhoodBall_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hd j i]
  split_ifs
  · ring
  · rfl

private lemma continuous_multipleOlsResidual_coord {p n : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    Continuous (fun y : Fin n → ℝ ↦ ProbabilityTheory.multipleOlsResidual X y i) := by
  have hCont : Continuous (fun y : Fin n → ℝ ↦
      y i - (X *ᵥ ((ProbabilityTheory.gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) i) := by
    refine (continuous_apply i).sub ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
    refine continuous_finsetSum Finset.univ fun r _ ↦ continuous_const.mul ?_
    exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  refine hCont.congr fun y ↦ ?_
  simp [ProbabilityTheory.multipleOlsResidual_apply, ProbabilityTheory.multipleOlsEstimate_def]

/-- Measurability of every entry of `sandwichMatrix` when coordinates of `Y n` are measurable. -/
theorem measurable_sandwichMatrix_apply {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    {Y : ∀ k, Ω k → Fin k → ℝ} (n : ℕ) (hY : ∀ i, Measurable (fun ω ↦ Y n ω i))
    (m : ℝ≥0∞) (r s : Fin p) :
    Measurable (fun ω ↦ sandwichMatrix d X Y n m ω r s) := by
  have hYVec : Measurable (Y n) := measurable_pi_iff.mpr hY
  have hRes : ∀ i : Fin n, Measurable
      (fun ω ↦ ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) i) := fun i ↦
    (continuous_multipleOlsResidual_coord (X n) i).measurable.comp hYVec
  simp_rw [sandwichMatrix_apply]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact (measurable_const.mul (hRes i)).mul (hRes j)

/-- Measurability of `sandwichMatrix` when coordinates of `Y n` are measurable. -/
theorem measurable_sandwichMatrix {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    {Y : ∀ k, Ω k → Fin k → ℝ} (n : ℕ) (hY : ∀ i, Measurable (fun ω ↦ Y n ω i))
    (m : ℝ≥0∞) :
    Measurable (sandwichMatrix d X Y n m) :=
  Matrix.measurable_iff.mpr (measurable_sandwichMatrix_apply d X n hY m)

end SandwichDefinitions

/-! ### 2. Entrywise Consistency of `sandwichMatrix` -/

section SandwichConsistency

private lemma residual_sub_noise_abs_le {p n : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ i j, |X i j| ≤ c) {y ε : Fin n → ℝ} {β : Fin p → ℝ}
    (hy : y = X *ᵥ β + ε) (i : Fin n) :
    |ProbabilityTheory.multipleOlsResidual X y i - ε i| ≤
      c * Real.sqrt p * ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate X y - β)‖ := by
  let dβ : Fin p → ℝ := ProbabilityTheory.multipleOlsEstimate X y - β
  have hResEq : ProbabilityTheory.multipleOlsResidual X y i - ε i = -(X *ᵥ dβ) i := by
    have hy' : y i - ε i = (X *ᵥ β) i := by rw [hy]; simp
    rw [ProbabilityTheory.multipleOlsResidual_apply]
    simp only [dβ, Matrix.mulVec_sub, Pi.sub_apply]
    linarith [hy']
  have hAbsSum : |(X *ᵥ dβ) i| ≤ c * ∑ r : Fin p, |dβ r| := by
    calc |(X *ᵥ dβ) i| = |∑ r : Fin p, X i r * dβ r| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ r : Fin p, |X i r * dβ r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin p, |X i r| * |dβ r| := by simp_rw [abs_mul]
      _ ≤ ∑ r : Fin p, c * |dβ r| := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right (hX i r) (abs_nonneg _)
      _ = c * ∑ r : Fin p, |dβ r| := (Finset.mul_sum _ _ _).symm
  have hCS : ∑ r : Fin p, |dβ r| ≤ Real.sqrt p * ‖WithLp.toLp 2 dβ‖ := by
    have hSq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
      (fun _ ↦ (1 : ℝ)) (fun r ↦ |dβ r|)
    have hNormSq : ∑ r : Fin p, |dβ r| ^ 2 = ‖WithLp.toLp 2 dβ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, sq]
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hNormSq] at hSq
    have hSq' : (∑ r : Fin p, |dβ r|) ^ 2 ≤ (Real.sqrt p * ‖WithLp.toLp 2 dβ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      exact hSq
    exact le_of_sq_le_sq hSq' (by positivity)
  rw [hResEq, abs_neg]
  calc |(X *ᵥ dβ) i| ≤ c * ∑ r : Fin p, |dβ r| := hAbsSum
    _ ≤ c * (Real.sqrt p * ‖WithLp.toLp 2 dβ‖) := mul_le_mul_of_nonneg_left hCS hc
    _ = c * Real.sqrt p * ‖WithLp.toLp 2 dβ‖ := by ring

private lemma sandwichMatrix_sub_sampleTruncWeightedQuad_le {p n : ℕ}
    {d : Fin n → Fin n → ℝ≥0∞} (hd : IsNetworkDistance d)
    {X : Matrix (Fin n) (Fin p) ℝ} {c : ℝ} (hc : 0 ≤ c) (hX : ∀ i j, |X i j| ≤ c)
    {y ε : Fin n → ℝ} {β : Fin p → ℝ} (hy : y = X *ᵥ β + ε)
    (m : ℝ≥0∞) (r s : Fin p) :
    |Matrix.of (fun r' s' ↦ ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i,
        X i r' * X j s' * ProbabilityTheory.multipleOlsResidual X y i *
          ProbabilityTheory.multipleOlsResidual X y j) r s -
      ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i,
        X i r * X j s * ε i * ε j| ≤
      c ^ 2 * ((c ^ 2 * (p : ℝ) *
          ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate X y - β)‖ ^ 2) *
          ∑ i : Fin n, (neighborhoodSize d m i : ℝ) +
        (2 * c * Real.sqrt p *
          ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate X y - β)‖) *
          ∑ i : Fin n, (neighborhoodSize d m i : ℝ) * |ε i|) := by
  let res : Fin n → ℝ := ProbabilityTheory.multipleOlsResidual X y
  let D : ℝ := ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate X y - β)‖
  let K : ℝ := c * Real.sqrt p * D
  have hResDiff : ∀ i : Fin n, |res i - ε i| ≤ K := fun i ↦
    residual_sub_noise_abs_le hc hX hy i
  have hProdBound : ∀ i j : Fin n, |res i * res j - ε i * ε j| ≤
      K ^ 2 + K * |ε i| + K * |ε j| := fun i j ↦ by
    have hAlg : res i * res j - ε i * ε j =
        (res i - ε i) * (res j - ε j) + (res i - ε i) * ε j + ε i * (res j - ε j) := by ring
    rw [hAlg]
    calc |(res i - ε i) * (res j - ε j) + (res i - ε i) * ε j + ε i * (res j - ε j)|
        ≤ |(res i - ε i) * (res j - ε j) + (res i - ε i) * ε j| + |ε i * (res j - ε j)| :=
          abs_add_le _ _
      _ ≤ (|(res i - ε i) * (res j - ε j)| + |(res i - ε i) * ε j|) + |ε i * (res j - ε j)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |res i - ε i| * |res j - ε j| + |res i - ε i| * |ε j| + |ε i| * |res j - ε j| := by
          simp_rw [abs_mul]
      _ ≤ K * K + K * |ε j| + |ε i| * K := by
          gcongr; exacts [hResDiff i, hResDiff j, hResDiff i, hResDiff j]
      _ = K ^ 2 + K * |ε i| + K * |ε j| := by ring
  have hSumSymm : ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i, |ε j| =
      ∑ i : Fin n, (neighborhoodSize d m i : ℝ) * |ε i| := by
    have hFilt : ∀ i : Fin n,
        ∑ j ∈ neighborhoodBall d m i, |ε j| = ∑ j : Fin n, if d i j ≤ m then |ε j| else 0 :=
      fun i ↦ by rw [neighborhoodBall_def, Finset.sum_filter]
    simp_rw [hFilt]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hComm : ∀ i : Fin n,
        (if d i j ≤ m then |ε j| else 0) = if d j i ≤ m then |ε j| else 0 :=
      fun i ↦ by rw [hd.symm i j]
    simp_rw [hComm, ← Finset.sum_filter, ← neighborhoodBall_def, Finset.sum_const, nsmul_eq_mul,
      ← neighborhoodSize_def]
  have hSumLeft : ∑ i : Fin n, ∑ _j ∈ neighborhoodBall d m i, |ε i| =
      ∑ i : Fin n, (neighborhoodSize d m i : ℝ) * |ε i| :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, ← neighborhoodSize_def]
  have hSumConst : ∑ i : Fin n, ∑ _j ∈ neighborhoodBall d m i, K ^ 2 =
      K ^ 2 * ∑ i : Fin n, (neighborhoodSize d m i : ℝ) := by
    calc ∑ i : Fin n, ∑ _j ∈ neighborhoodBall d m i, K ^ 2
        = ∑ i : Fin n, (neighborhoodSize d m i : ℝ) * K ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_const, nsmul_eq_mul, ← neighborhoodSize_def]
      _ = K ^ 2 * ∑ i : Fin n, (neighborhoodSize d m i : ℝ) := by
          rw [← Finset.sum_mul]; ring
  have hKSq : K ^ 2 = c ^ 2 * (p : ℝ) * D ^ 2 := by
    dsimp [K]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  simp only [Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, (∑ j ∈ neighborhoodBall d m i, X i r * X j s * res i * res j -
          ∑ j ∈ neighborhoodBall d m i, X i r * X j s * ε i * ε j)|
      ≤ ∑ i : Fin n, |∑ j ∈ neighborhoodBall d m i, X i r * X j s * res i * res j -
          ∑ j ∈ neighborhoodBall d m i, X i r * X j s * ε i * ε j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n,
          |∑ j ∈ neighborhoodBall d m i, X i r * X j s * (res i * res j - ε i * ε j)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    _ ≤ ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i, |X i r * X j s * (res i * res j - ε i * ε j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j ∈ neighborhoodBall d m i, c ^ 2 * (K ^ 2 + K * |ε i| + K * |ε j|) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        calc |X i r| * |X j s| * |res i * res j - ε i * ε j|
            ≤ (c * c) * (K ^ 2 + K * |ε i| + K * |ε j|) :=
              mul_le_mul (mul_le_mul (hX i r) (hX j s) (abs_nonneg _) hc)
                (hProdBound i j) (abs_nonneg _) (mul_nonneg hc hc)
          _ = c ^ 2 * (K ^ 2 + K * |ε i| + K * |ε j|) := by ring
    _ = c ^ 2 * (K ^ 2 * ∑ i : Fin n, (neighborhoodSize d m i : ℝ) +
          2 * K * ∑ i : Fin n, (neighborhoodSize d m i : ℝ) * |ε i|) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hSumConst, hSumLeft,
          hSumSymm]
        ring
    _ = _ := by rw [hKSq]; dsimp only [K, D]; ring

private lemma avg_neighborhoodSize_le {n : ℕ} (hn : 0 < n)
    (d : Fin n → Fin n → ℝ≥0∞) {c c₁ : ℝ} (hc : 0 ≤ c) (m : ℝ≥0)
    (hN2 : (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize d m i : ℝ) ^ 2 ≤
      c * Real.exp (c₁ * (m : ℝ))) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize d m i : ℝ) ≤
      Real.sqrt c * Real.exp (c₁ * (m : ℝ) / 2) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ (neighborhoodSize d m i : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hCS
  have hSq : ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize d m i : ℝ)) ^ 2 ≤
      (Real.sqrt c * Real.exp (c₁ * (m : ℝ) / 2)) ^ 2 := by
    calc ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize d m i : ℝ)) ^ 2
        = (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, (neighborhoodSize d m i : ℝ)) ^ 2 := by ring
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ i : Fin n, (neighborhoodSize d m i : ℝ) ^ 2) := by gcongr
      _ = (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize d m i : ℝ) ^ 2) *
            (n : ℝ) := by ring
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize d m i : ℝ) ^ 2 := by
          field_simp [hnPos.ne']
      _ ≤ c * Real.exp (c₁ * (m : ℝ)) := hN2
      _ = (Real.sqrt c * Real.exp (c₁ * (m : ℝ) / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hc, ← Real.exp_nat_mul]; ring_nf
  exact le_of_sq_le_sq hSq (by positivity)

private lemma integral_avg_neighborhoodSize_mul_abs_le {p n : ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {d : ∀ k, Fin k → Fin k → ℝ≥0∞} {X : ∀ k, Matrix (Fin k) (Fin p) ℝ}
    {ε : ∀ k, Ω k → Fin k → ℝ} {c c₁ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hB : IsBoundedDesignAndMoment P X ε c)
    (hN : IsSubExpNeighborGrowth d c c₁) (m : ℝ≥0) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i| ∂(P n) ≤
      c * Real.sqrt c * Real.exp (c₁ * (m : ℝ) / 2) := by
  have hAbsInt : ∀ i : Fin n, Integrable (fun ω ↦ |ε n ω i|) (P n) := fun i ↦
    (hB.integrable n i).abs
  have hAbsBound : ∀ i : Fin n, ∫ ω, |ε n ω i| ∂(P n) ≤ c := fun i ↦ by
    have hVar : 0 ≤ ProbabilityTheory.variance |fun ω ↦ ε n ω i| (P n) :=
      ProbabilityTheory.variance_nonneg _ _
    rw [ProbabilityTheory.variance_eq_sub (hB.memLp_two n i).abs] at hVar
    simp only [Pi.pow_apply, Pi.abs_apply, sq_abs] at hVar
    have hSq : (∫ ω, |ε n ω i| ∂(P n)) ^ 2 ≤ c ^ 2 := by
      linarith [hB.integral_sq_le hc.le n i]
    exact le_of_sq_le_sq hSq hc.le
  have hSumInt : ∫ ω, (n : ℝ)⁻¹ *
      ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i| ∂(P n) =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (neighborhoodSize (d n) m i : ℝ) * ∫ ω, |ε n ω i| ∂(P n) := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hAbsInt i).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  rw [hSumInt]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * ∫ ω, |ε n ω i| ∂(P n)
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * c := by
        gcongr with i _; exact hAbsBound i
    _ = c * ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ)) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ c * (Real.sqrt c * Real.exp (c₁ * (m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (avg_neighborhoodSize_le hn (d n) hc.le m (hN n hn m).2) hc.le
    _ = c * Real.sqrt c * Real.exp (c₁ * (m : ℝ) / 2) := by ring

private lemma tendsto_measureReal_inv_nat_sandwichMatrix_sub_sampleTruncWeightedQuad
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε Y : ∀ n, Ω n → Fin n → ℝ} {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) (r s : Fin p) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω |
      δ ≤ (n : ℝ)⁻¹ * |sandwichMatrix d X Y n (truncRadius ρ c₁ n) ω r s -
        sampleTruncWeightedQuad d ε n (truncRadius ρ c₁ n) ω
          (fun i ↦ X n i r) (fun j ↦ X n j s)|})
      atTop (𝓝 0) := by
  intro δ hδ
  rw [Metric.tendsto_nhds]
  intro γ hγ
  let B_E : ℝ := c * Real.sqrt c
  let R : ℝ := (2 * B_E + 1) / (γ / 2)
  have hR_pos : 0 < R := by positivity
  let coefSq : ℝ := c ^ 4 * (p : ℝ) * Real.sqrt c
  let coefLin : ℝ := 2 * c ^ 3 * Real.sqrt p * R
  let η : ℝ := min 1 (δ / (2 * (coefSq + coefLin + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hEstEv := tendsto_measureReal_exp_mul_norm_olsEstimate_sub_ge hc hc₁ hρ hRate
    hd hB hD hN hY η hη_pos
  rw [Metric.tendsto_nhds] at hEstEv
  filter_upwards [eventually_ge_atTop 1, hEstEv (γ / 2) (half_pos hγ)] with n hn hEst_n
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m : ℝ≥0 := truncRadius ρ c₁ n
  let E_n : Ω n → ℝ := fun ω ↦ Real.exp (-(c₁ * (m : ℝ) / 2)) *
    ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i|)
  have hE_int : Integrable E_n (P n) := by
    refine Integrable.const_mul (Integrable.const_mul ?_ _) _
    exact integrable_finsetSum _ fun i _ ↦ (hB.integrable n i).abs.const_mul _
  have hE_bound : ∫ ω, E_n ω ∂(P n) ≤ B_E := by
    rw [show E_n = fun ω ↦ Real.exp (-(c₁ * (m : ℝ) / 2)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i|) from rfl,
      integral_const_mul]
    have hAvg := integral_avg_neighborhoodSize_mul_abs_le hn hc hB hN m
    calc Real.exp (-(c₁ * (m : ℝ) / 2)) *
          ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i| ∂(P n)
        ≤ Real.exp (-(c₁ * (m : ℝ) / 2)) * (B_E * Real.exp (c₁ * (m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hAvg (Real.exp_pos _).le
      _ = B_E * (Real.exp (-(c₁ * (m : ℝ) / 2)) * Real.exp (c₁ * (m : ℝ) / 2)) := by ring
      _ = B_E := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hMarkov : (P n).real {ω | R ≤ E_n ω} ≤ (γ / 2) * (B_E / (2 * B_E + 1)) := by
    have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ by
      dsimp only [E_n]; positivity) hE_int R
    have hLe : R * ((P n) {ω | R ≤ E_n ω}).toReal ≤ B_E := hM.trans hE_bound
    have hDiv : ((P n) {ω | R ≤ E_n ω}).toReal ≤ B_E / R :=
      (le_div_iff₀' hR_pos).mpr hLe
    rw [MeasureTheory.measureReal_def]
    refine hDiv.trans_eq ?_
    dsimp [R]; field_simp [show (0 : ℝ) < 2 * B_E + 1 by positivity, hγ.ne']
  have hMarkovLt : (P n).real {ω | R ≤ E_n ω} < γ / 2 := by
    have hFrac : B_E / (2 * B_E + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [show 0 ≤ B_E by positivity])
    calc (P n).real {ω | R ≤ E_n ω} ≤ (γ / 2) * (B_E / (2 * B_E + 1)) := hMarkov
      _ < (γ / 2) * 1 := mul_lt_mul_of_pos_left hFrac (half_pos hγ)
      _ = γ / 2 := mul_one _
  let D_n : Ω n → ℝ := fun ω ↦
    Real.exp (c₁ * (m : ℝ) / 2) *
      ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)‖
  have hSub : {ω | δ ≤ (n : ℝ)⁻¹ * |sandwichMatrix d X Y n (m : ℝ≥0∞) ω r s -
        sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω (fun i ↦ X n i r) (fun j ↦ X n j s)|} ⊆
      {ω | η ≤ D_n ω} ∪ {ω | R ≤ E_n ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    rcases hlt with ⟨hD_lt, hE_lt⟩
    have hDiff := sandwichMatrix_sub_sampleTruncWeightedQuad_le (hd n) hc.le
      (fun i j ↦ hB.abs_design_le n i j) (hY n ω) (m : ℝ≥0∞) r s
    have hAvgN := avg_neighborhoodSize_le hn (d n) hc.le m (hN n hn m).2
    have hExpGe : 1 ≤ Real.exp (c₁ * (m : ℝ) / 2) := Real.one_le_exp (by positivity)
    set dNorm : ℝ := ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)‖
    have hD_nn : 0 ≤ D_n ω := by positivity
    have hE_nn : 0 ≤ E_n ω := by positivity
    have hExpSplit : Real.exp (c₁ * (m : ℝ) / 2) * Real.exp (-(c₁ * (m : ℝ) / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hTerm1 : c ^ 2 * (p : ℝ) * dNorm ^ 2 *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ)) ≤
        c ^ 2 * (p : ℝ) * Real.sqrt c * (D_n ω) ^ 2 := by
      have hSqLe : Real.exp (c₁ * (m : ℝ) / 2) * dNorm ^ 2 ≤ (D_n ω) ^ 2 := by
        calc Real.exp (c₁ * (m : ℝ) / 2) * dNorm ^ 2
            ≤ Real.exp (c₁ * (m : ℝ) / 2) ^ 2 * dNorm ^ 2 := by
              gcongr; exact le_self_pow₀ hExpGe (by norm_num)
          _ = (D_n ω) ^ 2 := by dsimp only [D_n, dNorm]; ring
      calc c ^ 2 * (p : ℝ) * dNorm ^ 2 *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ))
          ≤ c ^ 2 * (p : ℝ) * dNorm ^ 2 * (Real.sqrt c * Real.exp (c₁ * (m : ℝ) / 2)) := by
            gcongr
        _ = c ^ 2 * (p : ℝ) * Real.sqrt c * (Real.exp (c₁ * (m : ℝ) / 2) * dNorm ^ 2) := by ring
        _ ≤ c ^ 2 * (p : ℝ) * Real.sqrt c * (D_n ω) ^ 2 := by gcongr
    have hTerm2 : (2 * c * Real.sqrt p * dNorm) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i|) =
        2 * c * Real.sqrt p * (D_n ω * E_n ω) := by
      dsimp only [D_n, E_n, dNorm]
      calc (2 * c * Real.sqrt p * dNorm) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i|)
          = 2 * c * Real.sqrt p *
              ((Real.exp (c₁ * (m : ℝ) / 2) * Real.exp (-(c₁ * (m : ℝ) / 2))) *
                (dNorm *
                  ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i|))) := by
            rw [hExpSplit, one_mul]; ring
        _ = _ := by ring
    have hBound1 : c ^ 2 * ((c ^ 2 * (p : ℝ) * Real.sqrt c * (D_n ω) ^ 2) +
        2 * c * Real.sqrt p * (D_n ω * E_n ω)) < δ := by
      have hSqη : (D_n ω) ^ 2 ≤ η := by
        calc (D_n ω) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hD_nn hD_lt.le 2
          _ ≤ 1 * η := by
              rw [sq]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hη_pos.le
          _ = η := one_mul η
      have hProd : D_n ω * E_n ω ≤ η * R := mul_le_mul hD_lt.le hE_lt.le hE_nn hη_pos.le
      have hLin : c ^ 2 * ((c ^ 2 * (p : ℝ) * Real.sqrt c * (D_n ω) ^ 2) +
            2 * c * Real.sqrt p * (D_n ω * E_n ω)) ≤
          (coefSq + coefLin + 1) * η := by
        calc c ^ 2 * ((c ^ 2 * (p : ℝ) * Real.sqrt c * (D_n ω) ^ 2) +
              2 * c * Real.sqrt p * (D_n ω * E_n ω))
            ≤ c ^ 2 * (c ^ 2 * (p : ℝ) * Real.sqrt c * η +
                2 * c * Real.sqrt p * (η * R)) := by gcongr
          _ = (coefSq + coefLin) * η := by dsimp [coefSq, coefLin]; ring
          _ ≤ (coefSq + coefLin + 1) * η := by nlinarith [hη_pos]
      have hSubδ : (coefSq + coefLin + 1) * η ≤ δ / 2 := by
        have h1 : η ≤ δ / (2 * (coefSq + coefLin + 1)) := min_le_right _ _
        calc (coefSq + coefLin + 1) * η
            ≤ (coefSq + coefLin + 1) * (δ / (2 * (coefSq + coefLin + 1))) := by gcongr
          _ = δ / 2 := by
              rw [← mul_div_assoc,
                show 2 * (coefSq + coefLin + 1) = (coefSq + coefLin + 1) * 2 by ring,
                mul_div_mul_left _ _ (by positivity)]
      linarith
    have hScaled : (n : ℝ)⁻¹ * |sandwichMatrix d X Y n (m : ℝ≥0∞) ω r s -
        sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω (fun i ↦ X n i r) (fun j ↦ X n j s)| ≤
        c ^ 2 * ((c ^ 2 * (p : ℝ) * dNorm ^ 2 *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ))) +
          (2 * c * Real.sqrt p * dNorm) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i|)) := by
      have hEq : (n : ℝ)⁻¹ *
            (c ^ 2 * (c ^ 2 * (p : ℝ) * dNorm ^ 2 *
                ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) +
              2 * c * Real.sqrt p * dNorm *
                ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i|)) =
          c ^ 2 * ((c ^ 2 * (p : ℝ) * dNorm ^ 2 *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ))) +
            (2 * c * Real.sqrt p * dNorm) *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m i : ℝ) * |ε n ω i|)) := by ring
      rw [← hEq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnPos.le)
      simpa [sandwichMatrix_apply, sampleTruncWeightedQuad_apply, dNorm] using hDiff
    have hLtδ : (n : ℝ)⁻¹ * |sandwichMatrix d X Y n (m : ℝ≥0∞) ω r s -
        sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω (fun i ↦ X n i r) (fun j ↦ X n j s)| < δ :=
      hScaled.trans_lt
        ((mul_le_mul_of_nonneg_left (add_le_add hTerm1 hTerm2.le) (sq_nonneg c)).trans_lt hBound1)
    exact not_le_of_gt hLtδ hω
  have hEst_n' : (P n).real {ω | η ≤ D_n ω} < γ / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hEst_n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc (P n).real {ω | δ ≤ (n : ℝ)⁻¹ * |sandwichMatrix d X Y n (m : ℝ≥0∞) ω r s -
          sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω (fun i ↦ X n i r) (fun j ↦ X n j s)|}
      ≤ (P n).real ({ω | η ≤ D_n ω} ∪ {ω | R ≤ E_n ω}) := measureReal_mono hSub
    _ ≤ (P n).real {ω | η ≤ D_n ω} + (P n).real {ω | R ≤ E_n ω} := measureReal_union_le _ _
    _ < γ / 2 + γ / 2 := add_lt_add hEst_n' hMarkovLt
    _ = γ := add_halves γ

private lemma tendsto_measureReal_inv_nat_sampleTruncWeightedQuad_sub_expectation
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁) (r s : Fin p) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω |
      δ ≤ (n : ℝ)⁻¹ * |sampleTruncWeightedQuad d ε n (truncRadius ρ c₁ n : ℝ≥0∞) ω
          (fun i ↦ X n i r) (fun j ↦ X n j s) -
        truncWeightedQuadExpectation P d ε n (truncRadius ρ c₁ n : ℝ≥0∞)
          (fun i ↦ X n i r) (fun j ↦ X n j s)|})
      atTop (𝓝 0) := by
  intro δ hδ
  have h1 := tendsto_nat_inv_mul_exp_two_mul_truncRadius hc₁ hRate
  have h2 := tendsto_rpow_truncRadius_mul_exp_truncRadius hc₁ hρ hRate
  have hIn : Tendsto (fun n : ℕ ↦
      4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (truncRadius ρ c₁ n : ℝ))) +
        c ^ 2 * (ρ ^ (truncRadius ρ c₁ n : ℝ) *
          Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ)))) atTop (𝓝 0) := by
    simpa using (h1.const_mul (4 * c ^ 3)).add (h2.const_mul (c ^ 2))
  have hLim : Tendsto (fun n : ℕ ↦ δ⁻¹ * (c ^ 2 * Real.sqrt
      (4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (truncRadius ρ c₁ n : ℝ))) +
        c ^ 2 * (ρ ^ (truncRadius ρ c₁ n : ℝ) *
          Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ)))))) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.continuousAt.tendsto.comp hIn).const_mul (c ^ 2)).const_mul
      δ⁻¹
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hLim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m : ℝ≥0 := truncRadius ρ c₁ n
  let Z : Ω n → ℝ := fun ω ↦ (n : ℝ)⁻¹ *
    |sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω (fun i ↦ X n i r) (fun j ↦ X n j s) -
      truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞) (fun i ↦ X n i r) (fun j ↦ X n j s)|
  have hZ_int : Integrable Z (P n) := by
    have hSampleInt : Integrable (fun ω ↦
        sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω
          (fun i ↦ X n i r) (fun j ↦ X n j s)) (P n) := by
      simp_rw [sampleTruncWeightedQuad_def]
      refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
      rw [show (fun ω ↦ X n i r * X n j s * ε n ω i * ε n ω j) =
        fun ω ↦ (X n i r * X n j s) * (ε n ω i * ε n ω j) from funext fun ω ↦ by ring]
      exact (hB.integrable_mul n i j).const_mul _
    exact ((hSampleInt.sub (integrable_const _)).abs).const_mul _
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ by dsimp only [Z]; positivity) hZ_int δ
  have hIntLe := integral_abs_sampleTruncWeightedQuad_sub_le hn hc.le hρ.1.le hρ.2.le
    (hd n) hB hD hN m hc.le hc.le (fun i ↦ hB.abs_design_le n i r) (fun j ↦ hB.abs_design_le n j s)
  have hZBound : ∫ ω, Z ω ∂(P n) ≤ c ^ 2 * Real.sqrt
      (4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (m : ℝ))) +
        c ^ 2 * (ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)))) := by
    dsimp only [Z]
    rw [integral_const_mul]
    calc (n : ℝ)⁻¹ * ∫ ω, |sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω
          (fun i ↦ X n i r) (fun j ↦ X n j s) -
          truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞)
            (fun i ↦ X n i r) (fun j ↦ X n j s)| ∂(P n)
        ≤ c * c * ((n : ℝ)⁻¹ * Real.sqrt
            (4 * c ^ 3 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) +
              c ^ 2 * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)))) := by
          rw [show c * c * ((n : ℝ)⁻¹ * Real.sqrt _) =
              (n : ℝ)⁻¹ * (c * c * Real.sqrt _) by ring]
          exact mul_le_mul_of_nonneg_left hIntLe (inv_nonneg.mpr hnPos.le)
      _ = c ^ 2 * Real.sqrt ((n : ℝ)⁻¹ ^ 2 *
            (4 * c ^ 3 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) +
              c ^ 2 * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)))) := by
          nth_rw 1 [(Real.sqrt_sq (inv_nonneg.mpr hnPos.le)).symm]
          rw [← Real.sqrt_mul (sq_nonneg _)]; ring
      _ = c ^ 2 * Real.sqrt
            (4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (m : ℝ))) +
              c ^ 2 * (ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)))) := by
          congr 2; field_simp [hnPos.ne']
  rw [MeasureTheory.measureReal_def]
  calc ((P n) {ω | δ ≤ Z ω}).toReal ≤ δ⁻¹ * ∫ ω, Z ω ∂(P n) := by
        rw [inv_mul_eq_div, le_div_iff₀' hδ]; exact hMarkov
    _ ≤ _ := mul_le_mul_of_nonneg_left hZBound (inv_nonneg.mpr hδ.le)

/-- Entrywise consistency of the truncated network sandwich estimator under bounded design and error
moments, exponential correlation decay, sub-exponential neighborhood growth, and
$2 c_1 < \log(\rho^{-1})$ with $m_n = C \log n$:
$n^{-1} \widehat{X_n^{\mathsf{T}} \Sigma_n X_n} - n^{-1} X_n^{\mathsf{T}} \Sigma_n X_n \to 0$
entrywise in probability. -/
theorem tendstoInMeasure_inv_nat_smul_sandwichMatrix_sub
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {Y : ∀ n, Ω n → Fin n → ℝ}
    {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) :
    ∀ r s : Fin p, ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω |
      δ ≤ |((n : ℝ)⁻¹ • sandwichMatrix d X Y n (truncRadius ρ c₁ n) ω) r s -
        ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)) r s|})
      atTop (𝓝 0) := by
  intro r s δ hδ
  have h1 := tendsto_measureReal_inv_nat_sandwichMatrix_sub_sampleTruncWeightedQuad
    hc hc₁ hρ hRate hd hB hD hN hY r s (δ / 3) (by positivity)
  have h2 := tendsto_measureReal_inv_nat_sampleTruncWeightedQuad_sub_expectation
    hc hc₁ hρ hRate hd hB hD hN r s (δ / 3) (by positivity)
  have hBiasLim : Tendsto (fun n : ℕ ↦
      c * c * c * ((n : ℝ) * ρ ^ (truncRadius ρ c₁ n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_nat_mul_rpow_truncRadius hc₁ hρ hRate).const_mul (c * c * c)
  have hSum : Tendsto (fun n : ℕ ↦
      (P n).real {ω | δ / 3 ≤ (n : ℝ)⁻¹ * |sandwichMatrix d X Y n (truncRadius ρ c₁ n) ω r s -
        sampleTruncWeightedQuad d ε n (truncRadius ρ c₁ n : ℝ≥0∞) ω
          (fun i ↦ X n i r) (fun j ↦ X n j s)|} +
      (P n).real {ω | δ / 3 ≤ (n : ℝ)⁻¹ * |sampleTruncWeightedQuad d ε n
          (truncRadius ρ c₁ n : ℝ≥0∞) ω (fun i ↦ X n i r) (fun j ↦ X n j s) -
        truncWeightedQuadExpectation P d ε n (truncRadius ρ c₁ n : ℝ≥0∞)
          (fun i ↦ X n i r) (fun j ↦ X n j s)|}) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hSum
  filter_upwards [eventually_ge_atTop 1,
    hBiasLim.eventually (Iio_mem_nhds (by positivity : 0 < δ / 3))] with n hn hBias_n
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m : ℝ≥0 := truncRadius ρ c₁ n
  have hQuadEq : ((X n)ᵀ * covMatrix P ε n * X n) r s =
      ∑ i : Fin n, ∑ j : Fin n, X n i r * X n j s * covMatrix P ε n i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hBiasLe : (n : ℝ)⁻¹ * |truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞)
        (fun i ↦ X n i r) (fun j ↦ X n j s) -
      ((X n)ᵀ * covMatrix P ε n * X n) r s| < δ / 3 := by
    have hDet := abs_truncWeightedQuadExpectation_sub_le hc.le hρ.1.le hρ.2.le n m
      hc.le hc.le (fun i ↦ hB.abs_design_le n i r) (fun j ↦ hB.abs_design_le n j s) hD
    rw [← hQuadEq] at hDet
    have hScaled : (n : ℝ)⁻¹ * |truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞)
          (fun i ↦ X n i r) (fun j ↦ X n j s) -
        ((X n)ᵀ * covMatrix P ε n * X n) r s| ≤ c * c * c * ((n : ℝ) * ρ ^ (m : ℝ)) := by
      calc (n : ℝ)⁻¹ * |truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞) _ _ - _|
          ≤ (n : ℝ)⁻¹ * (c * c * c * (n : ℝ) ^ 2 * ρ ^ (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hDet (inv_nonneg.mpr hnPos.le)
        _ = c * c * c * ((n : ℝ) * ρ ^ (m : ℝ)) := by field_simp [hnPos.ne']
    exact hScaled.trans_lt hBias_n
  have hSub : {ω | δ ≤ |((n : ℝ)⁻¹ • sandwichMatrix d X Y n (m : ℝ≥0∞) ω) r s -
        ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)) r s|} ⊆
      {ω | δ / 3 ≤ (n : ℝ)⁻¹ * |sandwichMatrix d X Y n (m : ℝ≥0∞) ω r s -
        sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω (fun i ↦ X n i r) (fun j ↦ X n j s)|} ∪
      {ω | δ / 3 ≤ (n : ℝ)⁻¹ * |sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω
          (fun i ↦ X n i r) (fun j ↦ X n j s) -
        truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞)
          (fun i ↦ X n i r) (fun j ↦ X n j s)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    rcases hlt with ⟨h1_lt, h2_lt⟩
    have hTri : |((n : ℝ)⁻¹ • sandwichMatrix d X Y n (m : ℝ≥0∞) ω) r s -
          ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)) r s| < δ := by
      simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hnPos)]
      set s1 := sandwichMatrix d X Y n (m : ℝ≥0∞) ω r s
      set s2 := sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω (fun i ↦ X n i r) (fun j ↦ X n j s)
      set s3 := truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞)
        (fun i ↦ X n i r) (fun j ↦ X n j s)
      set s4 := ((X n)ᵀ * covMatrix P ε n * X n) r s
      have hSplit : |s1 - s4| ≤ |s1 - s2| + |s2 - s3| + |s3 - s4| := by
        calc |s1 - s4| = |(s1 - s2) + ((s2 - s3) + (s3 - s4))| := by ring_nf
          _ ≤ |s1 - s2| + |(s2 - s3) + (s3 - s4)| := abs_add_le _ _
          _ ≤ |s1 - s2| + (|s2 - s3| + |s3 - s4|) := add_le_add le_rfl (abs_add_le _ _)
          _ = _ := by ring
      calc (n : ℝ)⁻¹ * |s1 - s4|
          ≤ (n : ℝ)⁻¹ * (|s1 - s2| + |s2 - s3| + |s3 - s4|) :=
            mul_le_mul_of_nonneg_left hSplit (inv_nonneg.mpr hnPos.le)
        _ = (n : ℝ)⁻¹ * |s1 - s2| + (n : ℝ)⁻¹ * |s2 - s3| + (n : ℝ)⁻¹ * |s3 - s4| := by ring
        _ < δ / 3 + δ / 3 + δ / 3 := add_lt_add (add_lt_add h1_lt h2_lt) hBiasLe
        _ = δ := by ring
    exact not_le_of_gt hTri hω
  exact (measureReal_mono hSub).trans (measureReal_union_le _ _)

private lemma posDef_of_entrywise_close {p : ℕ} {c η : ℝ} (hη_nn : 0 ≤ η)
    (hη_lo : (p : ℝ) * η < c⁻¹) {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A) (hB : B.IsSymm)
    (hdiff : ∀ r s, |B r s - A r s| ≤ η) :
    B.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hB) fun v hv ↦ ?_
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv
  have hvPos : 0 < v ⬝ᵥ v :=
    Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (v k)) ⟨r₀, Finset.mem_univ r₀, mul_self_pos.mpr hr₀⟩
  have hCS : (∑ r : Fin p, |v r|) ^ 2 ≤ (p : ℝ) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq_abs, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
        (fun _ ↦ (1 : ℝ)) (fun r ↦ |v r|)
  have hQuadDiff : |v ⬝ᵥ ((B - A) *ᵥ v)| ≤ (p : ℝ) * η * (v ⬝ᵥ v) := by
    have hSumEq : v ⬝ᵥ ((B - A) *ᵥ v) = ∑ r : Fin p, ∑ s : Fin p, v r * v s * (B r s - A r s) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hSumEq]
    calc |∑ r : Fin p, ∑ s : Fin p, v r * v s * (B r s - A r s)|
        ≤ ∑ r : Fin p, ∑ s : Fin p, |v r * v s * (B r s - A r s)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ r : Fin p, ∑ s : Fin p, |v r| * |v s| * η := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hdiff r s) (by positivity)
      _ = η * (∑ r : Fin p, |v r|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ η * ((p : ℝ) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hCS hη_nn
      _ = (p : ℝ) * η * (v ⬝ᵥ v) := by ring
  have hA_lo := (Matrix.le_iff.mp hA).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hA_lo
  have hSplit : v ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (A *ᵥ v) + v ⬝ᵥ ((B - A) *ᵥ v) := by
    simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
  have hNeg : -((p : ℝ) * η * (v ⬝ᵥ v)) ≤ v ⬝ᵥ ((B - A) *ᵥ v) := (abs_le.mp hQuadDiff).1
  have hStrict : 0 < (c⁻¹ - (p : ℝ) * η) * (v ⬝ᵥ v) :=
    mul_pos (sub_pos.mpr hη_lo) hvPos
  simp only [star_trivial]
  linarith

/-- Under bounded design and error moments, exponential correlation decay, sub-exponential
neighborhood growth, and $2 c_1 < \log(\rho^{-1})$, the sandwich estimator
$\widehat{X_n^{\mathsf{T}} \Sigma_n X_n}$ at $m_n = C \log n$ is positive definite with
probability tending to $1$. -/
theorem tendsto_measureReal_not_posDef_sandwichMatrix
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {Y : ∀ n, Ω n → Fin n → ℝ}
    {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) :
    Tendsto (fun n ↦ (P n).real
      {ω | ¬ (sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω).PosDef})
      atTop (𝓝 0) := by
  let η : ℝ := c⁻¹ / (2 * ((p : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  have hpη_lt : (p : ℝ) * η < c⁻¹ := by
    have h1 : (p : ℝ) < 2 * ((p : ℝ) + 1) := by linarith
    calc (p : ℝ) * η = (p : ℝ) * (c⁻¹ / (2 * ((p : ℝ) + 1))) := rfl
      _ < (2 * ((p : ℝ) + 1)) * (c⁻¹ / (2 * ((p : ℝ) + 1))) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
      _ = c⁻¹ := mul_div_cancel₀ _ (by positivity)
  have hEntry := tendstoInMeasure_inv_nat_smul_sandwichMatrix_sub
    hc hc₁ hρ hRate hd hB hD hN hY
  have hSum : Tendsto (fun n ↦ ∑ idx : Fin p × Fin p, (P n).real {ω |
      η ≤ |((n : ℝ)⁻¹ • sandwichMatrix d X Y n (truncRadius ρ c₁ n) ω) idx.1 idx.2 -
        ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)) idx.1 idx.2|}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin p × Fin p))
        fun idx _ ↦ hEntry idx.1 idx.2 η hη_pos
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hSum
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSub : {ω | ¬ (sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω).PosDef} ⊆
      ⋃ idx : Fin p × Fin p, {ω |
        η ≤ |((n : ℝ)⁻¹ • sandwichMatrix d X Y n (truncRadius ρ c₁ n) ω) idx.1 idx.2 -
          ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)) idx.1 idx.2|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists] at hω ⊢
    by_contra! hlt
    have hSymm : ((n : ℝ)⁻¹ • sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω).IsSymm := by
      have hS := sandwichMatrix_isSymm d X Y n (fun i j ↦ (hd n).symm i j)
        (truncRadius ρ c₁ n : ℝ≥0∞) ω
      simp [Matrix.IsSymm, hS.eq]
    have hScaledPd := posDef_of_entrywise_close hη_pos.le hpη_lt
      (hB.cov_loewner_lower hn) hSymm fun r s ↦ (hlt r s).le
    have hUnscaledPd : (sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω).PosDef := by
      have hEq : sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω =
          (n : ℝ) • ((n : ℝ)⁻¹ • sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω) :=
        (smul_inv_smul₀ hnPos.ne' _).symm
      rw [hEq]; exact hScaledPd.smul hnPos
    exact hω hUnscaledPd
  exact (measureReal_mono hSub).trans (measureReal_iUnion_fintype_le _)

end SandwichConsistency

end Papers.arxiv_2404_01977
