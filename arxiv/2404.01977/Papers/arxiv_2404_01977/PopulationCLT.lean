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
public import Papers.arxiv_2404_01977.SteinNormalCLT
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2404_01977.MatrixSquareRootSlutsky
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Population Central Limit Theorem for Network-Dependent Least Squares

Formalization of the population asymptotic normality theorem for ordinary least squares under
network dependency (`\label{CLTmixing-reg}` part (a)) from Jing Lei, Kehui Chen, and Haeun Moon,
"Least Squares Inference for Data with Network Dependency" (`arXiv:2404.01977v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_01977.truncWeightedQuadExpectation`,
  `Papers.arxiv_2404_01977.sampleTruncWeightedQuad`,
  `Papers.arxiv_2404_01977.abs_truncWeightedQuadExpectation_sub_le`,
  `Papers.arxiv_2404_01977.integral_sampleTruncWeightedQuad`,
  `Papers.arxiv_2404_01977.integral_sq_sampleTruncWeightedQuad_sub_le`,
  `Papers.arxiv_2404_01977.integral_abs_sampleTruncWeightedQuad_sub_le`: neighborhood-truncated
  weighted quadratic forms, expectation truncation bias bounds, and second- and first-moment
  concentration bounds.
- `Papers.arxiv_2404_01977.truncRadiusConst`, `Papers.arxiv_2404_01977.truncRadius`: logarithmic
  neighborhood truncation schedule and asymptotic power-decay limits.
- `Papers.arxiv_2404_01977.popOlsPivot`, `Papers.arxiv_2404_01977.measurable_popOlsPivot`,
  `Papers.arxiv_2404_01977.tendstoInDistribution_inner_popOlsPivot`,
  `Papers.arxiv_2404_01977.tendstoInDistribution_popOlsPivot`,
  `Papers.arxiv_2404_01977.tendstoInDistribution_popOlsPivot_graph`: population whitened OLS
  pivot $(X^{\mathsf{T}} \Sigma X)^{-1/2} (X^{\mathsf{T}} X) (\hat{\beta} - \beta)$, univariate
  Stein projections along unit directions, and multivariate standard normal limit.

## Source correspondence

From `OLSnetwork.tex` (`arXiv:2404.01977v1`), Section 2 and
Appendix A.1:

- `\label{CLTmixing-reg}` part (a): `popOlsPivot`, `tendstoInDistribution_inner_popOlsPivot`,
  `tendstoInDistribution_popOlsPivot`, `tendstoInDistribution_popOlsPivot_graph`.
- Truncated quadratic-form variance and bias estimates: `truncWeightedQuadExpectation`,
  `sampleTruncWeightedQuad`, `abs_truncWeightedQuadExpectation_sub_le`,
  `integral_sampleTruncWeightedQuad`, `integral_sq_sampleTruncWeightedQuad_sub_le`,
  `integral_abs_sampleTruncWeightedQuad_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_01977

/-! ### 1. Finite-Sum $L^p$ and Hölder Helpers -/

section MomentHelpers

private lemma memLp_finset_sum_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hEq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        f a + fun ω ↦ ∑ i ∈ s, f i ω := by ext ω; simp [Finset.sum_insert ha]
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_abs_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, |f ω * g ω| ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfAbs : MemLp (fun ω ↦ |f ω|) 2 μ := hf.abs
  have hgAbs : MemLp (fun ω ↦ |g ω|) 2 μ := hg.abs
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun ω ↦ abs_nonneg (f ω))
    (ae_of_all _ fun ω ↦ abs_nonneg (g ω))
    (by simpa [Real.norm_eq_abs] using hfAbs) (by simpa [Real.norm_eq_abs] using hgAbs)
  simpa [abs_mul, Real.sqrt_eq_rpow, show ∀ x : ℝ, |x| ^ (2 : ℝ) = x ^ 2 from fun x ↦ by
    rw [show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast, sq_abs]] using h

private lemma sum_pow_four_le_card_cube_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by
  have hCS1 : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  have hCS2 : (∑ i ∈ s, f i ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ f i ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at h
    exact h
  calc (∑ i ∈ s, f i) ^ 4 = ((∑ i ∈ s, f i) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hCS1 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, f i ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 4) := by gcongr
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by ring

end MomentHelpers

/-! ### 2. Weighted Quadratic-Form Truncation and Variance Bounds -/

section TruncatedQuadraticForm

/-- Truncated expected weighted quadratic form
$\sum_{i=1}^n \sum_{j : d(i, j) \le m} u_i v_j \Sigma_{ij}$ at radius `m`. -/
noncomputable def truncWeightedQuadExpectation {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (d : ∀ n, Fin n → Fin n → ℝ≥0∞)
    (ε : ∀ n, Ω n → Fin n → ℝ) (n : ℕ) (m : ℝ≥0∞) (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i, u i * v j * covMatrix P ε n i j

lemma truncWeightedQuadExpectation_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (d : ∀ n, Fin n → Fin n → ℝ≥0∞)
    (ε : ∀ n, Ω n → Fin n → ℝ) (n : ℕ) (m : ℝ≥0∞) (u v : Fin n → ℝ) :
    truncWeightedQuadExpectation P d ε n m u v =
      ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i, u i * v j * covMatrix P ε n i j := rfl

@[simp, grind =]
theorem truncWeightedQuadExpectation_apply {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (d : ∀ n, Fin n → Fin n → ℝ≥0∞)
    (ε : ∀ n, Ω n → Fin n → ℝ) (n : ℕ) (m : ℝ≥0∞) (u v : Fin n → ℝ) :
    truncWeightedQuadExpectation P d ε n m u v =
      ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i, u i * v j * covMatrix P ε n i j := rfl

/-- Sample truncated weighted quadratic form
$\sum_{i=1}^n \sum_{j : d(i, j) \le m} u_i v_j \epsilon_{n,i} \epsilon_{n,j}$ at radius `m`. -/
noncomputable def sampleTruncWeightedQuad {Ω : ℕ → Type*}
    (d : ∀ n, Fin n → Fin n → ℝ≥0∞) (ε : ∀ n, Ω n → Fin n → ℝ)
    (n : ℕ) (m : ℝ≥0∞) (ω : Ω n) (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i, u i * v j * ε n ω i * ε n ω j

lemma sampleTruncWeightedQuad_def {Ω : ℕ → Type*}
    (d : ∀ n, Fin n → Fin n → ℝ≥0∞) (ε : ∀ n, Ω n → Fin n → ℝ)
    (n : ℕ) (m : ℝ≥0∞) (ω : Ω n) (u v : Fin n → ℝ) :
    sampleTruncWeightedQuad d ε n m ω u v =
      ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i, u i * v j * ε n ω i * ε n ω j := rfl

@[simp, grind =]
theorem sampleTruncWeightedQuad_apply {Ω : ℕ → Type*}
    (d : ∀ n, Fin n → Fin n → ℝ≥0∞) (ε : ∀ n, Ω n → Fin n → ℝ)
    (n : ℕ) (m : ℝ≥0∞) (ω : Ω n) (u v : Fin n → ℝ) :
    sampleTruncWeightedQuad d ε n m ω u v =
      ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i, u i * v j * ε n ω i * ε n ω j := rfl

/-- Deterministic bias bound for truncating a weighted covariance quadratic form at distance `m`
under exponential correlation decay. -/
theorem abs_truncWeightedQuadExpectation_sub_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {ε : ∀ n, Ω n → Fin n → ℝ} {ρ c : ℝ}
    (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (n : ℕ) (m : ℝ≥0) {u v : Fin n → ℝ} {Mu Mv : ℝ}
    (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv) (hu : ∀ i, |u i| ≤ Mu) (hv : ∀ j, |v j| ≤ Mv)
    (hD : IsExpCorrDecay P d ε ρ c) :
    |truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞) u v -
      ∑ i : Fin n, ∑ j : Fin n, u i * v j * covMatrix P ε n i j| ≤
      Mu * Mv * c * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) := by
  let f : Fin n → Fin n → ℝ := fun i j ↦ u i * v j * covMatrix P ε n i j
  have hSplit : ∀ i : Fin n,
      (∑ j ∈ neighborhoodBall (d n) (m : ℝ≥0∞) i, f i j) - ∑ j : Fin n, f i j =
        - ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ d n i j ≤ (m : ℝ≥0∞)), f i j := fun i ↦ by
    have hPart := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n)) (fun j ↦ d n i j ≤ (m : ℝ≥0∞)) (f i)).symm
    rw [← neighborhoodBall_def] at hPart; linarith
  have hDiff :
      truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞) u v -
        ∑ i : Fin n, ∑ j : Fin n, f i j =
        - ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ d n i j ≤ (m : ℝ≥0∞)), f i j := by
    rw [truncWeightedQuadExpectation_def, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ ↦ hSplit i, Finset.sum_neg_distrib]
  rw [hDiff, abs_neg]
  have hTerm : ∀ i j : Fin n, ¬ d n i j ≤ (m : ℝ≥0∞) →
      |f i j| ≤ Mu * Mv * c * ρ ^ (m : ℝ) := fun i j hj ↦ by
    have hDec := (decayPow_le_decayPow hρ0 hρ1 (le_of_not_ge hj)).trans_eq (decayPow_coe ρ m)
    calc |f i j| = |u i| * |v j| * |covMatrix P ε n i j| := by simp only [f, abs_mul]
      _ ≤ Mu * Mv * (c * decayPow ρ (d n i j)) :=
          mul_le_mul (mul_le_mul (hu i) (hv j) (abs_nonneg _) hMu)
            (hD.1 n i j).1 (abs_nonneg _) (mul_nonneg hMu hMv)
      _ ≤ Mu * Mv * c * ρ ^ (m : ℝ) := (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hDec hc) (mul_nonneg hMu hMv)).trans_eq (by ring)
  have hBoundNonneg : 0 ≤ Mu * Mv * c * ρ ^ (m : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hMu hMv) hc) (Real.rpow_nonneg hρ0 _)
  calc |∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ d n i j ≤ (m : ℝ≥0∞)), f i j|
      ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ d n i j ≤ (m : ℝ≥0∞)), |f i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (Mu * Mv * c * ρ ^ (m : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun j hj ↦
          hTerm i j (Finset.mem_filter.mp hj).2).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun _ : Fin n ↦ Mu * Mv * c * ρ ^ (m : ℝ))
            (Finset.filter_subset _ _) fun _ _ _ ↦ hBoundNonneg)
    _ = Mu * Mv * c * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, nsmul_eq_mul]; ring

/-- Expectation of `sampleTruncWeightedQuad` equals `truncWeightedQuadExpectation`. -/
theorem integral_sampleTruncWeightedQuad
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (d : ∀ n, Fin n → Fin n → ℝ≥0∞) (ε : ∀ n, Ω n → Fin n → ℝ)
    (n : ℕ) (m : ℝ≥0∞) (u v : Fin n → ℝ)
    (hInt : ∀ i j, Integrable (fun ω ↦ ε n ω i * ε n ω j) (P n)) :
    ∫ ω, sampleTruncWeightedQuad d ε n m ω u v ∂(P n) =
      truncWeightedQuadExpectation P d ε n m u v := by
  have hMulEq : ∀ i j : Fin n, (fun ω ↦ u i * v j * ε n ω i * ε n ω j) =
      fun ω ↦ (u i * v j) * (ε n ω i * ε n ω j) := fun i j ↦ funext fun ω ↦ by ring
  have hTermInt : ∀ i : Fin n, ∀ j ∈ neighborhoodBall (d n) m i,
      Integrable (fun ω ↦ u i * v j * ε n ω i * ε n ω j) (P n) := fun i j _ ↦ by
    rw [hMulEq i j]; exact (hInt i j).const_mul (u i * v j)
  simp_rw [sampleTruncWeightedQuad_def]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦ hTermInt i j hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hTermInt i j hj]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hMulEq i j, integral_const_mul, covMatrix_apply]

private lemma sum_neighborhoodSize_mul_sum_le {n : ℕ}
    (d : Fin n → Fin n → ℝ≥0∞) (hd : IsNetworkDistance d) (m : ℝ≥0∞) :
    ∑ a : Fin n, (neighborhoodSize d m a : ℝ) *
        ∑ b ∈ neighborhoodBall d m a, (neighborhoodSize d m b : ℝ) ≤
      ∑ a : Fin n, (neighborhoodSize d m a : ℝ) ^ 3 := by
  have h2 : 2 * ∑ a : Fin n, (neighborhoodSize d m a : ℝ) *
        ∑ b ∈ neighborhoodBall d m a, (neighborhoodSize d m b : ℝ) ≤
      ∑ a : Fin n, ∑ b ∈ neighborhoodBall d m a,
        ((neighborhoodSize d m a : ℝ) ^ 2 + (neighborhoodSize d m b : ℝ) ^ 2) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    simpa [mul_assoc] using
      two_mul_le_add_sq (neighborhoodSize d m a : ℝ) (neighborhoodSize d m b : ℝ)
  have hLeft : ∑ a : Fin n, ∑ b ∈ neighborhoodBall d m a, (neighborhoodSize d m a : ℝ) ^ 2 =
      ∑ a : Fin n, (neighborhoodSize d m a : ℝ) ^ 3 :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, ← neighborhoodSize_def]; ring
  have hRight : ∑ a : Fin n, ∑ b ∈ neighborhoodBall d m a, (neighborhoodSize d m b : ℝ) ^ 2 =
      ∑ b : Fin n, (neighborhoodSize d m b : ℝ) ^ 3 := by
    have hFilt : ∀ a : Fin n,
        ∑ b ∈ neighborhoodBall d m a, (neighborhoodSize d m b : ℝ) ^ 2 =
          ∑ b : Fin n, if d a b ≤ m then (neighborhoodSize d m b : ℝ) ^ 2 else 0 :=
      fun a ↦ by rw [neighborhoodBall_def, Finset.sum_filter]
    simp_rw [hFilt]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hComm : ∀ a : Fin n,
        (if d a b ≤ m then (neighborhoodSize d m b : ℝ) ^ 2 else 0) =
          if d b a ≤ m then (neighborhoodSize d m b : ℝ) ^ 2 else 0 :=
      fun a ↦ by rw [hd.symm a b]
    simp_rw [hComm, ← Finset.sum_filter, ← neighborhoodBall_def, Finset.sum_const, nsmul_eq_mul,
      ← neighborhoodSize_def]; ring
  have hSum : ∑ a : Fin n, ∑ b ∈ neighborhoodBall d m a,
        ((neighborhoodSize d m a : ℝ) ^ 2 + (neighborhoodSize d m b : ℝ) ^ 2) =
      2 * ∑ a : Fin n, (neighborhoodSize d m a : ℝ) ^ 3 := by
    simp_rw [Finset.sum_add_distrib, hLeft, hRight, two_mul]
  linarith

private lemma card_triple_ball_le {n : ℕ}
    (d : Fin n → Fin n → ℝ≥0∞) (hd : IsNetworkDistance d) (m : ℝ≥0∞)
    (f₁ f₂ f₃ f₄ : (Fin n × Fin n) × (Fin n × Fin n) → Fin n)
    (hinj : ∀ p q, f₁ p = f₁ q → f₂ p = f₂ q → f₃ p = f₃ q → f₄ p = f₄ q → p = q)
    (Ppred : (Fin n × Fin n) × (Fin n × Fin n) → Prop) [DecidablePred Ppred]
    (hMap : ∀ p, Ppred p →
      f₂ p ∈ neighborhoodBall d m (f₁ p) ∧
      f₃ p ∈ neighborhoodBall d m (f₁ p) ∧
      f₄ p ∈ neighborhoodBall d m (f₂ p)) :
    ((Finset.univ.filter Ppred).card : ℝ) ≤ ∑ a : Fin n, (neighborhoodSize d m a : ℝ) ^ 3 := by
  let T : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun q : Fin n × Fin n × Fin n × Fin n ↦
      q.2.1 ∈ neighborhoodBall d m q.1 ∧
      q.2.2.1 ∈ neighborhoodBall d m q.1 ∧
      q.2.2.2 ∈ neighborhoodBall d m q.2.1)
  let φ : (Fin n × Fin n) × (Fin n × Fin n) → Fin n × Fin n × Fin n × Fin n :=
    fun p ↦ (f₁ p, f₂ p, f₃ p, f₄ p)
  have hLeT : (Finset.univ.filter Ppred).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn φ (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hMap p hp.2⟩
    · simp only [φ, Prod.mk.injEq] at h
      exact hinj p₁ p₂ h.1 h.2.1 h.2.2.1 h.2.2.2
  have hTCard : (T.card : ℝ) =
      ∑ a : Fin n, (neighborhoodSize d m a : ℝ) *
        ∑ b ∈ neighborhoodBall d m a, (neighborhoodSize d m b : ℝ) := by
    have hInd : (T.card : ℝ) = ∑ q : Fin n × Fin n × Fin n × Fin n,
        (if q.2.1 ∈ neighborhoodBall d m q.1 ∧ q.2.2.1 ∈ neighborhoodBall d m q.1 ∧
            q.2.2.2 ∈ neighborhoodBall d m q.2.1 then (1 : ℝ) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp
    rw [hInd]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hB : ∀ b : Fin n,
        (∑ c : Fin n, ∑ e : Fin n,
          if b ∈ neighborhoodBall d m a ∧ c ∈ neighborhoodBall d m a ∧
              e ∈ neighborhoodBall d m b
          then (1 : ℝ) else 0) =
        (if b ∈ neighborhoodBall d m a then
          (neighborhoodSize d m a : ℝ) * (neighborhoodSize d m b : ℝ) else 0) := fun b ↦ by
      by_cases hb : b ∈ neighborhoodBall d m a
      · simp only [hb, true_and, ↓reduceIte]
        have hSplit : ∀ c e : Fin n,
            (if c ∈ neighborhoodBall d m a ∧ e ∈ neighborhoodBall d m b then (1 : ℝ) else 0) =
            (if c ∈ neighborhoodBall d m a then (1 : ℝ) else 0) *
              (if e ∈ neighborhoodBall d m b then (1 : ℝ) else 0) := fun c e ↦ by
          by_cases hc : c ∈ neighborhoodBall d m a <;>
            by_cases he : e ∈ neighborhoodBall d m b <;> simp [hc, he]
        simp_rw [hSplit, ← Finset.sum_mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one, neighborhoodSize_def]
      · simp [hb]
    simp_rw [hB, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  exact (Nat.cast_le.mpr hLeT).trans (hTCard ▸ sum_neighborhoodSize_mul_sum_le d hd m)

private lemma card_close_quad_pairs_le {n : ℕ}
    (d : Fin n → Fin n → ℝ≥0∞) (hd : IsNetworkDistance d) (m : ℝ≥0∞) :
    (((Finset.univ.filter (fun q : Fin n × Fin n ↦ d q.1 q.2 ≤ m) ×ˢ
        Finset.univ.filter (fun q : Fin n × Fin n ↦ d q.1 q.2 ≤ m)).filter
        (fun p : (Fin n × Fin n) × (Fin n × Fin n) ↦
          pairSetDist d p.1.1 p.1.2 p.2.1 p.2.2 ≤ m)).card : ℝ) ≤
      4 * ∑ a : Fin n, (neighborhoodSize d m a : ℝ) ^ 3 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun q : Fin n × Fin n ↦ d q.1 q.2 ≤ m)
  let P4 : Type := (Fin n × Fin n) × (Fin n × Fin n)
  let S : Finset P4 := (U ×ˢ U).filter (fun p ↦ pairSetDist d p.1.1 p.1.2 p.2.1 p.2.2 ≤ m)
  let P₁ : P4 → Prop := fun p ↦ d p.1.1 p.1.2 ≤ m ∧ d p.1.1 p.2.1 ≤ m ∧ d p.2.1 p.2.2 ≤ m
  let P₂ : P4 → Prop := fun p ↦ d p.1.1 p.1.2 ≤ m ∧ d p.1.1 p.2.2 ≤ m ∧ d p.2.1 p.2.2 ≤ m
  let P₃ : P4 → Prop := fun p ↦ d p.1.1 p.1.2 ≤ m ∧ d p.1.2 p.2.1 ≤ m ∧ d p.2.1 p.2.2 ≤ m
  let P₄ : P4 → Prop := fun p ↦ d p.1.1 p.1.2 ≤ m ∧ d p.1.2 p.2.2 ≤ m ∧ d p.2.1 p.2.2 ≤ m
  have hSub : S ⊆ Finset.univ.filter P₁ ∪ Finset.univ.filter P₂ ∪
      Finset.univ.filter P₃ ∪ Finset.univ.filter P₄ := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hPair⟩
    have h12 : d p.1.1 p.1.2 ≤ m := (Finset.mem_filter.mp hp1).2
    have h34 : d p.2.1 p.2.2 ≤ m := (Finset.mem_filter.mp hp2).2
    simp only [pairSetDist_def, min_le_iff] at hPair
    simp only [P₁, P₂, P₃, P₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hPair with (h13 | h14) | (h23 | h24)
    · exact Or.inl (Or.inl (Or.inl ⟨h12, h13, h34⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h12, h14, h34⟩))
    · exact Or.inl (Or.inr ⟨h12, h23, h34⟩)
    · exact Or.inr ⟨h12, h24, h34⟩
  have hA₁ := card_triple_ball_le d hd m (fun p ↦ p.1.1) (fun p ↦ p.2.1) (fun p ↦ p.1.2)
    (fun p ↦ p.2.2) (fun _ _ h1 h2 h3 h4 ↦ Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)) P₁
    (fun p ⟨h1, h2, h3⟩ ↦ ⟨(mem_neighborhoodBall _ _ _ _).mpr h2,
      (mem_neighborhoodBall _ _ _ _).mpr h1, (mem_neighborhoodBall _ _ _ _).mpr h3⟩)
  have hA₂ := card_triple_ball_le d hd m (fun p ↦ p.1.1) (fun p ↦ p.2.2) (fun p ↦ p.1.2)
    (fun p ↦ p.2.1) (fun _ _ h1 h2 h3 h4 ↦ Prod.ext (Prod.ext h1 h3) (Prod.ext h4 h2)) P₂
    (fun p ⟨h1, h2, h3⟩ ↦ ⟨(mem_neighborhoodBall _ _ _ _).mpr h2,
      (mem_neighborhoodBall _ _ _ _).mpr h1,
      (mem_neighborhoodBall _ _ _ _).mpr (hd.symm p.2.1 p.2.2 ▸ h3)⟩)
  have hA₃ := card_triple_ball_le d hd m (fun p ↦ p.1.2) (fun p ↦ p.2.1) (fun p ↦ p.1.1)
    (fun p ↦ p.2.2) (fun _ _ h1 h2 h3 h4 ↦ Prod.ext (Prod.ext h3 h1) (Prod.ext h2 h4)) P₃
    (fun p ⟨h1, h2, h3⟩ ↦ ⟨(mem_neighborhoodBall _ _ _ _).mpr h2,
      (mem_neighborhoodBall _ _ _ _).mpr (hd.symm p.1.1 p.1.2 ▸ h1),
      (mem_neighborhoodBall _ _ _ _).mpr h3⟩)
  have hA₄ := card_triple_ball_le d hd m (fun p ↦ p.1.2) (fun p ↦ p.2.2) (fun p ↦ p.1.1)
    (fun p ↦ p.2.1) (fun _ _ h1 h2 h3 h4 ↦ Prod.ext (Prod.ext h3 h1) (Prod.ext h4 h2)) P₄
    (fun p ⟨h1, h2, h3⟩ ↦ ⟨(mem_neighborhoodBall _ _ _ _).mpr h2,
      (mem_neighborhoodBall _ _ _ _).mpr (hd.symm p.1.1 p.1.2 ▸ h1),
      (mem_neighborhoodBall _ _ _ _).mpr (hd.symm p.2.1 p.2.2 ▸ h3)⟩)
  have hU12 := Finset.card_union_le (Finset.univ.filter P₁) (Finset.univ.filter P₂)
  have hU123 := (Finset.card_union_le (Finset.univ.filter P₁ ∪ Finset.univ.filter P₂)
    (Finset.univ.filter P₃)).trans (Nat.add_le_add_right hU12 _)
  have hUnion : (S.card : ℝ) ≤ ((Finset.univ.filter P₁).card : ℝ) +
      ((Finset.univ.filter P₂).card : ℝ) + ((Finset.univ.filter P₃).card : ℝ) +
      ((Finset.univ.filter P₄).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hSub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hU123 _))
  exact hUnion.trans (by linarith)

/-- Second-moment concentration bound for `sampleTruncWeightedQuad` around
`truncWeightedQuadExpectation` under `IsBoundedDesignAndMoment`, `IsExpCorrDecay`, and
`IsSubExpNeighborGrowth`. -/
theorem integral_sq_sampleTruncWeightedQuad_sub_le
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {ρ c c₁ : ℝ}
    {n : ℕ} (hn : 0 < n) (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hd : IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (m : ℝ≥0) {u v : Fin n → ℝ} {Mu Mv : ℝ}
    (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv) (hu : ∀ i, |u i| ≤ Mu) (hv : ∀ j, |v j| ≤ Mv) :
    ∫ ω, (sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω u v -
      truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞) u v) ^ 2 ∂(P n) ≤
      4 * Mu ^ 2 * Mv ^ 2 * c ^ 3 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) +
        Mu ^ 2 * Mv ^ 2 * c ^ 2 * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)) := by
  let m' : ℝ≥0∞ := (m : ℝ≥0∞)
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun q : Fin n × Fin n ↦ d n q.1 q.2 ≤ m')
  let W : Fin n × Fin n → Ω n → ℝ :=
    fun q ω ↦ u q.1 * v q.2 * (ε n ω q.1 * ε n ω q.2 - covMatrix P ε n q.1 q.2)
  have hDiffSum : ∀ ω : Ω n,
      sampleTruncWeightedQuad d ε n m' ω u v - truncWeightedQuadExpectation P d ε n m' u v =
        ∑ q ∈ U, W q ω := fun ω ↦ by
    have hSumEq : ∀ g : Fin n → Fin n → ℝ,
        (∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m' i, g i j) = ∑ q ∈ U, g q.1 q.2 := fun g ↦ by
      simp_rw [neighborhoodBall_def, Finset.sum_filter]
      rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
    rw [sampleTruncWeightedQuad_def, truncWeightedQuadExpectation_def, hSumEq, hSumEq,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [W]; ring
  have hSqSum : ∀ ω : Ω n,
      (sampleTruncWeightedQuad d ε n m' ω u v - truncWeightedQuadExpectation P d ε n m' u v) ^ 2 =
        ∑ p ∈ U ×ˢ U, W p.1 ω * W p.2 ω := fun ω ↦ by
    rw [hDiffSum ω, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hWMemLp : ∀ q : Fin n × Fin n, MemLp (W q) 2 (P n) := fun q ↦
    ((hB.memLp_mul n q.1 q.2).sub (memLp_const (covMatrix P ε n q.1 q.2))).const_mul _
  have hIntEq :
      ∫ ω, (sampleTruncWeightedQuad d ε n m' ω u v -
        truncWeightedQuadExpectation P d ε n m' u v) ^ 2 ∂(P n) =
        ∑ p ∈ U ×ˢ U, ∫ ω, W p.1 ω * W p.2 ω ∂(P n) := by
    simp_rw [hSqSum]
    exact integral_finsetSum (U ×ˢ U) fun p _ ↦ (hWMemLp p.1).integrable_mul (hWMemLp p.2)
  have hPairLe : ∀ i j k l : Fin n,
      ∫ ω, W (i, j) ω * W (k, l) ω ∂(P n) ≤
        Mu ^ 2 * Mv ^ 2 * (c * decayPow ρ (pairSetDist (d n) i j k l)) := fun i j k l ↦ by
    have hAlg : (fun ω ↦ W (i, j) ω * W (k, l) ω) =
        fun ω ↦ (u i * v j * (u k * v l)) *
          ((ε n ω i * ε n ω j - ∫ ω', ε n ω' i * ε n ω' j ∂(P n)) *
           (ε n ω k * ε n ω l - ∫ ω', ε n ω' k * ε n ω' l ∂(P n))) := by
      ext ω; simp only [W, covMatrix_apply]; ring
    rw [hAlg, integral_const_mul]
    have hLe : u i * v j * (u k * v l) *
          ProbabilityTheory.covariance (fun ω ↦ ε n ω i * ε n ω j)
            (fun ω ↦ ε n ω k * ε n ω l) (P n) ≤
        |u i * v j * (u k * v l) *
          ProbabilityTheory.covariance (fun ω ↦ ε n ω i * ε n ω j)
            (fun ω ↦ ε n ω k * ε n ω l) (P n)| := le_abs_self _
    simp only [abs_mul] at hLe
    have hCoeff : |u i| * |v j| * (|u k| * |v l|) ≤ Mu ^ 2 * Mv ^ 2 := by
      calc |u i| * |v j| * (|u k| * |v l|)
          ≤ Mu * Mv * (Mu * Mv) := mul_le_mul (mul_le_mul (hu i) (hv j) (abs_nonneg _) hMu)
            (mul_le_mul (hu k) (hv l) (abs_nonneg _) hMu) (by positivity) (by positivity)
        _ = Mu ^ 2 * Mv ^ 2 := by ring
    exact hLe.trans (mul_le_mul hCoeff (hD.2.1 n i j k l) (abs_nonneg _) (by positivity))
  let S₁ : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    (U ×ˢ U).filter (fun p ↦ pairSetDist (d n) p.1.1 p.1.2 p.2.1 p.2.2 ≤ m')
  let S₂ : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    (U ×ˢ U).filter (fun p ↦ ¬ pairSetDist (d n) p.1.1 p.1.2 p.2.1 p.2.2 ≤ m')
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hN3, hN2⟩ := hN n hn m
  have hBound1 : ∑ p ∈ S₁, ∫ ω, W p.1 ω * W p.2 ω ∂(P n) ≤
      4 * Mu ^ 2 * Mv ^ 2 * c ^ 3 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) := by
    have hTermS₁ : ∀ p ∈ S₁, ∫ ω, W p.1 ω * W p.2 ω ∂(P n) ≤ Mu ^ 2 * Mv ^ 2 * c := by
      rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ _
      exact (hPairLe i j k l).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (decayPow_le_one hρ0 hρ1 _) hc) (by positivity)).trans_eq
        (by ring))
    have hNonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ a : Fin n, (neighborhoodSize (d n) m' a : ℝ) ^ 3 := by
      positivity
    have hSumN3 : ∑ a : Fin n, (neighborhoodSize (d n) m' a : ℝ) ^ 3 ≤
        c ^ 2 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) := by
      have hSq : (n : ℝ)⁻¹ * ∑ a : Fin n, (neighborhoodSize (d n) m' a : ℝ) ^ 3 ≤
          c ^ 2 * Real.exp (2 * c₁ * (m : ℝ)) := by
        calc (n : ℝ)⁻¹ * ∑ a : Fin n, (neighborhoodSize (d n) m' a : ℝ) ^ 3
            = (((n : ℝ)⁻¹ * ∑ a : Fin n, (neighborhoodSize (d n) m' a : ℝ) ^ 3) ^
                (1 / 2 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNonneg]; norm_num
          _ ≤ (c * Real.exp (c₁ * (m : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (Real.rpow_nonneg hNonneg _) hN3 2
          _ = c ^ 2 * Real.exp (2 * c₁ * (m : ℝ)) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      calc ∑ a : Fin n, (neighborhoodSize (d n) m' a : ℝ) ^ 3
          = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ a : Fin n, (neighborhoodSize (d n) m' a : ℝ) ^ 3) := by
            field_simp [hnPos.ne']
        _ ≤ c ^ 2 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) := by
            calc (n : ℝ) * ((n : ℝ)⁻¹ * ∑ a : Fin n, (neighborhoodSize (d n) m' a : ℝ) ^ 3)
                ≤ (n : ℝ) * (c ^ 2 * Real.exp (2 * c₁ * (m : ℝ))) := by gcongr
              _ = _ := by ring
    calc ∑ p ∈ S₁, ∫ ω, W p.1 ω * W p.2 ω ∂(P n)
        ≤ ∑ _p ∈ S₁, (Mu ^ 2 * Mv ^ 2 * c) := Finset.sum_le_sum hTermS₁
      _ = (S₁.card : ℝ) * (Mu ^ 2 * Mv ^ 2 * c) := by simp [nsmul_eq_mul]
      _ ≤ (4 * (c ^ 2 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)))) * (Mu ^ 2 * Mv ^ 2 * c) :=
          mul_le_mul_of_nonneg_right
            ((card_close_quad_pairs_le (d n) hd m').trans (by gcongr)) (by positivity)
      _ = 4 * Mu ^ 2 * Mv ^ 2 * c ^ 3 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) := by ring
  have hBound2 : ∑ p ∈ S₂, ∫ ω, W p.1 ω * W p.2 ω ∂(P n) ≤
      Mu ^ 2 * Mv ^ 2 * c ^ 2 * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)) := by
    have hTermS₂ : ∀ p ∈ S₂,
        ∫ ω, W p.1 ω * W p.2 ω ∂(P n) ≤ Mu ^ 2 * Mv ^ 2 * c * ρ ^ (m : ℝ) := by
      rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hp
      have hDec := (decayPow_le_decayPow hρ0 hρ1
        (le_of_not_ge (Finset.mem_filter.mp hp).2)).trans_eq (decayPow_coe ρ m)
      exact (hPairLe i j k l).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDec hc) (by positivity)).trans_eq
          (by ring))
    have hUCard : (U.card : ℝ) = ∑ i : Fin n, (neighborhoodSize (d n) m' i : ℝ) := by
      have hInd : (U.card : ℝ) = ∑ q : Fin n × Fin n, if d n q.1 q.2 ≤ m' then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp
      rw [hInd, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, ← neighborhoodBall_def, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← neighborhoodSize_def]
    have hUCardSq : (U.card : ℝ) ^ 2 ≤ c * (n : ℝ) ^ 2 * Real.exp (c₁ * (m : ℝ)) := by
      have hCS : (U.card : ℝ) ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n, (neighborhoodSize (d n) m' i : ℝ) ^ 2 := by
        rw [hUCard]
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun _ ↦ (1 : ℝ)) (fun i ↦ (neighborhoodSize (d n) m' i : ℝ))
      have hSumN2 : ∑ i : Fin n, (neighborhoodSize (d n) m' i : ℝ) ^ 2 ≤
          c * (n : ℝ) * Real.exp (c₁ * (m : ℝ)) := by
        calc ∑ i : Fin n, (neighborhoodSize (d n) m' i : ℝ) ^ 2
            = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (neighborhoodSize (d n) m' i : ℝ) ^ 2) := by
              field_simp [hnPos.ne']
          _ ≤ (n : ℝ) * (c * Real.exp (c₁ * (m : ℝ))) := mul_le_mul_of_nonneg_left hN2 hnPos.le
          _ = c * (n : ℝ) * Real.exp (c₁ * (m : ℝ)) := by ring
      exact hCS.trans ((mul_le_mul_of_nonneg_left hSumN2 hnPos.le).trans_eq (by ring))
    have hCard2 : (S₂.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
      have hSub2 : S₂.card ≤ (U ×ˢ U).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product, ← sq] at hSub2; exact_mod_cast hSub2
    have hCoeffNonneg : 0 ≤ Mu ^ 2 * Mv ^ 2 * c * ρ ^ (m : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hρ0 _)
    calc ∑ p ∈ S₂, ∫ ω, W p.1 ω * W p.2 ω ∂(P n)
        ≤ ∑ _p ∈ S₂, (Mu ^ 2 * Mv ^ 2 * c * ρ ^ (m : ℝ)) := Finset.sum_le_sum hTermS₂
      _ = (S₂.card : ℝ) * (Mu ^ 2 * Mv ^ 2 * c * ρ ^ (m : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (c * (n : ℝ) ^ 2 * Real.exp (c₁ * (m : ℝ))) * (Mu ^ 2 * Mv ^ 2 * c * ρ ^ (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (hCard2.trans hUCardSq) hCoeffNonneg
      _ = Mu ^ 2 * Mv ^ 2 * c ^ 2 * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)) := by ring
  rw [hIntEq, ← Finset.sum_filter_add_sum_filter_not (U ×ˢ U)
    (fun p ↦ pairSetDist (d n) p.1.1 p.1.2 p.2.1 p.2.2 ≤ m')
    (fun p ↦ ∫ ω, W p.1 ω * W p.2 ω ∂(P n))]
  exact add_le_add hBound1 hBound2

/-- First-moment concentration bound for `sampleTruncWeightedQuad` around
`truncWeightedQuadExpectation` via Cauchy--Schwarz. -/
theorem integral_abs_sampleTruncWeightedQuad_sub_le
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {ρ c c₁ : ℝ}
    {n : ℕ} (hn : 0 < n) (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hd : IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (m : ℝ≥0) {u v : Fin n → ℝ} {Mu Mv : ℝ}
    (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv) (hu : ∀ i, |u i| ≤ Mu) (hv : ∀ j, |v j| ≤ Mv) :
    ∫ ω, |sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω u v -
      truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞) u v| ∂(P n) ≤
      Mu * Mv * Real.sqrt
        (4 * c ^ 3 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) +
          c ^ 2 * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ))) := by
  let Z : Ω n → ℝ := fun ω ↦
    sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω u v -
      truncWeightedQuadExpectation P d ε n (m : ℝ≥0∞) u v
  have hZMemLp : MemLp Z 2 (P n) := by
    have hSum : MemLp (fun ω ↦ sampleTruncWeightedQuad d ε n (m : ℝ≥0∞) ω u v) 2 (P n) := by
      simp_rw [sampleTruncWeightedQuad_def]
      refine memLp_finset_sum_aux _ fun i _ ↦ memLp_finset_sum_aux _ fun j _ ↦ ?_
      rw [show (fun ω ↦ u i * v j * ε n ω i * ε n ω j) =
        fun ω ↦ (u i * v j) * (ε n ω i * ε n ω j) from funext fun ω ↦ by ring]
      exact (hB.memLp_mul n i j).const_mul _
    exact hSum.sub (memLp_const _)
  have hAbsMemLp : MemLp (fun ω ↦ |Z ω|) 2 (P n) := hZMemLp.abs
  have hVar : 0 ≤ ProbabilityTheory.variance (fun ω ↦ |Z ω|) (P n) :=
    ProbabilityTheory.variance_nonneg _ _
  rw [ProbabilityTheory.variance_eq_sub hAbsMemLp] at hVar
  simp only [Pi.pow_apply, sq_abs] at hVar
  have hSqLe : (∫ ω, |Z ω| ∂(P n)) ^ 2 ≤
      (Mu * Mv) ^ 2 * (4 * c ^ 3 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) +
        c ^ 2 * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ))) := by
    have h2 := integral_sq_sampleTruncWeightedQuad_sub_le hn hc hρ0 hρ1 hd hB hD hN m hMu hMv hu hv
    linarith
  exact (Real.le_sqrt_of_sq_le hSqLe).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hMu hMv)])

end TruncatedQuadraticForm

/-! ### 3. Logarithmic Truncation Schedule and Asymptotic Decay Lemmas -/

section TruncationSchedule

/-- Logarithmic truncation slope $C = \frac{2}{2 c_1 + \log(\rho^{-1})}$. -/
noncomputable def truncRadiusConst (ρ c₁ : ℝ) : ℝ := 2 / (2 * c₁ + Real.log ρ⁻¹)

lemma truncRadiusConst_def (ρ c₁ : ℝ) :
    truncRadiusConst ρ c₁ = 2 / (2 * c₁ + Real.log ρ⁻¹) := rfl

@[simp, grind =]
theorem truncRadiusConst_apply (ρ c₁ : ℝ) :
    truncRadiusConst ρ c₁ = 2 / (2 * c₁ + Real.log ρ⁻¹) := rfl

/-- Logarithmic neighborhood truncation radius $m_n = C \log n$ valued in `ℝ≥0`. -/
noncomputable def truncRadius (ρ c₁ : ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (truncRadiusConst ρ c₁ * Real.log n)

lemma truncRadius_def (ρ c₁ : ℝ) (n : ℕ) :
    truncRadius ρ c₁ n = Real.toNNReal (truncRadiusConst ρ c₁ * Real.log n) := rfl

theorem truncRadiusConst_pos {ρ c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hRate : 2 * c₁ < Real.log ρ⁻¹) :
    0 < truncRadiusConst ρ c₁ := div_pos zero_lt_two (by linarith)

theorem coe_truncRadius {ρ c₁ : ℝ} (hC : 0 ≤ truncRadiusConst ρ c₁) (n : ℕ) :
    (truncRadius ρ c₁ n : ℝ) = truncRadiusConst ρ c₁ * Real.log n := by
  rw [truncRadius_def, Real.coe_toNNReal]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact mul_nonneg hC (Real.log_natCast_nonneg n)

private lemma tendsto_nat_rpow_mul_exp_truncRadius {ρ c₁ a b : ℝ}
    (hC : 0 ≤ truncRadiusConst ρ c₁) (hexp : a + b * truncRadiusConst ρ c₁ < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a * Real.exp (b * (truncRadius ρ c₁ n : ℝ))) atTop (𝓝 0) := by
  have hLim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a + b * truncRadiusConst ρ c₁)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  refine hLim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [coe_truncRadius hC n, show Real.exp (b * (truncRadiusConst ρ c₁ * Real.log n)) =
      (n : ℝ) ^ (b * truncRadiusConst ρ c₁) from by
    rw [Real.rpow_def_of_pos hnPos]; congr 1; ring, ← Real.rpow_add hnPos]

private lemma add_mul_truncRadiusConst_eq {ρ c₁ a b : ℝ} (hDenom : 2 * c₁ + Real.log ρ⁻¹ ≠ 0) :
    a + b * truncRadiusConst ρ c₁ =
      (a * (2 * c₁ + Real.log ρ⁻¹) + 2 * b) * (2 * c₁ + Real.log ρ⁻¹)⁻¹ := by
  rw [truncRadiusConst_def, div_eq_mul_inv]
  have hOne : (2 * c₁ + Real.log ρ⁻¹) * (2 * c₁ + Real.log ρ⁻¹)⁻¹ = 1 := mul_inv_cancel₀ hDenom
  calc a + b * (2 * (2 * c₁ + Real.log ρ⁻¹)⁻¹)
      = a * ((2 * c₁ + Real.log ρ⁻¹) * (2 * c₁ + Real.log ρ⁻¹)⁻¹) +
          b * (2 * (2 * c₁ + Real.log ρ⁻¹)⁻¹) := by rw [hOne, mul_one]
    _ = (a * (2 * c₁ + Real.log ρ⁻¹) + 2 * b) * (2 * c₁ + Real.log ρ⁻¹)⁻¹ := by ring

private lemma tendsto_truncRadius_linear {ρ c₁ a b : ℝ} (hc₁ : 0 ≤ c₁)
    (hRate : 2 * c₁ < Real.log ρ⁻¹) (hLin : a * (2 * c₁ + Real.log ρ⁻¹) + 2 * b < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a * Real.exp (b * (truncRadius ρ c₁ n : ℝ))) atTop (𝓝 0) := by
  have hC := truncRadiusConst_pos hc₁ hRate
  have hDenomPos : 0 < 2 * c₁ + Real.log ρ⁻¹ := by linarith
  exact tendsto_nat_rpow_mul_exp_truncRadius hC.le (by
    rw [add_mul_truncRadiusConst_eq hDenomPos.ne']
    exact mul_neg_of_neg_of_pos hLin (inv_pos.mpr hDenomPos))

theorem tendsto_nat_mul_rpow_truncRadius {ρ c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ ^ (truncRadius ρ c₁ n : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_truncRadius_linear (a := 1) (b := -Real.log ρ⁻¹) hc₁ hRate (by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Real.rpow_one, Real.rpow_def_of_pos hρ.1, Real.log_inv, neg_neg]

theorem tendsto_nat_inv_mul_exp_two_mul_truncRadius {ρ c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hRate : 2 * c₁ < Real.log ρ⁻¹) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.exp (2 * c₁ * (truncRadius ρ c₁ n : ℝ)))
      atTop (𝓝 0) := by
  have h := tendsto_truncRadius_linear (a := -1) (b := 2 * c₁) hc₁ hRate (by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [← Real.rpow_neg_one]

theorem tendsto_nat_rpow_neg_half_mul_exp_truncRadius {ρ c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hRate : 2 * c₁ < Real.log ρ⁻¹) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ)))
      atTop (𝓝 0) :=
  tendsto_truncRadius_linear (a := -(1 / 2)) (b := c₁) hc₁ hRate (by linarith)

theorem tendsto_rpow_truncRadius_mul_exp_truncRadius {ρ c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹) :
    Tendsto (fun n : ℕ ↦ ρ ^ (truncRadius ρ c₁ n : ℝ) * Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ)))
      atTop (𝓝 0) := by
  have h := tendsto_truncRadius_linear (a := 0) (b := c₁ - Real.log ρ⁻¹) hc₁ hRate (by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Real.rpow_zero, one_mul, Real.rpow_def_of_pos hρ.1, ← Real.exp_add, Real.log_inv]
  congr 1; ring

theorem tendsto_nat_rpow_neg_half_mul_exp_half_truncRadius {ρ c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hRate : 2 * c₁ < Real.log ρ⁻¹) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ) / 2))
      atTop (𝓝 0) := by
  have h := tendsto_truncRadius_linear (a := -(1 / 2)) (b := c₁ / 2) hc₁ hRate (by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  congr 2; ring

theorem tendsto_nat_inv_mul_exp_half_truncRadius {ρ c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hRate : 2 * c₁ < Real.log ρ⁻¹) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ) / 2))
      atTop (𝓝 0) := by
  have h := tendsto_truncRadius_linear (a := -1) (b := c₁ / 2) hc₁ hRate (by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [← Real.rpow_neg_one]; congr 2; ring

end TruncationSchedule

/-! ### 4. Population Central Limit Theorem (`\label{CLTmixing-reg}` part (a)) -/

section PopulationCLT

/-- Population whitened ordinary least-squares pivot
$(X_n^{\mathsf{T}} \Sigma_n X_n)^{-1/2} (X_n^{\mathsf{T}} X_n) (\hat{\beta}_n - \beta)$. -/
noncomputable def popOlsPivot {p n : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (ε : ∀ k, Ω k → Fin k → ℝ) (Y : ∀ k, Ω k → Fin k → ℝ)
    (β : Fin p → ℝ) (ω : Ω n) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2
    (((CFC.sqrt ((X n)ᵀ * covMatrix P ε n * X n))⁻¹ *
      ProbabilityTheory.gramMatrix (X n)) *ᵥ
      (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β))

lemma popOlsPivot_def {p n : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (ε : ∀ k, Ω k → Fin k → ℝ) (Y : ∀ k, Ω k → Fin k → ℝ)
    (β : Fin p → ℝ) (ω : Ω n) :
    popOlsPivot P X ε Y β ω =
      WithLp.toLp 2
        (((CFC.sqrt ((X n)ᵀ * covMatrix P ε n * X n))⁻¹ *
          ProbabilityTheory.gramMatrix (X n)) *ᵥ
          (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)) := rfl

@[simp, grind =]
theorem popOlsPivot_apply {p n : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (ε : ∀ k, Ω k → Fin k → ℝ) (Y : ∀ k, Ω k → Fin k → ℝ)
    (β : Fin p → ℝ) (ω : Ω n) (j : Fin p) :
    (popOlsPivot P X ε Y β ω) j =
      (((CFC.sqrt ((X n)ᵀ * covMatrix P ε n * X n))⁻¹ *
        ProbabilityTheory.gramMatrix (X n)) *ᵥ
        (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)) j := rfl

/-- Measurability of `popOlsPivot P X ε Y β` whenever all coordinates of `Y n` are measurable. -/
theorem measurable_popOlsPivot {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (ε : ∀ k, Ω k → Fin k → ℝ) (n : ℕ) {Y : ∀ k, Ω k → Fin k → ℝ}
    (hY : ∀ i, Measurable (fun ω ↦ Y n ω i)) (β : Fin p → ℝ) :
    Measurable (popOlsPivot (n := n) P X ε Y β) := by
  let A : Matrix (Fin p) (Fin p) ℝ :=
    (CFC.sqrt ((X n)ᵀ * covMatrix P ε n * X n))⁻¹ * ProbabilityTheory.gramMatrix (X n)
  let B : Matrix (Fin p) (Fin n) ℝ :=
    (ProbabilityTheory.gramMatrix (X n))⁻¹ * (X n)ᵀ
  have hCont : Continuous (fun y : Fin n → ℝ ↦ WithLp.toLp 2 (A *ᵥ (B *ᵥ y - β))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp ?_
    refine continuous_pi fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul ((continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (continuous_apply i)).sub continuous_const)
  have hEq : popOlsPivot (n := n) P X ε Y β =
      (fun y : Fin n → ℝ ↦ WithLp.toLp 2 (A *ᵥ (B *ᵥ y - β))) ∘ Y n := by
    ext ω j
    simp [popOlsPivot_def, A, B, ProbabilityTheory.multipleOlsEstimate_def, Matrix.mulVec_mulVec]
  rw [hEq]
  exact hCont.measurable.comp (measurable_pi_iff.mpr hY)

private lemma scaledCovGram_posDef {p n : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {X : ∀ k, Matrix (Fin k) (Fin p) ℝ}
    {ε : ∀ k, Ω k → Fin k → ℝ} {c : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hB : IsBoundedDesignAndMoment P X ε c) :
    ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)).PosDef := by
  let S : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)
  have hSymm : S.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      covMatrix_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have hLo := (Matrix.le_iff.mp (hB.cov_loewner_lower hn)).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hLo
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hx
  have hxPos : 0 < x ⬝ᵥ x :=
    Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (x k)) ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩
  have hProdPos : 0 < c⁻¹ * (x ⬝ᵥ x) := mul_pos (inv_pos.mpr hc) hxPos
  change 0 < x ⬝ᵥ (S *ᵥ x)
  simp only [S, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

private lemma inner_popOlsPivot_representation {p n : ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {X : ∀ k, Matrix (Fin k) (Fin p) ℝ} {ε Y : ∀ k, Ω k → Fin k → ℝ}
    {β : Fin p → ℝ} {c : ℝ} (hn : 0 < n) (hc : 0 < c)
    (hB : IsBoundedDesignAndMoment P X ε c) (hY : ∀ k ω, Y k ω = X k *ᵥ β + ε k ω)
    (α : EuclideanSpace ℝ (Fin p)) (hα : ‖α‖ = 1) :
    ∃ z : Fin n → ℝ,
      (∀ i, |z i| ≤ c * Real.sqrt (c * (p : ℝ))) ∧
      (∑ i : Fin n, ∑ j : Fin n, z i * z j * covMatrix P ε n i j = (n : ℝ)) ∧
      (∀ ω, ⟪popOlsPivot P X ε Y β ω, α⟫ = (Real.sqrt n)⁻¹ * ∑ i : Fin n, z i * ε n ω i) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : Matrix (Fin p) (Fin p) ℝ := (X n)ᵀ * covMatrix P ε n * X n
  let S : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • M
  have hS_pd : S.PosDef := scaledCovGram_posDef hn hc hB
  have hM_eq : M = (n : ℝ) • S := (smul_inv_smul₀ hnPos.ne' M).symm
  have hSqrtInv : (CFC.sqrt M)⁻¹ = (Real.sqrt n)⁻¹ • (CFC.sqrt S)⁻¹ := by
    rw [hM_eq]; exact inv_cfc_sqrt_smul_pos hnPos hS_pd.posSemidef
  let a : Fin p → ℝ := α.ofLp
  let w : Fin p → ℝ := (CFC.sqrt S)⁻¹ *ᵥ a
  let z : Fin n → ℝ := X n *ᵥ w
  have haDot : a ⬝ᵥ a = 1 := by
    have hNorm : ‖α‖ ^ 2 = a ⬝ᵥ a := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hα, one_pow] at hNorm; exact hNorm.symm
  have hSw_eq_one : w ⬝ᵥ (S *ᵥ w) = 1 := by
    calc w ⬝ᵥ (S *ᵥ w)
        = (Matrix.vecMul a (CFC.sqrt S)⁻¹) ⬝ᵥ (S *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ a)) := by
          rw [← Matrix.mulVec_transpose, hS_pd.inv_cfc_sqrt_transpose]
      _ = a ⬝ᵥ (((CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹) *ᵥ a) := by
          rw [← Matrix.dotProduct_mulVec]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 1 := by rw [hS_pd.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt, Matrix.one_mulVec, haDot]
  refine ⟨z, ?_, ?_, ?_⟩
  · have hwDot_le : w ⬝ᵥ w ≤ c := by
      have hLo := (Matrix.le_iff.mp (hB.cov_loewner_lower hn)).dotProduct_mulVec_nonneg w
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hLo
      have hSw : w ⬝ᵥ (S *ᵥ w) =
          (n : ℝ)⁻¹ * (w ⬝ᵥ (((X n)ᵀ * covMatrix P ε n * X n) *ᵥ w)) := by
        simp only [S, M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (by linarith : c⁻¹ * (w ⬝ᵥ w) ≤ 1) hc.le).trans_eq'
        (by field_simp [hc.ne']) |>.trans_eq (mul_one c)
    intro i
    have hAbs : |z i| ≤ c * ∑ r : Fin p, |w r| := by
      calc |z i| = |∑ r : Fin p, X n i r * w r| := by simp [z, Matrix.mulVec, dotProduct]
        _ ≤ ∑ r : Fin p, |X n i r * w r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin p, c * |w r| := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB.abs_design_le n i r) (abs_nonneg _)
        _ = c * ∑ r : Fin p, |w r| := (Finset.mul_sum _ _ _).symm
    have hCS : (∑ r : Fin p, |w r|) ^ 2 ≤ (p : ℝ) * (w ⬝ᵥ w) := by
      simpa [dotProduct, sq_abs, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
          (fun _ ↦ (1 : ℝ)) (fun r ↦ |w r|)
    have hSq : z i ^ 2 ≤ (c * Real.sqrt (c * (p : ℝ))) ^ 2 := by
      calc z i ^ 2 = |z i| ^ 2 := (sq_abs _).symm
        _ ≤ (c * ∑ r : Fin p, |w r|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
        _ = c ^ 2 * (∑ r : Fin p, |w r|) ^ 2 := by ring
        _ ≤ c ^ 2 * ((p : ℝ) * c) := by gcongr; exact hCS.trans (by gcongr)
        _ = (c * Real.sqrt (c * (p : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hSq (by positivity))
  · have hQuad : ∑ i : Fin n, ∑ j : Fin n, z i * z j * covMatrix P ε n i j =
        z ⬝ᵥ (covMatrix P ε n *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    calc ∑ i : Fin n, ∑ j : Fin n, z i * z j * covMatrix P ε n i j
        = (Matrix.vecMul w (X n)ᵀ) ⬝ᵥ (covMatrix P ε n *ᵥ (X n *ᵥ w)) := by
          rw [hQuad, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = (n : ℝ) * (w ⬝ᵥ (S *ᵥ w)) := by
          rw [← Matrix.dotProduct_mulVec]
          simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
          change w ⬝ᵥ (M *ᵥ w) = _
          rw [hM_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = (n : ℝ) := by rw [hSw_eq_one, mul_one]
  · intro ω
    have hGramUnit : IsUnit (ProbabilityTheory.gramMatrix (X n)).det :=
      isUnit_iff_ne_zero.mpr (gramMatrix_posDef_of_isBoundedDesignAndMoment hn hc hB).det_pos.ne'
    have hEst : ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β =
        (ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ ((X n)ᵀ *ᵥ ε n ω) := by
      rw [hY n ω, ProbabilityTheory.multipleOlsEstimate_mulVec_add hGramUnit β (ε n ω),
        add_sub_cancel_left, ProbabilityTheory.multipleOlsEstimate_def]
    have hPivotVec : (popOlsPivot P X ε Y β ω).ofLp =
        (Real.sqrt n)⁻¹ • ((CFC.sqrt S)⁻¹ *ᵥ ((X n)ᵀ *ᵥ ε n ω)) := by
      rw [popOlsPivot_def, hEst, hSqrtInv]
      calc (((Real.sqrt n)⁻¹ • (CFC.sqrt S)⁻¹ * ProbabilityTheory.gramMatrix (X n)) *ᵥ
              ((ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ ((X n)ᵀ *ᵥ ε n ω)))
          = ((Real.sqrt n)⁻¹ • (CFC.sqrt S)⁻¹ *
              (ProbabilityTheory.gramMatrix (X n) * (ProbabilityTheory.gramMatrix (X n))⁻¹)) *ᵥ
              ((X n)ᵀ *ᵥ ε n ω) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Real.sqrt n)⁻¹ • ((CFC.sqrt S)⁻¹ *ᵥ ((X n)ᵀ *ᵥ ε n ω)) := by
            rw [Matrix.mul_nonsing_inv _ hGramUnit, Matrix.mul_one, Matrix.smul_mulVec]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hPivotVec, dotProduct_smul,
      smul_eq_mul]
    congr 1
    calc a ⬝ᵥ ((CFC.sqrt S)⁻¹ *ᵥ ((X n)ᵀ *ᵥ ε n ω))
        = w ⬝ᵥ ((X n)ᵀ *ᵥ ε n ω) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_pd.inv_cfc_sqrt_transpose]
      _ = z ⬝ᵥ ε n ω := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = ∑ i : Fin n, z i * ε n ω i := rfl

private lemma continuous_intervalIntegral_zero_one
    {f : (ℝ × ℝ) → ℝ → ℝ} (hf : Continuous f.uncurry) :
    Continuous (fun x : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1, f x u) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact continuous_parametric_integral_of_continuous hf isCompact_Icc

private lemma stein_expectation_abs_le {p n : ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {d : ∀ k, Fin k → Fin k → ℝ≥0∞} {X : ∀ k, Matrix (Fin k) (Fin p) ℝ}
    {ε Y : ∀ k, Ω k → Fin k → ℝ} {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1)
    (hRate : 2 * c₁ < Real.log ρ⁻¹) (hd : IsNetworkDistance (d n))
    (hB : IsBoundedDesignAndMoment P X ε c) (hD : IsExpCorrDecay P d ε ρ c)
    (hN : IsSubExpNeighborGrowth d c c₁) (hY : ∀ k ω, Y k ω = X k *ᵥ β + ε k ω)
    (α : EuclideanSpace ℝ (Fin p)) (hα : ‖α‖ = 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hB₀ : ∀ x, |h x| ≤ 1) (hB₁ : ∀ x, |deriv h x| ≤ 1) (hB₂ : ∀ x, |deriv (deriv h) x| ≤ 2) :
    let Mz : ℝ := c * Real.sqrt (c * (p : ℝ))
    let m : ℝ≥0 := truncRadius ρ c₁ n
    |∫ ω, (⟪popOlsPivot P X ε Y β ω, α⟫ * h ⟪popOlsPivot P X ε Y β ω, α⟫ -
        deriv h ⟪popOlsPivot P X ε Y β ω, α⟫) ∂(P n)| ≤
      Mz ^ 2 * Real.sqrt
        (4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (m : ℝ))) +
          c ^ 2 * (ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)))) +
      Mz ^ 2 * c * ((n : ℝ) * ρ ^ (m : ℝ)) +
      2 * c * Mz * (1 + Mz) * ((n : ℝ) * ρ ^ (m : ℝ)) +
      2 * (Mz * c) ^ 3 * c * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (c₁ * (m : ℝ))) := by
  dsimp only
  set Mz : ℝ := c * Real.sqrt (c * (p : ℝ))
  have hMzNonneg : 0 ≤ Mz := by positivity
  set m : ℝ≥0 := truncRadius ρ c₁ n
  set m' : ℝ≥0∞ := (m : ℝ≥0∞)
  have hC : 0 < truncRadiusConst ρ c₁ := truncRadiusConst_pos hc₁ hRate
  obtain ⟨z, hzLe, hzCov, hInner⟩ := inner_popOlsPivot_representation hn hc hB hY α hα
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set σ : ℝ := Real.sqrt n
  have hσPos : 0 < σ := Real.sqrt_pos.mpr hnPos
  have hσSq : σ ^ 2 = (n : ℝ) := Real.sq_sqrt hnPos.le
  have hσCube : σ ^ 3 = (n : ℝ) * σ := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hσSq]
  let ξ : Fin n → Ω n → ℝ := fun i ω ↦ z i * ε n ω i
  let S : Ω n → ℝ := fun ω ↦ ∑ i : Fin n, ξ i ω
  let S_loc : Fin n → Ω n → ℝ := fun i ω ↦ ∑ j ∈ neighborhoodBall (d n) m' i, ξ j ω
  let S_rem : Fin n → Ω n → ℝ := fun i ω ↦ S ω - S_loc i ω
  let W : Ω n → ℝ := fun ω ↦ ⟪popOlsPivot P X ε Y β ω, α⟫
  have hW_eq : ∀ ω, W ω = S ω / σ := fun ω ↦ by
    dsimp only [W]; rw [hInner ω, div_eq_inv_mul]
  have hh_split := hh
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hh_split
  have hh1 : Differentiable ℝ h := hh_split.1
  have hderiv_c1 : ContDiff ℝ 1 (deriv h) := hh_split.2.2
  have hderiv2_cont : Continuous (deriv (deriv h)) := hderiv_c1.continuous_deriv le_rfl
  let R : Fin n → Ω n → ℝ := fun i ω ↦
    ∫ u in (0 : ℝ)..1, u * deriv (deriv h) (S_rem i ω / σ + u * (S_loc i ω / σ))
  let T₁ : Ω n → ℝ := fun ω ↦ deriv h (W ω) * ((∑ i : Fin n, ξ i ω * S_loc i ω) / σ ^ 2 - 1)
  let T₂ : Fin n → Ω n → ℝ := fun i ω ↦ (ξ i ω / σ) * h (S_rem i ω / σ)
  let T₃ : Fin n → Ω n → ℝ := fun i ω ↦ ((ξ i ω * S_loc i ω ^ 2) / σ ^ 3) * R i ω
  have hDecomp : ∀ ω, W ω * h (W ω) - deriv h (W ω) =
      T₁ ω + (∑ i : Fin n, T₂ i ω) - (∑ i : Fin n, T₃ i ω) := fun ω ↦ by
    have hPoint : ∀ i : Fin n, T₂ i ω - T₃ i ω =
        (ξ i ω / σ) * h (W ω) - deriv h (W ω) * ((ξ i ω * S_loc i ω) / σ ^ 2) := fun i ↦ by
      have hTay := c2_taylor_sub_identity hh (S_rem i ω / σ) (S_loc i ω / σ)
      rw [show S_rem i ω / σ + S_loc i ω / σ = W ω from by rw [hW_eq ω]; dsimp only [S_rem]; ring]
        at hTay
      have hSub : h (S_rem i ω / σ) - (S_loc i ω / σ) ^ 2 * R i ω =
          h (W ω) - (S_loc i ω / σ) * deriv h (W ω) := by dsimp only [R]; linarith
      calc T₂ i ω - T₃ i ω
          = (ξ i ω / σ) * (h (S_rem i ω / σ) - (S_loc i ω / σ) ^ 2 * R i ω) := by
            dsimp only [T₂, T₃]; ring
        _ = (ξ i ω / σ) * (h (W ω) - (S_loc i ω / σ) * deriv h (W ω)) := by rw [hSub]
        _ = (ξ i ω / σ) * h (W ω) - deriv h (W ω) * ((ξ i ω * S_loc i ω) / σ ^ 2) := by ring
    have hSum23 : (∑ i : Fin n, T₂ i ω) - (∑ i : Fin n, T₃ i ω) =
        W ω * h (W ω) - deriv h (W ω) * ((∑ i : Fin n, ξ i ω * S_loc i ω) / σ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hPoint, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [show (∑ i : Fin n, ξ i ω) * σ⁻¹ = W ω from by rw [hW_eq ω, div_eq_mul_inv],
        ← Finset.sum_mul]
    dsimp only [T₁]; linarith
  have hξMeas : ∀ i, Measurable (ξ i) := fun i ↦ measurable_const.mul (hB.measurable n i)
  have hSMeas : Measurable S := Finset.measurable_sum Finset.univ fun i _ ↦ hξMeas i
  have hSlocMeas : ∀ i, Measurable (S_loc i) :=
    fun i ↦ Finset.measurable_sum _ fun j _ ↦ hξMeas j
  have hSremMeas : ∀ i, Measurable (S_rem i) := fun i ↦ hSMeas.sub (hSlocMeas i)
  have hWMeas : Measurable W := by
    rw [show W = fun ω ↦ S ω / σ from funext hW_eq]; exact hSMeas.div_const σ
  have hSlocSqMem2 : ∀ i, MemLp (fun ω ↦ S_loc i ω ^ 2) 2 (P n) := fun i ↦ by
    have hEq : (fun ω ↦ S_loc i ω ^ 2) = fun ω ↦
        ∑ j ∈ neighborhoodBall (d n) m' i, ∑ k ∈ neighborhoodBall (d n) m' i,
          (z j * z k) * (ε n ω j * ε n ω k) := by
      ext ω; simp only [S_loc, ξ, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [hEq]
    exact memLp_finset_sum_aux _ fun j _ ↦ memLp_finset_sum_aux _ fun k _ ↦
      (hB.memLp_mul n j k).const_mul _
  have hT₁Int : Integrable T₁ (P n) := by
    have hProdInt : ∀ i : Fin n, Integrable (fun ω ↦ ξ i ω * S_loc i ω) (P n) := fun i ↦ by
      have hExpand : (fun ω ↦ ξ i ω * S_loc i ω) =
          fun ω ↦ ∑ j ∈ neighborhoodBall (d n) m' i, (z i * z j) * (ε n ω i * ε n ω j) := by
        ext ω; simp only [ξ, S_loc, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hExpand]; exact integrable_finsetSum _ fun j _ ↦ (hB.integrable_mul n i j).const_mul _
    exact (((integrable_finsetSum Finset.univ fun i _ ↦ hProdInt i).div_const _).sub
      (integrable_const _)).bdd_mul
      (hderiv_c1.continuous.measurable.comp hWMeas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB₁ _)
  have hT₂Int : ∀ i, Integrable (T₂ i) (P n) := fun i ↦ by
    rw [show T₂ i = fun ω ↦ h (S_rem i ω / σ) * (ξ i ω / σ) from funext fun ω ↦ mul_comm _ _]
    exact (((hB.integrable n i).const_mul (z i)).div_const σ).bdd_mul
      (hh1.continuous.measurable.comp ((hSremMeas i).div_const σ)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB₀ _)
  have hRBound : ∀ i ω, |R i ω| ≤ 2 := fun i ω ↦ by
    have hNormLe : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖u * deriv (deriv h) (S_rem i ω / σ + u * (S_loc i ω / σ))‖ ≤ 2 := fun u hu ↦ by
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu'.1]
      exact (mul_le_mul hu'.2 (hB₂ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hNormLe
  have hT₃Int : ∀ i, Integrable (T₃ i) (P n) := fun i ↦ by
    have hF : Continuous (Function.uncurry
        fun (ab : ℝ × ℝ) (u : ℝ) ↦ u * deriv (deriv h) (ab.1 + u * ab.2)) := by
      rw [Function.uncurry_def]; fun_prop
    have hRMeas : Measurable (R i) := (continuous_intervalIntegral_zero_one hF).measurable.comp
      (((hSremMeas i).div_const σ).prodMk ((hSlocMeas i).div_const σ))
    rw [show T₃ i = fun ω ↦ R i ω * ((ξ i ω * S_loc i ω ^ 2) / σ ^ 3) from
      funext fun ω ↦ mul_comm _ _]
    exact (((hB.memLp_two n i).const_mul (z i)).integrable_mul (hSlocSqMem2 i)).div_const _
      |>.bdd_mul hRMeas.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hRBound i ω)
  have hIntSplit :
      ∫ ω, (W ω * h (W ω) - deriv h (W ω)) ∂(P n) =
        (∫ ω, T₁ ω ∂(P n)) + (∑ i : Fin n, ∫ ω, T₂ i ω ∂(P n)) -
          (∑ i : Fin n, ∫ ω, T₃ i ω ∂(P n)) := by
    have hAddInt : Integrable (fun ω ↦ T₁ ω + ∑ i : Fin n, T₂ i ω) (P n) :=
      hT₁Int.add (integrable_finsetSum _ fun i _ ↦ hT₂Int i)
    rw [show (fun ω ↦ W ω * h (W ω) - deriv h (W ω)) =
        fun ω ↦ T₁ ω + (∑ i : Fin n, T₂ i ω) - (∑ i : Fin n, T₃ i ω) from funext hDecomp,
      integral_sub hAddInt (integrable_finsetSum _ fun i _ ↦ hT₃Int i),
      integral_add hT₁Int (integrable_finsetSum _ fun i _ ↦ hT₂Int i),
      integral_finsetSum _ fun i _ ↦ hT₂Int i, integral_finsetSum _ fun i _ ↦ hT₃Int i]
  have hBoundT₁ : |∫ ω, T₁ ω ∂(P n)| ≤
      Mz ^ 2 * Real.sqrt
        (4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (m : ℝ))) +
          c ^ 2 * (ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)))) +
      Mz ^ 2 * c * ((n : ℝ) * ρ ^ (m : ℝ)) := by
    let Q : Ω n → ℝ := fun ω ↦
      sampleTruncWeightedQuad d ε n m' ω z z - truncWeightedQuadExpectation P d ε n m' z z
    let bias : ℝ := |truncWeightedQuadExpectation P d ε n m' z z -
      ∑ i : Fin n, ∑ j : Fin n, z i * z j * covMatrix P ε n i j|
    have hQInt : Integrable (fun ω ↦ |Q ω|) (P n) := by
      have hQuadInt : Integrable (fun ω ↦ sampleTruncWeightedQuad d ε n m' ω z z) (P n) := by
        simp_rw [sampleTruncWeightedQuad_def]
        refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
        rw [show (fun ω ↦ z i * z j * ε n ω i * ε n ω j) =
          fun ω ↦ (z i * z j) * (ε n ω i * ε n ω j) from funext fun ω ↦ by ring]
        exact (hB.integrable_mul n i j).const_mul _
      exact (hQuadInt.sub (integrable_const _)).abs
    have hPointT₁ : ∀ ω, |T₁ ω| ≤ (n : ℝ)⁻¹ * |Q ω| + (n : ℝ)⁻¹ * bias := fun ω ↦ by
      have hSumEq : (∑ i : Fin n, ξ i ω * S_loc i ω) =
          sampleTruncWeightedQuad d ε n m' ω z z := by
        rw [sampleTruncWeightedQuad_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [ξ, S_loc, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have hInnerEq : (∑ i : Fin n, ξ i ω * S_loc i ω) / σ ^ 2 - 1 =
          (n : ℝ)⁻¹ * (Q ω + (truncWeightedQuadExpectation P d ε n m' z z -
            ∑ i : Fin n, ∑ j : Fin n, z i * z j * covMatrix P ε n i j)) := by
        rw [hSumEq, hσSq, hzCov]; field_simp [hnPos.ne']; ring
      rw [abs_mul]
      calc |deriv h (W ω)| * |(∑ i : Fin n, ξ i ω * S_loc i ω) / σ ^ 2 - 1|
          ≤ 1 * ((n : ℝ)⁻¹ * |Q ω + (truncWeightedQuadExpectation P d ε n m' z z -
              ∑ i : Fin n, ∑ j : Fin n, z i * z j * covMatrix P ε n i j)|) := by
            rw [hInnerEq, abs_mul, abs_of_pos (inv_pos.mpr hnPos)]
            exact mul_le_mul_of_nonneg_right (hB₁ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * |Q ω| + (n : ℝ)⁻¹ * bias := by
            rw [one_mul]; calc (n : ℝ)⁻¹ * |Q ω + (truncWeightedQuadExpectation P d ε n m' z z -
                ∑ i : Fin n, ∑ j : Fin n, z i * z j * covMatrix P ε n i j)|
              ≤ (n : ℝ)⁻¹ * (|Q ω| + bias) := by gcongr; exact abs_add_le _ _
            _ = _ := by ring
    have hIntMono : |∫ ω, T₁ ω ∂(P n)| ≤ (n : ℝ)⁻¹ * ∫ ω, |Q ω| ∂(P n) + (n : ℝ)⁻¹ * bias := by
      have hMono := integral_mono hT₁Int.abs ((hQInt.const_mul _).add (integrable_const _)) hPointT₁
      change _ ≤ ∫ ω, ((n : ℝ)⁻¹ * |Q ω| + (n : ℝ)⁻¹ * bias) ∂(P n) at hMono
      rw [integral_add (hQInt.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hMono
      exact abs_integral_le_integral_abs.trans hMono
    have hVarPart : (n : ℝ)⁻¹ * ∫ ω, |Q ω| ∂(P n) ≤
        Mz ^ 2 * Real.sqrt
          (4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (m : ℝ))) +
            c ^ 2 * (ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)))) := by
      have hConc := integral_abs_sampleTruncWeightedQuad_sub_le hn hc.le hρ.1.le (le_of_lt hρ.2)
        hd hB hD hN m hMzNonneg hMzNonneg hzLe hzLe
      calc (n : ℝ)⁻¹ * ∫ ω, |Q ω| ∂(P n)
          ≤ Mz ^ 2 * ((n : ℝ)⁻¹ * Real.sqrt
              (4 * c ^ 3 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) +
                c ^ 2 * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)))) :=
            (mul_le_mul_of_nonneg_left hConc (inv_nonneg.mpr hnPos.le)).trans_eq (by ring)
        _ = Mz ^ 2 * Real.sqrt ((n : ℝ)⁻¹ ^ 2 *
              (4 * c ^ 3 * (n : ℝ) * Real.exp (2 * c₁ * (m : ℝ)) +
                c ^ 2 * (n : ℝ) ^ 2 * ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)))) := by
            nth_rw 1 [(Real.sqrt_sq (inv_nonneg.mpr hnPos.le)).symm]
            rw [← Real.sqrt_mul (sq_nonneg _)]
        _ = Mz ^ 2 * Real.sqrt
              (4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (m : ℝ))) +
                c ^ 2 * (ρ ^ (m : ℝ) * Real.exp (c₁ * (m : ℝ)))) := by
            congr 2; field_simp [hnPos.ne']
    have hBiasPart : (n : ℝ)⁻¹ * bias ≤ Mz ^ 2 * c * ((n : ℝ) * ρ ^ (m : ℝ)) := by
      have hBiasLe := abs_truncWeightedQuadExpectation_sub_le hc.le hρ.1.le (le_of_lt hρ.2) n m
        hMzNonneg hMzNonneg hzLe hzLe hD
      have hAlg : (n : ℝ)⁻¹ * (Mz * Mz * c * (n : ℝ) ^ 2 * ρ ^ (m : ℝ)) =
          Mz ^ 2 * c * ((n : ℝ)⁻¹ * (n : ℝ) * (n : ℝ) * ρ ^ (m : ℝ)) := by ring
      refine (mul_le_mul_of_nonneg_left hBiasLe (inv_nonneg.mpr hnPos.le)).trans_eq ?_
      rw [hAlg, inv_mul_cancel₀ hnPos.ne', one_mul]
    exact hIntMono.trans (add_le_add hVarPart hBiasPart)
  have hBoundT₂ : ∑ i : Fin n, |∫ ω, T₂ i ω ∂(P n)| ≤
      2 * c * Mz * (1 + Mz) * ((n : ℝ) * ρ ^ (m : ℝ)) := by
    have hTermT₂ : ∀ i : Fin n, |∫ ω, T₂ i ω ∂(P n)| ≤
        2 * c * Mz * (1 + Mz) * ρ ^ (m : ℝ) := fun i ↦ by
      let U_c : Finset (Fin n) := Finset.univ.filter (fun j ↦ ¬ d n i j ≤ m')
      have hSremEq : ∀ ω, S_rem i ω = ∑ j ∈ U_c, z j * ε n ω j := fun ω ↦ by
        have hPart := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Fin n)) (fun j ↦ d n i j ≤ m') (fun j ↦ z j * ε n ω j)).symm
        rw [← neighborhoodBall_def] at hPart
        change (∑ j : Fin n, z j * ε n ω j) -
          (∑ j ∈ neighborhoodBall (d n) m' i, z j * ε n ω j) = ∑ j ∈ U_c, z j * ε n ω j
        linarith
      have hIntCov : ∫ ω, T₂ i ω ∂(P n) = (z i / σ) *
          ProbabilityTheory.covariance (fun ω ↦ ε n ω i)
            (fun ω ↦ h (σ⁻¹ * ∑ j ∈ U_c, z j * ε n ω j)) (P n) := by
        rw [show T₂ i = fun ω ↦ (z i / σ) * (ε n ω i * h (σ⁻¹ * ∑ j ∈ U_c, z j * ε n ω j)) from
          funext fun ω ↦ by simp only [T₂, ξ, hSremEq ω, div_eq_inv_mul]; ring,
          integral_const_mul]
        congr 1; rw [ProbabilityTheory.covariance]
        have hProdInt :
            Integrable (fun ω ↦ ε n ω i * h (σ⁻¹ * ∑ j ∈ U_c, z j * ε n ω j)) (P n) := by
          have hMeasH : Measurable (fun ω ↦ h (σ⁻¹ * ∑ j ∈ U_c, z j * ε n ω j)) :=
            hh1.continuous.measurable.comp (measurable_const.mul
              (Finset.measurable_sum U_c fun j _ ↦ measurable_const.mul (hB.measurable n j)))
          rw [show (fun ω ↦ ε n ω i * h (σ⁻¹ * ∑ j ∈ U_c, z j * ε n ω j)) =
            fun ω ↦ h (σ⁻¹ * ∑ j ∈ U_c, z j * ε n ω j) * ε n ω i from funext fun ω ↦ mul_comm _ _]
          exact (hB.integrable n i).bdd_mul hMeasH.aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB₀ _)
        set μH : ℝ := ∫ ω', h (σ⁻¹ * ∑ j ∈ U_c, z j * ε n ω' j) ∂(P n)
        have hSub : (fun ω ↦ (ε n ω i - ∫ ω', ε n ω' i ∂(P n)) *
            (h (σ⁻¹ * ∑ j ∈ U_c, z j * ε n ω j) - μH)) =
            fun ω ↦ ε n ω i * h (σ⁻¹ * ∑ j ∈ U_c, z j * ε n ω j) - ε n ω i * μH := by
          ext ω; rw [hB.integral_eq_zero n i]; ring
        rw [hSub, integral_sub hProdInt ((hB.integrable n i).mul_const μH), integral_mul_const,
          hB.integral_eq_zero n i, zero_mul, sub_zero]
      have hDecayLe : decayPow ρ (setDist (d n) i U_c) ≤ ρ ^ (m : ℝ) :=
        (decayPow_le_decayPow hρ.1.le (le_of_lt hρ.2) ((le_setDist_iff (d n) i U_c m').mpr
          fun j hj ↦ le_of_not_ge (Finset.mem_filter.mp hj).2)).trans_eq (decayPow_coe ρ m)
      have hCovBound := hD.2.2 n i U_c z Mz hMzNonneg (fun j _ ↦ hzLe j) σ⁻¹ h 1 1 hh1 hB₀ hB₁
      have hInnerFactor : 1 + |σ⁻¹| * Mz * (U_c.card : ℝ) ≤ (1 + Mz) * σ := by
        have hCardLe : (U_c.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ U_c).trans_eq (Fintype.card_fin n)
        have hProdLe : |σ⁻¹| * Mz * (U_c.card : ℝ) ≤ Mz * σ := by
          rw [abs_of_pos (inv_pos.mpr hσPos)]
          calc σ⁻¹ * Mz * (U_c.card : ℝ) ≤ σ⁻¹ * Mz * (n : ℝ) := by gcongr
            _ = σ⁻¹ * Mz * σ ^ 2 := by rw [← hσSq]
            _ = Mz * σ := by field_simp [hσPos.ne']
        have hOneLeσ : 1 ≤ σ := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
        linarith
      have hOuterFactor : |z i / σ| ≤ Mz * σ⁻¹ := by
        rw [abs_div, abs_of_pos hσPos, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hzLe i) (inv_nonneg.mpr hσPos.le)
      rw [hIntCov, abs_mul]
      calc |z i / σ| * |ProbabilityTheory.covariance (fun ω ↦ ε n ω i)
              (fun ω ↦ h (σ⁻¹ * ∑ j ∈ U_c, z j * ε n ω j)) (P n)|
          ≤ (Mz * σ⁻¹) * (c * (1 + 1) * (1 + |σ⁻¹| * Mz * (U_c.card : ℝ)) *
              decayPow ρ (setDist (d n) i U_c)) :=
            mul_le_mul hOuterFactor hCovBound (abs_nonneg _) (by positivity)
        _ ≤ (Mz * σ⁻¹) * (c * (1 + 1) * ((1 + Mz) * σ) * ρ ^ (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hInnerFactor
              (by positivity)) hDecayLe (decayPow_nonneg hρ.1.le _) (by positivity)) (by positivity)
        _ = 2 * c * Mz * (1 + Mz) * (σ⁻¹ * σ) * ρ ^ (m : ℝ) := by ring
        _ = 2 * c * Mz * (1 + Mz) * ρ ^ (m : ℝ) := by rw [inv_mul_cancel₀ hσPos.ne', mul_one]
    calc ∑ i : Fin n, |∫ ω, T₂ i ω ∂(P n)|
        ≤ ∑ _i : Fin n, (2 * c * Mz * (1 + Mz) * ρ ^ (m : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hTermT₂ i
      _ = 2 * c * Mz * (1 + Mz) * ((n : ℝ) * ρ ^ (m : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hBoundT₃ : ∑ i : Fin n, |∫ ω, T₃ i ω ∂(P n)| ≤
      2 * (Mz * c) ^ 3 * c * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (c₁ * (m : ℝ))) := by
    have hTermT₃ : ∀ i : Fin n, |∫ ω, T₃ i ω ∂(P n)| ≤
        (2 / σ ^ 3) * (Mz * c) ^ 3 * (neighborhoodSize (d n) m' i : ℝ) ^ 2 := fun i ↦ by
      have hξMem2 : MemLp (ξ i) 2 (P n) := (hB.memLp_two n i).const_mul (z i)
      have hSqrt1 : Real.sqrt (∫ ω, ξ i ω ^ 2 ∂(P n)) ≤ Mz * c := by
        have hInt1 : ∫ ω, ξ i ω ^ 2 ∂(P n) ≤ (Mz * c) ^ 2 := by
          rw [show (fun ω ↦ ξ i ω ^ 2) = fun ω ↦ z i ^ 2 * ε n ω i ^ 2 from
            funext fun ω ↦ by dsimp only [ξ]; ring, integral_const_mul]
          exact (mul_le_mul (sq_le_sq' (abs_le.mp (hzLe i)).1 (abs_le.mp (hzLe i)).2)
            (hB.integral_sq_le hc.le n i) (integral_nonneg fun ω ↦ sq_nonneg (ε n ω i))
            (sq_nonneg _)).trans_eq (by ring)
        exact (Real.sqrt_le_sqrt hInt1).trans_eq (Real.sqrt_sq (mul_nonneg hMzNonneg hc.le))
      have hSqrt2 : Real.sqrt (∫ ω, (S_loc i ω ^ 2) ^ 2 ∂(P n)) ≤
          (neighborhoodSize (d n) m' i : ℝ) ^ 2 * (Mz * c) ^ 2 := by
        let Ui : Finset (Fin n) := neighborhoodBall (d n) m' i
        have hXi4Eq : ∀ j : Fin n, (fun ω ↦ |ξ j ω| ^ 4) = fun ω ↦ z j ^ 4 * ε n ω j ^ 4 :=
          fun j ↦ funext fun ω ↦ by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]; dsimp only [ξ]; ring
        have hUiInt : ∀ j ∈ Ui, Integrable (fun ω ↦ |ξ j ω| ^ 4) (P n) := fun j _ ↦ by
          rw [hXi4Eq j]; exact (hB.integrable_pow_four n j).const_mul _
        have hPoint4 : ∀ ω, (S_loc i ω ^ 2) ^ 2 ≤
            (Ui.card : ℝ) ^ 3 * ∑ j ∈ Ui, |ξ j ω| ^ 4 := fun ω ↦ by
          calc (S_loc i ω ^ 2) ^ 2 = |∑ j ∈ Ui, ξ j ω| ^ 4 := by
                rw [← sq_abs (S_loc i ω)]; dsimp only [S_loc, Ui]; ring
            _ ≤ (∑ j ∈ Ui, |ξ j ω|) ^ 4 :=
                pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 4
            _ ≤ (Ui.card : ℝ) ^ 3 * ∑ j ∈ Ui, |ξ j ω| ^ 4 :=
                sum_pow_four_le_card_cube_mul_sum Ui fun j ↦ |ξ j ω|
        have hInt4 : ∫ ω, (S_loc i ω ^ 2) ^ 2 ∂(P n) ≤
            ((neighborhoodSize (d n) m' i : ℝ) ^ 2 * (Mz * c) ^ 2) ^ 2 := by
          have hSloc4Int : Integrable (fun ω ↦ (S_loc i ω ^ 2) ^ 2) (P n) := by
            simpa [Real.norm_eq_abs, sq_abs] using
              (hSlocSqMem2 i).integrable_norm_pow (by norm_num)
          calc ∫ ω, (S_loc i ω ^ 2) ^ 2 ∂(P n)
              ≤ ∫ ω, ((Ui.card : ℝ) ^ 3 * ∑ j ∈ Ui, |ξ j ω| ^ 4) ∂(P n) :=
                integral_mono hSloc4Int ((integrable_finsetSum Ui hUiInt).const_mul _) hPoint4
            _ = (Ui.card : ℝ) ^ 3 * ∑ j ∈ Ui, ∫ ω, |ξ j ω| ^ 4 ∂(P n) := by
                rw [integral_const_mul, integral_finsetSum Ui hUiInt]
            _ ≤ (Ui.card : ℝ) ^ 3 * ∑ _j ∈ Ui, (Mz ^ 4 * c ^ 4) := by
                gcongr with j _
                rw [hXi4Eq j, integral_const_mul]
                have hz4 : z j ^ 4 ≤ Mz ^ 4 := by
                  have h2 := sq_le_sq' (abs_le.mp (hzLe j)).1 (abs_le.mp (hzLe j)).2
                  calc z j ^ 4 = (z j ^ 2) ^ 2 := by ring
                    _ ≤ (Mz ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
                    _ = Mz ^ 4 := by ring
                exact mul_le_mul hz4 (hB.integral_pow_four_le n j)
                  (integral_nonneg fun ω ↦ by positivity) (by positivity)
            _ = ((neighborhoodSize (d n) m' i : ℝ) ^ 2 * (Mz * c) ^ 2) ^ 2 := by
                simp only [Ui, neighborhoodSize_def, Finset.sum_const, nsmul_eq_mul]; ring
        exact (Real.sqrt_le_sqrt hInt4).trans_eq (Real.sqrt_sq (by positivity))
      have hPointT₃ : ∀ ω, |T₃ i ω| ≤ (2 / σ ^ 3) * |ξ i ω * S_loc i ω ^ 2| := fun ω ↦ by
        rw [abs_mul, abs_div, abs_of_pos (pow_pos hσPos 3)]
        calc (|ξ i ω * S_loc i ω ^ 2| / σ ^ 3) * |R i ω|
            ≤ (|ξ i ω * S_loc i ω ^ 2| / σ ^ 3) * 2 :=
              mul_le_mul_of_nonneg_left (hRBound i ω) (by positivity)
          _ = (2 / σ ^ 3) * |ξ i ω * S_loc i ω ^ 2| := by ring
      calc |∫ ω, T₃ i ω ∂(P n)|
          ≤ (2 / σ ^ 3) * ∫ ω, |ξ i ω * S_loc i ω ^ 2| ∂(P n) :=
            abs_integral_le_integral_abs.trans ((integral_mono (hT₃Int i).abs
              ((hξMem2.integrable_mul (hSlocSqMem2 i)).abs.const_mul _) hPointT₃).trans_eq
              (integral_const_mul _ _))
        _ ≤ (2 / σ ^ 3) * ((Mz * c) * ((neighborhoodSize (d n) m' i : ℝ) ^ 2 * (Mz * c) ^ 2)) := by
            gcongr; exact (integral_abs_mul_le_sqrt_mul_sqrt hξMem2 (hSlocSqMem2 i)).trans
              (mul_le_mul hSqrt1 hSqrt2 (Real.sqrt_nonneg _) (by positivity))
        _ = (2 / σ ^ 3) * (Mz * c) ^ 3 * (neighborhoodSize (d n) m' i : ℝ) ^ 2 := by ring
    have hRpowHalf : (n : ℝ) ^ (-(1 / 2 : ℝ)) = σ⁻¹ := by
      rw [Real.rpow_neg hnPos.le, ← Real.sqrt_eq_rpow]
    calc ∑ i : Fin n, |∫ ω, T₃ i ω ∂(P n)|
        ≤ ∑ i : Fin n, (2 / σ ^ 3) * (Mz * c) ^ 3 * (neighborhoodSize (d n) m' i : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hTermT₃ i
      _ = 2 * (Mz * c) ^ 3 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ)⁻¹ *
            ∑ i : Fin n, (neighborhoodSize (d n) m' i : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum, hσCube, hRpowHalf]; field_simp [hnPos.ne', hσPos.ne']
      _ ≤ 2 * (Mz * c) ^ 3 * c * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (c₁ * (m : ℝ))) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hN n hn m).2
            (Real.rpow_nonneg hnPos.le (-(1 / 2 : ℝ)))) (by positivity)).trans_eq (by ring)
  rw [hIntSplit]
  have h12 : |(∫ ω, T₁ ω ∂(P n)) + (∑ i : Fin n, ∫ ω, T₂ i ω ∂(P n))| ≤
      |∫ ω, T₁ ω ∂(P n)| + ∑ i : Fin n, |∫ ω, T₂ i ω ∂(P n)| := by
    calc |(∫ ω, T₁ ω ∂(P n)) + (∑ i : Fin n, ∫ ω, T₂ i ω ∂(P n))|
        ≤ |∫ ω, T₁ ω ∂(P n)| + |∑ i : Fin n, ∫ ω, T₂ i ω ∂(P n)| := abs_add_le _ _
      _ ≤ |∫ ω, T₁ ω ∂(P n)| + ∑ i : Fin n, |∫ ω, T₂ i ω ∂(P n)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
  calc |(∫ ω, T₁ ω ∂(P n)) + (∑ i : Fin n, ∫ ω, T₂ i ω ∂(P n)) -
          (∑ i : Fin n, ∫ ω, T₃ i ω ∂(P n))|
      ≤ |∫ ω, T₁ ω ∂(P n)| + (∑ i : Fin n, |∫ ω, T₂ i ω ∂(P n)|) +
          (∑ i : Fin n, |∫ ω, T₃ i ω ∂(P n)|) :=
        (abs_sub _ _).trans (add_le_add h12 (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ _ := by gcongr

private lemma measurable_linearModelY {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (X : ∀ k, Matrix (Fin k) (Fin p) ℝ) {ε Y : ∀ k, Ω k → Fin k → ℝ} (β : Fin p → ℝ)
    (hEps : ∀ k (i : Fin k), Measurable (fun ω ↦ ε k ω i))
    (hY : ∀ k ω, Y k ω = X k *ᵥ β + ε k ω) (k : ℕ) (i : Fin k) :
    Measurable (fun ω ↦ Y k ω i) := by
  have hEq : (fun ω ↦ Y k ω i) = fun ω ↦ (X k *ᵥ β) i + ε k ω i := by ext ω; simp [hY k ω]
  rw [hEq]; exact measurable_const.add (hEps k i)

/-- Univariate Stein projection CLT: for any sequence of unit vectors `α n` (`‖α n‖ = 1`),
`⟪popOlsPivot P X ε Y β ω, α n⟫` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_inner_popOlsPivot
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {Y : ∀ n, Ω n → Fin n → ℝ}
    {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω)
    (α : ℕ → EuclideanSpace ℝ (Fin p)) (hα : ∀ n, ‖α n‖ = 1) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ ⟪popOlsPivot (n := n) P X ε Y β ω, α n⟫)
      Filter.atTop (id : ℝ → ℝ) P (ProbabilityTheory.gaussianReal 0 1) := by
  by_cases hp : p = 0
  · subst hp
    have h0 : α 0 = 0 := Subsingleton.elim _ _
    have h1 := hα 0
    rw [h0, norm_zero] at h1
    exact absurd h1 zero_ne_one
  let W : ∀ n, Ω n → ℝ := fun n ω ↦ ⟪popOlsPivot (n := n) P X ε Y β ω, α n⟫
  have hWMeas : ∀ n, Measurable (W n) := fun n ↦ continuous_inner.measurable.comp
    ((measurable_popOlsPivot P X ε n (measurable_linearModelY X β hB.measurable hY n) β).prodMk
      measurable_const)
  have hWInt : ∀ n, Integrable (W n) (P n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have hNe0 : Nonempty (Ω 0) := by
        by_contra hEmpty
        rw [not_nonempty_iff] at hEmpty
        have h1 : (P 0) Set.univ = 1 := measure_univ
        rw [Set.univ_eq_empty_iff.mpr hEmpty, measure_empty] at h1
        exact zero_ne_one h1
      obtain ⟨ω₀⟩ := hNe0
      have hConst : W 0 = fun _ ↦ ⟪popOlsPivot P X ε Y β ω₀, α 0⟫ := by
        ext ω; have hY0 : Y 0 ω = Y 0 ω₀ := Subsingleton.elim _ _
        simp [W, popOlsPivot_def, hY0]
      rw [hConst]; exact integrable_const _
    · obtain ⟨z, _, _, hInner⟩ :=
        inner_popOlsPivot_representation (Nat.pos_of_ne_zero hn) hc hB hY (α n) (hα n)
      rw [show W n = fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, z i * ε n ω i from funext hInner]
      exact (integrable_finsetSum _ fun i _ ↦ (hB.integrable n i).const_mul (z i)).const_mul _
  refine tendstoInDistribution_gaussianReal_of_stein hWMeas hWInt fun h hh hB₀ hB₁ hB₂ ↦ ?_
  rw [tendsto_zero_iff_abs_tendsto_zero]
  set Mz : ℝ := c * Real.sqrt (c * (p : ℝ))
  have hL1 := tendsto_nat_mul_rpow_truncRadius hc₁ hρ hRate
  have hL2 := tendsto_nat_inv_mul_exp_two_mul_truncRadius hc₁ hRate
  have hL3 := tendsto_nat_rpow_neg_half_mul_exp_truncRadius hc₁ hRate
  have hL4 := tendsto_rpow_truncRadius_mul_exp_truncRadius hc₁ hρ hRate
  have hIn : Tendsto (fun n : ℕ ↦
      4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (truncRadius ρ c₁ n : ℝ))) +
        c ^ 2 * (ρ ^ (truncRadius ρ c₁ n : ℝ) *
          Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ)))) atTop (𝓝 0) := by
    simpa using (hL2.const_mul (4 * c ^ 3)).add (hL4.const_mul (c ^ 2))
  have hSq : Tendsto (fun n : ℕ ↦ Mz ^ 2 * Real.sqrt
      (4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (truncRadius ρ c₁ n : ℝ))) +
        c ^ 2 * (ρ ^ (truncRadius ρ c₁ n : ℝ) *
          Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ))))) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hIn).const_mul (Mz ^ 2)
  have hU : Tendsto (fun n : ℕ ↦
      Mz ^ 2 * Real.sqrt
        (4 * c ^ 3 * ((n : ℝ)⁻¹ * Real.exp (2 * c₁ * (truncRadius ρ c₁ n : ℝ))) +
          c ^ 2 * (ρ ^ (truncRadius ρ c₁ n : ℝ) *
            Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ)))) +
      Mz ^ 2 * c * ((n : ℝ) * ρ ^ (truncRadius ρ c₁ n : ℝ)) +
      2 * c * Mz * (1 + Mz) * ((n : ℝ) * ρ ^ (truncRadius ρ c₁ n : ℝ)) +
      2 * (Mz * c) ^ 3 * c *
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ)))) atTop (𝓝 0) := by
    simpa using ((hSq.add (hL1.const_mul (Mz ^ 2 * c))).add
      (hL1.const_mul (2 * c * Mz * (1 + Mz)))).add (hL3.const_mul (2 * (Mz * c) ^ 3 * c))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hU
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact stein_expectation_abs_le hn hc hc₁ hρ hRate (hd n) hB hD hN hY (α n) (hα n)
    hh hB₀ hB₁ hB₂

/-- **Population CLT for OLS under network dependency**:
$(X_n^{\mathsf{T}} \Sigma_n X_n)^{-1/2} (X_n^{\mathsf{T}} X_n) (\hat{\beta}_n - \beta)$
converges in distribution to the standard $p$-variate normal distribution $\mathcal{N}(0, I_p)$. -/
theorem tendstoInDistribution_popOlsPivot
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {Y : ∀ n, Ω n → Fin n → ℝ}
    {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ popOlsPivot (n := n) P X ε Y β ω)
      Filter.atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      P
      (ProbabilityTheory.multivariateGaussian 0 1) :=
  tendstoInDistribution_multivariateGaussian_of_unit_inner
    (fun n ↦ measurable_popOlsPivot P X ε n (measurable_linearModelY X β hB.measurable hY n) β)
    (fun α hα ↦ tendstoInDistribution_inner_popOlsPivot hc hc₁ hρ hRate hd hB hD hN hY
      (fun _ ↦ α) (fun _ ↦ hα))

/-- Specialization of the population OLS CLT to shortest-path extended distance `graphEdist (G n)`
on a sequence of simple graphs `G : ∀ n, SimpleGraph (Fin n)`. -/
theorem tendstoInDistribution_popOlsPivot_graph
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, SimpleGraph (Fin n)} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {Y : ∀ n, Ω n → Fin n → ℝ}
    {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P (fun n ↦ graphEdist (G n)) ε ρ c)
    (hN : IsSubExpNeighborGrowth (fun n ↦ graphEdist (G n)) c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ popOlsPivot (n := n) P X ε Y β ω)
      Filter.atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      P
      (ProbabilityTheory.multivariateGaussian 0 1) :=
  tendstoInDistribution_popOlsPivot hc hc₁ hρ hRate
    (fun n ↦ isNetworkDistance_graphEdist (G n)) hB hD hN hY

end PopulationCLT

end Papers.arxiv_2404_01977
