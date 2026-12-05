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
public import Papers.arxiv_2404_01977.ContrastVariance
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.Concentration.HansonWright.Decoupling
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Section 3 Three-Column Design--Covariance Alignment Analysis

Formalization of the Section 3 three-column design--covariance alignment illustration
($x_{\cdot 1} = \mathbf{1}$, $x_{\cdot 2} \sim \mathcal{N}(0, \Sigma)$, and
$x_{\cdot 3} \sim \mathcal{N}(0, I_n)$) and its Gaussian quadratic-form and Hanson--Wright
concentration bounds from Jing Lei, Kehui Chen, and Haeun Moon, "Least Squares Inference for
Data with Network Dependency" (`arXiv:2404.01977v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_01977.section3_aligned_var_eq`,
  `Papers.arxiv_2404_01977.section3_expected_gram_eq_one`: reduction of `popContrastVar` under
  $n^{-1} X_n^{\mathsf{T}} X_n = I_p$ and $\mathbb{E}[n^{-1} X^{\mathsf{T}} X] = I_3$.
- `Papers.arxiv_2404_01977.section3_col1_quadForm_eq_sum`,
  `Papers.arxiv_2404_01977.section3_col1_scaled_var_eq_avg_sum`,
  `Papers.arxiv_2404_01977.section3_col1_scaled_var_eq_one_add_offDiag`: Column 1 exact
  intercept-variance decomposition.
- `Papers.arxiv_2404_01977.section3_col2_hasTwoSidedSubGammaMGF`,
  `Papers.arxiv_2404_01977.section3_col2_integral_eq_trace_sq`,
  `Papers.arxiv_2404_01977.section3_col2_measureReal_abs_sub_trace_sq_ge_le`,
  `Papers.arxiv_2404_01977.section3_col2_scaled_measureReal_abs_sub_ge_le`: Column 2
  expectation $\mathrm{tr}(\Sigma^2)$ and sub-gamma concentration.
- `Papers.arxiv_2404_01977.section3_col3_integral_eq_trace`,
  `Papers.arxiv_2404_01977.section3_col3_measureReal_abs_sub_trace_ge_le`,
  `Papers.arxiv_2404_01977.section3_col3_scaled_measureReal_abs_sub_one_ge_le`,
  `Papers.arxiv_2404_01977.section3_col3_scaled_measureReal_abs_sub_one_ge_le_of_opNorm`:
  Column 3 expectation $\mathrm{tr}(\Sigma)$ and Hanson--Wright concentration around $1$.

## Source correspondence

From `OLSnetwork.tex` (`arXiv:2404.01977v1`), Section 3
(lines 367--399):

- `section3_aligned_var_eq`, `section3_expected_gram_eq_one`, `section3_col1_quadForm_eq_sum`,
  `section3_col1_scaled_var_eq_avg_sum`, `section3_col1_scaled_var_eq_one_add_offDiag`,
  `section3_col2_hasTwoSidedSubGammaMGF`, `section3_col2_integral_eq_trace_sq`,
  `section3_col2_measureReal_abs_sub_trace_sq_ge_le`,
  `section3_col2_scaled_measureReal_abs_sub_ge_le`, `section3_col3_integral_eq_trace`,
  `section3_col3_measureReal_abs_sub_trace_ge_le`,
  `section3_col3_scaled_measureReal_abs_sub_one_ge_le`,
  `section3_col3_scaled_measureReal_abs_sub_one_ge_le_of_opNorm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2404_01977

section Section3Alignment

/-- When $n^{-1} X_n^{\mathsf{T}} X_n = I_p$ and $a = e_k$, the population contrast variance
`popContrastVar` reduces to $n^{-1} x_{\cdot k}^{\mathsf{T}} \Sigma_n x_{\cdot k}$. -/
theorem section3_aligned_var_eq {p n : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (ε : ∀ k, Ω k → Fin k → ℝ) (hn : 0 < n)
    (hGram : (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X n) = 1) (k : Fin p) :
    popContrastVar P X ε n (Pi.single k (1 : ℝ)) =
      (n : ℝ)⁻¹ * ((fun i : Fin n ↦ X n i k) ⬝ᵥ
        (covMatrix P ε n *ᵥ (fun i : Fin n ↦ X n i k))) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hGramEq : ProbabilityTheory.gramMatrix (X n) = (n : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    calc ProbabilityTheory.gramMatrix (X n)
        = (n : ℝ) • ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X n)) :=
          (smul_inv_smul₀ hnPos.ne' _).symm
      _ = (n : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by rw [hGram]
  have hInv : (ProbabilityTheory.gramMatrix (X n))⁻¹ =
      (n : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have hProd : ((n : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) *
        ProbabilityTheory.gramMatrix (X n) = 1 := by
      rw [hGramEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hnPos.ne',
        one_smul, Matrix.one_mul]
    have hUnit : IsUnit (ProbabilityTheory.gramMatrix (X n)).det := by
      rw [hGramEq, Matrix.smul_one_eq_diagonal, Matrix.det_diagonal, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero p hnPos.ne')
    calc (ProbabilityTheory.gramMatrix (X n))⁻¹
        = 1 * (ProbabilityTheory.gramMatrix (X n))⁻¹ := (Matrix.one_mul _).symm
      _ = (((n : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) *
            ProbabilityTheory.gramMatrix (X n)) *
          (ProbabilityTheory.gramMatrix (X n))⁻¹ := by rw [hProd]
      _ = (n : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) :=
          Matrix.mul_nonsing_inv_cancel_right _ _ hUnit
  have hCol : X n *ᵥ Pi.single k (1 : ℝ) = fun i : Fin n ↦ X n i k := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [popContrastVar_eq_quadForm, contrastWeightVec_def, hInv, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, hCol, smul_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hCoeff : (Real.sqrt n * (n : ℝ)⁻¹) * (Real.sqrt n * (n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
    calc (Real.sqrt n * (n : ℝ)⁻¹) * (Real.sqrt n * (n : ℝ)⁻¹)
        = (Real.sqrt n * Real.sqrt n) * (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by ring
      _ = (n : ℝ) * (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by rw [Real.mul_self_sqrt hnPos.le]
      _ = (n : ℝ)⁻¹ := by field_simp [hnPos.ne']
  calc (Real.sqrt n * (n : ℝ)⁻¹) * ((Real.sqrt n * (n : ℝ)⁻¹) *
        ((fun i ↦ X n i k) ⬝ᵥ (covMatrix P ε n *ᵥ (fun i ↦ X n i k))))
      = ((Real.sqrt n * (n : ℝ)⁻¹) * (Real.sqrt n * (n : ℝ)⁻¹)) *
          ((fun i ↦ X n i k) ⬝ᵥ (covMatrix P ε n *ᵥ (fun i ↦ X n i k))) := by ring
    _ = (n : ℝ)⁻¹ * ((fun i ↦ X n i k) ⬝ᵥ (covMatrix P ε n *ᵥ (fun i ↦ X n i k))) := by
        rw [hCoeff]

/-- For the three-column random design ($x_{\cdot 1} = \mathbf{1}$,
$x_{\cdot 2} \sim \mathcal{N}(0, \Sigma)$ with $\mathrm{diag}(\Sigma) = \mathbf{1}$, and
$x_{\cdot 3} \sim \mathcal{N}(0, I_n)$ independent), the expected normalized Gram matrix equals
$\mathbb{E}[n^{-1} X^{\mathsf{T}} X] = I_3$ entrywise. -/
theorem section3_expected_gram_eq_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hSigma : Sigma.PosSemidef) (hDiag : ∀ i : Fin n, Sigma i i = 1)
    {x₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₂ : ProbabilityTheory.HasLaw x₂ (ProbabilityTheory.multivariateGaussian 0 Sigma) P)
    {x₃ : Fin n → Ω → ℝ}
    (hx₃ : ∀ i : Fin n, ProbabilityTheory.HasLaw (x₃ i) (ProbabilityTheory.gaussianReal 0 1) P)
    (hx₂₃ : ProbabilityTheory.IndepFun x₂ (fun ω i ↦ x₃ i ω) P) (r s : Fin 3) :
    let X : Ω → Matrix (Fin n) (Fin 3) ℝ := fun ω ↦ Matrix.of fun i k ↦
      if k = 0 then 1 else if k = 1 then x₂ ω i else x₃ i ω
    ∫ ω, ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X ω)) r s ∂P =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) r s := by
  intro X
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hCol0 : ∀ ω i, X ω i (0 : Fin 3) = 1 := fun _ _ ↦ rfl
  have hCol1 : ∀ ω i, X ω i (1 : Fin 3) = x₂ ω i := fun _ _ ↦ rfl
  have hCol2 : ∀ ω i, X ω i (2 : Fin 3) = x₃ i ω := fun _ _ ↦ rfl
  have hx₂_law : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (fun ω ↦ x₂ ω i) (ProbabilityTheory.gaussianReal 0 1) P := by
    intro i
    have hEvalMeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) := by fun_prop
    have hMapEq : Measure.map (fun ω ↦ x₂ ω i) P = ProbabilityTheory.gaussianReal 0 1 := by
      have h1 : (fun ω ↦ x₂ ω i) = (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ∘ x₂ := rfl
      rw [h1, ← AEMeasurable.map_map_of_aemeasurable hEvalMeas.aemeasurable hx₂.aemeasurable,
        hx₂.map_eq,
        (ProbabilityTheory.measurePreserving_eval_multivariateGaussian hSigma).map_eq]
      simp [hDiag i]
    exact ⟨hEvalMeas.comp_aemeasurable hx₂.aemeasurable, hMapEq⟩
  have hx₂_mem : ∀ i : Fin n, MemLp (fun ω ↦ x₂ ω i) 2 P := fun i ↦
    ((hx₂_law i).map_eq.symm ▸ ProbabilityTheory.memLp_id_gaussianReal 2).comp_of_map
      (hx₂_law i).aemeasurable
  have hx₃_mem : ∀ i : Fin n, MemLp (x₃ i) 2 P := fun i ↦
    ((hx₃ i).map_eq.symm ▸ ProbabilityTheory.memLp_id_gaussianReal 2).comp_of_map
      (hx₃ i).aemeasurable
  have hx₂_int : ∀ i : Fin n, Integrable (fun ω ↦ x₂ ω i) P :=
    fun i ↦ (hx₂_mem i).integrable one_le_two
  have hx₃_int : ∀ i : Fin n, Integrable (x₃ i) P :=
    fun i ↦ (hx₃_mem i).integrable one_le_two
  have hx₂_mean : ∀ i : Fin n, ∫ ω, x₂ ω i ∂P = 0 := fun i ↦ by
    rw [(hx₂_law i).integral_eq]; simp
  have hx₃_mean : ∀ i : Fin n, ∫ ω, x₃ i ω ∂P = 0 := fun i ↦ by
    rw [(hx₃ i).integral_eq]; simp
  have hx₂_sq : ∀ i : Fin n, ∫ ω, (x₂ ω i) ^ 2 ∂P = 1 := fun i ↦ by
    have hVar : Var[fun ω ↦ x₂ ω i; P] = 1 := by
      rw [← ProbabilityTheory.variance_id_map (hx₂_law i).aemeasurable, (hx₂_law i).map_eq]
      simp
    rw [ProbabilityTheory.variance_eq_sub (hx₂_mem i), hx₂_mean i] at hVar
    simpa using hVar
  have hx₃_sq : ∀ i : Fin n, ∫ ω, (x₃ i ω) ^ 2 ∂P = 1 := fun i ↦ by
    have hVar : Var[x₃ i; P] = 1 := by
      rw [← ProbabilityTheory.variance_id_map (hx₃ i).aemeasurable, (hx₃ i).map_eq]
      simp
    rw [ProbabilityTheory.variance_eq_sub (hx₃_mem i), hx₃_mean i] at hVar
    simpa using hVar
  have hx₂₃_indep : ∀ i : Fin n, ProbabilityTheory.IndepFun (fun ω ↦ x₂ ω i) (x₃ i) P :=
    fun i ↦ hx₂₃.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable
      (measurable_pi_apply i)
  have hx₂₃_int : ∀ i : Fin n, Integrable (fun ω ↦ x₂ ω i * x₃ i ω) P :=
    fun i ↦ (hx₂_mem i).integrable_mul (hx₃_mem i)
  have hx₂₃_mean : ∀ i : Fin n, ∫ ω, x₂ ω i * x₃ i ω ∂P = 0 := fun i ↦ by
    have hMul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral (hx₂₃_indep i)
      (hx₂_int i).aestronglyMeasurable (hx₃_int i).aestronglyMeasurable
    simp only [Pi.mul_apply] at hMul
    rw [hMul, hx₂_mean i, zero_mul]
  have hColFun : ∀ ω (a b : Fin 3), ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X ω)) a b =
      (n : ℝ)⁻¹ * ∑ i : Fin n, X ω i a * X ω i b := fun ω a b ↦ by
    simp [Matrix.smul_apply, smul_eq_mul, ProbabilityTheory.gramMatrix_apply]
  simp_rw [hColFun]
  fin_cases r <;> fin_cases s <;> dsimp
  · have hEq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X ω i 0 * X ω i 0) =
        fun _ ↦ (n : ℝ)⁻¹ * (n : ℝ) := funext fun ω ↦ by
      simp [hCol0 ω]
    rw [hEq, integral_const]
    simp [hnPos.ne']
  · have hEq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X ω i 0 * X ω i 1) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x₂ ω i := funext fun ω ↦ by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [hCol0 ω i, hCol1 ω i, one_mul]
    rw [hEq, integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hx₂_int i]
    simp [hx₂_mean]
  · have hEq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X ω i 0 * X ω i 2) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x₃ i ω := funext fun ω ↦ by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [hCol0 ω i, hCol2 ω i, one_mul]
    rw [hEq, integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hx₃_int i]
    simp [hx₃_mean]
  · have hEq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X ω i 1 * X ω i 0) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x₂ ω i := funext fun ω ↦ by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [hCol1 ω i, hCol0 ω i, mul_one]
    rw [hEq, integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hx₂_int i]
    simp [hx₂_mean]
  · have hEq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X ω i 1 * X ω i 1) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (x₂ ω i) ^ 2 := funext fun ω ↦ by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [hCol1 ω i, sq]
    rw [hEq, integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ (hx₂_mem i).integrable_sq]
    simp [hx₂_sq, hnPos.ne']
  · have hEq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X ω i 1 * X ω i 2) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x₂ ω i * x₃ i ω := funext fun ω ↦ by
      simp only [hCol1, hCol2]
    rw [hEq, integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hx₂₃_int i]
    simp [hx₂₃_mean]
  · have hEq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X ω i 2 * X ω i 0) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x₃ i ω := funext fun ω ↦ by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [hCol2 ω i, hCol0 ω i, mul_one]
    rw [hEq, integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hx₃_int i]
    simp [hx₃_mean]
  · have hEq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X ω i 2 * X ω i 1) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x₂ ω i * x₃ i ω := funext fun ω ↦ by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [hCol2 ω i, hCol1 ω i, mul_comm]
    rw [hEq, integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hx₂₃_int i]
    simp [hx₂₃_mean]
  · have hEq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X ω i 2 * X ω i 2) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (x₃ i ω) ^ 2 := funext fun ω ↦ by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [hCol2 ω i, sq]
    rw [hEq, integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ (hx₃_mem i).integrable_sq]
    simp [hx₃_sq, hnPos.ne']

/-- For the constant intercept column $x_{\cdot 1} = \mathbf{1}$, the quadratic form
$x_{\cdot 1}^{\mathsf{T}} \Sigma x_{\cdot 1}$ equals the entrywise sum of $\Sigma$. -/
theorem section3_col1_quadForm_eq_sum {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (Sigma *ᵥ (fun _ : Fin n ↦ (1 : ℝ))) =
      ∑ i : Fin n, ∑ j : Fin n, Sigma i j := by
  simp [dotProduct, Matrix.mulVec]

/-- Scaled asymptotic variance for Column 1 ($x_{\cdot 1} = \mathbf{1}$):
$n^{-1} x_{\cdot 1}^{\mathsf{T}} \Sigma x_{\cdot 1} = n^{-1} \sum_{i,j} \Sigma_{ij}$. -/
theorem section3_col1_scaled_var_eq_avg_sum {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    (n : ℝ)⁻¹ * ((fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (Sigma *ᵥ (fun _ : Fin n ↦ (1 : ℝ)))) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, Sigma i j := by
  rw [section3_col1_quadForm_eq_sum]

/-- When $\Sigma_{ii} = 1$ and $n > 0$, Column 1's variance decomposes as
$1 + n^{-1} \sum_{i \ne j} \Sigma_{ij}$. -/
theorem section3_col1_scaled_var_eq_one_add_offDiag {n : ℕ} (hn : 0 < n)
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hDiag : ∀ i : Fin n, Sigma i i = 1) :
    (n : ℝ)⁻¹ * ((fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (Sigma *ᵥ (fun _ : Fin n ↦ (1 : ℝ)))) =
      1 + (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else Sigma i j) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [section3_col1_scaled_var_eq_avg_sum]
  have hSplit : ∑ i : Fin n, ∑ j : Fin n, Sigma i j =
      (n : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else Sigma i j) := by
    have hRow : ∀ i : Fin n, ∑ j : Fin n, Sigma i j =
        1 + ∑ j : Fin n, (if i = j then (0 : ℝ) else Sigma i j) := fun i ↦ by
      have hSub : ∑ j : Fin n, (if i = j then Sigma i j else 0) = 1 := by
        simp [hDiag i]
      have hAdd : ∑ j : Fin n, Sigma i j =
          (∑ j : Fin n, if i = j then Sigma i j else 0) +
            ∑ j : Fin n, (if i = j then 0 else Sigma i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hAdd, hSub]
    simp_rw [hRow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hSplit, mul_add, inv_mul_cancel₀ hnPos.ne']

/-- For a Gaussian design column $x_{\cdot 2} \sim \mathcal{N}(0, \Sigma)$, two-sided sub-gamma
MGF bound for $x_{\cdot 2}^{\mathsf{T}} \Sigma x_{\cdot 2} - \mathrm{tr}(\Sigma^2)$. -/
theorem section3_col2_hasTwoSidedSubGammaMGF {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    {x₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₂ : ProbabilityTheory.HasLaw x₂ (ProbabilityTheory.multivariateGaussian 0 Sigma) P) :
    ProbabilityTheory.HasTwoSidedSubGammaMGF
      (fun ω ↦ x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) - (Sigma * Sigma).trace)
      (2 * Real.toNNReal (Sigma * Sigma * Sigma * Sigma).trace)
      (2 * ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖₊) P := by
  have hQuad : ∀ ω, ⟪x₂ ω, Sigma.toEuclideanLin (x₂ ω)⟫ = x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) := fun ω ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct_comm]
  have hUp : ProbabilityTheory.HasSubGammaMGF
      (fun ω ↦ x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) - (Sigma * Sigma).trace)
      (2 * Real.toNNReal (Sigma * Sigma * Sigma * Sigma).trace)
      (2 * ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖₊) P :=
    (hx₂.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian hSigma hSigma).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [hQuad ω])
  have hLo : ProbabilityTheory.HasSubGammaMGF
      (-fun ω ↦ x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) - (Sigma * Sigma).trace)
      (2 * Real.toNNReal (Sigma * Sigma * Sigma * Sigma).trace)
      (2 * ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖₊) P :=
    ((hx₂.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_multivariateGaussian hSigma hSigma).mono
      le_rfl (by positivity : (0 : ℝ≥0) ≤ _)).congr (Filter.Eventually.of_forall fun ω ↦ by
        simp [hQuad ω, Pi.neg_apply, neg_sub])
  rw [ProbabilityTheory.hasTwoSidedSubGammaMGF_iff]
  exact ⟨hUp, hLo⟩

/-- Expectation identity $\mathbb{E}[x_{\cdot 2}^{\mathsf{T}} \Sigma x_{\cdot 2}] =
\mathrm{tr}(\Sigma^2)$ for $x_{\cdot 2} \sim \mathcal{N}(0, \Sigma)$. -/
theorem section3_col2_integral_eq_trace_sq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) {x₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₂ : ProbabilityTheory.HasLaw x₂ (ProbabilityTheory.multivariateGaussian 0 Sigma) P) :
    ∫ ω, x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) ∂P = (Sigma * Sigma).trace := by
  have hSG := section3_col2_hasTwoSidedSubGammaMGF hSigma hx₂
  have hZero := hSG.integral_eq_zero
  have hInt : Integrable (fun ω ↦ x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) - (Sigma * Sigma).trace) P :=
    hSG.integrable
  have hInt1 : Integrable (fun ω ↦ x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω)) P := by
    have hSum := hInt.add (integrable_const (Sigma * Sigma).trace)
    have hEq : (fun ω ↦ (x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) - (Sigma * Sigma).trace) +
        (Sigma * Sigma).trace) = fun ω ↦ x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) := funext fun ω ↦ by ring
    exact hEq ▸ hSum
  rw [integral_sub hInt1 (integrable_const _), integral_const] at hZero
  simp only [probReal_univ, one_smul] at hZero
  linarith

/-- Two-sided sub-gamma concentration of $x_{\cdot 2}^{\mathsf{T}} \Sigma x_{\cdot 2}$ around
$\mathrm{tr}(\Sigma^2)$ for any $t \ge 0$. -/
theorem section3_col2_measureReal_abs_sub_trace_sq_ge_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    {x₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₂ : ProbabilityTheory.HasLaw x₂ (ProbabilityTheory.multivariateGaussian 0 Sigma) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) - (Sigma * Sigma).trace|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (2 * (Sigma * Sigma * Sigma * Sigma).trace +
        2 * ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖ * t))) := by
  have hSG := section3_col2_hasTwoSidedSubGammaMGF hSigma hx₂
  have hTail := hSG.measureReal_abs_ge_le ht
  have hTrNn : 0 ≤ (Sigma * Sigma * Sigma * Sigma).trace := by
    have hB : (CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma).PosSemidef := by
      simpa only [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sigma)).isHermitian.eq] using
        hSigma.conjTranspose_mul_mul_same (CFC.sqrt Sigma)
    simpa only [← hSigma.trace_sqrt_mul_mul_sqrt_mul_self Sigma] using
      hB.isHermitian.trace_mul_self_nonneg
  refine hTail.trans_eq ?_
  congr 2
  push_cast
  rw [Real.coe_toNNReal _ hTrNn]

/-- Scaled concentration for $x_{\cdot 2} \sim \mathcal{N}(0, \Sigma)$: for $n > 0$ and
$\delta \ge 0$,
$\mathbb{P}(|n^{-1} x_{\cdot 2}^{\mathsf{T}} \Sigma x_{\cdot 2} -
n^{-1} \mathrm{tr}(\Sigma^2)| \ge \delta) \le
2 \exp(-n \delta^2 / (2 (2 \|\Sigma\|^4 + 2 \|\Sigma\|^2 \delta)))$. -/
theorem section3_col2_scaled_measureReal_abs_sub_ge_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n) (hSigma : Sigma.PosSemidef)
    {x₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₂ : ProbabilityTheory.HasLaw x₂ (ProbabilityTheory.multivariateGaussian 0 Sigma) P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(n : ℝ)⁻¹ * (x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω)) -
        (n : ℝ)⁻¹ * (Sigma * Sigma).trace|} ≤
      2 * Real.exp (-(n : ℝ) * δ ^ 2 / (2 * (2 * ‖Sigma‖ ^ 4 + 2 * ‖Sigma‖ ^ 2 * δ))) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSetEq : {ω | δ ≤ |(n : ℝ)⁻¹ * (x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω)) -
        (n : ℝ)⁻¹ * (Sigma * Sigma).trace|} =
      {ω | (n : ℝ) * δ ≤ |x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) - (Sigma * Sigma).trace|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hnPos)]
    constructor <;> intro h
    · calc (n : ℝ) * δ
          ≤ (n : ℝ) * ((n : ℝ)⁻¹ * |x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) - (Sigma * Sigma).trace|) :=
            mul_le_mul_of_nonneg_left h hnPos.le
        _ = |x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) - (Sigma * Sigma).trace| := by
            rw [← mul_assoc, mul_inv_cancel₀ hnPos.ne', one_mul]
    · calc δ = (n : ℝ)⁻¹ * ((n : ℝ) * δ) := by field_simp [hnPos.ne']
        _ ≤ (n : ℝ)⁻¹ * |x₂ ω ⬝ᵥ (Sigma *ᵥ x₂ ω) - (Sigma * Sigma).trace| :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hnPos.le)
  rw [hSetEq]
  have hTail := section3_col2_measureReal_abs_sub_trace_sq_ge_le hSigma hx₂ (mul_nonneg hnPos.le hδ)
  have hSigmaH : Sigmaᴴ = Sigma := hSigma.isHermitian.eq
  have hSigma2_herm : (Sigma * Sigma).IsHermitian := by
    have hPsd : (Sigmaᴴ * Sigma).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Sigma
    rw [hSigmaH] at hPsd
    exact hPsd.isHermitian
  have hNormSigma2 : ‖Sigma * Sigma‖ = ‖Sigma‖ ^ 2 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Sigma
    rw [hSigmaH] at h1
    exact h1.trans (sq _).symm
  have hTr4 : (Sigma * Sigma * Sigma * Sigma).trace ≤ (n : ℝ) * ‖Sigma‖ ^ 4 := by
    have hAssoc : Sigma * Sigma * Sigma * Sigma = (Sigma * Sigma) * (Sigma * Sigma) := by
      simp only [Matrix.mul_assoc]
    rw [hAssoc, hSigma2_herm.trace_mul_self_eq_sum_eigenvalues_sq]
    calc ∑ i : Fin n, hSigma2_herm.eigenvalues i ^ 2
        ≤ ∑ _i : Fin n, ‖Sigma‖ ^ 4 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : |hSigma2_herm.eigenvalues i| ≤ ‖Sigma‖ ^ 2 :=
            (hSigma2_herm.abs_eigenvalues_le_l2_opNorm i).trans_eq hNormSigma2
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          simpa [sq_abs, (by ring : (‖Sigma‖ ^ 2) ^ 2 = ‖Sigma‖ ^ 4)] using h2
      _ = (n : ℝ) * ‖Sigma‖ ^ 4 := by simp
  have hScaleOp : ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖ ≤ ‖Sigma‖ ^ 2 := by
    have hSqrtNorm : ‖CFC.sqrt Sigma‖ ^ 2 = ‖Sigma‖ := by
      have hSqrtHerm : (CFC.sqrt Sigma)ᴴ = CFC.sqrt Sigma :=
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sigma)).isHermitian.eq
      calc ‖CFC.sqrt Sigma‖ ^ 2
          = ‖CFC.sqrt Sigma‖ * ‖CFC.sqrt Sigma‖ := sq _
        _ = ‖(CFC.sqrt Sigma)ᴴ * CFC.sqrt Sigma‖ :=
            (Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt Sigma)).symm
        _ = ‖CFC.sqrt Sigma * CFC.sqrt Sigma‖ := by rw [hSqrtHerm]
        _ = ‖Sigma‖ := by rw [CFC.sqrt_mul_sqrt_self Sigma hSigma.nonneg]
    calc ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖
        ≤ ‖CFC.sqrt Sigma * Sigma‖ * ‖CFC.sqrt Sigma‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖CFC.sqrt Sigma‖ * ‖Sigma‖) * ‖CFC.sqrt Sigma‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖Sigma‖ * ‖CFC.sqrt Sigma‖ ^ 2 := by ring
      _ = ‖Sigma‖ ^ 2 := by rw [hSqrtNorm, sq]
  have hTr4Nn : 0 ≤ (Sigma * Sigma * Sigma * Sigma).trace := by
    have hAssoc : Sigma * Sigma * Sigma * Sigma = (Sigma * Sigma) * (Sigma * Sigma) := by
      simp only [Matrix.mul_assoc]
    rw [hAssoc]; exact hSigma2_herm.trace_mul_self_nonneg
  by_cases hSigma0 : Sigma = 0
  · subst hSigma0
    simp only [Matrix.zero_mul, Matrix.trace_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at hTail ⊢
    exact hTail.trans (by simp)
  · have hNormPos : 0 < ‖Sigma‖ := norm_pos_iff.mpr hSigma0
    have hDenPos : 0 < 2 * ‖Sigma‖ ^ 4 + 2 * ‖Sigma‖ ^ 2 * δ := by positivity
    refine hTail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hLhsEq : -((n : ℝ) * δ) ^ 2 /
        (2 * (2 * (Sigma * Sigma * Sigma * Sigma).trace +
          2 * ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖ * ((n : ℝ) * δ))) ≤
        -((n : ℝ) * δ) ^ 2 / (2 * (n : ℝ) * (2 * ‖Sigma‖ ^ 4 + 2 * ‖Sigma‖ ^ 2 * δ)) := by
      by_cases hLhs0 : 2 * (Sigma * Sigma * Sigma * Sigma).trace +
          2 * ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖ * ((n : ℝ) * δ) = 0
      · have hδ0 : δ = 0 := by
          have h1 : 2 * ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖ * ((n : ℝ) * δ) ≤ 0 := by
            linarith
          by_contra hne
          have hδPos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hne)
          have hTrPos : 0 < (Sigma * Sigma * Sigma * Sigma).trace ∨
              0 < ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖ := by
            have hA : Sigma * Sigma ≠ 0 := by
              intro hZero
              have := hNormSigma2
              rw [hZero, norm_zero] at this
              exact hNormPos.ne' (sq_eq_zero_iff.mp this.symm)
            have hPos : 0 < ((Sigma * Sigma) * (Sigma * Sigma)).trace := by
              rw [hSigma2_herm.trace_mul_self_eq_sum_eigenvalues_sq]
              by_contra hle
              push Not at hle
              have hEq0 : ∑ i : Fin n, hSigma2_herm.eigenvalues i ^ 2 = 0 :=
                le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              have hAll0 : ∀ i, hSigma2_herm.eigenvalues i = 0 := fun i ↦
                sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
                  hEq0 i (Finset.mem_univ i))
              have hOp0 : ‖Sigma * Sigma‖ = 0 := by
                rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hSigma2_herm,
                  show hSigma2_herm.eigenvalues = 0 from funext hAll0, norm_zero]
              exact hA (norm_eq_zero.mp hOp0)
            left
            simpa only [Matrix.mul_assoc] using hPos
          rcases hTrPos with ht | ho
          · linarith [mul_nonneg (norm_nonneg (CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma))
              (mul_nonneg hnPos.le hδ)]
          · have hPosMul := mul_pos (mul_pos zero_lt_two ho) (mul_pos hnPos hδPos)
            linarith
        simp [hδ0]
      · have hLhsPos : 0 < 2 * (Sigma * Sigma * Sigma * Sigma).trace +
            2 * ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖ * ((n : ℝ) * δ) :=
          lt_of_le_of_ne (add_nonneg (mul_nonneg zero_le_two hTr4Nn) (by positivity))
            (Ne.symm hLhs0)
        rw [neg_div, neg_div, neg_le_neg_iff]
        refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
        have hBd : 2 * (Sigma * Sigma * Sigma * Sigma).trace +
            2 * ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖ * ((n : ℝ) * δ) ≤
            (n : ℝ) * (2 * ‖Sigma‖ ^ 4 + 2 * ‖Sigma‖ ^ 2 * δ) := by
          have h1 : 2 * ‖CFC.sqrt Sigma * Sigma * CFC.sqrt Sigma‖ * ((n : ℝ) * δ) ≤
              2 * ‖Sigma‖ ^ 2 * ((n : ℝ) * δ) := by gcongr
          nlinarith [hTr4, h1]
        linarith
    refine hLhsEq.trans_eq ?_
    field_simp [hnPos.ne']

/-- For an isotropic Gaussian design column $x_{\cdot 3} \sim \mathcal{N}(0, I_n)$, expectation
identity $\mathbb{E}[x_{\cdot 3}^{\mathsf{T}} \Sigma x_{\cdot 3}] = \mathrm{tr}(\Sigma)$. -/
theorem section3_col3_integral_eq_trace {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Sigma : Matrix (Fin n) (Fin n) ℝ)
    {x₃ : Fin n → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun x₃ P)
    (hx₃ : ∀ i : Fin n, ProbabilityTheory.HasLaw (x₃ i) (ProbabilityTheory.gaussianReal 0 1) P) :
    ∫ ω, ProbabilityTheory.quadForm Sigma x₃ ω ∂P = Sigma.trace := by
  have hx₃_mem : ∀ i : Fin n, MemLp (x₃ i) 2 P := fun i ↦
    ((hx₃ i).map_eq.symm ▸ ProbabilityTheory.memLp_id_gaussianReal 2).comp_of_map
      (hx₃ i).aemeasurable
  have hx₃_int : ∀ i : Fin n, Integrable (x₃ i) P :=
    fun i ↦ (hx₃_mem i).integrable one_le_two
  have hx₃_sq : ∀ i : Fin n, Integrable (fun ω ↦ (x₃ i ω) ^ 2) P :=
    fun i ↦ (hx₃_mem i).integrable_sq
  have hx₃_mean : ∀ i : Fin n, ∫ ω, x₃ i ω ∂P = 0 := fun i ↦ by
    rw [(hx₃ i).integral_eq]; simp
  have hx₃_var : ∀ i : Fin n, ∫ ω, (x₃ i ω) ^ 2 ∂P = 1 := fun i ↦ by
    have hVar : Var[x₃ i; P] = 1 := by
      rw [← ProbabilityTheory.variance_id_map (hx₃ i).aemeasurable, (hx₃ i).map_eq]
      simp
    rw [ProbabilityTheory.variance_eq_sub (hx₃_mem i), hx₃_mean i] at hVar
    simpa using hVar
  rw [ProbabilityTheory.integral_quadForm_eq_sum_diag Sigma hindep hx₃_int hx₃_sq hx₃_mean]
  simp [hx₃_var, Matrix.trace]

/-- Hanson--Wright concentration of $x_{\cdot 3}^{\mathsf{T}} \Sigma x_{\cdot 3}$ around
$\mathrm{tr}(\Sigma)$ for $x_{\cdot 3} \sim \mathcal{N}(0, I_n)$. -/
theorem section3_col3_measureReal_abs_sub_trace_ge_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Sigma : Matrix (Fin n) (Fin n) ℝ) {x₃ : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun x₃ P)
    (hx₃ : ∀ i : Fin n, ProbabilityTheory.HasLaw (x₃ i) (ProbabilityTheory.gaussianReal 0 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |ProbabilityTheory.quadForm Sigma x₃ ω - Sigma.trace|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (32 * (∑ i : Fin n, ∑ j : Fin n, Sigma i j ^ 2) +
        8 * ‖Sigma‖ * t))) :=
  ProbabilityTheory.measureReal_abs_quadForm_sub_trace_ge_le_gaussian hindep hx₃ Sigma ht

/-- Scaled Hanson--Wright concentration of $n^{-1} x_{\cdot 3}^{\mathsf{T}} \Sigma x_{\cdot 3}$
around $1$ when $\mathrm{diag}(\Sigma) = \mathbf{1}$. -/
theorem section3_col3_scaled_measureReal_abs_sub_one_ge_le {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    (hDiag : ∀ i : Fin n, Sigma i i = 1) {x₃ : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun x₃ P)
    (hx₃ : ∀ i : Fin n, ProbabilityTheory.HasLaw (x₃ i) (ProbabilityTheory.gaussianReal 0 1) P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ProbabilityTheory.quadForm Sigma x₃ ω - 1|} ≤
      2 * Real.exp (-((n : ℝ) * δ) ^ 2 / (2 * (32 * (∑ i : Fin n, ∑ j : Fin n, Sigma i j ^ 2) +
        8 * ‖Sigma‖ * ((n : ℝ) * δ)))) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hTrace : Sigma.trace = n := by simp [Matrix.trace, hDiag]
  have hSetEq : {ω | δ ≤ |(n : ℝ)⁻¹ * ProbabilityTheory.quadForm Sigma x₃ ω - 1|} =
      {ω | (n : ℝ) * δ ≤ |ProbabilityTheory.quadForm Sigma x₃ ω - Sigma.trace|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hTrace]
    have hEq : (n : ℝ)⁻¹ * ProbabilityTheory.quadForm Sigma x₃ ω - 1 =
        (n : ℝ)⁻¹ * (ProbabilityTheory.quadForm Sigma x₃ ω - (n : ℝ)) := by
      field_simp [hnPos.ne']
    rw [hEq, abs_mul, abs_of_pos (inv_pos.mpr hnPos)]
    constructor <;> intro h
    · calc (n : ℝ) * δ
          ≤ (n : ℝ) * ((n : ℝ)⁻¹ * |ProbabilityTheory.quadForm Sigma x₃ ω - (n : ℝ)|) :=
            mul_le_mul_of_nonneg_left h hnPos.le
        _ = |ProbabilityTheory.quadForm Sigma x₃ ω - (n : ℝ)| := by
            rw [← mul_assoc, mul_inv_cancel₀ hnPos.ne', one_mul]
    · calc δ = (n : ℝ)⁻¹ * ((n : ℝ) * δ) := by field_simp [hnPos.ne']
        _ ≤ (n : ℝ)⁻¹ * |ProbabilityTheory.quadForm Sigma x₃ ω - (n : ℝ)| :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hnPos.le)
  rw [hSetEq]
  exact section3_col3_measureReal_abs_sub_trace_ge_le Sigma hindep hx₃ (mul_nonneg hnPos.le hδ)

/-- Operator-norm concentration for $x_{\cdot 3} \sim \mathcal{N}(0, I_n)$: when $\Sigma$ is
symmetric with unit diagonal and $n > 0$,
$\mathbb{P}(|n^{-1} x_{\cdot 3}^{\mathsf{T}} \Sigma x_{\cdot 3} - 1| \ge \delta) \le
2 \exp(-n \delta^2 / (2 (32 \|\Sigma\|^2 + 8 \|\Sigma\| \delta)))$. -/
theorem section3_col3_scaled_measureReal_abs_sub_one_ge_le_of_opNorm {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    (hHerm : Sigma.IsHermitian) (hDiag : ∀ i : Fin n, Sigma i i = 1) {x₃ : Fin n → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun x₃ P)
    (hx₃ : ∀ i : Fin n, ProbabilityTheory.HasLaw (x₃ i) (ProbabilityTheory.gaussianReal 0 1) P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ProbabilityTheory.quadForm Sigma x₃ ω - 1|} ≤
      2 * Real.exp (-(n : ℝ) * δ ^ 2 / (2 * (32 * ‖Sigma‖ ^ 2 + 8 * ‖Sigma‖ * δ))) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hTail := section3_col3_scaled_measureReal_abs_sub_one_ge_le hn hDiag hindep hx₃ hδ
  have hFrob : ∑ i : Fin n, ∑ j : Fin n, Sigma i j ^ 2 ≤ (n : ℝ) * ‖Sigma‖ ^ 2 := by
    rw [← hHerm.trace_mul_self_eq_sum_sq, hHerm.trace_mul_self_eq_sum_eigenvalues_sq]
    calc ∑ i : Fin n, hHerm.eigenvalues i ^ 2
        ≤ ∑ _i : Fin n, ‖Sigma‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (hHerm.abs_eigenvalues_le_l2_opNorm i) 2
      _ = (n : ℝ) * ‖Sigma‖ ^ 2 := by simp
  refine hTail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  by_cases hSigma0 : Sigma = 0
  · simp [hSigma0]
  · have hOpPos : 0 < ‖Sigma‖ := norm_pos_iff.mpr hSigma0
    have hFrobPos : 0 < ∑ i : Fin n, ∑ j : Fin n, Sigma i j ^ 2 := by
      refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) ?_
      obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hn
      refine ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ?_⟩
      exact ⟨i₀, Finset.mem_univ i₀, by simp [hDiag i₀]⟩
    have hLhsEq : -((n : ℝ) * δ) ^ 2 /
        (2 * (32 * (∑ i : Fin n, ∑ j : Fin n, Sigma i j ^ 2) + 8 * ‖Sigma‖ * ((n : ℝ) * δ))) ≤
        -((n : ℝ) * δ) ^ 2 / (2 * (n : ℝ) * (32 * ‖Sigma‖ ^ 2 + 8 * ‖Sigma‖ * δ)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      have hBd : 32 * (∑ i : Fin n, ∑ j : Fin n, Sigma i j ^ 2) + 8 * ‖Sigma‖ * ((n : ℝ) * δ) ≤
          (n : ℝ) * (32 * ‖Sigma‖ ^ 2 + 8 * ‖Sigma‖ * δ) := by
        nlinarith [hFrob]
      linarith
    refine hLhsEq.trans_eq ?_
    field_simp [hnPos.ne']

end Section3Alignment

end Papers.arxiv_2404_01977
