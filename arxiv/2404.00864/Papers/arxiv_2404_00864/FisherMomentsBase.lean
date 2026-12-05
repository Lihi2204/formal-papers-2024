module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2404_00864.LikelihoodDefs

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.MultivariateT.Moments

/-!
# Fisher Information Matrix Blocks and Base Measure Symmetries

Supporting module for Section 3.2 (`thm:ExpecScoreHess`, `Convolt.tex` lines 1019–1063 and
Appendix lines 2263–2600) of Hansen and Tong (2024, `arXiv:2404.00864v1`) under standard
Lean axioms: closed-form Fisher information block definitions, vector/matrix Bochner integration
helpers, affine `convTMeasure` transport, negation/single-cluster symmetry, cluster
independence, and Gaussian 2nd/4th coordinate moments.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Matrix Kronecker BigOperators

namespace Papers.arxiv_2404_00864

open scoped Matrix.Norms.L2Operator

/-! ### 1. Closed-Form Fisher Information Matrix Blocks -/

section Definitions

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Cluster information damping scalar $\phi_k = (\nu_k + n_k) / (\nu_k + n_k + 2)$. -/
def fisherPhi (ν : κ → ℝ) (k : κ) : ℝ :=
  (ν k + Fintype.card (ι k)) / (ν k + Fintype.card (ι k) + 2)

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem fisherPhi_def (ν : κ → ℝ) (k : κ) :
    fisherPhi ι ν k = (ν k + Fintype.card (ι k)) / (ν k + Fintype.card (ι k) + 2) := by rfl

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem fisherPhi_pos {ν : κ → ℝ} {k : κ} (hν : 0 < ν k) : 0 < fisherPhi ι ν k := by
  rw [fisherPhi_def]; positivity

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem fisherPhi_sub_one {ν : κ → ℝ} {k : κ} (hν : 0 < ν k) :
    fisherPhi ι ν k - 1 = -2 / (ν k + Fintype.card (ι k) + 2) := by
  rw [fisherPhi_def]; have hden : ν k + Fintype.card (ι k) + 2 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Weighted block selector
$J_k^{\bullet} = \sum_{l \neq k} \frac{\nu_l}{\nu_l - 2} J_l + J_k$. -/
def fisherJBullet (ν : κ → ℝ) (k : κ) : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ :=
  (∑ l ∈ Finset.univ.erase k, (ν l / (ν l - 2)) • JBlock (ι := ι) l) + JBlock (ι := ι) k

theorem fisherJBullet_def (ν : κ → ℝ) (k : κ) :
    fisherJBullet ι ν k =
      (∑ l ∈ Finset.univ.erase k, (ν l / (ν l - 2)) • JBlock (ι := ι) l) +
        JBlock (ι := ι) k := by rfl

theorem isSymm_fisherJBullet (ν : κ → ℝ) (k : κ) : (fisherJBullet ι ν k).IsSymm := by
  rw [Matrix.IsSymm, fisherJBullet_def, Matrix.transpose_add, Matrix.transpose_sum,
    JBlock_transpose]
  congr 1; refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.transpose_smul, JBlock_transpose]

/-- Location Fisher information block $\mathcal{I}_{\mu} = \sum_k \phi_k A' J_k A$. -/
def fisherMuMatrix (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) :
    Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ :=
  ∑ k : κ, fisherPhi ι ν k • (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹)

theorem fisherMuMatrix_def (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) :
    fisherMuMatrix ι Ξ ν =
      ∑ k : κ, fisherPhi ι ν k • (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹) := by rfl

theorem isSymm_fisherMuMatrix (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) :
    (fisherMuMatrix ι Ξ ν).IsSymm := by
  rw [Matrix.IsSymm, fisherMuMatrix_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, JBlock_transpose, Matrix.mul_assoc]

/-- Cluster summand $\Psi_k$ in $\mathcal{I}_{\tilde{\Xi}}$. -/
def fisherXiPsi (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) (k : κ) :
    Matrix (((k : κ) × ι k) × ((k : κ) × ι k)) (((k : κ) × ι k) × ((k : κ) × ι k)) ℝ :=
  let A := Ξ⁻¹; let Jk := JBlock (ι := ι) k; let phik := fisherPhi ι ν k
  let KN := Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k)
  phik • (fisherJBullet ι ν k ⊗ₖ (Aᵀ * Jk * A)) +
    (phik - 1) • (((Jk * A) ⊗ₖ (Aᵀ * Jk)) * KN +
      Matrix.vecMulVec (Aᵀ * Jk).vec (Aᵀ * Jk).vec)

theorem fisherXiPsi_def (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) (k : κ) :
    fisherXiPsi ι Ξ ν k =
      fisherPhi ι ν k • (fisherJBullet ι ν k ⊗ₖ (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹)) +
        (fisherPhi ι ν k - 1) •
          (((JBlock (ι := ι) k * Ξ⁻¹) ⊗ₖ (Ξ⁻¹ᵀ * JBlock (ι := ι) k)) *
              Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
            Matrix.vecMulVec (Ξ⁻¹ᵀ * JBlock (ι := ι) k).vec
              (Ξ⁻¹ᵀ * JBlock (ι := ι) k).vec) := by rfl

/-- Unstructured scale Fisher information block
$\mathcal{I}_{\tilde{\Xi}} = (A \otimes A') K_n + \sum_k \Psi_k$. -/
def fisherXiMatrix (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) :
    Matrix (((k : κ) × ι k) × ((k : κ) × ι k)) (((k : κ) × ι k) × ((k : κ) × ι k)) ℝ :=
  (Ξ⁻¹ ⊗ₖ Ξ⁻¹ᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
    ∑ k : κ, fisherXiPsi ι Ξ ν k

theorem fisherXiMatrix_def (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) :
    fisherXiMatrix ι Ξ ν =
      (Ξ⁻¹ ⊗ₖ Ξ⁻¹ᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
        ∑ k : κ, fisherXiPsi ι Ξ ν k := by rfl

/-- Diagonal degree-of-freedom Fisher information entry $\mathcal{I}_{\nu_k}$. -/
def fisherNuDiag (ν : κ → ℝ) (k : κ) : ℝ :=
  let nk : ℝ := Fintype.card (ι k)
  (1 / 4 : ℝ) * (Real.polygamma 1 (ν k / 2) - Real.polygamma 1 ((ν k + nk) / 2)) -
    (nk * (ν k + nk + 4)) / (2 * ν k * (ν k + nk + 2) * (ν k + nk))

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem fisherNuDiag_def (ν : κ → ℝ) (k : κ) :
    fisherNuDiag ι ν k =
      (1 / 4 : ℝ) * (Real.polygamma 1 (ν k / 2) -
          Real.polygamma 1 ((ν k + Fintype.card (ι k)) / 2)) -
        ((Fintype.card (ι k) : ℝ) * (ν k + Fintype.card (ι k) + 4)) /
          (2 * ν k * (ν k + Fintype.card (ι k) + 2) * (ν k + Fintype.card (ι k))) := by rfl

/-- Diagonal degree-of-freedom Fisher information matrix $\mathcal{I}_{\nu}$. -/
def fisherNuMatrix (ν : κ → ℝ) : Matrix κ κ ℝ := Matrix.diagonal (fisherNuDiag ι ν)

omit [Fintype κ] [∀ k, DecidableEq (ι k)] in
theorem fisherNuMatrix_def (ν : κ → ℝ) :
    fisherNuMatrix ι ν = Matrix.diagonal (fisherNuDiag ι ν) := by rfl

/-- Cross-information column $\mathcal{I}_{\tilde{\Xi}\nu_k} =
\frac{\phi_k - 1}{\nu_k + n_k} \mathrm{vec}(A' J_k)$. -/
def fisherXiNuCol (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) (k : κ) :
    ((k : κ) × ι k) × ((k : κ) × ι k) → ℝ :=
  ((fisherPhi ι ν k - 1) / (ν k + Fintype.card (ι k))) • (Ξ⁻¹ᵀ * JBlock (ι := ι) k).vec

theorem fisherXiNuCol_def (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) (k : κ) :
    fisherXiNuCol ι Ξ ν k =
      ((fisherPhi ι ν k - 1) / (ν k + Fintype.card (ι k))) •
        (Ξ⁻¹ᵀ * JBlock (ι := ι) k).vec := by rfl

/-- Cross-information matrix $\mathcal{I}_{\tilde{\Xi}\nu}$ of size $n^2 \times K$. -/
def fisherXiNuMatrix (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) :
    Matrix (((k : κ) × ι k) × ((k : κ) × ι k)) κ ℝ :=
  fun p k => fisherXiNuCol ι Ξ ν k p

theorem fisherXiNuMatrix_def (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ) :
    fisherXiNuMatrix ι Ξ ν = fun p k => fisherXiNuCol ι Ξ ν k p := by rfl

end Definitions

/-! ### 2. Measure Transport, Symmetries, Gaussian & Cluster Moments -/

section MeasureAndMoments

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
@[fun_prop]
theorem measurable_convTWeight {k : κ} (r : ℝ) :
    Measurable (convTWeight ι r : EuclideanSpace ℝ (ι k) → ℝ) := by
  have heq : (convTWeight ι r : EuclideanSpace ℝ (ι k) → ℝ) =
      fun x => (r + Fintype.card (ι k)) / (r + ‖x‖ ^ 2) := funext (convTWeight_def ι r)
  rw [heq]; fun_prop

theorem integrable_matrix_iff {α m n : Type*} [MeasurableSpace α] [Fintype m] [Fintype n]
    [DecidableEq n] {μ : Measure α} {M : α → Matrix m n ℝ} :
    Integrable M μ ↔ ∀ i j, Integrable (fun x => M x i j) μ := by
  let e := (Matrix.vecLinearEquiv ℝ m n).toContinuousLinearEquiv
  have he (x : α) (p : n × m) : e (M x) p = M x p.2 p.1 := Matrix.vecLinearEquiv_apply (M x) p
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · simpa [he] using integrable_pi_iff.mp (e.toContinuousLinearMap.integrable_comp h) (j, i)
  · have hpi : Integrable (fun x => e (M x)) μ :=
      integrable_pi_iff.mpr fun p => by simpa [he] using h p.2 p.1
    simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
      e.symm.toContinuousLinearMap.integrable_comp hpi

theorem integral_matrix_apply {α m n : Type*} [MeasurableSpace α] [Fintype m] [Fintype n]
    [DecidableEq n] {μ : Measure α} {M : α → Matrix m n ℝ} (hM : Integrable M μ)
    (i : m) (j : n) : (∫ x, M x ∂μ) i j = ∫ x, M x i j ∂μ := by
  let e := (Matrix.vecLinearEquiv ℝ m n).toContinuousLinearEquiv
  have he (B : Matrix m n ℝ) : e B (j, i) = B i j := Matrix.vecLinearEquiv_apply B (j, i)
  have hpi := integrable_pi_iff.mp (e.toContinuousLinearMap.integrable_comp hM)
  calc (∫ x, M x ∂μ) i j = e.toContinuousLinearMap (∫ x, M x ∂μ) (j, i) := (he _).symm
    _ = (∫ x, e.toContinuousLinearMap (M x) ∂μ) (j, i) :=
        (congrFun (e.toContinuousLinearMap.integral_comp_comm hM) (j, i)).symm
    _ = ∫ x, M x i j ∂μ := by
        rw [eval_integral hpi (j, i)]; simp only [ContinuousLinearEquiv.coe_coe, he]

theorem integrable_euclideanSpace_iff {α d : Type*} [MeasurableSpace α] [Fintype d]
    {μ : Measure α} {f : α → EuclideanSpace ℝ d} :
    Integrable f μ ↔ ∀ i, Integrable (fun x => f x i) μ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : d => ℝ)
  exact ⟨fun h i => integrable_pi_iff.mp (e.toContinuousLinearMap.integrable_comp h) i,
    fun h => e.symm.toContinuousLinearMap.integrable_comp (integrable_pi_iff.mpr h)⟩

theorem integral_euclideanSpace_apply {α d : Type*} [MeasurableSpace α] [Fintype d]
    {μ : Measure α} {f : α → EuclideanSpace ℝ d} (hf : Integrable f μ) (i : d) :
    (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : d => ℝ)
  have hpi := integrable_pi_iff.mp (e.toContinuousLinearMap.integrable_comp hf)
  exact (congrFun (e.toContinuousLinearMap.integral_comp_comm hf) i).symm.trans
    (eval_integral hpi i)

theorem integral_matrix_mul_lr {α m₁ n₁ m₂ n₂ : Type*} [MeasurableSpace α] [Fintype m₁]
    [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    {μ : Measure α} (L : Matrix m₂ m₁ ℝ) (R : Matrix n₁ n₂ ℝ)
    {M : α → Matrix m₁ n₁ ℝ} (hM : Integrable M μ) :
    Integrable (fun x => L * M x * R) μ ∧ ∫ x, L * M x * R ∂μ = L * (∫ x, M x ∂μ) * R := by
  let F : Matrix m₁ n₁ ℝ →L[ℝ] Matrix m₂ n₂ ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun B => L * B * R
      map_add' := fun B₁ B₂ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c B => by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  exact ⟨F.integrable_comp hM, F.integral_comp_comm hM⟩

theorem integral_matrix_vec {α m n : Type*} [MeasurableSpace α] [Fintype m] [Fintype n]
    [DecidableEq n] {μ : Measure α} {M : α → Matrix m n ℝ} (hM : Integrable M μ) :
    Integrable (fun x => (M x).vec) μ ∧ (∫ x, M x ∂μ).vec = ∫ x, (M x).vec ∂μ := by
  have hpi : ∀ p : n × m, Integrable (fun x => (M x).vec p) μ :=
    fun p => (integrable_matrix_iff.mp hM) p.2 p.1
  exact ⟨integrable_pi_iff.mpr hpi, funext fun p =>
    (integral_matrix_apply hM p.2 p.1).trans (eval_integral hpi p).symm⟩

theorem integrable_bdd_mul_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {B : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ B)
    (hg : Integrable g μ) : Integrable (fun x => f x * g x) μ :=
  hg.bdd_mul hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hf_bdd x)

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem convTWeight_mul_abs_coord_le {k : κ} {ν : ℝ} (hν : 0 < ν)
    (x : EuclideanSpace ℝ (ι k)) (i : ι k) :
    |convTWeight ι ν x * x i| ≤ (ν + Fintype.card (ι k)) / (2 * √ν) := by
  rw [abs_mul, abs_of_pos (convTWeight_pos ι hν x), convTWeight_def]
  have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hden : 0 < ν + ‖x‖ ^ 2 := by positivity
  have hsq : 2 * √ν * ‖x‖ ≤ ν + ‖x‖ ^ 2 := by
    have := sq_nonneg (√ν - ‖x‖); nlinarith [Real.sq_sqrt hν.le]
  calc ((ν + Fintype.card (ι k)) / (ν + ‖x‖ ^ 2)) * |x i|
      ≤ ((ν + Fintype.card (ι k)) / (ν + ‖x‖ ^ 2)) * ‖x‖ := by gcongr
    _ ≤ (ν + Fintype.card (ι k)) / (2 * √ν) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (ι k)), norm_nonneg x]

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem convTWeight_sq_mul_abs_coord_le {k : κ} {r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (ι k)) (i : ι k) :
    |convTWeight ι r z ^ 2 * z i| ≤
      ((r + Fintype.card (ι k)) / r) * ((r + Fintype.card (ι k)) / (2 * √r)) := by
  rw [sq, mul_assoc, abs_mul, abs_of_pos (convTWeight_pos ι hr z)]
  exact mul_le_mul (convTWeight_le ι hr z) (convTWeight_mul_abs_coord_le ι hr z i)
    (abs_nonneg _) (by positivity)

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem log_mul_convTWeight_mul_abs_coord_le {k : κ} {r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (ι k)) (i : ι k) :
    |Real.log (1 + ‖z‖ ^ 2 / r) * convTWeight ι r z * z i| ≤
      2 * ((r + Fintype.card (ι k)) / r) * √r := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have hu : 1 ≤ 1 + ‖z‖ ^ 2 / r := le_add_of_nonneg_right (by positivity)
  have hlog : Real.log (1 + ‖z‖ ^ 2 / r) ≤ 2 * √(r + ‖z‖ ^ 2) / √r := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hu))
    rw [Real.log_sqrt (le_trans zero_le_one hu),
      show 1 + ‖z‖ ^ 2 / r = (r + ‖z‖ ^ 2) / r by field_simp, Real.sqrt_div (by positivity)] at h1
    have hlog_eq : Real.log ((r + ‖z‖ ^ 2) / r) = Real.log (1 + ‖z‖ ^ 2 / r) := by
      congr 1; field_simp
    rw [hlog_eq] at h1
    calc Real.log (1 + ‖z‖ ^ 2 / r)
        = 2 * (Real.log (1 + ‖z‖ ^ 2 / r) / 2) := by ring
      _ ≤ 2 * (√(r + ‖z‖ ^ 2) / √r - 1) := by linarith
      _ ≤ 2 * √(r + ‖z‖ ^ 2) / √r := by ring_nf; linarith
  have hzi : |z i| ≤ √(r + ‖z‖ ^ 2) :=
    (PiLp.norm_apply_le z i).trans ((Real.sqrt_sq hz).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith)))
  have hsqrt : √(r + ‖z‖ ^ 2) ^ 2 = r + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsr : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.log_nonneg hu),
    abs_of_pos (convTWeight_pos ι hr z), convTWeight_def]
  calc Real.log (1 + ‖z‖ ^ 2 / r) * ((r + Fintype.card (ι k)) / (r + ‖z‖ ^ 2)) * |z i|
      ≤ (2 * √(r + ‖z‖ ^ 2) / √r) * ((r + Fintype.card (ι k)) / (r + ‖z‖ ^ 2)) *
          √(r + ‖z‖ ^ 2) := by gcongr
    _ = 2 * ((r + Fintype.card (ι k)) / r) * √r * (√(r + ‖z‖ ^ 2) ^ 2 / (r + ‖z‖ ^ 2)) := by
        have hsr2 : √r ^ 2 = r := Real.sq_sqrt hr.le
        field_simp [hsr]; nlinarith [hsr2]
    _ = 2 * ((r + Fintype.card (ι k)) / r) * √r := by
        rw [hsqrt, div_self (by positivity), mul_one]

/-- Affine change-of-variables equivalence $x \\mapsto \\mu + \\Xi x$. -/
def convTAffineEquiv (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0) :
    EuclideanSpace ℝ ((k : κ) × ι k) ≃ᵐ EuclideanSpace ℝ ((k : κ) × ι k) :=
  let hunit : IsUnit Ξ.det := isUnit_iff_ne_zero.mpr hΞ
  { toFun := fun x => μ + Ξ.toEuclideanLin x
    invFun := fun y => Ξ⁻¹.toEuclideanLin (y - μ)
    left_inv := fun x => by
      dsimp only; rw [add_sub_cancel_left]
      simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.nonsing_inv_mul _ hunit, Matrix.toLpLin_one, LinearMap.id_apply]
    right_inv := fun y => by
      dsimp only
      have hmul : Ξ.toEuclideanLin (Ξ⁻¹.toEuclideanLin (y - μ)) = y - μ := by
        simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.mul_nonsing_inv _ hunit, Matrix.toLpLin_one, LinearMap.id_apply]
      rw [hmul, add_sub_cancel]
    measurable_toFun := measurable_const.add
      Ξ.toEuclideanLin.continuous_of_finiteDimensional.measurable
    measurable_invFun := Ξ⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (measurable_id.sub measurable_const) }

theorem convTResponse_affineEquiv (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    (x : EuclideanSpace ℝ ((k : κ) × ι k)) :
    convTResponse ι μ Ξ (convTAffineEquiv ι μ hΞ x) = x :=
  (convTAffineEquiv ι μ hΞ).left_inv x

theorem convTClusterResponse_affineEquiv (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0) (k : κ)
    (x : EuclideanSpace ℝ ((k : κ) × ι k)) :
    convTClusterResponse ι μ Ξ k (convTAffineEquiv ι μ hΞ x) =
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin x := by
  rw [convTClusterResponse_def, convTResponse_affineEquiv]

theorem integrable_convTMeasure_iff {E : Type*} [NormedAddCommGroup E]
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    (ν : κ → WithTop ℝ) (f : EuclideanSpace ℝ ((k : κ) × ι k) → E) :
    Integrable f (convTMeasure ι μ Ξ ν) ↔
      Integrable (fun x => f (convTAffineEquiv ι μ hΞ x)) (convTBaseMeasure ι ν) := by
  rw [convTMeasure_def]; exact integrable_map_equiv (convTAffineEquiv ι μ hΞ) f

theorem integral_convTMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    (ν : κ → WithTop ℝ) (f : EuclideanSpace ℝ ((k : κ) × ι k) → E) :
    ∫ y, f y ∂(convTMeasure ι μ Ξ ν) =
      ∫ x, f (convTAffineEquiv ι μ hΞ x) ∂(convTBaseMeasure ι ν) := by
  rw [convTMeasure_def]; exact integral_map_equiv (convTAffineEquiv ι μ hΞ) f

/-- Cluster-wise sign reflection map on base coordinates. -/
def clusterSignMap (s : κ → ℝ) (x : EuclideanSpace ℝ ((k : κ) × ι k)) :
    EuclideanSpace ℝ ((k : κ) × ι k) :=
  sigmaPackCLE (ι := ι) fun k => s k • (sigmaPackCLE (ι := ι)).symm x k

omit [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem measurable_clusterSignMap (s : κ → ℝ) : Measurable (clusterSignMap ι s) := by
  change Measurable (fun x => sigmaPackCLE (ι := ι) fun k =>
    s k • (sigmaPackCLE (ι := ι)).symm x k)
  fun_prop

theorem clusterSignMap_cluster (s : κ → ℝ) (x : EuclideanSpace ℝ ((k : κ) × ι k))
    (k : κ) :
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin (clusterSignMap ι s x) =
      s k • (eBlock (ι := ι) k)ᵀ.toEuclideanLin x := by
  rw [← sigmaPackCLE_symm_apply, clusterSignMap, ContinuousLinearEquiv.symm_apply_apply,
    sigmaPackCLE_symm_apply]

omit [DecidableEq κ] in
theorem map_clusterSignMap_convTBaseMeasure {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    {s : κ → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1) :
    (convTBaseMeasure ι ν).map (clusterSignMap ι s) = convTBaseMeasure ι ν := by
  have hprob (k : κ) : IsProbabilityMeasure
      (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)) :=
    isProbabilityMeasure_tOrGaussianMeasure _ (hν k) Matrix.PosSemidef.one
  have h1d (k : κ) :
      (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k)).map (fun z => s k • z) =
        tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) 1 (ν k) := by
    have hlin : (fun z : EuclideanSpace ℝ (ι k) => s k • z) =
        fun z => (s k • (1 : Matrix (ι k) (ι k) ℝ)).toEuclideanLin z + 0 := by funext z; simp
    have hsq : s k * s k = 1 := by rcases hs k with h | h <;> simp [h]
    rw [hlin, map_affine_tOrGaussianMeasure 0 Matrix.PosSemidef.one (ν k)]
    simp [smul_smul, hsq]
  let g : (Π k : κ, EuclideanSpace ℝ (ι k)) → (Π k : κ, EuclideanSpace ℝ (ι k)) :=
    fun z k => s k • z k
  have hg_meas : Measurable g := Measurable.of_eval fun k =>
    (continuous_const_smul (s k)).measurable.comp (measurable_pi_apply k)
  have hcomm : (clusterSignMap ι s) ∘ (sigmaPackCLE (ι := ι) : _ → _) =
      (sigmaPackCLE (ι := ι) : _ → _) ∘ g := by funext z; simp [clusterSignMap, g]
  rw [convTBaseMeasure_def, Measure.map_map (measurable_clusterSignMap ι s)
      (sigmaPackCLE (ι := ι)).continuous.measurable,
    hcomm, ← Measure.map_map (sigmaPackCLE (ι := ι)).continuous.measurable hg_meas,
    Measure.pi_map_pi fun k => (continuous_const_smul (s k)).measurable.aemeasurable]
  simp_rw [h1d]

omit [DecidableEq κ] in
theorem integral_eq_zero_of_neg_convTBaseMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    {g : EuclideanSpace ℝ ((k : κ) × ι k) → E} (hg : Integrable g (convTBaseMeasure ι ν))
    (hodd : ∀ x, g (-x) = -g x) :
    ∫ x, g x ∂(convTBaseMeasure ι ν) = 0 := by
  classical
  have hmap : (convTBaseMeasure ι ν).map Neg.neg = convTBaseMeasure ι ν := by
    have heq : (Neg.neg : EuclideanSpace ℝ ((k : κ) × ι k) → _) =
        clusterSignMap ι (fun _ => -1) := by
      funext x; ext ⟨k, i⟩
      simp [clusterSignMap, sigmaPackCLE_apply, sigmaPackCLE_symm_apply,
        toEuclideanLin_transpose_eBlock]
    rw [heq]
    exact map_clusterSignMap_convTBaseMeasure ι hν fun _ => Or.inr rfl
  have h := MeasureTheory.integral_map (μ := convTBaseMeasure ι ν)
    measurable_neg.aemeasurable (hmap ▸ hg.aestronglyMeasurable)
  rw [hmap, funext hodd, integral_neg] at h
  have htwo : (2 : ℝ) • ∫ x, g x ∂(convTBaseMeasure ι ν) = 0 := by
    rw [two_smul]; nth_rw 1 [h]; abel
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Sign-flip equivalence negating cluster `l`. -/
def singleClusterFlip (l : κ) :
    EuclideanSpace ℝ ((k : κ) × ι k) ≃ᵐ EuclideanSpace ℝ ((k : κ) × ι k) :=
  let s : κ → ℝ := fun m => if m = l then -1 else 1
  have hinv : Function.LeftInverse (clusterSignMap ι s) (clusterSignMap ι s) := fun x => by
    ext ⟨m, i⟩; by_cases h : m = l <;> simp [clusterSignMap, s, h]
  { toFun := clusterSignMap ι s, invFun := clusterSignMap ι s,
    left_inv := hinv, right_inv := hinv,
    measurable_toFun := measurable_clusterSignMap ι s,
    measurable_invFun := measurable_clusterSignMap ι s }

theorem singleClusterFlip_same (l : κ) (x : EuclideanSpace ℝ ((k : κ) × ι k)) :
    (eBlock (ι := ι) l)ᵀ.toEuclideanLin (singleClusterFlip ι l x) =
      -(eBlock (ι := ι) l)ᵀ.toEuclideanLin x := by
  change (eBlock (ι := ι) l)ᵀ.toEuclideanLin (clusterSignMap ι _ x) = _
  rw [clusterSignMap_cluster]; simp

theorem singleClusterFlip_ne {l m : κ} (hml : m ≠ l)
    (x : EuclideanSpace ℝ ((k : κ) × ι k)) :
    (eBlock (ι := ι) m)ᵀ.toEuclideanLin (singleClusterFlip ι l x) =
      (eBlock (ι := ι) m)ᵀ.toEuclideanLin x := by
  change (eBlock (ι := ι) m)ᵀ.toEuclideanLin (clusterSignMap ι _ x) = _
  rw [clusterSignMap_cluster]; simp [hml]

theorem integral_eq_zero_of_singleCluster_odd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) (l : κ)
    {g : EuclideanSpace ℝ ((k : κ) × ι k) → E} (hg : Integrable g (convTBaseMeasure ι ν))
    (hodd : ∀ x, g (singleClusterFlip ι l x) = -g x) :
    ∫ x, g x ∂(convTBaseMeasure ι ν) = 0 := by
  have hmap : (convTBaseMeasure ι ν).map (singleClusterFlip ι l) = convTBaseMeasure ι ν := by
    change (convTBaseMeasure ι ν).map
      (clusterSignMap ι (fun m => if m = l then -1 else 1)) = _
    exact map_clusterSignMap_convTBaseMeasure ι hν fun m => by by_cases h : m = l <;> simp [h]
  have h := MeasureTheory.integral_map (singleClusterFlip ι l).measurable.aemeasurable
    (hmap ▸ hg.aestronglyMeasurable)
  rw [hmap, funext hodd, integral_neg] at h
  have htwo : (2 : ℝ) • ∫ x, g x ∂(convTBaseMeasure ι ν) = 0 := by
    rw [two_smul]; nth_rw 1 [h]; abel
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

theorem integrable_mul_clusters {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) {k l : κ} (hkl : k ≠ l)
    {f : EuclideanSpace ℝ (ι k) → ℝ} {g : EuclideanSpace ℝ (ι l) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : Integrable (fun x => f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x))
      (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))))
    (hg : Integrable (fun x => g ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x))
      (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ)))) :
    Integrable (fun x => f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
        g ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x))
      (convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) :=
  (((iIndepFun_cluster_convTBaseMeasure ι fun j =>
    WithTop.coe_pos.mpr (hν j)).indepFun hkl).comp hf_meas hg_meas).integrable_mul hf hg

theorem integral_mul_clusters {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) {k l : κ} (hkl : k ≠ l)
    {f : EuclideanSpace ℝ (ι k) → ℝ} {g : EuclideanSpace ℝ (ι l) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g) :
    ∫ x, f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) *
        g ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)
        ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ))) =
      (∫ x, f ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x)
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ)))) *
        (∫ x, g ((eBlock (ι := ι) l)ᵀ.toEuclideanLin x)
          ∂(convTBaseMeasure ι (fun j => (ν j : WithTop ℝ)))) :=
  (((iIndepFun_cluster_convTBaseMeasure ι fun j =>
    WithTop.coe_pos.mpr (hν j)).indepFun hkl).comp hf_meas hg_meas).integral_mul_eq_mul_integral
    ((hf_meas.comp
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable)
      : Measurable (f ∘ fun x => (eBlock (ι := ι) k)ᵀ.toEuclideanLin x)).aestronglyMeasurable
    ((hg_meas.comp
      (eBlock (ι := ι) l)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable)
      : Measurable (g ∘ fun x => (eBlock (ι := ι) l)ᵀ.toEuclideanLin x)).aestronglyMeasurable

/-! #### Standard Gaussian 2nd and 4th Coordinate Moments -/

theorem integrable_coord_pow_stdGaussian {α : Type*} [Fintype α] [DecidableEq α]
    (i : α) (m : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ α => z i ^ m)
      (multivariateGaussian 0 (1 : Matrix α α ℝ)) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)) fun s _ => ?_)
    rw [integrableExpSet, Set.mem_ofPred_eq]; exact integrable_exp_mul_gaussianReal s
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, integrable_map_measure
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ α => z i ^ m).aestronglyMeasurable
    (PiLp.continuous_toLp 2 (fun _ : α => ℝ)).measurable.aemeasurable]
  simpa only [Function.comp_def, WithLp.ofLp_toLp, id_eq] using
    (measurePreserving_eval (fun _ : α => gaussianReal 0 1) i).integrable_comp_of_integrable
      (integrable_pow_of_mem_interior_integrableExpSet h0 m)

theorem integrable_two_coord_stdGaussian {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) :
    Integrable (fun z : EuclideanSpace ℝ α => z a * z b)
      (multivariateGaussian 0 (1 : Matrix α α ℝ)) := by
  have hdom := ((integrable_coord_pow_stdGaussian a 2).add
    (integrable_coord_pow_stdGaussian b 2)).const_mul (1 / 2 : ℝ)
  refine hdom.mono' (by fun_prop : Measurable fun z : EuclideanSpace ℝ α =>
      z a * z b).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]; have := sq_nonneg (|z a| - |z b|)
  change |z a| * |z b| ≤ 1 / 2 * (z a ^ 2 + z b ^ 2); linarith [sq_abs (z a), sq_abs (z b)]

theorem integrable_four_coord_stdGaussian {α : Type*} [Fintype α] [DecidableEq α]
    (a b c d : α) :
    Integrable (fun z : EuclideanSpace ℝ α => z a * z b * z c * z d)
      (multivariateGaussian 0 (1 : Matrix α α ℝ)) := by
  have hdom := ((((integrable_coord_pow_stdGaussian a 4).add
    (integrable_coord_pow_stdGaussian b 4)).add (integrable_coord_pow_stdGaussian c 4)).add
    (integrable_coord_pow_stdGaussian d 4)).const_mul (1 / 4 : ℝ)
  refine hdom.mono' (by fun_prop : Measurable fun z : EuclideanSpace ℝ α =>
      z a * z b * z c * z d).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have h1 : |z a| * |z b| ≤ (z a ^ 2 + z b ^ 2) / 2 := by
    have := sq_nonneg (|z a| - |z b|); linarith [sq_abs (z a), sq_abs (z b)]
  have h2 : |z c| * |z d| ≤ (z c ^ 2 + z d ^ 2) / 2 := by
    have := sq_nonneg (|z c| - |z d|); linarith [sq_abs (z c), sq_abs (z d)]
  have h3 := sq_nonneg (z a ^ 2 - z b ^ 2); have h4 := sq_nonneg (z c ^ 2 - z d ^ 2)
  have h5 := sq_nonneg ((z a ^ 2 + z b ^ 2) - (z c ^ 2 + z d ^ 2))
  calc |z a| * |z b| * |z c| * |z d|
      = (|z a| * |z b|) * (|z c| * |z d|) := by ring
    _ ≤ ((z a ^ 2 + z b ^ 2) / 2) * ((z c ^ 2 + z d ^ 2) / 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ 1 / 4 * (z a ^ 4 + z b ^ 4 + z c ^ 4 + z d ^ 4) := by linarith

theorem integral_two_coord_stdGaussian {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) :
    ∫ z : EuclideanSpace ℝ α, z a * z b ∂(multivariateGaussian 0 (1 : Matrix α α ℝ)) =
      if a = b then 1 else 0 := by
  have hcov := TauCeti.Probability.covMatrix_multivariateGaussian
    (0 : EuclideanSpace ℝ α) (Matrix.PosSemidef.one (n := α))
  have happly := TauCeti.covMatrix_apply (multivariateGaussian 0 (1 : Matrix α α ℝ)) a b
  rw [hcov, Matrix.one_apply] at happly
  have hm (i : α) : MemLp (fun z : EuclideanSpace ℝ α => z i) 2
      (multivariateGaussian 0 (1 : Matrix α α ℝ)) :=
    (memLp_two_iff_integrable_sq
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable).mpr
      (integrable_coord_pow_stdGaussian i 2)
  rw [covariance_eq_sub (hm a) (hm b),
    TauCeti.Probability.integral_eval_multivariateGaussian 0 1 a,
    TauCeti.Probability.integral_eval_multivariateGaussian 0 1 b] at happly
  simpa using happly.symm

theorem integral_pi_gaussianReal_unique_zero {α : Type*} [Fintype α]
    {m x y z : α} (hmx : m ≠ x) (hmy : m ≠ y) (hmz : m ≠ z) :
    ∫ w : α → ℝ, w m * w x * w y * w z ∂(Measure.pi fun _ : α => gaussianReal 0 1) = 0 := by
  classical
  let P := Measure.pi fun _ : α => gaussianReal 0 1
  let flipFun : (α → ℝ) → (α → ℝ) := fun w i => (if i = m then (-1 : ℝ) else 1) * w i
  have hmeas : Measurable flipFun :=
    Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
  have hinv : Function.LeftInverse flipFun flipFun := fun w => by
    ext i; by_cases h : i = m <;> simp [flipFun, h]
  let flip : (α → ℝ) ≃ᵐ (α → ℝ) := ⟨⟨flipFun, flipFun, hinv, hinv⟩, hmeas, hmeas⟩
  have hmap : P.map flip = P := by
    have hpi := Measure.pi_map_pi (μ := fun _ : α => gaussianReal 0 1)
      (f := fun i : α => fun t : ℝ => (if i = m then (-1 : ℝ) else 1) * t)
      (fun _ => (measurable_const.mul measurable_id).aemeasurable)
    change P.map flipFun = P
    rw [show flipFun = fun w i => (if i = m then (-1 : ℝ) else 1) * w i from rfl, hpi]
    congr 1; funext i; by_cases h : i = m
    · subst h; simp only [↓reduceIte]
      rw [show (fun t : ℝ => (-1 : ℝ) * t) = Neg.neg by funext t; ring]
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    · simp [h]
  have h := integral_map_equiv flip (fun w : α → ℝ => w m * w x * w y * w z) (μ := P)
  have hodd : (fun w : α → ℝ => flip w m * flip w x * flip w y * flip w z) =
      fun w : α → ℝ => -(w m * w x * w y * w z) := by
    funext w; change flipFun w m * flipFun w x * flipFun w y * flipFun w z = _
    simp [flipFun, hmx.symm, hmy.symm, hmz.symm]
  rw [hmap, hodd, integral_neg] at h
  have htwo : (2 : ℝ) • ∫ w : α → ℝ, w m * w x * w y * w z ∂P = 0 := by
    rw [two_smul]; nth_rw 1 [h]; abel
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

theorem integral_four_coord_stdGaussian {α : Type*} [Fintype α] [DecidableEq α]
    (a b c d : α) :
    ∫ z : EuclideanSpace ℝ α, z a * z b * z c * z d
        ∂(multivariateGaussian 0 (1 : Matrix α α ℝ)) =
      (if a = b ∧ c = d then 1 else 0) +
        (if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0) := by
  have hm : Measurable fun z : EuclideanSpace ℝ α => z a * z b * z c * z d := by fun_prop
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    integral_map (PiLp.continuous_toLp 2 (fun _ : α => ℝ)).measurable.aemeasurable
      hm.aestronglyMeasurable]
  let P := Measure.pi fun _ : α => gaussianReal 0 1
  change ∫ w : α → ℝ, w a * w b * w c * w d ∂P = _
  have heval (i : α) (n : ℕ) :
      ∫ w : α → ℝ, w i ^ n ∂P = ∫ t : ℝ, t ^ n ∂(gaussianReal 0 1) := by
    let f : ℝ → ℝ := fun t => t ^ n
    have hm_eval : Measure.map (fun w : α → ℝ => w i) P = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : α => gaussianReal 0 1) i).map_eq
    have hf_meas : AEStronglyMeasurable f (Measure.map (fun w : α → ℝ => w i) P) :=
      (continuous_pow n).measurable.aestronglyMeasurable
    simpa only [Function.comp_apply, hm_eval, f] using
      (integral_map (μ := P) (measurable_pi_apply i).aemeasurable hf_meas).symm
  have hpair (u x y : α) :
      ∫ w : α → ℝ, w u * w u * w x * w y ∂P =
        if x = y then (if u = x then 3 else 1) else 0 := by
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      by_cases hux : u = x
      · subst hux; simp only [↓reduceIte]
        rw [show (fun w : α → ℝ => w u * w u * w u * w u) = fun w => w u ^ 4 by funext w; ring,
          heval u 4]
        have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
        norm_num at h4 ⊢; exact h4
      · simp only [hux, ↓reduceIte]
        have hind0 : IndepFun (fun w : α → ℝ => w u) (fun w : α → ℝ => w x) P :=
          (iIndepFun_pi (μ := fun _ : α => gaussianReal 0 1) fun _ =>
            aemeasurable_id).indepFun hux
        have hm2 : Measurable (fun t : ℝ => t ^ 2) := by fun_prop
        have hind := hind0.comp hm2 hm2
        have hmul := hind.integral_mul_eq_mul_integral
          ((measurable_pi_apply u).pow_const 2).aestronglyMeasurable
          ((measurable_pi_apply x).pow_const 2).aestronglyMeasurable
        have h2 := TauCeti.Probability.integral_sq_gaussianReal 0 1
        norm_num at h2
        rw [show (fun w : α → ℝ => w u * w u * w x * w x) =
            ((fun t : ℝ => t ^ 2) ∘ fun w => w u) * ((fun t : ℝ => t ^ 2) ∘ fun w => w x)
            by funext w; simp; ring,
          hmul]
        simp [heval u 2, heval x 2, h2]
    · simp only [hxy, ↓reduceIte]
      by_cases hux : u = x
      · subst hux
        rw [show (fun w : α → ℝ => w u * w u * w u * w y) = fun w => w y * w u * w u * w u
          by funext w; ring]
        exact integral_pi_gaussianReal_unique_zero (Ne.symm hxy) (Ne.symm hxy) (Ne.symm hxy)
      · rw [show (fun w : α → ℝ => w u * w u * w x * w y) = fun w => w x * w u * w u * w y
          by funext w; ring]
        exact integral_pi_gaussianReal_unique_zero (Ne.symm hux) (Ne.symm hux) hxy
  by_cases hab : a = b
  · subst hab; rw [hpair a c d]
    by_cases hcd : c = d
    · subst hcd; by_cases hac : a = c <;> simp [hac]; norm_num
    · simp [hcd, show ¬(a = c ∧ a = d) from fun ⟨h, h'⟩ => hcd (h.symm.trans h'),
        show ¬(a = d ∧ a = c) from fun ⟨h, h'⟩ => hcd (h'.symm.trans h)]
  · by_cases hac : a = c
    · subst hac; rw [show (fun w : α → ℝ => w a * w b * w a * w d) =
        fun w => w a * w a * w b * w d by funext w; ring, hpair a b d]
      by_cases hbd : b = d
      · subst hbd; simp [hab]
      · simp [hab, hbd, show ¬(a = d ∧ b = a) from fun ⟨_, hba⟩ => hab hba.symm]
    · by_cases had : a = d
      · subst had; rw [show (fun w : α → ℝ => w a * w b * w c * w a) =
          fun w => w a * w a * w b * w c by funext w; ring, hpair a b c]
        by_cases hbc : b = c <;> simp [hab, hac, hbc]
      · rw [integral_pi_gaussianReal_unique_zero hab hac had]; simp [hab, hac, had]

end MeasureAndMoments

end Papers.arxiv_2404_00864
