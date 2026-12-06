module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v1),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Gauss--Markov and Aitken GLS Optimality

Finite-dimensional moment matrices, Gauss--Markov error assumptions (`IsGaussMarkovError`),
generalized least squares (`glsMatrix`, `glsEstimate`), and Aitken's BLUE optimality and
uniqueness theorems in the Loewner positive-semidefinite order (`MatrixOrder`), supporting the
univariate and multivariate linear regression modules of `arXiv:2401.08622`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder ProbabilityTheory

namespace Papers.arxiv_2401_08622

section EstimatorMoments

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Coordinatewise expectation vector of a vector-valued estimator `T : Ω → κ → ℝ`. -/
noncomputable def estimatorMean (P : Measure Ω) (T : Ω → κ → ℝ) : κ → ℝ :=
  fun j ↦ ∫ ω, T ω j ∂P

/-- Definitional unfolding of `estimatorMean`. -/
theorem estimatorMean_def :
    (estimatorMean : Measure Ω → (Ω → κ → ℝ) → κ → ℝ) = fun P T j ↦ ∫ ω, T ω j ∂P := by rfl

/-- Coordinatewise evaluation of `estimatorMean`. -/
@[simp, grind =]
theorem estimatorMean_apply (P : Measure Ω) (T : Ω → κ → ℝ) (j : κ) :
    estimatorMean P T j = ∫ ω, T ω j ∂P := by rfl

/-- Entrywise covariance matrix of a vector-valued estimator `T : Ω → κ → ℝ`. -/
noncomputable def estimatorCov (P : Measure Ω) (T : Ω → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ T ω i, fun ω ↦ T ω j; P]

/-- Definitional unfolding of `estimatorCov`. -/
theorem estimatorCov_def :
    (estimatorCov : Measure Ω → (Ω → κ → ℝ) → Matrix κ κ ℝ) =
      fun P T ↦ Matrix.of fun i j ↦ cov[fun ω ↦ T ω i, fun ω ↦ T ω j; P] := by rfl

/-- Entrywise evaluation of `estimatorCov`. -/
@[simp, grind =]
theorem estimatorCov_apply (P : Measure Ω) (T : Ω → κ → ℝ) (i j : κ) :
    estimatorCov P T i j = cov[fun ω ↦ T ω i, fun ω ↦ T ω j; P] := by rfl

/-- The covariance matrix `estimatorCov P T` is symmetric. -/
theorem isSymm_estimatorCov (P : Measure Ω) (T : Ω → κ → ℝ) : (estimatorCov P T).IsSymm := by
  ext i j
  simp [estimatorCov_apply, covariance_comm]

/-- For an $L^2$ random vector `T`, `estimatorCov P T` agrees with `TauCeti.covMatrix` of its
pushforward law on `EuclideanSpace ℝ κ`. -/
theorem estimatorCov_eq_covMatrix_map [Finite κ] {P : Measure Ω} {T : Ω → κ → ℝ}
    (hT : ∀ j, MemLp (fun ω ↦ T ω j) 2 P) :
    estimatorCov P T = TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (T ω))) := by
  cases nonempty_fintype κ
  have hTlp : MemLp (fun ω ↦ WithLp.toLp 2 (T ω)) 2 P := MemLp.of_eval_piLp hT
  have hmeas : AEMeasurable (fun ω ↦ WithLp.toLp 2 (T ω)) P :=
    hTlp.aestronglyMeasurable.aemeasurable
  ext i j
  rw [estimatorCov_apply, TauCeti.covMatrix_apply]
  have hci : AEStronglyMeasurable (fun z : EuclideanSpace ℝ κ ↦ z i)
      (P.map (fun ω ↦ WithLp.toLp 2 (T ω))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
  have hcj : AEStronglyMeasurable (fun z : EuclideanSpace ℝ κ ↦ z j)
      (P.map (fun ω ↦ WithLp.toLp 2 (T ω))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
  exact (covariance_map hci hcj hmeas).symm

/-- Raw second-moment matrix $(\mathbb{E}[u_i u_j])_{i, j \in \iota}$ of an error vector `u`. -/
noncomputable def errMomentMatrix (P : Measure Ω) (u : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, u ω i * u ω j ∂P

/-- Definitional unfolding of `errMomentMatrix`. -/
theorem errMomentMatrix_def :
    (errMomentMatrix : Measure Ω → (Ω → ι → ℝ) → Matrix ι ι ℝ) =
      fun P u ↦ Matrix.of fun i j ↦ ∫ ω, u ω i * u ω j ∂P := by rfl

/-- Entrywise evaluation of `errMomentMatrix`. -/
@[simp, grind =]
theorem errMomentMatrix_apply (P : Measure Ω) (u : Ω → ι → ℝ) (i j : ι) :
    errMomentMatrix P u i j = ∫ ω, u ω i * u ω j ∂P := by rfl

/-- Gauss--Markov second-moment assumptions on an error vector `u : Ω → ι → ℝ`:
each coordinate lies in $L^2(P)$, has zero mean, and has second-moment matrix $\sigma^2 V$. -/
structure IsGaussMarkovError (P : Measure Ω) (u : Ω → ι → ℝ) (σSq : ℝ)
    (V : Matrix ι ι ℝ) : Prop where
  memLp : ∀ i, MemLp (fun ω ↦ u ω i) 2 P
  mean_zero : ∀ i, ∫ ω, u ω i ∂P = 0
  errMomentMatrix_eq : errMomentMatrix P u = σSq • V

/-- Second moment of a linear combination $v^{\mathsf{T}} u$ under `IsGaussMarkovError`. -/
theorem integral_dotProduct_sq_of_isGaussMarkovError [Fintype ι] {P : Measure Ω}
    {u : Ω → ι → ℝ} {σSq : ℝ} {V : Matrix ι ι ℝ} (hGM : IsGaussMarkovError P u σSq V)
    (v : ι → ℝ) :
    ∫ ω, (v ⬝ᵥ u ω) ^ 2 ∂P = σSq * (v ⬝ᵥ (V *ᵥ v)) := by
  have hpt : (fun ω ↦ (v ⬝ᵥ u ω) ^ 2) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, (v i * v j) * (u ω i * u ω j) := by
    funext ω
    simp only [sq, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint : ∀ i j : ι, Integrable (fun ω ↦ (v i * v j) * (u ω i * u ω j)) P :=
    fun i j ↦ ((hGM.memLp i).integrable_mul (hGM.memLp j)).const_mul _
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  have hsum : (∑ i : ι, ∫ ω, ∑ j : ι, (v i * v j) * (u ω i * u ω j) ∂P) =
      ∑ i : ι, ∑ j : ι, (v i * v j) * (σSq * V i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    have hij := congr_fun (congr_fun hGM.errMomentMatrix_eq i) j
    simp only [errMomentMatrix_apply, Matrix.smul_apply, smul_eq_mul] at hij
    rw [hij]
  rw [hsum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end EstimatorMoments

section GLSAndAitken

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- Generalized least-squares precision inverse $(X^{\mathsf{T}} V^{-1} X)^{-1}$. -/
noncomputable def glsMatrix (X : Matrix ι κ ℝ) (V : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  (Xᵀ * V⁻¹ * X)⁻¹

/-- Definitional unfolding of `glsMatrix`. -/
theorem glsMatrix_def (X : Matrix ι κ ℝ) (V : Matrix ι ι ℝ) :
    glsMatrix X V = (Xᵀ * V⁻¹ * X)⁻¹ := by rfl

/-- Generalized least-squares estimator
$\hat{\theta}_{\mathrm{GLS}} = (X^{\mathsf{T}} V^{-1} X)^{-1} X^{\mathsf{T}} V^{-1} y$. -/
noncomputable def glsEstimate (X : Matrix ι κ ℝ) (V : Matrix ι ι ℝ) (y : ι → ℝ) : κ → ℝ :=
  glsMatrix X V *ᵥ (Xᵀ *ᵥ (V⁻¹ *ᵥ y))

/-- Definitional unfolding of `glsEstimate`. -/
theorem glsEstimate_def (X : Matrix ι κ ℝ) (V : Matrix ι ι ℝ) (y : ι → ℝ) :
    glsEstimate X V y = glsMatrix X V *ᵥ (Xᵀ *ᵥ (V⁻¹ *ᵥ y)) := by rfl

/-- For `V = 1`, `glsMatrix X 1` reduces to `(gramMatrix X)⁻¹`. -/
@[simp]
theorem glsMatrix_one (X : Matrix ι κ ℝ) : glsMatrix X 1 = (gramMatrix X)⁻¹ := by
  simp [glsMatrix_def, gramMatrix_def]

/-- For `V = 1`, `glsEstimate X 1 y` coincides with `multipleOlsEstimate X y`. -/
@[simp]
theorem glsEstimate_one_eq_multipleOlsEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    glsEstimate X 1 y = multipleOlsEstimate X y := by
  simp [glsEstimate_def, multipleOlsEstimate_def, glsMatrix_one]

omit [DecidableEq κ] in
private lemma posDef_transpose_mul_inv_mul {X : Matrix ι κ ℝ} {V : Matrix ι ι ℝ}
    (hV : V.PosDef) (hX : Function.Injective X.mulVec) :
    (Xᵀ * V⁻¹ * X).PosDef := by
  have hVi : V⁻¹.PosDef := hV.inv
  have hVi_symm : (V⁻¹)ᵀ = V⁻¹ := hVi.isHermitian
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hVi_symm,
      Matrix.mul_assoc]
  · have hXz : X *ᵥ z ≠ 0 := by
      intro h0
      exact hz (hX (by simpa [Matrix.mulVec_zero] using h0))
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hVi).2 hXz
    have hquad : star z ⬝ᵥ (Xᵀ * V⁻¹ * X) *ᵥ z = star (X *ᵥ z) ⬝ᵥ V⁻¹ *ᵥ (X *ᵥ z) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    exact hpos

private lemma glsLinearMap_mul_design {X : Matrix ι κ ℝ} {V : Matrix ι ι ℝ}
    (hV : V.PosDef) (hX : Function.Injective X.mulVec) :
    (glsMatrix X V * Xᵀ * V⁻¹) * X = 1 := by
  have hM : (Xᵀ * V⁻¹ * X).PosDef := posDef_transpose_mul_inv_mul hV hX
  have hunit : IsUnit (Xᵀ * V⁻¹ * X).det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  calc
    (glsMatrix X V * Xᵀ * V⁻¹) * X
        = (Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹ * X) := by
          simp only [glsMatrix_def, Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ hunit

private lemma glsLinearMap_mul_cov_mul_transpose {X : Matrix ι κ ℝ} {V : Matrix ι ι ℝ}
    (hV : V.PosDef) (hX : Function.Injective X.mulVec) :
    (glsMatrix X V * Xᵀ * V⁻¹) * V * (glsMatrix X V * Xᵀ * V⁻¹)ᵀ = glsMatrix X V := by
  have hVunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hM : (Xᵀ * V⁻¹ * X).PosDef := posDef_transpose_mul_inv_mul hV hX
  have hMunit : IsUnit (Xᵀ * V⁻¹ * X).det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hVsymm : Vᵀ = V := hV.isHermitian
  have hVisymm : (V⁻¹)ᵀ = V⁻¹ := by rw [Matrix.transpose_nonsing_inv, hVsymm]
  have hMsymm : (Xᵀ * V⁻¹ * X)ᵀ = Xᵀ * V⁻¹ * X := hM.isHermitian
  have hGsymm : (glsMatrix X V)ᵀ = glsMatrix X V := by
    rw [glsMatrix_def, Matrix.transpose_nonsing_inv, hMsymm]
  have htrans : (glsMatrix X V * Xᵀ * V⁻¹)ᵀ = V⁻¹ * X * glsMatrix X V := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hVisymm, Matrix.transpose_transpose,
      hGsymm, Matrix.mul_assoc]
  rw [htrans]
  calc
    glsMatrix X V * Xᵀ * V⁻¹ * V * (V⁻¹ * X * glsMatrix X V)
        = glsMatrix X V * Xᵀ * (V⁻¹ * V) * (V⁻¹ * X * glsMatrix X V) := by
          simp only [Matrix.mul_assoc]
    _ = glsMatrix X V * Xᵀ * (1 : Matrix ι ι ℝ) * (V⁻¹ * X * glsMatrix X V) := by
          rw [Matrix.nonsing_inv_mul _ hVunit]
    _ = ((Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹ * X)) * glsMatrix X V := by
          simp only [glsMatrix_def, Matrix.mul_one, Matrix.mul_assoc]
    _ = (1 : Matrix κ κ ℝ) * glsMatrix X V := by rw [Matrix.nonsing_inv_mul _ hMunit]
    _ = glsMatrix X V := Matrix.one_mul _

omit [DecidableEq ι] [DecidableEq κ] in
private lemma estimatorMean_affine_of_isGaussMarkovError {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} {u : Ω → ι → ℝ} {σSq : ℝ}
    {V : Matrix ι ι ℝ} (hGM : IsGaussMarkovError P u σSq V) (L : Matrix κ ι ℝ) (l : κ → ℝ)
    (θ : κ → ℝ) :
    estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ θ + u ω) + l) = (L * X) *ᵥ θ + l := by
  ext j
  rw [estimatorMean_apply]
  have hpt : (fun ω ↦ (L *ᵥ (X *ᵥ θ + u ω) + l) j) =
      fun ω ↦ ((L * X) *ᵥ θ + l) j + ∑ i : ι, L j i * u ω i := by
    funext ω
    simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    ring
  have hint : Integrable (fun ω ↦ ∑ i : ι, L j i * u ω i) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ ((hGM.memLp i).integrable one_le_two).const_mul _
  have hzero : ∫ ω, (∑ i : ι, L j i * u ω i) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((hGM.memLp i).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hGM.mean_zero i, mul_zero]
  rw [hpt, integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    hzero, add_zero]

omit [DecidableEq ι] in
private lemma unbiased_affine_iff_of_isGaussMarkovError {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} {u : Ω → ι → ℝ} {σSq : ℝ}
    {V : Matrix ι ι ℝ} (hGM : IsGaussMarkovError P u σSq V) (L : Matrix κ ι ℝ) (l : κ → ℝ) :
    (∀ θ' : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ θ' + u ω) + l) = θ') ↔
      L * X = 1 ∧ l = 0 := by
  constructor
  · intro hunb
    have hl : l = 0 := by
      have h0 := hunb 0
      rw [estimatorMean_affine_of_isGaussMarkovError hGM, Matrix.mulVec_zero, zero_add] at h0
      exact h0
    refine ⟨?_, hl⟩
    ext j k
    have hk := congr_fun (hunb (Pi.single k 1)) j
    rw [estimatorMean_affine_of_isGaussMarkovError hGM, hl, add_zero] at hk
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hk
  · rintro ⟨hLX, hl⟩ θ'
    rw [estimatorMean_affine_of_isGaussMarkovError hGM, hLX, hl, Matrix.one_mulVec, add_zero]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma estimatorCov_affine_of_isGaussMarkovError {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} {u : Ω → ι → ℝ} {σSq : ℝ}
    {V : Matrix ι ι ℝ} (hGM : IsGaussMarkovError P u σSq V) (L : Matrix κ ι ℝ) (l : κ → ℝ)
    (θ : κ → ℝ) :
    estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ θ + u ω) + l) = σSq • (L * V * Lᵀ) := by
  ext j k
  rw [estimatorCov_apply]
  have hmem (r : κ) : MemLp (fun ω ↦ (L *ᵥ u ω) r) 2 P := by
    simpa [Matrix.mulVec, dotProduct] using
      memLp_finsetSum Finset.univ fun i _ ↦ (hGM.memLp i).const_mul (L r i)
  have hmean0 (r : κ) : ∫ ω, (L *ᵥ u ω) r ∂P = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((hGM.memLp i).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hGM.mean_zero i, mul_zero]
  have hsplit (r : κ) : (fun ω ↦ (L *ᵥ (X *ᵥ θ + u ω) + l) r) =
      fun ω ↦ (L *ᵥ u ω) r + ((L * X) *ᵥ θ + l) r := by
    funext ω
    simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    ring
  rw [hsplit j, hsplit k, covariance_add_const_left ((hmem j).integrable one_le_two),
    covariance_add_const_right ((hmem k).integrable one_le_two),
    covariance_eq_sub (hmem j) (hmem k), hmean0 j, hmean0 k, mul_zero, sub_zero]
  simp only [Pi.mul_apply]
  have hpt : (fun ω ↦ (L *ᵥ u ω) j * (L *ᵥ u ω) k) =
      fun ω ↦ ∑ a : ι, ∑ b : ι, (L j a * L k b) * (u ω a * u ω b) := by
    funext ω
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hint (a b : ι) : Integrable (fun ω ↦ (L j a * L k b) * (u ω a * u ω b)) P :=
    ((hGM.memLp a).integrable_mul (hGM.memLp b)).const_mul _
  rw [hpt, integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hint a b]
  have hsum : (∑ a : ι, ∫ ω, ∑ b : ι, (L j a * L k b) * (u ω a * u ω b) ∂P) =
      ∑ a : ι, ∑ b : ι, (L j a * L k b) * (σSq * V a b) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦ hint a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul]
    have hab := congr_fun (congr_fun hGM.errMomentMatrix_eq a) b
    simp only [errMomentMatrix_apply, Matrix.smul_apply, smul_eq_mul] at hab
    rw [hab]
  rw [hsum]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Exact unbiasedness of the generalized least-squares estimator `glsEstimate X V`. -/
theorem estimatorMean_glsEstimate {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} {u : Ω → ι → ℝ} {σSq : ℝ} {V : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq V) (hV : V.PosDef) (hX : Function.Injective X.mulVec)
    (θ : κ → ℝ) :
    estimatorMean P (fun ω ↦ glsEstimate X V (X *ᵥ θ + u ω)) = θ := by
  have hrew : (fun ω ↦ glsEstimate X V (X *ᵥ θ + u ω)) =
      fun ω ↦ (glsMatrix X V * Xᵀ * V⁻¹) *ᵥ (X *ᵥ θ + u ω) + 0 := by
    funext ω
    simp [glsEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hrew, estimatorMean_affine_of_isGaussMarkovError hGM, glsLinearMap_mul_design hV hX,
    Matrix.one_mulVec, add_zero]

/-- Exact covariance matrix $\sigma^2 (X^{\mathsf{T}} V^{-1} X)^{-1}$ of `glsEstimate X V`. -/
theorem estimatorCov_glsEstimate {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} {u : Ω → ι → ℝ} {σSq : ℝ} {V : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq V) (hV : V.PosDef) (hX : Function.Injective X.mulVec)
    (θ : κ → ℝ) :
    estimatorCov P (fun ω ↦ glsEstimate X V (X *ᵥ θ + u ω)) = σSq • glsMatrix X V := by
  have hrew : (fun ω ↦ glsEstimate X V (X *ᵥ θ + u ω)) =
      fun ω ↦ (glsMatrix X V * Xᵀ * V⁻¹) *ᵥ (X *ᵥ θ + u ω) + 0 := by
    funext ω
    simp [glsEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hrew, estimatorCov_affine_of_isGaussMarkovError hGM,
    glsLinearMap_mul_cov_mul_transpose hV hX]

private lemma aitken_cov_diff {X : Matrix ι κ ℝ} {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) {L : Matrix κ ι ℝ} (hLX : L * X = 1) :
    let G := glsMatrix X V * Xᵀ * V⁻¹
    let D := L - G
    L * V * Lᵀ - glsMatrix X V = D * V * Dᵀ := by
  intro G D
  have hVunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hVsymm : Vᵀ = V := hV.isHermitian
  have hVisymm : (V⁻¹)ᵀ = V⁻¹ := by rw [Matrix.transpose_nonsing_inv, hVsymm]
  have hM : (Xᵀ * V⁻¹ * X).PosDef := posDef_transpose_mul_inv_mul hV hX
  have hMsymm : (Xᵀ * V⁻¹ * X)ᵀ = Xᵀ * V⁻¹ * X := hM.isHermitian
  have hGsymm : (glsMatrix X V)ᵀ = glsMatrix X V := by
    rw [glsMatrix_def, Matrix.transpose_nonsing_inv, hMsymm]
  have hGtrans : Gᵀ = V⁻¹ * X * glsMatrix X V := by
    dsimp [G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hVisymm, Matrix.transpose_transpose,
      hGsymm, Matrix.mul_assoc]
  have hDX : D * X = 0 := by
    dsimp [D]
    rw [Matrix.sub_mul, hLX, glsLinearMap_mul_design hV hX, sub_self]
  have hDVG : D * V * Gᵀ = 0 := by
    rw [hGtrans]
    calc
      D * V * (V⁻¹ * X * glsMatrix X V)
          = D * (V * V⁻¹) * X * glsMatrix X V := by simp only [Matrix.mul_assoc]
      _ = D * (1 : Matrix ι ι ℝ) * X * glsMatrix X V := by rw [Matrix.mul_nonsing_inv _ hVunit]
      _ = (D * X) * glsMatrix X V := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 0 := by rw [hDX, Matrix.zero_mul]
  have hGVD : G * V * Dᵀ = 0 := by
    have htr := congr_arg Matrix.transpose hDVG
    simpa [Matrix.transpose_mul, hVsymm, Matrix.mul_assoc] using htr
  have hL : L = G + D := (add_sub_cancel G L).symm
  have hGVG : G * V * Gᵀ = glsMatrix X V := glsLinearMap_mul_cov_mul_transpose hV hX
  calc
    L * V * Lᵀ - glsMatrix X V
        = (G + D) * V * (G + D)ᵀ - G * V * Gᵀ := by rw [hL, hGVG]
    _ = (G * V * Gᵀ + G * V * Dᵀ + D * V * Gᵀ + D * V * Dᵀ) - G * V * Gᵀ := by
          rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.add_mul]
          abel
    _ = D * V * Dᵀ := by rw [hGVD, hDVG, add_zero, add_zero, add_sub_cancel_left]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private lemma posSemidef_mul_posDef_mul_transpose [Finite κ] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (D : Matrix κ ι ℝ) : (D * V * Dᵀ).PosSemidef := by
  cases nonempty_fintype κ
  have hVsymm : Vᵀ = V := hV.isHermitian
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hVsymm,
      Matrix.mul_assoc]
  · have hquad : star z ⬝ᵥ (D * V * Dᵀ) *ᵥ z = star (Dᵀ *ᵥ z) ⬝ᵥ V *ᵥ (Dᵀ *ᵥ z) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hquad]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV.posSemidef).2 (Dᵀ *ᵥ z)

/-- Aitken's Gauss--Markov BLUE theorem: among all unbiased affine estimators
$L y + l$ of $\theta$, `glsEstimate X V` minimizes the covariance matrix in the Loewner order. -/
theorem aitken_gauss_markov_blue {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} {u : Ω → ι → ℝ} {σSq : ℝ} {V : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq V) (hσ : 0 ≤ σSq) (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) {L : Matrix κ ι ℝ} {l : κ → ℝ}
    (hunb : ∀ θ' : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ θ' + u ω) + l) = θ')
    (θ : κ → ℝ) :
    estimatorCov P (fun ω ↦ glsEstimate X V (X *ᵥ θ + u ω)) ≤
      estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ θ + u ω) + l) := by
  have hLX : L * X = 1 := ((unbiased_affine_iff_of_isGaussMarkovError hGM L l).mp hunb).1
  rw [estimatorCov_glsEstimate hGM hV hX θ, estimatorCov_affine_of_isGaussMarkovError hGM,
    Matrix.le_iff, ← smul_sub, aitken_cov_diff hV hX hLX]
  exact (posSemidef_mul_posDef_mul_transpose hV (L - glsMatrix X V * Xᵀ * V⁻¹)).smul hσ

/-- Uniqueness of the Aitken Gauss--Markov BLUE when `0 < σSq`. -/
theorem aitken_gauss_markov_blue_eq_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} {u : Ω → ι → ℝ} {σSq : ℝ} {V : Matrix ι ι ℝ}
    (hGM : IsGaussMarkovError P u σSq V) (hσ : 0 < σSq) (hV : V.PosDef)
    (hX : Function.Injective X.mulVec) (L : Matrix κ ι ℝ) (l : κ → ℝ) (θ : κ → ℝ) :
    ((∀ θ' : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ θ' + u ω) + l) = θ') ∧
      estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ θ + u ω) + l) =
        estimatorCov P (fun ω ↦ glsEstimate X V (X *ᵥ θ + u ω))) ↔
      L = glsMatrix X V * Xᵀ * V⁻¹ ∧ l = 0 := by
  set G : Matrix κ ι ℝ := glsMatrix X V * Xᵀ * V⁻¹
  constructor
  · rintro ⟨hunb, hcov⟩
    obtain ⟨hLX, hl⟩ := (unbiased_affine_iff_of_isGaussMarkovError hGM L l).mp hunb
    rw [estimatorCov_affine_of_isGaussMarkovError hGM,
      estimatorCov_glsEstimate hGM hV hX θ] at hcov
    have hdiff0 : σSq • (L * V * Lᵀ - glsMatrix X V) = 0 := by
      rw [smul_sub, hcov, sub_self]
    have hDVD : (L - G) * V * (L - G)ᵀ = 0 := by
      rw [← aitken_cov_diff hV hX hLX]
      exact (smul_eq_zero.mp hdiff0).resolve_left hσ.ne'
    have hD0 : L - G = 0 := by
      have hDt : ∀ z : κ → ℝ, (L - G)ᵀ *ᵥ z = 0 := fun z ↦ by
        by_contra hne
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hV).2 hne
        have hzero : star ((L - G)ᵀ *ᵥ z) ⬝ᵥ V *ᵥ ((L - G)ᵀ *ᵥ z) = 0 := by
          have hq : star z ⬝ᵥ ((L - G) * V * (L - G)ᵀ) *ᵥ z =
              star ((L - G)ᵀ *ᵥ z) ⬝ᵥ V *ᵥ ((L - G)ᵀ *ᵥ z) := by
            simp only [star_trivial]
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          rw [← hq, hDVD, Matrix.zero_mulVec, dotProduct_zero]
        linarith
      ext j i
      have hi := congr_fun (hDt (Pi.single j 1)) i
      simpa [Matrix.mulVec_single, Matrix.transpose_apply] using hi
    exact ⟨sub_eq_zero.mp hD0, hl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · exact (unbiased_affine_iff_of_isGaussMarkovError hGM G 0).mpr
        ⟨glsLinearMap_mul_design hV hX, rfl⟩
    · rw [estimatorCov_affine_of_isGaussMarkovError hGM,
        glsLinearMap_mul_cov_mul_transpose hV hX, estimatorCov_glsEstimate hGM hV hX θ]

end GLSAndAitken

end Papers.arxiv_2401_08622
