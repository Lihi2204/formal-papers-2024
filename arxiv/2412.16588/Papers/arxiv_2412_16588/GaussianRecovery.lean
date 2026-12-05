module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Boumediene Hamzi, Boya Hou,
   Houman Owhadi, Gabriele Santin, Umesh Vaidya, "Kernel Methods for the Approximation of the
   Eigenfunctions of the Koopman Operator", arXiv:2412.16588, https://arxiv.org/abs/2412.16588,
   DOI: https://doi.org/10.1016/j.physd.2025.134662. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.CovarianceRKHS
public import PaperLib.Statistics.GaussianProcess.Calibration
public import PaperLib.Statistics.GaussianProcess.Posterior
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Optimal Recovery in RKHS and Gaussian Process Representer Theorems

Formalizes Theorems 5 and 6
of Section 3.1 of `main_122024.tex` (`arXiv:2412.16588`):

1. **General Hilbert-space minimum-norm recovery**: feasibility, Pythagorean optimality, and
   existence/uniqueness of the minimum-norm interpolant subject to finitely many linearly
   independent continuous linear functional constraints (`minNorm_of_linearFunctionals`,
   `existsUnique_minNorm_of_linearFunctionals`).
2. **Banach / Cameron–Martin `CovarianceRKHS` recovery**: specialization to the Cameron–Martin
   space `ProbabilityTheory.CovarianceRKHS γ` of a centered Gaussian measure on a Banach space
   (`existsUnique_minNorm_covarianceRKHS`, `covarianceRKHSEmb_minNorm_eq`).
3. **Theorem 6 (Generalized Representer Theorem for Conditional Expectations)**: dual-pairing
   conditional expectation (`condExp_dual_pairing_representer`), full Banach-space Bochner
   conditional expectation via Hahn–Banach separability (`condExp_banach_representer`), and
   regular conditional Gaussian distribution (`condDistrib_dual_pairing_gaussian`).
4. **Theorem 5 (Optimal Recovery = Gaussian Conditional Mean)**: equivalence between the
   minimum-norm interpolant in `CovarianceRKHS γ` and the Gaussian conditional mean
   (`optimalRecovery_eq_gaussianCondMean`, `condExp_banach_eq_optimalRecovery`), together with the
   discrete-evaluation RKHS specialization for `gpPosteriorMean 0 k xs 0 y`
   (`gpPosteriorMean_eq_minNormInterpolant`).

## Source correspondence

* `main_122024.tex` (`arXiv:2412.16588`):
  * §3.1 Theorem 5, `L500-508`
  * §3.1 Theorem 6 and proof, `L512-531`

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory TopologicalSpace WithLp
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2412_16588

private lemma sum_mul_symm_eq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (a b : ι → ℝ) :
    ∑ i, (∑ j, a j * A j i) * b i = ∑ i, ∑ j, b i * A i j * a j := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply i j]
  ring

private lemma sum_mul_symm_dotProduct {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (a b : ι → ℝ) :
    ∑ i, ∑ j, (b i * A i j) * a j = ∑ j, a j * ∑ i, A j i * b i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.apply j i]
  ring

/-! ### 1. General Hilbert-space minimum-norm linear-functional recovery -/

section HilbertMinNorm

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Feasibility and Pythagorean optimality of the explicit Riesz-representer linear combination
`uStar = ∑ i, ∑ j, (y i * Θ⁻¹ i j) • v j` for `Φ : ι → StrongDual ℝ H` with positive-definite
Gram matrix `Θ_{i,j} = ⟪v i, v j⟫_ℝ`. -/
theorem minNorm_of_linearFunctionals [Fintype ι] [DecidableEq ι]
    (Φ : ι → StrongDual ℝ H) (y : ι → ℝ)
    (hΘ : (Matrix.of fun i j ↦ ⟪(toDual ℝ H).symm (Φ i),
      (toDual ℝ H).symm (Φ j)⟫_ℝ).PosDef) :
    let v : ι → H := fun i ↦ (toDual ℝ H).symm (Φ i)
    let Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ
    let uStar : H := ∑ i, ∑ j, (y i * Θ⁻¹ i j) • v j
    (∀ i, Φ i uStar = y i) ∧
      ∀ u : H, (∀ i, Φ i u = y i) → ‖u‖ ^ 2 = ‖uStar‖ ^ 2 + ‖u - uStar‖ ^ 2 := by
  intro v Θ uStar
  have hdet : IsUnit Θ.det := (Matrix.isUnit_iff_isUnit_det Θ).mp hΘ.isUnit
  have hfeas : ∀ k, Φ k uStar = y k := by
    intro k
    have hinner : Φ k uStar = ⟪v k, uStar⟫_ℝ :=
      (toDual_symm_apply (x := uStar) (y := Φ k)).symm
    rw [hinner]
    simp only [uStar, inner_sum, inner_smul_right]
    calc
      ∑ i, ∑ j, (y i * Θ⁻¹ i j) * ⟪v k, v j⟫_ℝ
          = ∑ i, y i * ∑ j, Θ⁻¹ i j * Θ j k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_assoc, real_inner_comm (v j) (v k)]
            rfl
      _ = ∑ i, y i * (Θ⁻¹ * Θ) i k := by simp [Matrix.mul_apply]
      _ = ∑ i, y i * (1 : Matrix ι ι ℝ) i k := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = y k := by simp [Matrix.one_apply]
  refine ⟨hfeas, fun u hu ↦ ?_⟩
  have horth_v : ∀ j, ⟪u - uStar, v j⟫_ℝ = 0 := fun j ↦ by
    rw [real_inner_comm, toDual_symm_apply, map_sub, hu j, hfeas j, sub_self]
  have horth : ⟪u - uStar, uStar⟫_ℝ = 0 := by
    simp only [uStar, inner_sum, inner_smul_right, horth_v, mul_zero, Finset.sum_const_zero]
  have hpyth := norm_add_sq_real uStar (u - uStar)
  rw [add_sub_cancel, real_inner_comm (u - uStar) uStar, horth, mul_zero, add_zero] at hpyth
  exact hpyth

/-- Any feasible minimum-norm vector under `Φ : ι → StrongDual ℝ H` with positive-definite Gram
matrix equals the explicit representer `∑ i, ∑ j, (y i * Θ⁻¹ i j) • v j`. -/
theorem eq_minNorm_of_linearFunctionals [Fintype ι] [DecidableEq ι]
    (Φ : ι → StrongDual ℝ H) (y : ι → ℝ)
    (hΘ : (Matrix.of fun i j ↦ ⟪(toDual ℝ H).symm (Φ i),
      (toDual ℝ H).symm (Φ j)⟫_ℝ).PosDef)
    {u : H} (hu_feas : ∀ i, Φ i u = y i)
    (hu_min : ∀ w : H, (∀ i, Φ i w = y i) → ‖u‖ ≤ ‖w‖) :
    u = ∑ i, ∑ j, (y i *
      (Matrix.of fun a b ↦ ⟪(toDual ℝ H).symm (Φ a),
        (toDual ℝ H).symm (Φ b)⟫_ℝ)⁻¹ i j) • (toDual ℝ H).symm (Φ j) := by
  obtain ⟨hfeas, hpyth⟩ := minNorm_of_linearFunctionals Φ y hΘ
  set v : ι → H := fun i ↦ (toDual ℝ H).symm (Φ i)
  set Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ
  set uStar : H := ∑ i, ∑ j, (y i * Θ⁻¹ i j) • v j
  have hle : ‖u‖ ≤ ‖uStar‖ := hu_min uStar hfeas
  have hsq_le : ‖u‖ ^ 2 ≤ ‖uStar‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg u) (norm_nonneg uStar)).mpr hle
  have hsq_eq : ‖u‖ ^ 2 = ‖uStar‖ ^ 2 + ‖u - uStar‖ ^ 2 := hpyth u hu_feas
  have hdiff_sq : ‖u - uStar‖ ^ 2 ≤ 0 := by linarith
  have hdiff_zero : ‖u - uStar‖ = 0 := by
    nlinarith [sq_nonneg ‖u - uStar‖, norm_nonneg (u - uStar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

/-- Existence and uniqueness of the minimum-norm element in a Hilbert space `H` satisfying
`∀ i, Φ i u = y i` when the Riesz-representer Gram matrix is positive definite. -/
theorem existsUnique_minNorm_of_linearFunctionals [Finite ι]
    (Φ : ι → StrongDual ℝ H) (y : ι → ℝ)
    (hΘ : (Matrix.of fun i j ↦ ⟪(toDual ℝ H).symm (Φ i),
      (toDual ℝ H).symm (Φ j)⟫_ℝ).PosDef) :
    ∃! u : H, (∀ i, Φ i u = y i) ∧ ∀ w : H, (∀ i, Φ i w = y i) → ‖u‖ ≤ ‖w‖ := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨hfeas, hpyth⟩ := minNorm_of_linearFunctionals Φ y hΘ
  set v : ι → H := fun i ↦ (toDual ℝ H).symm (Φ i)
  set Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ
  set uStar : H := ∑ i, ∑ j, (y i * Θ⁻¹ i j) • v j
  refine ⟨uStar, ⟨hfeas, fun w hw ↦ ?_⟩, fun u hu ↦ ?_⟩
  · have hsq : ‖uStar‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [hpyth w hw, sq_nonneg ‖w - uStar‖]
    exact (sq_le_sq₀ (norm_nonneg uStar) (norm_nonneg w)).mp hsq
  · exact eq_minNorm_of_linearFunctionals Φ y hΘ hu.1 hu.2

end HilbertMinNorm

/-! ### 2. Cameron–Martin `CovarianceRKHS` minimum-norm recovery -/

section CovarianceRKHSMinNorm

variable {B ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [MeasurableSpace B] [BorelSpace B]

private lemma gramMatrix_comp_covarianceRKHSEmb_eq {γ : Measure B}
    (h0 : ∫ b, b ∂γ = 0) (Φ : ι → StrongDual ℝ B) :
    (Matrix.of fun i j ↦
      ⟪(toDual ℝ (CovarianceRKHS γ)).symm ((Φ i).comp (covarianceRKHSEmb γ)),
       (toDual ℝ (CovarianceRKHS γ)).symm ((Φ j).comp (covarianceRKHSEmb γ))⟫_ℝ) =
      Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j)) := by
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, toDual_symm_comp_covarianceRKHSEmb,
    toDual_symm_comp_covarianceRKHSEmb, inner_toCovarianceRKHS_eq_covarianceBilinDual h0,
    apply_covarianceOp_comm γ (Φ j) (Φ i), apply_covarianceOp]

/-- Existence and uniqueness of the minimum-norm element in `CovarianceRKHS γ` satisfying
`∀ i, Φ i (covarianceRKHSEmb γ u) = y i` when `Θ_{i,j} = Φ_i(covarianceOp γ Φ_j)` is positive
definite. -/
theorem existsUnique_minNorm_covarianceRKHS [Finite ι] {γ : Measure B} (h0 : ∫ b, b ∂γ = 0)
    (Φ : ι → StrongDual ℝ B) (y : ι → ℝ)
    (hΘ : (Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))).PosDef) :
    ∃! u : CovarianceRKHS γ, (∀ i, Φ i (covarianceRKHSEmb γ u) = y i) ∧
      ∀ w : CovarianceRKHS γ, (∀ i, Φ i (covarianceRKHSEmb γ w) = y i) → ‖u‖ ≤ ‖w‖ := by
  let Ψ : ι → StrongDual ℝ (CovarianceRKHS γ) := fun i ↦ (Φ i).comp (covarianceRKHSEmb γ)
  have hΨ : (Matrix.of fun i j ↦
      ⟪(toDual ℝ (CovarianceRKHS γ)).symm (Ψ i),
       (toDual ℝ (CovarianceRKHS γ)).symm (Ψ j)⟫_ℝ).PosDef := by
    simpa only [Ψ, gramMatrix_comp_covarianceRKHSEmb_eq h0 Φ] using hΘ
  simpa only [Ψ, ContinuousLinearMap.comp_apply] using
    existsUnique_minNorm_of_linearFunctionals Ψ y hΨ

/-- Formula for the embedded minimum-norm element in `CovarianceRKHS γ`: its canonical embedding
into `B` equals `∑ i, ∑ j, (y i * Θ⁻¹ i j) • covarianceOp γ (Φ j)`. -/
theorem covarianceRKHSEmb_minNorm_eq [Fintype ι] [DecidableEq ι]
    {γ : Measure B} (h0 : ∫ b, b ∂γ = 0)
    (Φ : ι → StrongDual ℝ B) (y : ι → ℝ)
    (hΘ : (Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))).PosDef)
    {uStar : CovarianceRKHS γ} (hu_feas : ∀ i, Φ i (covarianceRKHSEmb γ uStar) = y i)
    (hu_min : ∀ w : CovarianceRKHS γ,
      (∀ i, Φ i (covarianceRKHSEmb γ w) = y i) → ‖uStar‖ ≤ ‖w‖) :
    let Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))
    covarianceRKHSEmb γ uStar = ∑ i, ∑ j, (y i * Θ⁻¹ i j) • covarianceOp γ (Φ j) := by
  intro Θ
  let Ψ : ι → StrongDual ℝ (CovarianceRKHS γ) := fun i ↦ (Φ i).comp (covarianceRKHSEmb γ)
  have hΨ : (Matrix.of fun i j ↦
      ⟪(toDual ℝ (CovarianceRKHS γ)).symm (Ψ i),
       (toDual ℝ (CovarianceRKHS γ)).symm (Ψ j)⟫_ℝ).PosDef := by
    simpa only [Ψ, gramMatrix_comp_covarianceRKHSEmb_eq h0 Φ] using hΘ
  have hu_eq := eq_minNorm_of_linearFunctionals Ψ y hΨ
    (fun i ↦ hu_feas i) (fun w hw ↦ hu_min w hw)
  dsimp only [Ψ] at hu_eq
  rw [gramMatrix_comp_covarianceRKHSEmb_eq h0 Φ] at hu_eq
  simp only [toDual_symm_comp_covarianceRKHSEmb] at hu_eq
  rw [hu_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, covarianceRKHSEmb_toCovarianceRKHS_eq_covarianceOp h0]

end CovarianceRKHSMinNorm

private def dualJointCov {B ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] (γ : Measure B) (ψ : StrongDual ℝ B) (Φ : ι → StrongDual ℝ B) :
    Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ :=
  let χ : Fin 1 ⊕ ι → StrongDual ℝ B := Sum.elim (fun _ ↦ ψ) Φ
  Matrix.of fun a b ↦ χ a (covarianceOp γ (χ b))

private lemma dualJointCov_posSemidef {B ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [MeasurableSpace B] [BorelSpace B] [Finite ι]
    {γ : Measure B} (h0 : ∫ b, b ∂γ = 0)
    (ψ : StrongDual ℝ B) (Φ : ι → StrongDual ℝ B) :
    (dualJointCov γ ψ Φ).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let χ : Fin 1 ⊕ ι → StrongDual ℝ B := Sum.elim (fun _ ↦ ψ) Φ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext a b
    simp only [dualJointCov, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact apply_covarianceOp_comm γ (χ a) (χ b)
  · have hentry : ∀ a b, dualJointCov γ ψ Φ a b =
        ⟪toCovarianceRKHS γ (χ a), toCovarianceRKHS γ (χ b)⟫_ℝ := fun a b ↦ by
      rw [inner_toCovarianceRKHS_eq_covarianceBilinDual h0, ← apply_covarianceOp]
      exact apply_covarianceOp_comm γ (χ b) (χ a)
    have hsq : star x ⬝ᵥ dualJointCov γ ψ Φ *ᵥ x =
        ‖∑ a, x a • toCovarianceRKHS γ (χ a)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, star_trivial, inner_sum, real_inner_smul_left,
        real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hentry a b]
      ring
    rw [hsq]
    exact sq_nonneg _

private lemma gaussianCondMean_dualJointCov_zero {B ι : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [MeasurableSpace B] [Fintype ι] [DecidableEq ι]
    {γ : Measure B} (Φ : ι → StrongDual ℝ B)
    (ψ : StrongDual ℝ B) (hΘ : (Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))).PosDef)
    (y : EuclideanSpace ℝ ι) :
    let Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))
    (EuclideanSpace.gaussianCondMean (0 : EuclideanSpace ℝ (Fin 1 ⊕ ι))
      (dualJointCov γ ψ Φ) y) 0 =
      ∑ i, ∑ j, y i * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j)) := by
  intro Θ
  have hS22 : ((dualJointCov γ ψ Φ).submatrix Sum.inr Sum.inr).PosDef := by
    simpa only [show (dualJointCov γ ψ Φ).submatrix Sum.inr Sum.inr = Θ from rfl] using hΘ
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS22 y]
  simp only [map_zero, Prod.fst_zero, Prod.snd_zero, zero_add, sub_zero,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, Matrix.mul_apply, dualJointCov, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, WithLp.ofLp_toLp]
  exact sum_mul_symm_eq hΘ.inv.isHermitian (fun j ↦ ψ (covarianceOp γ (Φ j))) y

/-! ### 3. Theorem 6: Generalized representer theorem for Gaussian conditional expectations -/

section GaussianRepresenter

variable {B Ω ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [MeasurableSpace B] [BorelSpace B] [SeparableSpace B]
  [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]

private lemma hasLaw_dualJointVec {γ : Measure B} [IsGaussian γ] (h0 : ∫ b, b ∂γ = 0)
    {ξ : Ω → B} (hξ : HasLaw ξ γ P) (ψ : StrongDual ℝ B) (Φ : ι → StrongDual ℝ B) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ ψ (ξ ω)) (fun i ↦ Φ i (ξ ω))))
      (multivariateGaussian 0 (dualJointCov γ ψ Φ)) P := by
  let _ : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  let χ : Fin 1 ⊕ ι → StrongDual ℝ B := Sum.elim (fun _ ↦ ψ) Φ
  let eLp : (Fin 1 ⊕ ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ ι) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 ⊕ ι ↦ ℝ).symm
  let L : B →L[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ ι) :=
    eLp.toContinuousLinearMap.comp (ContinuousLinearMap.pi χ)
  let Z : Ω → EuclideanSpace ℝ (Fin 1 ⊕ ι) :=
    fun ω ↦ WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ ψ (ξ ω)) (fun i ↦ Φ i (ξ ω)))
  have hZ_eq : Z = L ∘ ξ := by
    ext ω (k | i) <;> rfl
  have hZ_gauss : HasGaussianLaw Z P := by
    rw [hZ_eq]
    exact hξ.hasGaussianLaw.map L
  have hS_psd : (dualJointCov γ ψ Φ).PosSemidef := dualJointCov_posSemidef h0 ψ Φ
  refine ⟨hZ_gauss.aemeasurable, ?_⟩
  have _ : IsGaussian (P.map Z) := hZ_gauss.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [integral_map hZ_gauss.aemeasurable (f := fun u : EuclideanSpace ℝ (Fin 1 ⊕ ι) ↦ u)
      (by fun_prop)]
    ext a
    have hproj := (EuclideanSpace.proj a).integral_comp_comm hZ_gauss.integrable
    have hcoord : (fun ω ↦ (Z ω) a) = fun ω ↦ χ a (ξ ω) := by
      ext ω; rcases a with _ | i <;> rfl
    have hmean_a : ∫ ω, χ a (ξ ω) ∂P = 0 := by
      rw [show (fun ω ↦ χ a (ξ ω)) = χ a ∘ ξ from rfl,
        hξ.integral_comp (χ a).continuous.aestronglyMeasurable,
        (χ a).integral_comp_id_comm IsGaussian.integrable_id, h0, map_zero]
    simpa [EuclideanSpace.proj, hcoord, hmean_a] using hproj.symm
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin 1 ⊕ ι) ℝ).toBasis
      fun a b ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS_psd,
      covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
        (Measurable.aestronglyMeasurable (by fun_prop)) hZ_gauss.aemeasurable]
    have hcoord (c : Fin 1 ⊕ ι) :
        (fun u : EuclideanSpace ℝ (Fin 1 ⊕ ι) ↦
          ⟪(EuclideanSpace.basisFun (Fin 1 ⊕ ι) ℝ).toBasis c, u⟫_ℝ) ∘ Z =
          χ c ∘ ξ := by
      ext ω
      simp only [Function.comp_apply, PiLp.inner_apply, EuclideanSpace.basisFun_toBasis]
      rcases c with _ | i <;> simp [Z, χ]
    rw [hcoord a, hcoord b,
      hξ.covariance_comp (χ a).continuous.aemeasurable (χ b).continuous.aemeasurable,
      ← covarianceBilinDual_eq_covariance (IsGaussian.memLp_id γ 2 ENNReal.ofNat_ne_top),
      ← apply_covarianceOp γ (χ a) (χ b), apply_covarianceOp_comm γ (χ a) (χ b)]
    simp [dualJointCov, χ]

/-- **Theorem 6 (dual-pairing form)**: for a centered Gaussian random element `ξ` in a separable
Banach space `B` and `Φ : ι → StrongDual ℝ B` with positive-definite covariance Gram matrix
`Θ_{i,j} = Φ_i(covarianceOp γ Φ_j)`, the conditional expectation of `ψ(ξ)` given `Φ(ξ)` equals
`∑ i, ∑ j, Φ_i(ξ) * Θ⁻¹_{i,j} * ψ(covarianceOp γ Φ_j)` almost surely. -/
theorem condExp_dual_pairing_representer {γ : Measure B} [IsGaussian γ] (h0 : ∫ b, b ∂γ = 0)
    {ξ : Ω → B} (hξm : Measurable ξ) (hξ : HasLaw ξ γ P)
    (Φ : ι → StrongDual ℝ B) (ψ : StrongDual ℝ B)
    (hΘ : (Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))).PosDef) :
    let obs : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 fun i ↦ Φ i (ξ ω)
    let mObs : MeasurableSpace Ω := MeasurableSpace.comap obs inferInstance
    let Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))
    P[fun ω ↦ ψ (ξ ω) | mObs] =ᵐ[P]
      fun ω ↦ ∑ i, ∑ j, Φ i (ξ ω) * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j)) := by
  intro obs
  dsimp only
  set Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))
  let _ : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ (Fin 1 ⊕ ι) :=
    fun ω ↦ WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ ψ (ξ ω)) (fun i ↦ Φ i (ξ ω)))
  let S := dualJointCov γ ψ Φ
  have hZ : HasLaw Z (multivariateGaussian 0 S) P := hasLaw_dualJointVec h0 hξ ψ Φ
  have hindep_vec := hZ.indepFun_gaussianResidual
  have hS22 : S.submatrix Sum.inr Sum.inr = Θ := by
    ext i j; rfl
  let R : Ω → ℝ := fun ω ↦ ψ (ξ ω) - ∑ i, ∑ j, Φ i (ξ ω) * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j))
  have hR_eq : R = (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 -
        (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 1 ⊕ ι))).1 -
        (S.submatrix Sum.inl Sum.inr *
          (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
            ((EuclideanSpace.sumEquivProd (Z ω)).2 -
              (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 1 ⊕ ι))).2)) := by
    ext ω
    simp only [Function.comp_apply, map_zero, Prod.fst_zero, Prod.snd_zero, PiLp.sub_apply,
      sub_zero, hS22, Matrix.covariancePseudoInverse_of_posDef hΘ]
    have hZ1 : (EuclideanSpace.sumEquivProd (Z ω)).1 0 = ψ (ξ ω) := rfl
    have hZ2 : (EuclideanSpace.sumEquivProd (Z ω)).2 = obs ω := by
      ext i; rfl
    rw [hZ1, hZ2]
    have hlin : ((S.submatrix Sum.inl Sum.inr * Θ⁻¹).toEuclideanLin (obs ω)) 0 =
        ∑ i, ∑ j, Φ i (ξ ω) * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j)) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, Matrix.mul_apply, S, dualJointCov, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, WithLp.ofLp_toLp]
      exact sum_mul_symm_eq hΘ.inv.isHermitian
        (fun j ↦ ψ (covarianceOp γ (Φ j))) (fun i ↦ Φ i (ξ ω))
    rw [hlin]
  have hobs_eq : obs = fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2 := by
    ext ω i; rfl
  have hindep : IndepFun R obs P := by
    rw [hR_eq, hobs_eq]
    exact hindep_vec.comp (by fun_prop) measurable_id
  have hobs_meas : Measurable obs :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm.continuous.measurable).comp
      (Measurable.of_eval fun i ↦ (Φ i).continuous.measurable.comp hξm)
  have hR_meas : Measurable R := by
    refine ((ψ.continuous.measurable.comp hξm).sub ?_)
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact (((Φ i).continuous.measurable.comp hξm).mul measurable_const).mul measurable_const
  have hcond_indep : P[R | MeasurableSpace.comap obs inferInstance] =ᵐ[P] fun _ ↦ ∫ ω, R ω ∂P :=
    condExp_indep_eq hR_meas.comap_le hobs_meas.comap_le
      (Measurable.of_comap_le le_rfl).stronglyMeasurable ((IndepFun_iff_Indep R obs P).mp hindep)
  have hint_dual : ∀ χ : StrongDual ℝ B, Integrable (fun ω ↦ χ (ξ ω)) P := fun χ ↦
    hξ.integrable_comp (IsGaussian.integrable_dual γ χ)
  have hmean_dual : ∀ χ : StrongDual ℝ B, ∫ ω, χ (ξ ω) ∂P = 0 := fun χ ↦ by
    rw [show (fun ω ↦ χ (ξ ω)) = χ ∘ ξ from rfl,
      hξ.integral_comp χ.continuous.aestronglyMeasurable,
      χ.integral_comp_id_comm IsGaussian.integrable_id, h0, map_zero]
  have hR_mean : ∫ ω, R ω ∂P = 0 := by
    have hint_sum : Integrable
        (fun ω ↦ ∑ i, ∑ j, Φ i (ξ ω) * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j))) P := by
      refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
      simpa only [mul_assoc] using (hint_dual (Φ i)).mul_const _
    rw [integral_sub (hint_dual ψ) hint_sum, hmean_dual ψ, zero_sub,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ by
        simpa only [mul_assoc] using (hint_dual (Φ i)).mul_const _]
    simp only [neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ by
      simpa only [mul_assoc] using (hint_dual (Φ i)).mul_const _]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [mul_assoc, integral_mul_const, hmean_dual (Φ i), zero_mul]
  have hcondR_zero : P[R | MeasurableSpace.comap obs inferInstance] =ᵐ[P] 0 := by
    filter_upwards [hcond_indep] with ω hω
    simpa [hR_mean] using hω
  let G : Ω → ℝ := fun ω ↦ ∑ i, ∑ j, Φ i (ξ ω) * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j))
  have hG_sm : StronglyMeasurable[MeasurableSpace.comap obs inferInstance] G := by
    let g : EuclideanSpace ℝ ι → ℝ :=
      fun z ↦ ∑ i, ∑ j, z i * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j))
    have hg : Continuous g := by fun_prop
    have hG_eq : G = g ∘ obs := by
      ext ω
      simp only [Function.comp_apply, G, g, obs]
    rw [hG_eq]
    exact hg.stronglyMeasurable.comp_measurable (Measurable.of_comap_le (f := obs) le_rfl)
  have hG_int : Integrable G P := by
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    simpa only [mul_assoc] using (hint_dual (Φ i)).mul_const _
  have hcond_sub : P[R | MeasurableSpace.comap obs inferInstance] =ᵐ[P]
      P[fun ω ↦ ψ (ξ ω) | MeasurableSpace.comap obs inferInstance] -
        P[G | MeasurableSpace.comap obs inferInstance] :=
    condExp_sub (hint_dual ψ) hG_int (MeasurableSpace.comap obs inferInstance)
  have hcond_G : P[G | MeasurableSpace.comap obs inferInstance] = G :=
    condExp_of_stronglyMeasurable hobs_meas.comap_le hG_sm hG_int
  filter_upwards [hcondR_zero, hcond_sub] with ω h0ω hsubω
  have hdiff : P[fun ω ↦ ψ (ξ ω) | MeasurableSpace.comap obs inferInstance] ω - G ω = 0 := by
    simpa [hcond_G, Pi.sub_apply] using hsubω.symm.trans h0ω
  exact sub_eq_zero.mp hdiff

/-- **Theorem 6 (generalized representer formula in `B`)**: for a centered Gaussian random element
`ξ` in a separable Banach space `B` and `Φ : ι → StrongDual ℝ B` with positive-definite covariance
Gram matrix `Θ`, the Bochner conditional expectation `P[ξ | mObs]` equals
`∑ i, ∑ j, (Φ_i(ξ) * Θ⁻¹_{i,j}) • covarianceOp γ Φ_j` almost surely. -/
theorem condExp_banach_representer {γ : Measure B} [IsGaussian γ] (h0 : ∫ b, b ∂γ = 0)
    {ξ : Ω → B} (hξm : Measurable ξ) (hξ : HasLaw ξ γ P)
    (Φ : ι → StrongDual ℝ B)
    (hΘ : (Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))).PosDef) :
    let obs : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 fun i ↦ Φ i (ξ ω)
    let mObs : MeasurableSpace Ω := MeasurableSpace.comap obs inferInstance
    let Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))
    P[ξ | mObs] =ᵐ[P]
      fun ω ↦ ∑ i, ∑ j, (Φ i (ξ ω) * Θ⁻¹ i j) • covarianceOp γ (Φ j) := by
  intro obs
  dsimp only
  set Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))
  let rhs : Ω → B := fun ω ↦ ∑ i, ∑ j, (Φ i (ξ ω) * Θ⁻¹ i j) • covarianceOp γ (Φ j)
  have hξ_int : Integrable ξ P := hξ.hasGaussianLaw.integrable
  have h_dual : ∀ ψ : StrongDual ℝ B, ∀ᵐ ω ∂P,
      ψ (P[ξ | MeasurableSpace.comap obs inferInstance] ω) = ψ (rhs ω) := by
    intro ψ
    have hcomm := ψ.comp_condExp_comm (m := MeasurableSpace.comap obs inferInstance) hξ_int
    have hrep := condExp_dual_pairing_representer h0 hξm hξ Φ ψ hΘ
    filter_upwards [hcomm, hrep] with ω h1 h2
    have hψ_rhs : ψ (rhs ω) = ∑ i, ∑ j, Φ i (ξ ω) * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j)) := by
      simp only [rhs, map_sum, map_smul, smul_eq_mul]
    calc
      ψ (P[ξ | MeasurableSpace.comap obs inferInstance] ω) =
          (ψ ∘ P[ξ | MeasurableSpace.comap obs inferInstance]) ω := rfl
      _ = P[ψ ∘ ξ | MeasurableSpace.comap obs inferInstance] ω := h1
      _ = ∑ i, ∑ j, Φ i (ξ ω) * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j)) := h2
      _ = ψ (rhs ω) := hψ_rhs.symm
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense B
  have _ : Countable s := hs_count.to_subtype
  choose ψs hψs_norm hψs_val using fun d : s ↦ exists_dual_vector'' ℝ (d : B)
  have h_all : ∀ᵐ ω ∂P, ∀ d : s,
      ψs d (P[ξ | MeasurableSpace.comap obs inferInstance] ω) = ψs d (rhs ω) :=
    ae_all_iff.mpr fun d ↦ h_dual (ψs d)
  filter_upwards [h_all] with ω hω
  by_contra hne
  set x : B := P[ξ | MeasurableSpace.comap obs inferInstance] ω - rhs ω
  have hx_ne : x ≠ 0 := sub_ne_zero.mpr hne
  have hx_pos : 0 < ‖x‖ / 2 := half_pos (norm_pos_iff.mpr hx_ne)
  obtain ⟨d, hd_mem, hd_dist⟩ :=
    Metric.mem_closure_iff.mp (hs_dense.closure_eq ▸ Set.mem_univ x) (‖x‖ / 2) hx_pos
  have hψx : ψs ⟨d, hd_mem⟩ x = 0 := by
    simp only [x, map_sub, hω ⟨d, hd_mem⟩, sub_self]
  have hd_le : ‖d‖ ≤ ‖x - d‖ := by
    have h1 : ‖d‖ = ψs ⟨d, hd_mem⟩ (d - x) := by
      rw [map_sub, hψx, sub_zero]
      exact (hψs_val ⟨d, hd_mem⟩).symm
    have h2 : ψs ⟨d, hd_mem⟩ (d - x) ≤ ‖ψs ⟨d, hd_mem⟩‖ * ‖d - x‖ :=
      (Real.le_norm_self _).trans ((ψs ⟨d, hd_mem⟩).le_opNorm _)
    have h3 : ‖ψs ⟨d, hd_mem⟩‖ * ‖d - x‖ ≤ 1 * ‖d - x‖ :=
      mul_le_mul_of_nonneg_right (hψs_norm ⟨d, hd_mem⟩) (norm_nonneg _)
    rw [h1]
    simpa [norm_sub_rev] using h2.trans h3
  have htri : ‖x‖ ≤ ‖d‖ + ‖x - d‖ := by
    simpa [add_comm] using norm_le_norm_add_norm_sub' x d
  rw [dist_eq_norm] at hd_dist
  linarith

/-- **Theorem 6 (regular conditional distribution)**: for any `ψ : StrongDual ℝ B`, the regular
conditional distribution `condDistrib (fun ω ↦ toLp 2 (fun _ : Fin 1 ↦ ψ (ξ ω))) obs P` agrees
`P.map obs`-a.e. with `EuclideanSpace.gaussianCondKernel 0 S`, whose conditional mean at
`y : EuclideanSpace ℝ ι` has `0`-th coordinate `∑ i, ∑ j, y i * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j))`.
-/
theorem condDistrib_dual_pairing_gaussian [IsFiniteMeasure P] {γ : Measure B} [IsGaussian γ]
    (h0 : ∫ b, b ∂γ = 0) {ξ : Ω → B} (hξ : HasLaw ξ γ P) (Φ : ι → StrongDual ℝ B)
    (ψ : StrongDual ℝ B) (hΘ : (Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))).PosDef) :
    let obs : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 fun i ↦ Φ i (ξ ω)
    let Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))
    let S : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ :=
      Matrix.of fun a b ↦ Sum.elim (fun _ ↦ ψ) Φ a (covarianceOp γ (Sum.elim (fun _ ↦ ψ) Φ b))
    condDistrib (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ψ (ξ ω))) obs P =ᵐ[P.map obs]
      EuclideanSpace.gaussianCondKernel 0 S ∧
      ∀ y : EuclideanSpace ℝ ι,
        (EuclideanSpace.gaussianCondMean (0 : EuclideanSpace ℝ (Fin 1 ⊕ ι)) S y) 0 =
          ∑ i, ∑ j, y i * Θ⁻¹ i j * ψ (covarianceOp γ (Φ j)) := by
  intro obs Θ S
  let _ : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ (Fin 1 ⊕ ι) :=
    fun ω ↦ WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ ψ (ξ ω)) (fun i ↦ Φ i (ξ ω)))
  have hZ : HasLaw Z (multivariateGaussian 0 S) P := hasLaw_dualJointVec h0 hξ ψ Φ
  have hS_psd : S.PosSemidef := dualJointCov_posSemidef h0 ψ Φ
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian Z 0 hZ hS_psd
  have hZ1 : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1) =
      fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ψ (ξ ω)) := by
    ext ω i; rfl
  have hZ2 : (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) = obs := by
    ext ω i; rfl
  rw [hZ1, hZ2] at hcd
  exact ⟨hcd, fun y ↦ gaussianCondMean_dualJointCov_zero Φ ψ hΘ y⟩

end GaussianRepresenter

/-! ### 4. Theorem 5: Optimal recovery equals Gaussian conditional mean and GP posterior mean -/

section OptimalRecoveryBridge

/-- **Theorem 5 (Cameron–Martin optimal recovery = Gaussian conditional mean)**: for a centered
Gaussian measure `γ` on a separable Banach space `B`, any minimum-norm element `uStar` in
`CovarianceRKHS γ` satisfying `∀ i, Φ i (covarianceRKHSEmb γ uStar) = y i` embeds to the Gaussian
conditional mean vector `∑ i, ∑ j, (y i * Θ⁻¹ i j) • covarianceOp γ (Φ j)`, and for every
`ψ : StrongDual ℝ B`, `ψ (covarianceRKHSEmb γ uStar)` equals the conditional Gaussian mean of
`ψ(ξ)` given `Φ(ξ) = y`. -/
theorem optimalRecovery_eq_gaussianCondMean {B ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [MeasurableSpace B] [BorelSpace B] [Fintype ι] [DecidableEq ι]
    {γ : Measure B} (h0 : ∫ b, b ∂γ = 0) (Φ : ι → StrongDual ℝ B) (y : ι → ℝ)
    (hΘ : (Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))).PosDef)
    {uStar : CovarianceRKHS γ} (hu_feas : ∀ i, Φ i (covarianceRKHSEmb γ uStar) = y i)
    (hu_min : ∀ w : CovarianceRKHS γ,
      (∀ i, Φ i (covarianceRKHSEmb γ w) = y i) → ‖uStar‖ ≤ ‖w‖) :
    let Θ : Matrix ι ι ℝ := Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))
    covarianceRKHSEmb γ uStar = ∑ i, ∑ j, (y i * Θ⁻¹ i j) • covarianceOp γ (Φ j) ∧
      ∀ ψ : StrongDual ℝ B,
        let S : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ :=
          Matrix.of fun a b ↦
            Sum.elim (fun _ ↦ ψ) Φ a (covarianceOp γ (Sum.elim (fun _ ↦ ψ) Φ b))
        ψ (covarianceRKHSEmb γ uStar) =
          (EuclideanSpace.gaussianCondMean (0 : EuclideanSpace ℝ (Fin 1 ⊕ ι)) S
            (WithLp.toLp 2 y)) 0 := by
  intro Θ
  have hemb := covarianceRKHSEmb_minNorm_eq h0 Φ y hΘ hu_feas hu_min
  refine ⟨hemb, fun ψ ↦ ?_⟩
  intro S'
  rw [hemb, map_sum, show S' = dualJointCov γ ψ Φ from rfl,
    gaussianCondMean_dualJointCov_zero Φ ψ hΘ (WithLp.toLp 2 y)]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- **Theorem 5 (pathwise conditional-expectation form)**: almost surely in `ω`, the Bochner
conditional expectation `P[ξ | mObs] ω` equals the embedded minimum-norm interpolant
`covarianceRKHSEmb γ u` of the observation vector `i ↦ Φ i (ξ ω)`. -/
theorem condExp_banach_eq_optimalRecovery {B Ω ι : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] [MeasurableSpace B] [BorelSpace B] [SeparableSpace B]
    [MeasurableSpace Ω] {P : Measure Ω} [Finite ι]
    {γ : Measure B} [IsGaussian γ] (h0 : ∫ b, b ∂γ = 0)
    {ξ : Ω → B} (hξm : Measurable ξ) (hξ : HasLaw ξ γ P) (Φ : ι → StrongDual ℝ B)
    (hΘ : (Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))).PosDef) :
    let obs : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 fun i ↦ Φ i (ξ ω)
    let mObs : MeasurableSpace Ω := MeasurableSpace.comap obs inferInstance
    ∀ᵐ ω ∂P, ∀ u : CovarianceRKHS γ,
      (∀ i, Φ i (covarianceRKHSEmb γ u) = Φ i (ξ ω)) →
      (∀ w : CovarianceRKHS γ,
        (∀ i, Φ i (covarianceRKHSEmb γ w) = Φ i (ξ ω)) → ‖u‖ ≤ ‖w‖) →
      P[ξ | mObs] ω = covarianceRKHSEmb γ u := by
  classical
  let _ := Fintype.ofFinite ι
  intro obs
  dsimp only
  filter_upwards [condExp_banach_representer h0 hξm hξ Φ hΘ] with ω hω u hu_feas hu_min
  rw [hω, covarianceRKHSEmb_minNorm_eq h0 Φ (fun i ↦ Φ i (ξ ω)) hΘ hu_feas hu_min]

section DiscreteRKHS

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

private lemma toDual_symm_rkhs_eval (x : X) :
    (toDual ℝ H).symm (RKHS.eval H x) = RKHS.kerFun H x 1 := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [toDual_symm_apply, RKHS.eval_apply, RKHS.kerFun_inner]
  simp

private lemma rkhs_kernel_symm (x y : X) :
    RKHS.kernel H x y 1 = RKHS.kernel H y x 1 := by
  have h1 : RKHS.kernel H x y 1 = ⟪RKHS.kernel H x y 1, (1 : ℝ)⟫_ℝ := by simp
  have h2 : RKHS.kernel H y x 1 = ⟪RKHS.kernel H y x 1, (1 : ℝ)⟫_ℝ := by simp
  rw [h1, h2, RKHS.kernel_inner, RKHS.kernel_inner, real_inner_comm]

private lemma gramMatrix_rkhs_eval_eq (k : X → X → ℝ) (hk : ∀ x z, RKHS.kernel H x z 1 = k x z)
    (xs : ι → X) :
    (Matrix.of fun i j ↦
      ⟪(toDual ℝ H).symm (RKHS.eval H (xs i)),
       (toDual ℝ H).symm (RKHS.eval H (xs j))⟫_ℝ) = gpGramMatrix k xs := by
  ext i j
  rw [Matrix.of_apply, gpGramMatrix_apply, toDual_symm_rkhs_eval, toDual_symm_rkhs_eval,
    real_inner_comm, ← RKHS.kernel_inner H (xs i) (xs j) 1 1, hk (xs i) (xs j)]
  simp

/-- Existence and uniqueness of the minimum-norm interpolant in `RKHS ℝ H X ℝ` given discrete
point evaluations `xs : ι → X` with positive-definite Gram matrix `gpGramMatrix k xs`. -/
theorem existsUnique_minNorm_rkhs [Finite ι] (k : X → X → ℝ)
    (hk : ∀ x z, RKHS.kernel H x z 1 = k x z)
    (xs : ι → X) (y : ι → ℝ) (hK : (gpGramMatrix k xs).PosDef) :
    ∃! u : H, (∀ i, u (xs i) = y i) ∧ ∀ w : H, (∀ i, w (xs i) = y i) → ‖u‖ ≤ ‖w‖ := by
  let Φ : ι → StrongDual ℝ H := fun i ↦ RKHS.eval H (xs i)
  have hΦ : (Matrix.of fun i j ↦
      ⟪(toDual ℝ H).symm (Φ i), (toDual ℝ H).symm (Φ j)⟫_ℝ).PosDef := by
    simpa only [Φ, gramMatrix_rkhs_eval_eq k hk xs] using hK
  simpa only [Φ, RKHS.eval_apply] using existsUnique_minNorm_of_linearFunctionals Φ y hΦ

/-- **Discrete-evaluation Theorem 5 specialization**: any minimum-norm RKHS interpolant `uStar : H`
satisfying `uStar (xs i) = y i` coincides pointwise with `gpPosteriorMean 0 k xs 0 y`. -/
theorem gpPosteriorMean_eq_minNormInterpolant [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (hk : ∀ x z, RKHS.kernel H x z 1 = k x z) (xs : ι → X) (y : ι → ℝ)
    (hK : (gpGramMatrix k xs).PosDef) {uStar : H} (hu_feas : ∀ i, uStar (xs i) = y i)
    (hu_min : ∀ w : H, (∀ i, w (xs i) = y i) → ‖uStar‖ ≤ ‖w‖) :
    ⇑uStar = gpPosteriorMean 0 k xs 0 y := by
  let Φ : ι → StrongDual ℝ H := fun i ↦ RKHS.eval H (xs i)
  have hΦ : (Matrix.of fun i j ↦
      ⟪(toDual ℝ H).symm (Φ i), (toDual ℝ H).symm (Φ j)⟫_ℝ).PosDef := by
    simpa only [Φ, gramMatrix_rkhs_eval_eq k hk xs] using hK
  have hu_eq := eq_minNorm_of_linearFunctionals Φ y hΦ
    (fun i ↦ by simpa only [Φ, RKHS.eval_apply] using hu_feas i)
    (fun w hw ↦ hu_min w fun i ↦ by simpa only [Φ, RKHS.eval_apply] using hw i)
  dsimp only [Φ] at hu_eq
  rw [gramMatrix_rkhs_eval_eq k hk xs] at hu_eq
  simp only [toDual_symm_rkhs_eval] at hu_eq
  ext x
  rw [hu_eq, ← RKHS.eval_apply x]
  simp only [map_sum, map_smul, smul_eq_mul, RKHS.eval_apply, RKHS.kerFun_apply]
  simp_rw [rkhs_kernel_symm x, hk]
  rw [gpPosteriorMean_apply, Pi.zero_apply, zero_add, sq, zero_mul, nuggetMatrix_zero]
  simp only [dotProduct, Matrix.mulVec, gpCrossCov_apply, Pi.sub_apply, Pi.zero_apply, sub_zero]
  exact sum_mul_symm_dotProduct (show (gpGramMatrix k xs)⁻¹.IsSymm from hK.inv.isHermitian)
    (fun i ↦ k (xs i) x) y

/-- Existence of the unique minimum-norm RKHS interpolant realizing `gpPosteriorMean 0 k xs 0 y`.
-/
theorem exists_minNormInterpolant_eq_gpPosteriorMean [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (hk : ∀ x z, RKHS.kernel H x z 1 = k x z) (xs : ι → X) (y : ι → ℝ)
    (hK : (gpGramMatrix k xs).PosDef) :
    ∃ uStar : H, (∀ i, uStar (xs i) = y i) ∧
      (∀ w : H, (∀ i, w (xs i) = y i) → ‖uStar‖ ≤ ‖w‖) ∧
      ⇑uStar = gpPosteriorMean 0 k xs 0 y := by
  obtain ⟨uStar, ⟨hu_feas, hu_min⟩, -⟩ := existsUnique_minNorm_rkhs k hk xs y hK
  exact ⟨uStar, hu_feas, hu_min,
    gpPosteriorMean_eq_minNormInterpolant k hk xs y hK hu_feas hu_min⟩

end DiscreteRKHS

end OptimalRecoveryBridge

/-! ### 5. Non-vacuity witness on standard 1D Gaussian -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on `B = ℝ`, `γ = gaussianReal 0 1`, `ξ = id`, `Φ 0 = id`,
jointly satisfying all hypotheses of Theorems 5 and 6. -/
theorem exists_gaussianRecovery_witness :
    ∃ (γ : Measure ℝ) (_ : IsGaussian γ) (Φ : Fin 1 → StrongDual ℝ ℝ)
      (ξ : ℝ → ℝ),
      (∫ b, b ∂γ = 0) ∧ Measurable ξ ∧ HasLaw ξ γ γ ∧
      (Matrix.of fun i j ↦ Φ i (covarianceOp γ (Φ j))).PosDef := by
  refine ⟨gaussianReal 0 1, inferInstance, fun _ ↦ ContinuousLinearMap.id ℝ ℝ, id,
    by simp, measurable_id, HasLaw.id, ?_⟩
  have h1 : Matrix.of (fun _ _ : Fin 1 ↦
      ContinuousLinearMap.id ℝ ℝ (covarianceOp (gaussianReal 0 1)
        (ContinuousLinearMap.id ℝ ℝ))) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [covarianceOp_gaussianReal_std]
  rw [h1]
  exact Matrix.PosDef.one

end NonVacuityWitness

end Papers.arxiv_2412_16588
