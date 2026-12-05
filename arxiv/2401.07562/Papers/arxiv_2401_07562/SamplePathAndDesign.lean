module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris. J. Oates, Toni Karvonen, Aretha L.
   Teckentrup, Marina Strocchi, Steven A. Niederer, "Probabilistic Richardson Extrapolation",
   arXiv:2401.07562 (v1), https://arxiv.org/abs/2401.07562v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2401_07562.PriorAndConditioning

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical Richardson Recovery, Radial Kernels, Optimal Design, and Multidimensional Output

This module formalizes the classical 1D polynomial Richardson extrapolation recovery for general
polynomial-reproducing kernels on arbitrary data and the two-point linear extrapolation bound,
standard Matérn, Wendland, and anisotropic Gaussian error kernels
$\exp(-\sum_{i=1}^d (x_i - x'_i)^2 / \ell_i^2)$, cost-constrained optimal experimental design with
iterative-method prefix optimality, and the multidimensional Kronecker-product extension from
Sections 2.1, 2.4, 2.7, 2.9, Appendix A, and Appendix B.10 of Oates, Karvonen, Teckentrup,
Strocchi, and Niederer, *Probabilistic Richardson Extrapolation* (`arXiv:2401.07562v1`).

## Main declarations

* **Sections 2.1 & 2.4 — Classical 1D polynomial Richardson extrapolation and two-point linear
  intercept (Remark 1, & Remark 3)**:
  `generalPolyKernel`, `posSemidef_generalPolyKernel`, `richardsonPolyKernel`,
  `richardsonPolyKernel_eq_generalPolyKernel`, `posDef_diagonal_choose`,
  `isUnit_det_diagonal_choose`, `inhomogPolyKernel_eq_generalPolyKernel`,
  `richardsonDesignMatrix`, `richardsonFeatureVec`, `richardsonAnsatzCoeffs`,
  `richardsonAnsatzInterpolant`, `existsUnique_richardson_ansatz_interpolant`,
  `richardsonAnsatzInterpolant_zero_eq_coeffs_fst`,
  `richardsonAnsatzCoeffs_fst_eq_eAlgorithmEstimator`,
  `finitePriorPosteriorMean_generalPolyKernel`,
  `tendsto_finitePriorPosteriorMean_generalPolyKernel_atTop`,
  `finitePriorPosteriorMean_generalPolyKernel_zero`,
  `tendsto_finitePriorPosteriorMean_generalPolyKernel_zero_atTop`,
  `finitePriorUnitPosteriorCov_generalPolyKernel_eq_zero`,
  `tendsto_finitePriorUnitPosteriorCov_generalPolyKernel_atTop`,
  `finitePriorPosteriorMean_richardsonPolyKernel`,
  `tendsto_finitePriorPosteriorMean_richardsonPolyKernel_atTop`,
  `tendsto_finitePriorPosteriorMean_richardsonPolyKernel_zero_atTop`,
  `finitePriorPosteriorMean_richardson_ansatz`, `finitePriorPosteriorMean_richardson_zero`,
  `finitePriorUnitPosteriorCov_richardson_eq_zero`,
  `tendsto_finitePriorUnitPosteriorCov_richardson_atTop`,
  `finitePriorPosteriorMean_inhomogPolyKernel`,
  `tendsto_finitePriorPosteriorMean_inhomogPolyKernel_atTop`,
  `finitePriorPosteriorMean_inhomogPolyKernel_zero`,
  `tendsto_finitePriorPosteriorMean_inhomogPolyKernel_zero_atTop`,
  `finitePriorUnitPosteriorCov_inhomogPolyKernel_eq_zero`,
  `tendsto_finitePriorUnitPosteriorCov_inhomogPolyKernel_atTop`,
  `twoPointRichardson_error_bound`.
* **Appendix A — Standard Matérn, Wendland, and anisotropic Gaussian error kernels**:
  `paperMaternProfile`, `paperMaternProfile_zero_eq_maternC0Profile`,
  `paperMaternProfile_one_eq_maternC2Profile`, `paperMaternKernel_zero_eq_maternC0Kernel`,
  `paperMaternKernel_one_eq_maternC2Kernel`, `isStrictlyPosDefKernel_paperMatern_zero`,
  `isStrictlyPosDefKernel_paperMatern_one`, `contDiff_paperMatern_one`,
  `paperWendlandBase_eq_wendlandTruncPow`, `anisoScaleMap`, `anisoScaleMap_injective`,
  `anisoScaleDist`, `anisoScaleDist_eq_sqrt`, `anisoScaleDist_sq`, `paperGaussianKernel`,
  `paperGaussianKernel_eq_gaussianKernel`, `paperGaussianKernel_const_eq_gaussianKernel`,
  `isStrictlyPosDefKernel_paperGaussianKernel`, `contDiff_uncurry_paperGaussianKernel`,
  `isStrictlyPosDefKernel_anisoMatern_zero`, `isStrictlyPosDefKernel_anisoMatern_one`,
  `contDiff_anisoMatern_one`.
* **Section 2.7 — Optimal experimental design and iterative-method prefix optimality
  (`\label{subsec: design}`, Remark 11)**:
  `oedPrecisionObjective`, `oedPrecisionObjective_pos`,
  `oedPrecisionObjective_eq_inv_greUnitPosteriorCov`,
  `inv_oedPrecisionObjective_le_quadForm_of_sum_eq_one`, `oedPrecisionObjective_mono_of_injective`,
  `iterativeDesign_optimal_of_prefix`.
* **Section 2.9 & Appendix B.10 — Multidimensional output via Kronecker products**:
  `kroneckerPriorKernel`, `kronecker_mul_kronecker`, `kronecker_inv`, `kroneckerVec`,
  `multiFinitePriorPosteriorMean`, `greMultiPosteriorMean`,
  `tendsto_multiFinitePriorPosteriorMean_atTop`, `multiFinitePriorUnitPosteriorCov`,
  `greMultiUnitPosteriorCov`, `tendsto_multiFinitePriorUnitPosteriorCov_atTop`,
  `kT_schur_eq_zero_of_left_node`, `greMultiUnitPosteriorCov_nodes_eq`.

## Source correspondence

* Section 2.1, Remark 1 & Section 2.4, Remark 3:
  `generalPolyKernel`, `inhomogPolyKernel_eq_generalPolyKernel`, `richardsonAnsatzCoeffs`,
  `richardsonAnsatzInterpolant`, `existsUnique_richardson_ansatz_interpolant`,
  `finitePriorPosteriorMean_generalPolyKernel`,
  `tendsto_finitePriorPosteriorMean_generalPolyKernel_atTop`,
  `richardsonAnsatzCoeffs_fst_eq_eAlgorithmEstimator`,
  `tendsto_finitePriorPosteriorMean_generalPolyKernel_zero_atTop`,
  `finitePriorUnitPosteriorCov_generalPolyKernel_eq_zero`,
  `tendsto_finitePriorUnitPosteriorCov_generalPolyKernel_atTop`,
  `tendsto_finitePriorPosteriorMean_inhomogPolyKernel_atTop`,
  `tendsto_finitePriorUnitPosteriorCov_inhomogPolyKernel_atTop`,
  `twoPointRichardson_error_bound`.
* Appendix A: `paperMaternProfile`, `anisoScaleMap`, `anisoScaleDist`,
  `paperGaussianKernel` ($\exp(-\sum_{i=1}^d (x_i - x'_i)^2 / \ell_i^2)$),
  `paperGaussianKernel_eq_gaussianKernel`, `paperGaussianKernel_const_eq_gaussianKernel`,
  `isStrictlyPosDefKernel_paperGaussianKernel`, `contDiff_uncurry_paperGaussianKernel`,
  `isStrictlyPosDefKernel_anisoMatern_zero`, `isStrictlyPosDefKernel_anisoMatern_one`,
  `contDiff_anisoMatern_one`, `paperWendlandBase_eq_wendlandTruncPow`.
* Section 2.7 & Remark 11: `oedPrecisionObjective`,
  `oedPrecisionObjective_pos`, `oedPrecisionObjective_eq_inv_greUnitPosteriorCov`,
  `oedPrecisionObjective_mono_of_injective`, `iterativeDesign_optimal_of_prefix`.
* Section 2.9 & Appendix B.10: `kroneckerPriorKernel`, `kronecker_mul_kronecker`,
  `kronecker_inv`, `greMultiPosteriorMean`, `tendsto_multiFinitePriorPosteriorMean_atTop`,
  `greMultiUnitPosteriorCov`, `tendsto_multiFinitePriorUnitPosteriorCov_atTop`,
  `greMultiUnitPosteriorCov_nodes_eq`.
-/

public section

open Set Filter Function Matrix ProbabilityTheory
open scoped Matrix Real Topology BigOperators

namespace Papers.arxiv_2401_07562

/-! ### 1. Recovering Classical 1D Polynomial Richardson Extrapolation -/
section RemarkClassicalConnection

/-- General univariate polynomial-reproducing kernel on $\pi_{m-1}(\mathbb{R})$ associated with a
weight matrix $A \in \mathbb{R}^{m \times m}$:
$k_e(u, v) = (1, u, \dots, u^{m-1})^\top A (1, v, \dots, v^{m-1})$. -/
def generalPolyKernel {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u v : ℝ) : ℝ :=
  (fun j : Fin m ↦ u ^ (j : ℕ)) ⬝ᵥ (A *ᵥ fun l : Fin m ↦ v ^ (l : ℕ))

/-- Definitional expansion of `generalPolyKernel`. -/
@[grind =]
lemma generalPolyKernel_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u v : ℝ) :
    generalPolyKernel A u v =
      (fun j : Fin m ↦ u ^ (j : ℕ)) ⬝ᵥ (A *ᵥ fun l : Fin m ↦ v ^ (l : ℕ)) := by rfl

/-- Symmetry of `generalPolyKernel A` when $A$ is symmetric. -/
lemma generalPolyKernel_symm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hAsymm : A.IsSymm)
    (u v : ℝ) :
    generalPolyKernel A u v = generalPolyKernel A v u := by
  rw [generalPolyKernel_def, generalPolyKernel_def, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hAsymm.eq, dotProduct_comm]

/-- Positive semidefiniteness of `generalPolyKernel A` when $A$ is positive semidefinite. -/
theorem posSemidef_generalPolyKernel {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) : Matrix.PosSemidef (generalPolyKernel A) := by
  refine ⟨Matrix.IsHermitian.ext fun u v ↦ ?_, fun w ↦ ?_⟩
  · have hAsymm : A.IsSymm := hA.isHermitian
    simp [star_trivial, generalPolyKernel_symm hAsymm v u]
  · let ξ : Fin m → ℝ := fun j ↦ ∑ u ∈ w.support, u ^ (j : ℕ) * w u
    have hξ : 0 ≤ star ξ ⬝ᵥ (A *ᵥ ξ) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 ξ
    refine hξ.trans_eq ?_
    simp only [Finsupp.sum, Pi.star_apply, star_trivial, generalPolyKernel_def, Matrix.mulVec,
      dotProduct, ξ, Finset.sum_mul, Finset.mul_sum]
    calc (∑ j : Fin m, ∑ l : Fin m, ∑ v ∈ w.support, ∑ u ∈ w.support,
            u ^ (j : ℕ) * w u * (A j l * (v ^ (l : ℕ) * w v)))
        = ∑ j : Fin m, ∑ l : Fin m, ∑ u ∈ w.support, ∑ v ∈ w.support,
            u ^ (j : ℕ) * w u * (A j l * (v ^ (l : ℕ) * w v)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin m, ∑ u ∈ w.support, ∑ l : Fin m, ∑ v ∈ w.support,
            u ^ (j : ℕ) * w u * (A j l * (v ^ (l : ℕ) * w v)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u ∈ w.support, ∑ j : Fin m, ∑ l : Fin m, ∑ v ∈ w.support,
            u ^ (j : ℕ) * w u * (A j l * (v ^ (l : ℕ) * w v)) :=
          Finset.sum_comm
      _ = ∑ u ∈ w.support, ∑ j : Fin m, ∑ v ∈ w.support, ∑ l : Fin m,
            u ^ (j : ℕ) * w u * (A j l * (v ^ (l : ℕ) * w v)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u ∈ w.support, ∑ v ∈ w.support, ∑ j : Fin m, ∑ l : Fin m,
            u ^ (j : ℕ) * w u * (A j l * (v ^ (l : ℕ) * w v)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u ∈ w.support, ∑ v ∈ w.support, ∑ j : Fin m, ∑ l : Fin m,
            w u * (u ^ (j : ℕ) * (A j l * v ^ (l : ℕ))) * w v :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The degree-$(m - 1)$ univariate polynomial reproducing kernel
$k_e(x, x') = \sum_{j=0}^{m-1} (x x')^j$. -/
def richardsonPolyKernel (m : ℕ) (x x' : ℝ) : ℝ :=
  ∑ j : Fin m, (x * x') ^ (j : ℕ)

/-- Definitional expansion of `richardsonPolyKernel`. -/
lemma richardsonPolyKernel_def (m : ℕ) (x x' : ℝ) :
    richardsonPolyKernel m x x' = ∑ j : Fin m, (x * x') ^ (j : ℕ) := by rfl

/-- Identification of `richardsonPolyKernel m` with `generalPolyKernel 1`. -/
theorem richardsonPolyKernel_eq_generalPolyKernel (m : ℕ) :
    richardsonPolyKernel m = generalPolyKernel (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext u v
  simp [richardsonPolyKernel_def, generalPolyKernel_def, dotProduct, mul_pow]

/-- At the identity weight matrix, `generalPolyKernel 1` reduces to `richardsonPolyKernel`. -/
@[simp]
theorem generalPolyKernel_one (m : ℕ) (u v : ℝ) :
    generalPolyKernel (1 : Matrix (Fin m) (Fin m) ℝ) u v = richardsonPolyKernel m u v := by
  rw [richardsonPolyKernel_eq_generalPolyKernel]

/-- Positive definiteness of the $(n - 1) \times (n - 1)$ binomial diagonal matrix
$\mathrm{diag}\!\bigl(\binom{n - 2}{j}\bigr)_{j=0}^{n-2}$. -/
theorem posDef_diagonal_choose (n : ℕ) :
    (Matrix.diagonal fun j : Fin (n - 1) ↦ (Nat.choose (n - 2) (j : ℕ) : ℝ)).PosDef :=
  Matrix.PosDef.diagonal fun j ↦ Nat.cast_pos.mpr (Nat.choose_pos (by omega))

/-- Invertibility of the determinant of the $(n - 1) \times (n - 1)$ binomial diagonal matrix
$\mathrm{diag}\!\bigl(\binom{n - 2}{j}\bigr)_{j=0}^{n-2}$. -/
theorem isUnit_det_diagonal_choose (n : ℕ) :
    IsUnit (Matrix.diagonal fun j : Fin (n - 1) ↦ (Nat.choose (n - 2) (j : ℕ) : ℝ)).det :=
  (posDef_diagonal_choose n).det_pos.ne'.isUnit

/-- Binomial representation of the inhomogeneous degree-$(n - 2)$ polynomial kernel
$(1 + u v)^{n - 2}$ as an instance of `generalPolyKernel` for $2 \le n$. -/
theorem inhomogPolyKernel_eq_generalPolyKernel {n : ℕ} (hn : 2 ≤ n) (u v : ℝ) :
    (1 + u * v) ^ (n - 2) =
      generalPolyKernel
        (Matrix.diagonal fun j : Fin (n - 1) ↦ (Nat.choose (n - 2) (j : ℕ) : ℝ)) u v := by
  have hsub : n - 2 + 1 = n - 1 := by omega
  rw [add_comm (1 : ℝ) (u * v), add_pow, hsub, generalPolyKernel_def]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ u ^ k * ((Nat.choose (n - 2) k : ℝ) * v ^ k)) (n - 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, mul_pow]; ring

private lemma inhomogPolyKernel_fun_eq {n : ℕ} (hn : 2 ≤ n) :
    (fun u v : ℝ ↦ (1 + u * v) ^ (n - 2)) =
      generalPolyKernel
        (Matrix.diagonal fun j : Fin (n - 1) ↦ (Nat.choose (n - 2) (j : ℕ) : ℝ)) :=
  funext fun u ↦ funext fun v ↦ inhomogPolyKernel_eq_generalPolyKernel hn u v

/-- Generalized Vandermonde design matrix of the Richardson basis
$\{1, b(x), b(x) x, \dots, b(x) x^{n-2}\}$ at nodes $x_1, \dots, x_n \in \mathbb{R}$, equal to the
transpose of `eAlgorithmDenMatrix (fun j z ↦ b z * z ^ (j : ℕ)) x`. -/
def richardsonDesignMatrix {n : ℕ} (b : ℝ → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (eAlgorithmDenMatrix (fun j : Fin (n - 1) ↦ fun z : ℝ ↦ b z * z ^ (j : ℕ)) x)ᵀ

/-- Feature vector $\phi(z) = (1, b(z), b(z) z, \dots, b(z) z^{n-2})^\top$ of the Richardson basis
at $z \in \mathbb{R}$. -/
def richardsonFeatureVec {n : ℕ} (b : ℝ → ℝ) (z : ℝ) : Fin n → ℝ :=
  fun m ↦ if (m : ℕ) = 0 then 1 else b z * z ^ ((m : ℕ) - 1)

private lemma richardsonDesignMatrix_apply {n : ℕ} (b : ℝ → ℝ) (x : Fin n → ℝ) (i l : Fin n) :
    richardsonDesignMatrix b x i l = richardsonFeatureVec b (x i) l := by
  simp only [richardsonDesignMatrix, Matrix.transpose_apply, eAlgorithmDenMatrix_apply,
    richardsonFeatureVec]
  split_ifs <;> rfl

/-- Coefficient pair $(\mu, c) \in \mathbb{R} \times \mathbb{R}^{n-1}$ of the Richardson ansatz
interpolant $z \mapsto \mu + b(z) \sum_{j=0}^{n-2} c_j z^j$ obtained by solving the generalized
Vandermonde system `(richardsonDesignMatrix b x)⁻¹ *ᵥ (fun i ↦ f (x i))`. -/
noncomputable def richardsonAnsatzCoeffs {n : ℕ} (b : ℝ → ℝ) (x : Fin n → ℝ)
    (f : ℝ → ℝ) : ℝ × (Fin (n - 1) → ℝ) :=
  let β := (richardsonDesignMatrix b x)⁻¹ *ᵥ fun i ↦ f (x i)
  (if h : 0 < n then β ⟨0, h⟩ else 0, fun j : Fin (n - 1) ↦ β ⟨(j : ℕ) + 1, by omega⟩)

/-- Definitional expansion of `richardsonAnsatzCoeffs`. -/
lemma richardsonAnsatzCoeffs_def {n : ℕ} (b : ℝ → ℝ) (x : Fin n → ℝ) (f : ℝ → ℝ) :
    richardsonAnsatzCoeffs b x f =
      let β := (richardsonDesignMatrix b x)⁻¹ *ᵥ fun i ↦ f (x i)
      (if h : 0 < n then β ⟨0, h⟩ else 0,
        fun j : Fin (n - 1) ↦ β ⟨(j : ℕ) + 1, by omega⟩) := by rfl

/-- The Richardson ansatz interpolant
$z \mapsto \mu + b(z) \sum_{j=0}^{n-2} c_j z^j$ with coefficients
$(\mu, c) = \mathrm{richardsonAnsatzCoeffs}\ b\ x\ f$. -/
noncomputable def richardsonAnsatzInterpolant {n : ℕ} (b : ℝ → ℝ) (x : Fin n → ℝ)
    (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (richardsonAnsatzCoeffs b x f).1 +
    b z * ∑ j : Fin (n - 1), (richardsonAnsatzCoeffs b x f).2 j * z ^ (j : ℕ)

/-- Definitional expansion of `richardsonAnsatzInterpolant`. -/
lemma richardsonAnsatzInterpolant_def {n : ℕ} (b : ℝ → ℝ) (x : Fin n → ℝ) (f : ℝ → ℝ) (z : ℝ) :
    richardsonAnsatzInterpolant b x f z =
      (richardsonAnsatzCoeffs b x f).1 +
        b z * ∑ j : Fin (n - 1), (richardsonAnsatzCoeffs b x f).2 j * z ^ (j : ℕ) := by rfl

private def packAnsatzVec {n : ℕ} (p : ℝ × (Fin (n - 1) → ℝ)) : Fin n → ℝ :=
  fun l ↦ if h : (l : ℕ) = 0 then p.1 else p.2 ⟨(l : ℕ) - 1, by omega⟩

private lemma featureVec_dotProduct_packAnsatzVec {n : ℕ} [NeZero n] (b : ℝ → ℝ) (z : ℝ)
    (p : ℝ × (Fin (n - 1) → ℝ)) :
    richardsonFeatureVec b z ⬝ᵥ packAnsatzVec p =
      p.1 + b z * ∑ j : Fin (n - 1), p.2 j * z ^ (j : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [richardsonFeatureVec, packAnsatzVec, Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel,
    Nat.succ_ne_zero, ↓reduceDIte, ↓reduceIte, one_mul, Finset.mul_sum, Fin.eta]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma packAnsatzVec_richardsonAnsatzCoeffs {n : ℕ} [NeZero n] (b : ℝ → ℝ)
    (x : Fin n → ℝ) (f : ℝ → ℝ) :
    packAnsatzVec (richardsonAnsatzCoeffs b x f) =
      (richardsonDesignMatrix b x)⁻¹ *ᵥ fun i ↦ f (x i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  ext l
  cases l using Fin.cases with
  | zero => simp [packAnsatzVec, richardsonAnsatzCoeffs]
  | succ j => simp [packAnsatzVec, richardsonAnsatzCoeffs, Fin.succ]

private lemma packAnsatzVec_eq_iff {n : ℕ} [NeZero n] (p : ℝ × (Fin (n - 1) → ℝ))
    (β : Fin n → ℝ) :
    packAnsatzVec p = β ↔
      p = (if h : 0 < n then β ⟨0, h⟩ else 0,
        fun j : Fin (n - 1) ↦ β ⟨(j : ℕ) + 1, by omega⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rcases p with ⟨μ, c⟩
  constructor
  · intro h
    subst h
    simp only [Prod.mk.injEq, Nat.zero_lt_succ, ↓reduceDIte]
    refine ⟨by simp [packAnsatzVec], ?_⟩
    ext j
    simp [packAnsatzVec]
  · intro h
    simp only [Prod.mk.injEq, Nat.zero_lt_succ, ↓reduceDIte] at h
    rcases h with ⟨rfl, rfl⟩
    ext l
    cases l using Fin.cases with
    | zero => simp [packAnsatzVec]
    | succ j => simp [packAnsatzVec, Fin.succ]

/-- Linear-algebraic representation of `richardsonAnsatzInterpolant` as the inner product of
`richardsonFeatureVec b z` with `(richardsonDesignMatrix b x)⁻¹ *ᵥ (fun i ↦ f (x i))`. -/
theorem richardsonAnsatzInterpolant_eq_dotProduct {n : ℕ} (b : ℝ → ℝ) (x : Fin n → ℝ)
    (f : ℝ → ℝ) (z : ℝ) :
    richardsonAnsatzInterpolant b x f z =
      richardsonFeatureVec b z ⬝ᵥ ((richardsonDesignMatrix b x)⁻¹ *ᵥ fun i ↦ f (x i)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [richardsonAnsatzInterpolant, richardsonAnsatzCoeffs, dotProduct]
  · have : NeZero n := ⟨hn.ne'⟩
    rw [richardsonAnsatzInterpolant_def, ← featureVec_dotProduct_packAnsatzVec,
      packAnsatzVec_richardsonAnsatzCoeffs]

/-- Characterization of all Richardson ansatz interpolants on a nonsingular node set: a coefficient
pair $p = (\mu, c)$ interpolates $f$ at every $x_i$ if and only if
$p = \mathrm{richardsonAnsatzCoeffs}\ b\ x\ f$. -/
theorem richardson_ansatz_interpolates_iff {n : ℕ} [NeZero n] {b : ℝ → ℝ} {x : Fin n → ℝ}
    (hV : (richardsonDesignMatrix b x).det ≠ 0) (f : ℝ → ℝ) (p : ℝ × (Fin (n - 1) → ℝ)) :
    (∀ i : Fin n, p.1 + b (x i) * ∑ j : Fin (n - 1), p.2 j * (x i) ^ (j : ℕ) = f (x i)) ↔
      p = richardsonAnsatzCoeffs b x f := by
  set V := richardsonDesignMatrix b x
  have hrow : ∀ i : Fin n,
      (p.1 + b (x i) * ∑ j : Fin (n - 1), p.2 j * (x i) ^ (j : ℕ)) =
        (V *ᵥ packAnsatzVec p) i := fun i ↦ by
    rw [← featureVec_dotProduct_packAnsatzVec]
    simp only [V, Matrix.mulVec, dotProduct, richardsonDesignMatrix_apply]
  simp_rw [hrow, ← funext_iff (f := V *ᵥ packAnsatzVec p)]
  rw [richardsonAnsatzCoeffs_def, ← packAnsatzVec_eq_iff]
  constructor
  · intro h
    calc packAnsatzVec p
        = (V⁻¹ * V) *ᵥ packAnsatzVec p := by
          rw [Matrix.nonsing_inv_mul _ hV.isUnit, Matrix.one_mulVec]
      _ = V⁻¹ *ᵥ fun i ↦ f (x i) := by rw [← Matrix.mulVec_mulVec, h]
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV.isUnit, Matrix.one_mulVec]

/-- Nodal interpolation of `richardsonAnsatzCoeffs b x f` at every node $x_i$ for any function
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem richardsonAnsatzCoeffs_interpolates {n : ℕ} [NeZero n] {b : ℝ → ℝ} {x : Fin n → ℝ}
    (hV : (richardsonDesignMatrix b x).det ≠ 0) (f : ℝ → ℝ) (i : Fin n) :
    (richardsonAnsatzCoeffs b x f).1 +
      b (x i) * ∑ j : Fin (n - 1), (richardsonAnsatzCoeffs b x f).2 j * (x i) ^ (j : ℕ) =
      f (x i) :=
  (richardson_ansatz_interpolates_iff hV f (richardsonAnsatzCoeffs b x f)).mpr rfl i

/-- Nodal interpolation of `richardsonAnsatzInterpolant b x f` at every node $x_i$ for any function
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem richardsonAnsatzInterpolant_node {n : ℕ} [NeZero n] {b : ℝ → ℝ} {x : Fin n → ℝ}
    (hV : (richardsonDesignMatrix b x).det ≠ 0) (f : ℝ → ℝ) (i : Fin n) :
    richardsonAnsatzInterpolant b x f (x i) = f (x i) :=
  richardsonAnsatzCoeffs_interpolates hV f i

/-- **Existence and uniqueness of the Richardson ansatz interpolant on arbitrary data**: when
`richardsonDesignMatrix b x` is nonsingular, for every $f : \mathbb{R} \to \mathbb{R}$ there exists
a unique pair $(\mu, c) \in \mathbb{R} \times \mathbb{R}^{n-1}$ satisfying
$\mu + b(x_i) \sum_{j=0}^{n-2} c_j x_i^j = f(x_i)$ for all $i$. -/
theorem existsUnique_richardson_ansatz_interpolant {n : ℕ} [NeZero n] {b : ℝ → ℝ} {x : Fin n → ℝ}
    (hV : (richardsonDesignMatrix b x).det ≠ 0) (f : ℝ → ℝ) :
    ∃! p : ℝ × (Fin (n - 1) → ℝ),
      ∀ i : Fin n, p.1 + b (x i) * ∑ j : Fin (n - 1), p.2 j * (x i) ^ (j : ℕ) = f (x i) :=
  ⟨richardsonAnsatzCoeffs b x f, richardsonAnsatzCoeffs_interpolates hV f,
    fun p hp ↦ (richardson_ansatz_interpolates_iff hV f p).mp hp⟩

/-- When $b(0) = 0$, evaluating `richardsonAnsatzInterpolant b x f` at $0$ recovers the intercept
`(richardsonAnsatzCoeffs b x f).1`. -/
@[simp]
theorem richardsonAnsatzInterpolant_zero_eq_coeffs_fst {n : ℕ} {b : ℝ → ℝ} (hb0 : b 0 = 0)
    (x : Fin n → ℝ) (f : ℝ → ℝ) :
    richardsonAnsatzInterpolant b x f 0 = (richardsonAnsatzCoeffs b x f).1 := by
  simp [richardsonAnsatzInterpolant_def, hb0]

/-- **Equivalence of the Richardson ansatz intercept with the classical E-algorithm estimator on
arbitrary data**: when `richardsonDesignMatrix b x` is nonsingular, the intercept
`(richardsonAnsatzCoeffs b x f).1` coincides with the determinantal E-algorithm estimator
`eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x` for every $f : \mathbb{R} \to \mathbb{R}$.
-/
theorem richardsonAnsatzCoeffs_fst_eq_eAlgorithmEstimator {n : ℕ} [NeZero n] {b : ℝ → ℝ}
    {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0) (f : ℝ → ℝ) :
    (richardsonAnsatzCoeffs b x f).1 =
      eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x := by
  have hdet : (eAlgorithmDenMatrix (fun j : Fin (n - 1) ↦ fun u : ℝ ↦ b u * u ^ (j : ℕ)) x).det ≠
      0 := by rwa [← Matrix.det_transpose]
  symm
  refine eAlgorithmEstimator_eq_of_ansatz f (fun j u ↦ b u * u ^ (j : ℕ)) x
    (richardsonAnsatzCoeffs b x f).1 (richardsonAnsatzCoeffs b x f).2 (fun k ↦ ?_) hdet
  rw [← richardsonAnsatzCoeffs_interpolates hV f k, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private def generalPolyPriorMatrix {n : ℕ} (k₀ : ℝ)
    (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (r s : Fin n) ↦
    if hr : (r : ℕ) = 0 then
      if (s : ℕ) = 0 then k₀ ^ 2 else 0
    else
      if hs : (s : ℕ) = 0 then 0
      else A ⟨(r : ℕ) - 1, by omega⟩ ⟨(s : ℕ) - 1, by omega⟩

private lemma isSymm_generalPolyPriorMatrix {n : ℕ} (k₀ : ℝ)
    {A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (hAsymm : A.IsSymm) :
    (generalPolyPriorMatrix k₀ A).IsSymm := by
  refine Matrix.IsSymm.ext fun r s ↦ ?_
  simp only [generalPolyPriorMatrix, Matrix.of_apply]
  split_ifs with hr hs hs
  · rfl
  · rfl
  · rfl
  · exact hAsymm.apply _ _

private lemma det_generalPolyPriorMatrix {n : ℕ} [NeZero n] (k₀ : ℝ)
    (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) :
    (generalPolyPriorMatrix k₀ A).det = k₀ ^ 2 * A.det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · have hsub : (generalPolyPriorMatrix k₀ A).submatrix Fin.succ Fin.succ = A := by
      ext i l
      simp [generalPolyPriorMatrix]
    have h00 : generalPolyPriorMatrix k₀ A 0 0 = k₀ ^ 2 := by
      simp [generalPolyPriorMatrix]
    rw [Fin.succAbove_zero, hsub, h00]
    simp
  · intro j _ hj0
    have h0j : generalPolyPriorMatrix k₀ A 0 j = 0 := by
      simp [generalPolyPriorMatrix, hj0]
    rw [h0j, mul_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ 0)).elim

private lemma isUnit_det_generalPolyPriorMatrix {n : ℕ} [NeZero n] {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    {A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (hA : IsUnit A.det) :
    IsUnit (generalPolyPriorMatrix k₀ A).det := by
  rw [det_generalPolyPriorMatrix]
  exact ((pow_ne_zero 2 hk₀).isUnit).mul hA

private lemma featureVec_dotProduct_priorMatrix_mulVec {n : ℕ} [NeZero n] (k₀ : ℝ)
    (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) (b : ℝ → ℝ) (u v : ℝ) :
    richardsonFeatureVec b u ⬝ᵥ (generalPolyPriorMatrix k₀ A *ᵥ richardsonFeatureVec b v) =
      k₀ ^ 2 + scaledErrorKernel b (generalPolyKernel A) u v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [dotProduct, Fin.sum_univ_succ]
  have h0 : (generalPolyPriorMatrix k₀ A *ᵥ richardsonFeatureVec b v) 0 = k₀ ^ 2 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp [generalPolyPriorMatrix, richardsonFeatureVec]
  have hsucc : ∀ j : Fin m,
      (generalPolyPriorMatrix k₀ A *ᵥ richardsonFeatureVec b v) j.succ =
        b v * (A *ᵥ fun l : Fin m ↦ v ^ (l : ℕ)) j := fun j ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [generalPolyPriorMatrix, Matrix.of_apply, richardsonFeatureVec, Fin.val_zero,
      Fin.val_succ, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceDIte, ↓reduceIte, zero_mul,
      zero_add, Fin.eta, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [richardsonFeatureVec, Fin.val_zero, ↓reduceIte, one_mul, h0, hsucc, Fin.val_succ,
    Nat.succ_ne_zero, Nat.add_sub_cancel, scaledErrorKernel_def, generalPolyKernel_def]
  congr 1
  change (∑ j : Fin m, b u * u ^ (j : ℕ) * (b v * (A *ᵥ fun l : Fin m ↦ v ^ (l : ℕ)) j)) =
    b u * b v * ∑ j : Fin m, u ^ (j : ℕ) * (A *ᵥ fun l : Fin m ↦ v ^ (l : ℕ)) j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma finitePriorGram_eq_designMatrix_mul_priorMatrix {n : ℕ} [NeZero n] (k₀ : ℝ)
    (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) (b : ℝ → ℝ) (x : Fin n → ℝ) :
    finitePriorGram k₀ b (generalPolyKernel A) x =
      richardsonDesignMatrix b x * generalPolyPriorMatrix k₀ A *
        (richardsonDesignMatrix b x)ᵀ := by
  ext i j
  rw [finitePriorGram_apply, add_comm, ← featureVec_dotProduct_priorMatrix_mulVec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, richardsonDesignMatrix_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private lemma finitePriorVec_eq_designMatrix_mul_priorMatrix_mulVec {n : ℕ} [NeZero n] (k₀ : ℝ)
    (A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) (b : ℝ → ℝ) (x : Fin n → ℝ) (z : ℝ) :
    finitePriorVec k₀ b (generalPolyKernel A) x z =
      (richardsonDesignMatrix b x * generalPolyPriorMatrix k₀ A) *ᵥ
        richardsonFeatureVec b z := by
  ext i
  rw [finitePriorVec_apply, ← featureVec_dotProduct_priorMatrix_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, richardsonDesignMatrix_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private lemma generalPolyKernel_quadForm_id {n : ℕ} [NeZero n] {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    {A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (hA : IsUnit A.det)
    {b : ℝ → ℝ} {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0) (z : ℝ) :
    (finitePriorGram k₀ b (generalPolyKernel A) x)⁻¹ *ᵥ
        finitePriorVec k₀ b (generalPolyKernel A) x z =
      (richardsonDesignMatrix b x)ᵀ⁻¹ *ᵥ richardsonFeatureVec b z := by
  set M := richardsonDesignMatrix b x
  set B := generalPolyPriorMatrix k₀ A
  have hMB_unit : IsUnit (M * B).det := by
    rw [Matrix.det_mul]; exact hV.isUnit.mul (isUnit_det_generalPolyPriorMatrix hk₀ hA)
  rw [finitePriorGram_eq_designMatrix_mul_priorMatrix,
    finitePriorVec_eq_designMatrix_mul_priorMatrix_mulVec,
    Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hMB_unit, Matrix.mul_one]

/-- **Exact posterior mean for general polynomial-reproducing kernels on arbitrary data**: when
$A \in \mathbb{R}^{(n-1)\times(n-1)}$ is symmetric with invertible determinant and
`richardsonDesignMatrix b x` is nonsingular, for every $f : \mathbb{R} \to \mathbb{R}$, every
$z \in \mathbb{R}$, and every $k_0 \ne 0$, the finite-$k_0$ posterior mean equals the unique
Richardson ansatz interpolant `richardsonAnsatzInterpolant b x f z`. -/
theorem finitePriorPosteriorMean_generalPolyKernel {n : ℕ} [NeZero n] {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (b : ℝ → ℝ) {A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (hAsymm : A.IsSymm)
    (hA : IsUnit A.det) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (f : ℝ → ℝ) (z : ℝ) :
    finitePriorPosteriorMean k₀ b (generalPolyKernel A) x (fun i ↦ f (x i)) z =
      richardsonAnsatzInterpolant b x f z := by
  have hgram_symm : (finitePriorGram k₀ b (generalPolyKernel A) x)⁻¹ᵀ =
      (finitePriorGram k₀ b (generalPolyKernel A) x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1; ext i j
    simp [finitePriorGram_def, scaledErrorGram_def,
      scaledErrorKernel_symm (generalPolyKernel_symm hAsymm)]
  rw [finitePriorPosteriorMean_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hgram_symm, generalPolyKernel_quadForm_id hk₀ hA hV z, ← Matrix.transpose_nonsing_inv,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, richardsonAnsatzInterpolant_eq_dotProduct]

/-- **Objective flat-prior ($k_0 \to \infty$) posterior mean limit for general
polynomial-reproducing kernels**: for every $f : \mathbb{R} \to \mathbb{R}$ and $z \in \mathbb{R}$,
as $k_0 \to \infty$, `finitePriorPosteriorMean k₀ b (generalPolyKernel A) x (fun i ↦ f (x i)) z`
converges to `richardsonAnsatzInterpolant b x f z`. -/
theorem tendsto_finitePriorPosteriorMean_generalPolyKernel_atTop {n : ℕ} [NeZero n]
    (b : ℝ → ℝ) {A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (hAsymm : A.IsSymm)
    (hA : IsUnit A.det) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (f : ℝ → ℝ) (z : ℝ) :
    Tendsto (fun k₀ : ℝ ↦
        finitePriorPosteriorMean k₀ b (generalPolyKernel A) x (fun i ↦ f (x i)) z)
      atTop (𝓝 (richardsonAnsatzInterpolant b x f z)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with k₀ hk₀
  exact (finitePriorPosteriorMean_generalPolyKernel hk₀.ne' b hAsymm hA hV f z).symm

/-- **Exact equivalence with classical Richardson / E-algorithm extrapolation at $z = 0$**: when
$b(0) = 0$, $A$ is symmetric with invertible determinant, and `richardsonDesignMatrix b x` is
nonsingular, for every $f : \mathbb{R} \to \mathbb{R}$ and $k_0 \ne 0$, the posterior mean at $0$
equals both `(richardsonAnsatzCoeffs b x f).1` and
`eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x`. -/
theorem finitePriorPosteriorMean_generalPolyKernel_zero {n : ℕ} [NeZero n] {k₀ : ℝ}
    (hk₀ : k₀ ≠ 0) {b : ℝ → ℝ} (hb0 : b 0 = 0) {A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hAsymm : A.IsSymm) (hA : IsUnit A.det) {x : Fin n → ℝ}
    (hV : (richardsonDesignMatrix b x).det ≠ 0) (f : ℝ → ℝ) :
    finitePriorPosteriorMean k₀ b (generalPolyKernel A) x (fun i ↦ f (x i)) 0 =
        (richardsonAnsatzCoeffs b x f).1 ∧
      finitePriorPosteriorMean k₀ b (generalPolyKernel A) x (fun i ↦ f (x i)) 0 =
        eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x := by
  have h1 : finitePriorPosteriorMean k₀ b (generalPolyKernel A) x (fun i ↦ f (x i)) 0 =
      (richardsonAnsatzCoeffs b x f).1 := by
    rw [finitePriorPosteriorMean_generalPolyKernel hk₀ b hAsymm hA hV f 0,
      richardsonAnsatzInterpolant_zero_eq_coeffs_fst hb0]
  exact ⟨h1, h1.trans (richardsonAnsatzCoeffs_fst_eq_eAlgorithmEstimator hV f)⟩

/-- **Objective flat-prior ($k_0 \to \infty$) recovery of the E-algorithm estimator at $z = 0$**:
when $b(0) = 0$, $A$ is symmetric with invertible determinant, and `richardsonDesignMatrix b x` is
nonsingular, for every $f : \mathbb{R} \to \mathbb{R}$ the posterior mean at $0$ converges as
$k_0 \to \infty$ to `eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x`. -/
theorem tendsto_finitePriorPosteriorMean_generalPolyKernel_zero_atTop {n : ℕ} [NeZero n]
    {b : ℝ → ℝ} (hb0 : b 0 = 0) {A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hAsymm : A.IsSymm) (hA : IsUnit A.det) {x : Fin n → ℝ}
    (hV : (richardsonDesignMatrix b x).det ≠ 0) (f : ℝ → ℝ) :
    Tendsto (fun k₀ : ℝ ↦
        finitePriorPosteriorMean k₀ b (generalPolyKernel A) x (fun i ↦ f (x i)) 0)
      atTop (𝓝 (eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x)) := by
  rw [← richardsonAnsatzCoeffs_fst_eq_eAlgorithmEstimator hV f,
    ← richardsonAnsatzInterpolant_zero_eq_coeffs_fst hb0 x f]
  exact tendsto_finitePriorPosteriorMean_generalPolyKernel_atTop b hAsymm hA hV f 0

/-- **Identical vanishing of the posterior covariance for general polynomial-reproducing kernels**:
when $A$ is symmetric with invertible determinant and `richardsonDesignMatrix b x` is nonsingular,
for every $k_0 \ne 0$ and all $z, z' \in \mathbb{R}$,
`finitePriorUnitPosteriorCov k₀ b (generalPolyKernel A) x z z' = 0`. -/
theorem finitePriorUnitPosteriorCov_generalPolyKernel_eq_zero {n : ℕ} [NeZero n] {k₀ : ℝ}
    (hk₀ : k₀ ≠ 0) (b : ℝ → ℝ) {A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    (hAsymm : A.IsSymm) (hA : IsUnit A.det) {x : Fin n → ℝ}
    (hV : (richardsonDesignMatrix b x).det ≠ 0) (z z' : ℝ) :
    finitePriorUnitPosteriorCov k₀ b (generalPolyKernel A) x z z' = 0 := by
  set B := generalPolyPriorMatrix k₀ A
  have hBsymm : Bᵀ = B := (isSymm_generalPolyPriorMatrix k₀ hAsymm).eq
  rw [finitePriorUnitPosteriorCov_def, generalPolyKernel_quadForm_id hk₀ hA hV z',
    finitePriorVec_eq_designMatrix_mul_priorMatrix_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
    Matrix.nonsing_inv_mul _ hV.isUnit, Matrix.one_mulVec, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBsymm, dotProduct_comm,
    featureVec_dotProduct_priorMatrix_mulVec, sub_self]

/-- **Objective flat-prior ($k_0 \to \infty$) vanishing posterior covariance for general
polynomial-reproducing kernels**: as $k_0 \to \infty$,
`finitePriorUnitPosteriorCov k₀ b (generalPolyKernel A) x z z'` converges to $0$ everywhere on
$\mathbb{R} \times \mathbb{R}$. -/
theorem tendsto_finitePriorUnitPosteriorCov_generalPolyKernel_atTop {n : ℕ} [NeZero n]
    (b : ℝ → ℝ) {A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (hAsymm : A.IsSymm)
    (hA : IsUnit A.det) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0) (z z' : ℝ) :
    Tendsto (fun k₀ : ℝ ↦ finitePriorUnitPosteriorCov k₀ b (generalPolyKernel A) x z z')
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with k₀ hk₀
  exact (finitePriorUnitPosteriorCov_generalPolyKernel_eq_zero hk₀.ne' b hAsymm hA hV z z').symm

/-- Specialization of `finitePriorPosteriorMean_generalPolyKernel` to `richardsonPolyKernel (n - 1)`
on arbitrary data $f : \mathbb{R} \to \mathbb{R}$. -/
theorem finitePriorPosteriorMean_richardsonPolyKernel {n : ℕ} [NeZero n] {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (b : ℝ → ℝ) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (f : ℝ → ℝ) (z : ℝ) :
    finitePriorPosteriorMean k₀ b (richardsonPolyKernel (n - 1)) x (fun i ↦ f (x i)) z =
      richardsonAnsatzInterpolant b x f z := by
  rw [richardsonPolyKernel_eq_generalPolyKernel]
  exact finitePriorPosteriorMean_generalPolyKernel hk₀ b Matrix.isSymm_one
    (by simp [Matrix.det_one]) hV f z

/-- Specialization of `tendsto_finitePriorPosteriorMean_generalPolyKernel_atTop` to
`richardsonPolyKernel (n - 1)` on arbitrary data $f : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_finitePriorPosteriorMean_richardsonPolyKernel_atTop {n : ℕ} [NeZero n]
    (b : ℝ → ℝ) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (f : ℝ → ℝ) (z : ℝ) :
    Tendsto (fun k₀ : ℝ ↦
        finitePriorPosteriorMean k₀ b (richardsonPolyKernel (n - 1)) x (fun i ↦ f (x i)) z)
      atTop (𝓝 (richardsonAnsatzInterpolant b x f z)) := by
  rw [richardsonPolyKernel_eq_generalPolyKernel]
  exact tendsto_finitePriorPosteriorMean_generalPolyKernel_atTop b Matrix.isSymm_one
    (by simp [Matrix.det_one]) hV f z

/-- Specialization of `tendsto_finitePriorPosteriorMean_generalPolyKernel_zero_atTop` to
`richardsonPolyKernel (n - 1)` on arbitrary data $f : \mathbb{R} \to \mathbb{R}$ when $b(0) = 0$.
-/
theorem tendsto_finitePriorPosteriorMean_richardsonPolyKernel_zero_atTop {n : ℕ} [NeZero n]
    {b : ℝ → ℝ} (hb0 : b 0 = 0) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (f : ℝ → ℝ) :
    Tendsto (fun k₀ : ℝ ↦
        finitePriorPosteriorMean k₀ b (richardsonPolyKernel (n - 1)) x (fun i ↦ f (x i)) 0)
      atTop (𝓝 (eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x)) := by
  rw [richardsonPolyKernel_eq_generalPolyKernel]
  exact tendsto_finitePriorPosteriorMean_generalPolyKernel_zero_atTop hb0 Matrix.isSymm_one
    (by simp [Matrix.det_one]) hV f

/-- **Exact reproduction of Richardson ansatz functions**: when $k_e$ is `richardsonPolyKernel
(n - 1)` and `richardsonDesignMatrix b x` is nonsingular, for any function of the form
$f(z) = \mu + b(z) \sum_{j=0}^{n-2} c_j z^j$ and any $k_0 \ne 0$, the posterior mean reproduces
$f(z)$ everywhere on $\mathbb{R}$. -/
theorem finitePriorPosteriorMean_richardson_ansatz {n : ℕ} [NeZero n] {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (b : ℝ → ℝ) (x : Fin n → ℝ) (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (μ : ℝ) (c : Fin (n - 1) → ℝ) (z : ℝ) :
    let f : ℝ → ℝ := fun u ↦ μ + b u * ∑ j : Fin (n - 1), c j * u ^ (j : ℕ)
    finitePriorPosteriorMean k₀ b (richardsonPolyKernel (n - 1)) x (fun i ↦ f (x i)) z = f z := by
  intro f
  have hpair : (μ, c) = richardsonAnsatzCoeffs b x f :=
    (richardson_ansatz_interpolates_iff hV f (μ, c)).mp fun _ ↦ rfl
  rw [finitePriorPosteriorMean_richardsonPolyKernel hk₀ b hV f z,
    richardsonAnsatzInterpolant_def, ← hpair]

/-- **Exact recovery of the intercept $\mu$ and agreement with the E-algorithm at $z = 0$**: under
the hypotheses of `finitePriorPosteriorMean_richardson_ansatz` with $b(0) = 0$, the posterior mean
at $z = 0$ recovers $\mu = f(0)$ and coincides with the determinantal E-algorithm estimator. -/
theorem finitePriorPosteriorMean_richardson_zero {n : ℕ} [NeZero n] {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (b : ℝ → ℝ) (hb0 : b 0 = 0) (x : Fin n → ℝ) (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (μ : ℝ) (c : Fin (n - 1) → ℝ) :
    let f : ℝ → ℝ := fun u ↦ μ + b u * ∑ j : Fin (n - 1), c j * u ^ (j : ℕ)
    finitePriorPosteriorMean k₀ b (richardsonPolyKernel (n - 1)) x (fun i ↦ f (x i)) 0 = μ ∧
      finitePriorPosteriorMean k₀ b (richardsonPolyKernel (n - 1)) x (fun i ↦ f (x i)) 0 =
        eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x := by
  intro f
  have hpair : (μ, c) = richardsonAnsatzCoeffs b x f :=
    (richardson_ansatz_interpolates_iff hV f (μ, c)).mp fun _ ↦ rfl
  have h0 := finitePriorPosteriorMean_generalPolyKernel_zero hk₀ hb0 Matrix.isSymm_one
    (by simp [Matrix.det_one]) hV f
  rw [← richardsonPolyKernel_eq_generalPolyKernel] at h0
  exact ⟨h0.1.trans (congrArg Prod.fst hpair.symm), h0.2⟩

/-- **Identical vanishing of the posterior covariance for `richardsonPolyKernel (n - 1)`**: when
`richardsonDesignMatrix b x` is nonsingular, the finite-$k_0$ posterior covariance vanishes
identically across $\mathbb{R} \times \mathbb{R}$ for every $k_0 \ne 0$. -/
theorem finitePriorUnitPosteriorCov_richardson_eq_zero {n : ℕ} [NeZero n] {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (b : ℝ → ℝ) (x : Fin n → ℝ) (hV : (richardsonDesignMatrix b x).det ≠ 0) (z z' : ℝ) :
    finitePriorUnitPosteriorCov k₀ b (richardsonPolyKernel (n - 1)) x z z' = 0 := by
  rw [richardsonPolyKernel_eq_generalPolyKernel]
  exact finitePriorUnitPosteriorCov_generalPolyKernel_eq_zero hk₀ b Matrix.isSymm_one
    (by simp [Matrix.det_one]) hV z z'

/-- Objective flat-prior ($k_0 \to \infty$) vanishing posterior covariance for
`richardsonPolyKernel (n - 1)`. -/
theorem tendsto_finitePriorUnitPosteriorCov_richardson_atTop {n : ℕ} [NeZero n]
    (b : ℝ → ℝ) (x : Fin n → ℝ) (hV : (richardsonDesignMatrix b x).det ≠ 0) (z z' : ℝ) :
    Tendsto (fun k₀ : ℝ ↦ finitePriorUnitPosteriorCov k₀ b (richardsonPolyKernel (n - 1)) x z z')
      atTop (𝓝 0) := by
  rw [richardsonPolyKernel_eq_generalPolyKernel]
  exact tendsto_finitePriorUnitPosteriorCov_generalPolyKernel_atTop b Matrix.isSymm_one
    (by simp [Matrix.det_one]) hV z z'

/-- **Exact posterior mean for the inhomogeneous polynomial kernel $(1 + u v)^{n-2}$ on arbitrary
data**: for $2 \le n$, nonsingular `richardsonDesignMatrix b x`, any $f : \mathbb{R} \to
\mathbb{R}$, any $z \in \mathbb{R}$, and any $k_0 \ne 0$, the finite-$k_0$ posterior mean equals
`richardsonAnsatzInterpolant b x f z`. -/
theorem finitePriorPosteriorMean_inhomogPolyKernel {n : ℕ} (hn : 2 ≤ n) {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (b : ℝ → ℝ) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (f : ℝ → ℝ) (z : ℝ) :
    finitePriorPosteriorMean k₀ b (fun u v ↦ (1 + u * v) ^ (n - 2)) x (fun i ↦ f (x i)) z =
      richardsonAnsatzInterpolant b x f z := by
  have : NeZero n := ⟨by omega⟩
  rw [inhomogPolyKernel_fun_eq hn]
  exact finitePriorPosteriorMean_generalPolyKernel hk₀ b (Matrix.isSymm_diagonal _)
    (isUnit_det_diagonal_choose n) hV f z

/-- **Objective flat-prior ($k_0 \to \infty$) posterior mean limit for $(1 + u v)^{n-2}$**: for
$2 \le n$, nonsingular `richardsonDesignMatrix b x`, and any $f : \mathbb{R} \to \mathbb{R}$, as
$k_0 \to \infty$ the posterior mean converges to `richardsonAnsatzInterpolant b x f z`. -/
theorem tendsto_finitePriorPosteriorMean_inhomogPolyKernel_atTop {n : ℕ} (hn : 2 ≤ n)
    (b : ℝ → ℝ) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (f : ℝ → ℝ) (z : ℝ) :
    Tendsto (fun k₀ : ℝ ↦
        finitePriorPosteriorMean k₀ b (fun u v ↦ (1 + u * v) ^ (n - 2)) x (fun i ↦ f (x i)) z)
      atTop (𝓝 (richardsonAnsatzInterpolant b x f z)) := by
  have : NeZero n := ⟨by omega⟩
  rw [inhomogPolyKernel_fun_eq hn]
  exact tendsto_finitePriorPosteriorMean_generalPolyKernel_atTop b (Matrix.isSymm_diagonal _)
    (isUnit_det_diagonal_choose n) hV f z

/-- **Exact equivalence with the E-algorithm at $z = 0$ for $(1 + u v)^{n-2}$**: for $2 \le n$,
$b(0) = 0$, nonsingular `richardsonDesignMatrix b x`, any $f : \mathbb{R} \to \mathbb{R}$, and
$k_0 \ne 0$, the posterior mean at $0$ equals both `(richardsonAnsatzCoeffs b x f).1` and
`eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x`. -/
theorem finitePriorPosteriorMean_inhomogPolyKernel_zero {n : ℕ} (hn : 2 ≤ n) {k₀ : ℝ}
    (hk₀ : k₀ ≠ 0) {b : ℝ → ℝ} (hb0 : b 0 = 0) {x : Fin n → ℝ}
    (hV : (richardsonDesignMatrix b x).det ≠ 0) (f : ℝ → ℝ) :
    finitePriorPosteriorMean k₀ b (fun u v ↦ (1 + u * v) ^ (n - 2)) x (fun i ↦ f (x i)) 0 =
        (richardsonAnsatzCoeffs b x f).1 ∧
      finitePriorPosteriorMean k₀ b (fun u v ↦ (1 + u * v) ^ (n - 2)) x (fun i ↦ f (x i)) 0 =
        eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x := by
  have : NeZero n := ⟨by omega⟩
  rw [inhomogPolyKernel_fun_eq hn]
  exact finitePriorPosteriorMean_generalPolyKernel_zero hk₀ hb0 (Matrix.isSymm_diagonal _)
    (isUnit_det_diagonal_choose n) hV f

/-- **Objective flat-prior ($k_0 \to \infty$) E-algorithm recovery at $z = 0$ for
$(1 + u v)^{n-2}$**: for $2 \le n$, $b(0) = 0$, nonsingular `richardsonDesignMatrix b x`, and any
$f : \mathbb{R} \to \mathbb{R}$, the posterior mean at $0$ converges as $k_0 \to \infty$ to
`eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x`. -/
theorem tendsto_finitePriorPosteriorMean_inhomogPolyKernel_zero_atTop {n : ℕ} (hn : 2 ≤ n)
    {b : ℝ → ℝ} (hb0 : b 0 = 0) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (f : ℝ → ℝ) :
    Tendsto (fun k₀ : ℝ ↦
        finitePriorPosteriorMean k₀ b (fun u v ↦ (1 + u * v) ^ (n - 2)) x (fun i ↦ f (x i)) 0)
      atTop (𝓝 (eAlgorithmEstimator f (fun j u ↦ b u * u ^ (j : ℕ)) x)) := by
  have : NeZero n := ⟨by omega⟩
  rw [inhomogPolyKernel_fun_eq hn]
  exact tendsto_finitePriorPosteriorMean_generalPolyKernel_zero_atTop hb0 (Matrix.isSymm_diagonal _)
    (isUnit_det_diagonal_choose n) hV f

/-- **Identical vanishing of the posterior covariance for $(1 + u v)^{n-2}$**: for $2 \le n$,
nonsingular `richardsonDesignMatrix b x`, any $k_0 \ne 0$, and all $z, z' \in \mathbb{R}$,
`finitePriorUnitPosteriorCov k₀ b (fun u v ↦ (1 + u * v) ^ (n - 2)) x z z' = 0`. -/
theorem finitePriorUnitPosteriorCov_inhomogPolyKernel_eq_zero {n : ℕ} (hn : 2 ≤ n) {k₀ : ℝ}
    (hk₀ : k₀ ≠ 0) (b : ℝ → ℝ) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0)
    (z z' : ℝ) :
    finitePriorUnitPosteriorCov k₀ b (fun u v ↦ (1 + u * v) ^ (n - 2)) x z z' = 0 := by
  have : NeZero n := ⟨by omega⟩
  rw [inhomogPolyKernel_fun_eq hn]
  exact finitePriorUnitPosteriorCov_generalPolyKernel_eq_zero hk₀ b (Matrix.isSymm_diagonal _)
    (isUnit_det_diagonal_choose n) hV z z'

/-- **Objective flat-prior ($k_0 \to \infty$) vanishing posterior covariance for
$(1 + u v)^{n-2}$**: for $2 \le n$ and nonsingular `richardsonDesignMatrix b x`, as
$k_0 \to \infty$, `finitePriorUnitPosteriorCov k₀ b (fun u v ↦ (1 + u * v) ^ (n - 2)) x z z'`
converges to $0$. -/
theorem tendsto_finitePriorUnitPosteriorCov_inhomogPolyKernel_atTop {n : ℕ} (hn : 2 ≤ n)
    (b : ℝ → ℝ) {x : Fin n → ℝ} (hV : (richardsonDesignMatrix b x).det ≠ 0) (z z' : ℝ) :
    Tendsto (fun k₀ : ℝ ↦
        finitePriorUnitPosteriorCov k₀ b (fun u v ↦ (1 + u * v) ^ (n - 2)) x z z')
      atTop (𝓝 0) := by
  have : NeZero n := ⟨by omega⟩
  rw [inhomogPolyKernel_fun_eq hn]
  exact tendsto_finitePriorUnitPosteriorCov_generalPolyKernel_atTop b (Matrix.isSymm_diagonal _)
    (isUnit_det_diagonal_choose n) hV z z'

/-- **Two-point linear Richardson extrapolation order-2 acceleration**: for any first-order accurate
approximation $f(u) = f(0) + c_1 u + R(u)$ satisfying $|R(h)| \le M h^2$ and
$|R(2 h)| \le M (2 h)^2$, the two-point linear intercept $2 f(h) - f(2 h)$ cancels the linear error
term $c_1 h$ and achieves $|(2 f(h) - f(2 h)) - f(0)| \le 6 M h^2$. -/
theorem twoPointRichardson_error_bound {f R : ℝ → ℝ} {c₁ M h : ℝ}
    (hf : ∀ u : ℝ, f u = f 0 + c₁ * u + R u)
    (hRh : |R h| ≤ M * h ^ 2) (hR2h : |R (2 * h)| ≤ M * (2 * h) ^ 2) :
    |(2 * f h - f (2 * h)) - f 0| ≤ 6 * M * h ^ 2 := by
  have hcancel : (2 * f h - f (2 * h)) - f 0 = 2 * R h - R (2 * h) := by
    rw [hf h, hf (2 * h)]; ring
  rw [hcancel]
  have htri : |2 * R h - R (2 * h)| ≤ 2 * |R h| + |R (2 * h)| := by
    calc |2 * R h - R (2 * h)|
        ≤ |2 * R h| + |R (2 * h)| := abs_sub _ _
      _ = 2 * |R h| + |R (2 * h)| := by rw [abs_mul, abs_of_pos zero_lt_two]
  nlinarith

end RemarkClassicalConnection

/-! ### 2. Standard Matérn, Wendland, and Gaussian Error Kernels -/
section StandardKernels

/-- General half-integer Matérn radial profile for integer smoothness index $s \in \mathbb{N}$
($\nu = s + 1/2$). -/
noncomputable def paperMaternProfile (s : ℕ) (z : ℝ) : ℝ :=
  Real.exp (-√(2 * (s : ℝ) + 1) * z) * ((s.factorial : ℝ) / ((2 * s).factorial : ℝ)) *
    ∑ i ∈ Finset.range (s + 1),
      (((s + i).factorial : ℝ) / ((i.factorial : ℝ) * ((s - i).factorial : ℝ))) *
        (2 * √(2 * (s : ℝ) + 1) * z) ^ (s - i)

/-- Definitional expansion of `paperMaternProfile`. -/
lemma paperMaternProfile_def (s : ℕ) (z : ℝ) : paperMaternProfile s z =
      Real.exp (-√(2 * (s : ℝ) + 1) * z) * ((s.factorial : ℝ) / ((2 * s).factorial : ℝ)) *
        ∑ i ∈ Finset.range (s + 1),
          (((s + i).factorial : ℝ) / ((i.factorial : ℝ) * ((s - i).factorial : ℝ))) *
            (2 * √(2 * (s : ℝ) + 1) * z) ^ (s - i) := by rfl

/-- At $s = 0$ ($\nu = 1/2$), `paperMaternProfile 0` equals `RadialBasis.maternC0Profile 1`. -/
@[simp, grind =]
theorem paperMaternProfile_zero_eq_maternC0Profile (z : ℝ) :
    paperMaternProfile 0 z = RadialBasis.maternC0Profile 1 z := by
  simp [paperMaternProfile_def, RadialBasis.maternC0Profile_def]

/-- At $s = 1$ ($\nu = 3/2$), `paperMaternProfile 1` equals `RadialBasis.maternC2Profile √3`. -/
@[simp, grind =]
theorem paperMaternProfile_one_eq_maternC2Profile (z : ℝ) :
    paperMaternProfile 1 z = RadialBasis.maternC2Profile √3 z := by
  rw [paperMaternProfile_def, RadialBasis.maternC2Profile_def]
  simp only [Nat.cast_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num; ring

/-- At $s = 0$ ($\nu = 1/2$), the radial kernel induced by `paperMaternProfile 0` coincides with
`RadialBasis.maternC0Kernel 1`. -/
theorem paperMaternKernel_zero_eq_maternC0Kernel {E : Type*} [SeminormedAddCommGroup E]
    (x x' : E) :
    paperMaternProfile 0 ‖x - x'‖ = RadialBasis.maternC0Kernel 1 x x' := by
  rw [paperMaternProfile_zero_eq_maternC0Profile, RadialBasis.maternC0Kernel_def]

/-- At $s = 1$ ($\nu = 3/2$), the radial kernel induced by `paperMaternProfile 1` coincides with
`RadialBasis.maternC2Kernel √3`. -/
theorem paperMaternKernel_one_eq_maternC2Kernel {E : Type*} [SeminormedAddCommGroup E]
    (x x' : E) :
    paperMaternProfile 1 ‖x - x'‖ = RadialBasis.maternC2Kernel √3 x x' := by
  rw [paperMaternProfile_one_eq_maternC2Profile, RadialBasis.maternC2Kernel_def]

/-- Strict positive definiteness of the $s = 0$ ($\nu = 1/2$) Matérn kernel on any real
inner-product space. -/
theorem isStrictlyPosDefKernel_paperMatern_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    Matrix.IsStrictlyPosDefKernel (fun x x' : V ↦ paperMaternProfile 0 ‖x - x'‖) := by
  simp_rw [paperMaternKernel_zero_eq_maternC0Kernel]
  exact RadialBasis.isStrictlyPosDefKernel_maternC0Kernel zero_lt_one

/-- Strict positive definiteness of the $s = 1$ ($\nu = 3/2$) Matérn kernel on any real
inner-product space. -/
theorem isStrictlyPosDefKernel_paperMatern_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    Matrix.IsStrictlyPosDefKernel (fun x x' : V ↦ paperMaternProfile 1 ‖x - x'‖) := by
  simp_rw [paperMaternKernel_one_eq_maternC2Kernel]
  exact RadialBasis.isStrictlyPosDefKernel_maternC2Kernel (Real.sqrt_pos.mpr (by norm_num))

/-- Global $C^2$ regularity of the $s = 1$ ($\nu = 3/2$) Matérn kernel on any real inner-product
space. -/
theorem contDiff_paperMatern_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ContDiff ℝ 2 (fun p : V × V ↦ paperMaternProfile 1 ‖p.1 - p.2‖) := by
  simp_rw [paperMaternKernel_one_eq_maternC2Kernel]
  exact RadialBasis.contDiff_maternC2Kernel √3

/-- Identification of the Wendland truncated power base function
$\varphi_m(z) = (1 - z)_+^m = \max(0, 1 - z)^m$ with `Wendland.wendlandTruncPow`. -/
theorem paperWendlandBase_eq_wendlandTruncPow (m : ℕ) (z : ℝ) :
    max 0 (1 - z) ^ m = Wendland.wendlandTruncPow m z := by
  rw [Wendland.wendlandTruncPow_def, max_comm]

/-- Anisotropic scaling map $\mathbf{x} \mapsto (x_i / \ell_i)_{i=1}^d$ on $\mathbb{R}^d$. -/
noncomputable def anisoScaleMap {d : ℕ} (ℓ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x i / ℓ i)
      map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply, add_div]
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }

/-- Coordinatewise evaluation of `anisoScaleMap`. -/
@[simp]
lemma anisoScaleMap_apply {d : ℕ} (ℓ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    anisoScaleMap ℓ x i = x i / ℓ i := by rfl

/-- Injectivity of `anisoScaleMap ℓ` whenever every length scale $\ell_i$ is nonzero. -/
theorem anisoScaleMap_injective {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, ℓ i ≠ 0) :
    Function.Injective (anisoScaleMap ℓ) := fun x y hxy ↦ by
  ext i
  have hi : anisoScaleMap ℓ x i = anisoScaleMap ℓ y i := congrArg (fun v ↦ v i) hxy
  rw [anisoScaleMap_apply, anisoScaleMap_apply, div_left_inj₀ (hℓ i)] at hi
  exact hi

/-- Anisotropic scaled Euclidean distance between `x` and `y` under length scales `ℓ`. -/
noncomputable def anisoScaleDist {d : ℕ} (ℓ : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖anisoScaleMap ℓ x - anisoScaleMap ℓ y‖

/-- Definitional expansion of `anisoScaleDist`. -/
lemma anisoScaleDist_def {d : ℕ} (ℓ : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    anisoScaleDist ℓ x y = ‖anisoScaleMap ℓ x - anisoScaleMap ℓ y‖ := by rfl

/-- Coordinate formula for `anisoScaleDist ℓ x y` as a square root of scaled squares. -/
theorem anisoScaleDist_eq_sqrt {d : ℕ} (ℓ : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    anisoScaleDist ℓ x y = √(∑ i : Fin d, (x i - y i) ^ 2 / ℓ i ^ 2) := by
  rw [anisoScaleDist_def, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt <| Finset.sum_congr rfl fun i _ ↦ by
    simp only [PiLp.sub_apply, anisoScaleMap_apply, Real.norm_eq_abs, sq_abs, ← sub_div, div_pow]

/-- Squared coordinate formula for `anisoScaleDist ℓ x y ^ 2`. -/
theorem anisoScaleDist_sq {d : ℕ} (ℓ : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    anisoScaleDist ℓ x y ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 / ℓ i ^ 2 := by
  rw [anisoScaleDist_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- Anisotropic Gaussian kernel $\exp(-\sum_{i=1}^d (x_i - x'_i)^2 / \ell_i^2)$. -/
noncomputable def paperGaussianKernel {d : ℕ} (ℓ : Fin d → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-∑ i : Fin d, (x i - x' i) ^ 2 / ℓ i ^ 2)

/-- Definitional expansion of `paperGaussianKernel`. -/
lemma paperGaussianKernel_def {d : ℕ} (ℓ : Fin d → ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    paperGaussianKernel ℓ x x' = Real.exp (-∑ i : Fin d, (x i - x' i) ^ 2 / ℓ i ^ 2) := by rfl

/-- Identifying `paperGaussianKernel ℓ` with `RadialBasis.gaussianKernel 1` via `anisoScaleMap`. -/
theorem paperGaussianKernel_eq_gaussianKernel {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, 0 < ℓ i)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    paperGaussianKernel ℓ x x' =
      RadialBasis.gaussianKernel 1 (anisoScaleMap ℓ x) (anisoScaleMap ℓ x') := by
  rw [paperGaussianKernel_def, RadialBasis.gaussianKernel_def, neg_one_mul]
  congr 2
  have hsq : 0 ≤ ∑ i : Fin d, (x i - x' i) ^ 2 / ℓ i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_pos_of_pos (hℓ i)).le
  rw [EuclideanSpace.norm_eq, show (∑ i : Fin d, ‖(anisoScaleMap ℓ x - anisoScaleMap ℓ x') i‖ ^ 2) =
      ∑ i : Fin d, (x i - x' i) ^ 2 / ℓ i ^ 2 from Finset.sum_congr rfl fun i _ ↦ by
    simp only [PiLp.sub_apply, anisoScaleMap_apply, Real.norm_eq_abs, sq_abs, ← sub_div, div_pow],
    Real.sq_sqrt hsq]

/-- Isotropic specialization of `paperGaussianKernel` to constant length scale $c > 0$. -/
theorem paperGaussianKernel_const_eq_gaussianKernel {d : ℕ} {c : ℝ} (hc : 0 < c)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    paperGaussianKernel (fun _ ↦ c) x x' = RadialBasis.gaussianKernel (1 / c ^ 2) x x' := by
  rw [paperGaussianKernel_eq_gaussianKernel (fun _ ↦ hc) x x',
    RadialBasis.gaussianKernel_def, RadialBasis.gaussianKernel_def, neg_one_mul]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, anisoScaleMap_apply, ← sub_div, div_pow, ← Finset.sum_div]
  ring

/-- Strict positive definiteness of `paperGaussianKernel ℓ` for componentwise positive `ℓ`. -/
theorem isStrictlyPosDefKernel_paperGaussianKernel {d : ℕ} {ℓ : Fin d → ℝ}
    (hℓ : ∀ i, 0 < ℓ i) :
    Matrix.IsStrictlyPosDefKernel (paperGaussianKernel (d := d) ℓ) := by
  rw [show paperGaussianKernel (d := d) ℓ =
      fun x x' ↦ RadialBasis.gaussianKernel 1 (anisoScaleMap ℓ x) (anisoScaleMap ℓ x') from
    funext fun x ↦ funext fun x' ↦ paperGaussianKernel_eq_gaussianKernel hℓ x x']
  exact (RadialBasis.isStrictlyPosDefKernel_gaussianKernel zero_lt_one).comp_injective
    (anisoScaleMap_injective fun i ↦ (hℓ i).ne')

/-- Smoothness ($C^\infty$) of `Function.uncurry (paperGaussianKernel ℓ)`. -/
theorem contDiff_uncurry_paperGaussianKernel {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, 0 < ℓ i)
    (n : WithTop ℕ∞) :
    ContDiff ℝ n (Function.uncurry (paperGaussianKernel (d := d) ℓ)) := by
  rw [show Function.uncurry (paperGaussianKernel (d := d) ℓ) =
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-‖anisoScaleMap ℓ p.1 - anisoScaleMap ℓ p.2‖ ^ 2) from funext fun p ↦ by
      rw [Function.uncurry_apply_pair, paperGaussianKernel_eq_gaussianKernel hℓ,
        RadialBasis.gaussianKernel_def, neg_one_mul]]
  exact Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).comp
    (((anisoScaleMap ℓ).contDiff.comp contDiff_fst).sub
      ((anisoScaleMap ℓ).contDiff.comp contDiff_snd))).neg)

/-- Strict positive definiteness of the anisotropic $s = 0$ ($\nu = 1/2$) Matérn kernel. -/
theorem isStrictlyPosDefKernel_anisoMatern_zero {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    Matrix.IsStrictlyPosDefKernel
      (fun x x' : EuclideanSpace ℝ (Fin d) ↦ paperMaternProfile 0 (anisoScaleDist ℓ x x')) := by
  simp_rw [anisoScaleDist_def, paperMaternKernel_zero_eq_maternC0Kernel]
  exact (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel zero_lt_one).comp_injective
    (anisoScaleMap_injective fun i ↦ (hℓ i).ne')

/-- Strict positive definiteness of the anisotropic $s = 1$ ($\nu = 3/2$) Matérn kernel. -/
theorem isStrictlyPosDefKernel_anisoMatern_one {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    Matrix.IsStrictlyPosDefKernel
      (fun x x' : EuclideanSpace ℝ (Fin d) ↦ paperMaternProfile 1 (anisoScaleDist ℓ x x')) := by
  simp_rw [anisoScaleDist_def, paperMaternKernel_one_eq_maternC2Kernel]
  exact (RadialBasis.isStrictlyPosDefKernel_maternC2Kernel
    (Real.sqrt_pos.mpr (by norm_num))).comp_injective
    (anisoScaleMap_injective fun i ↦ (hℓ i).ne')

/-- Global $C^2$ regularity of the anisotropic $s = 1$ ($\nu = 3/2$) Matérn kernel for componentwise
positive `ℓ`. -/
theorem contDiff_anisoMatern_one {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        paperMaternProfile 1 (anisoScaleDist ℓ p.1 p.2)) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      paperMaternProfile 1 (anisoScaleDist ℓ p.1 p.2)) =
      fun p ↦ RadialBasis.maternC2Kernel √3 (anisoScaleMap ℓ p.1) (anisoScaleMap ℓ p.2) := by
    ext p
    rw [anisoScaleDist_eq_sqrt, paperMaternProfile_one_eq_maternC2Profile,
      RadialBasis.maternC2Kernel_def]
    congr 1
    rw [EuclideanSpace.norm_eq, Real.sqrt_inj
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_pos_of_pos (hℓ i)).le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [PiLp.sub_apply, anisoScaleMap_apply, Real.norm_eq_abs, sq_abs, ← sub_div, div_pow]
  rw [heq]
  exact (RadialBasis.contDiff_maternC2Kernel √3).comp
    (((anisoScaleMap ℓ).contDiff.comp contDiff_fst).prodMk
      ((anisoScaleMap ℓ).contDiff.comp contDiff_snd))

end StandardKernels

/-! ### 3. Optimal Experimental Design and Iterative-Method Prefix Optimality -/
section OptimalExperimentalDesign
variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gauss–Richardson optimal experimental design precision objective
$\mathbf{1}^\top \mathbf{K}_b(X)^{-1} \mathbf{1}$. -/
@[expose]
noncomputable def oedPrecisionObjective (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) : ℝ :=
  dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)

/-- Definitional expansion of `oedPrecisionObjective`. -/
lemma oedPrecisionObjective_def (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) :
    oedPrecisionObjective b ke x =
      dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) := by rfl

/-- Strict positivity of `oedPrecisionObjective b ke x` when `scaledErrorGram b ke x` is positive
definite on a nonempty design set. -/
theorem oedPrecisionObjective_pos [Nonempty ι] {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) :
    0 < oedPrecisionObjective b ke x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 i₀)
  simpa [oedPrecisionObjective_def] using hKb.inv.dotProduct_mulVec_pos hne

/-- Exact identity between `oedPrecisionObjective b ke x` and the reciprocal of the unscaled
continuum-limit posterior variance `(greUnitPosteriorCov b ke x z₀ z₀)⁻¹` at $b(z_0) = 0$ when
`scaledErrorGram b ke x` is positive definite on a nonempty design set. -/
theorem oedPrecisionObjective_eq_inv_greUnitPosteriorCov [Nonempty ι]
    (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (hKb : (scaledErrorGram b ke x).PosDef)
    {z₀ : α} (hz₀ : b z₀ = 0) :
    oedPrecisionObjective b ke x = (greUnitPosteriorCov b ke x z₀ z₀)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [greUnitPosteriorCov_zero_eq b ke x hz₀, ← oedPrecisionObjective_def,
      mul_inv_cancel₀ (oedPrecisionObjective_pos hKb).ne'])

/-- Variational optimality of the Gauss–Richardson weights: for any positive definite $\mathbf{K}_b$
and any normalized weight vector $w \in \mathbb{R}^\iota$ with $\mathbf{1}^\top w = 1$,
$(\mathbf{1}^\top \mathbf{K}_b^{-1} \mathbf{1})^{-1} \le w^\top \mathbf{K}_b w$. -/
theorem inv_oedPrecisionObjective_le_quadForm_of_sum_eq_one [Nonempty ι]
    {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef)
    {w : ι → ℝ} (hw : dotProduct (fun _ ↦ 1) w = 1) :
    (oedPrecisionObjective b ke x)⁻¹ ≤ dotProduct w (scaledErrorGram b ke x *ᵥ w) := by
  set K := scaledErrorGram b ke x; set s := oedPrecisionObjective b ke x
  have hs_pos : 0 < s := oedPrecisionObjective_pos hKb
  have hK_symm : Kᵀ = K := hKb.isHermitian.eq
  set w₀ : ι → ℝ := s⁻¹ • (K⁻¹ *ᵥ fun _ ↦ 1); set d : ι → ℝ := w - w₀
  have hKw₀ : K *ᵥ w₀ = s⁻¹ • (fun _ ↦ 1) := by
    dsimp [w₀]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hKb.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hw₀_sum : dotProduct (fun _ ↦ 1) w₀ = 1 := by
    change dotProduct (fun _ ↦ 1) (s⁻¹ • (K⁻¹ *ᵥ fun _ ↦ 1)) = 1
    rw [dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hs_pos.ne'
  have hd_sum : dotProduct (fun _ ↦ 1) d = 0 := by
    dsimp [d]; rw [dotProduct_sub, hw, hw₀_sum, sub_self]
  have hw₀_quad : dotProduct w₀ (K *ᵥ w₀) = s⁻¹ := by
    rw [hKw₀, dotProduct_smul, dotProduct_comm, hw₀_sum, smul_eq_mul, mul_one]
  have hcross1 : dotProduct d (K *ᵥ w₀) = 0 := by
    rw [hKw₀, dotProduct_smul, dotProduct_comm, hd_sum, smul_eq_mul, mul_zero]
  have hcross2 : dotProduct w₀ (K *ᵥ d) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK_symm, dotProduct_comm, hcross1]
  have hdecomp : dotProduct w (K *ᵥ w) = s⁻¹ + dotProduct d (K *ᵥ d) := by
    have hw_eq : w = w₀ + d := (add_sub_cancel w₀ w).symm
    rw [hw_eq, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hw₀_quad, hcross1, hcross2, add_zero, zero_add]
  have hd_nonneg : 0 ≤ dotProduct d (K *ᵥ d) := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · exact (hKb.dotProduct_mulVec_pos hd0).le
  linarith

/-- Enlarging an experimental design along an injective embedding $e : \iota_1 \hookrightarrow
\iota_2$ (with $x_1 = x_2 \circ e$) monotonically increases or preserves the OED precision objective
$\mathbf{1}^\top \mathbf{K}_b^{-1} \mathbf{1}$. -/
theorem oedPrecisionObjective_mono_of_injective {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {b : α → ℝ} {ke : α → α → ℝ} {x₂ : ι₂ → α}
    (hKb₂ : (scaledErrorGram b ke x₂).PosDef)
    {e : ι₁ → ι₂} (he : Function.Injective e) :
    oedPrecisionObjective b ke (x₂ ∘ e) ≤ oedPrecisionObjective b ke x₂ := by
  have : Nonempty ι₂ := Nonempty.map e ‹Nonempty ι₁›
  have hKb₁ : (scaledErrorGram b ke (x₂ ∘ e)).PosDef := hKb₂.submatrix he
  have hs₁_pos : 0 < oedPrecisionObjective b ke (x₂ ∘ e) := oedPrecisionObjective_pos hKb₁
  have hs₂_pos : 0 < oedPrecisionObjective b ke x₂ := oedPrecisionObjective_pos hKb₂
  set K₁ := scaledErrorGram b ke (x₂ ∘ e); set K₂ := scaledErrorGram b ke x₂
  set s₁ := oedPrecisionObjective b ke (x₂ ∘ e); set w₁ : ι₁ → ℝ := s₁⁻¹ • (K₁⁻¹ *ᵥ fun _ ↦ 1)
  let w₂ : ι₂ → ℝ := fun j ↦ ∑ i : ι₁, if e i = j then w₁ i else 0
  have hw₁_sum : dotProduct (fun _ ↦ 1) w₁ = 1 := by
    change dotProduct (fun _ ↦ 1) (s₁⁻¹ • (K₁⁻¹ *ᵥ fun _ ↦ 1)) = 1
    rw [dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hs₁_pos.ne'
  have hw₂_sum : dotProduct (fun _ ↦ 1) w₂ = 1 := by
    change (∑ j : ι₂, 1 * ∑ i : ι₁, if e i = j then w₁ i else 0) = 1
    simp_rw [one_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ i : ι₁, (∑ j : ι₂, if e i = j then w₁ i else 0) = w₁ i := fun i ↦ by simp
    simp_rw [hinner]
    simpa [dotProduct] using hw₁_sum
  have hw₂_quad : dotProduct w₂ (K₂ *ᵥ w₂) = s₁⁻¹ := by
    have hK₂w₂ : ∀ i : ι₁, (K₂ *ᵥ w₂) (e i) = (K₁ *ᵥ w₁) i := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, w₂, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single (e k)]
      · simp [K₁, K₂, scaledErrorGram_def]
      · intro j _ hje; simp [hje.symm]
      · intro h; exact (h (Finset.mem_univ (e k))).elim
    have hlhs : dotProduct w₂ (K₂ *ᵥ w₂) = dotProduct w₁ (K₁ *ᵥ w₁) := by
      change (∑ j : ι₂, (∑ i : ι₁, if e i = j then w₁ i else 0) * (K₂ *ᵥ w₂) j) =
        dotProduct w₁ (K₁ *ᵥ w₁)
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (e i)]
      · simp only [↓reduceIte, hK₂w₂ i]
      · intro j _ hje; simp [hje.symm]
      · intro h; exact (h (Finset.mem_univ (e i))).elim
    have hK₁w₁ : K₁ *ᵥ w₁ = s₁⁻¹ • (fun _ ↦ 1) := by
      dsimp [w₁]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hKb₁.det_pos.ne'.isUnit, Matrix.one_mulVec]
    rw [hlhs, hK₁w₁, dotProduct_smul, dotProduct_comm, hw₁_sum, smul_eq_mul, mul_one]
  have hle := inv_oedPrecisionObjective_le_quadForm_of_sum_eq_one hKb₂ hw₂_sum
  rw [hw₂_quad] at hle
  exact (inv_le_inv₀ hs₂_pos hs₁_pos).mp hle

/-- **Iterative-method prefix design optimality**: When an iterative numerical method produces
approximations along a sequence $x_0, \dots, x_N$ such that running up to step $k \le N$ yields
the prefix dataset $\{x_0, \dots, x_k\}$ at cost $c(x_k)$ and the final step satisfies
$c(x_N) \le C$, the full prefix design $\{x_0, \dots, x_N\}$ is budget-feasible and maximizes
`oedPrecisionObjective` over all prefix runs $0 \le k \le N$. -/
theorem iterativeDesign_optimal_of_prefix {N : ℕ} (b : α → ℝ) (ke : α → α → ℝ)
    (x : Fin (N + 1) → α) (hKb : (scaledErrorGram b ke x).PosDef)
    (cost : α → ℝ) (C : ℝ) (hbudget : cost (x (Fin.last N)) ≤ C) (k : ℕ) (hk : k ≤ N) :
    cost (x (Fin.last N)) ≤ C ∧
      oedPrecisionObjective b ke (fun i : Fin (k + 1) ↦ x (Fin.castLE (by omega) i)) ≤
        oedPrecisionObjective b ke x :=
  ⟨hbudget, oedPrecisionObjective_mono_of_injective hKb (Fin.castLE_injective (by omega))⟩

end OptimalExperimentalDesign

/-! ### 4. Multidimensional Output via Kronecker Products -/
section MultidimensionalOutput
variable {α τ ι κ : Type*}

/-- Separable tensor-product numerical analysis-informed covariance kernel on
$\mathcal{X} \times \mathcal{T}$. -/
def kroneckerPriorKernel (σ k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (kT : τ → τ → ℝ)
    (p p' : α × τ) : ℝ :=
  naInformedKernel σ k₀ b ke p.1 p'.1 * kT p.2 p'.2

/-- Definitional expansion of `kroneckerPriorKernel`. -/
lemma kroneckerPriorKernel_def (σ k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ) (kT : τ → τ → ℝ)
    (p p' : α × τ) :
    kroneckerPriorKernel σ k₀ b ke kT p p' =
      naInformedKernel σ k₀ b ke p.1 p'.1 * kT p.2 p'.2 := by rfl

/-- Kronecker product of two vectors $(u \otimes v)_{(i, j)} = u_i v_j$. -/
def kroneckerVec (u : ι → ℝ) (v : κ → ℝ) : ι × κ → ℝ :=
  fun p ↦ u p.1 * v p.2

/-- Definitional expansion of `kroneckerVec`. -/
@[simp, grind =]
lemma kroneckerVec_apply (u : ι → ℝ) (v : κ → ℝ) (p : ι × κ) :
    kroneckerVec u v p = u p.1 * v p.2 := by rfl

private lemma one_kronecker_one [DecidableEq ι] [DecidableEq κ] :
    (1 : Matrix ι ι ℝ).kroneckerMap (· * ·) (1 : Matrix κ κ ℝ) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]

section FintypeKroneckerMul
variable [Fintype ι] [Fintype κ]

/-- **Mixed-product property of the matrix Kronecker product**:
$(A \otimes B)(C \otimes D) = (AC) \otimes (BD)$. -/
theorem kronecker_mul_kronecker (A C : Matrix ι ι ℝ) (B D : Matrix κ κ ℝ) :
    A.kroneckerMap (· * ·) B * C.kroneckerMap (· * ·) D =
      (A * C).kroneckerMap (· * ·) (B * D) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Mixed-product action of a Kronecker matrix on a Kronecker vector:
$(A \otimes B)(u \otimes v) = (Au) \otimes (Bv)$. -/
theorem kronecker_mulVec_kroneckerVec (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    A.kroneckerMap (· * ·) B *ᵥ kroneckerVec u v = kroneckerVec (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, k⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, kroneckerVec_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Dot product of Kronecker vectors factors as the product of dot products:
$(u_1 \otimes v_1)^\top (u_2 \otimes v_2) = (u_1^\top u_2)(v_1^\top v_2)$. -/
theorem dotProduct_kroneckerVec (u₁ u₂ : ι → ℝ) (v₁ v₂ : κ → ℝ) :
    dotProduct (kroneckerVec u₁ v₁) (kroneckerVec u₂ v₂) =
      dotProduct u₁ u₂ * dotProduct v₁ v₂ := by
  simp only [dotProduct, kroneckerVec_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma dotProduct_kroneckerVec_kroneckerMap_mulVec (u : ι → ℝ) (v : κ → ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (Y : ι × κ → ℝ) :
    dotProduct (kroneckerVec u v) (A.kroneckerMap (· * ·) B *ᵥ Y) =
      dotProduct u (A *ᵥ fun i ↦ dotProduct v (B *ᵥ fun l ↦ Y (i, l))) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, kroneckerVec_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

end FintypeKroneckerMul

section FintypeKronecker
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Kronecker product matrix inversion identity**: when $\det A \ne 0$ and $\det B \ne 0$,
$(A \otimes B)^{-1} = A^{-1} \otimes B^{-1}$. -/
theorem kronecker_inv {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (A.kroneckerMap (· * ·) B)⁻¹ = A⁻¹.kroneckerMap (· * ·) B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [kronecker_mul_kronecker, Matrix.mul_nonsing_inv _ hA.isUnit,
    Matrix.mul_nonsing_inv _ hB.isUnit, one_kronecker_one]

/-- The output-domain Gram matrix $\mathbf{K}_{\mathcal{T}}$ with entries
$k_{\mathcal{T}}(t_j, t_l)$. -/
def outputGram (kT : τ → τ → ℝ) (t : κ → τ) : Matrix κ κ ℝ :=
  Matrix.of fun j l ↦ kT (t j) (t l)

/-- The output-domain cross-covariance vector $\mathbf{k}_{\mathcal{T}}(s)$ with entries
$k_{\mathcal{T}}(t_j, s)$. -/
def outputVec (kT : τ → τ → ℝ) (t : κ → τ) (s : τ) : κ → ℝ :=
  fun j ↦ kT (t j) s

/-- The finite-$k_0$ multidimensional Gaussian process posterior mean on a Cartesian grid
$X_n = \{x_i\} \times \{t_j\}$. -/
noncomputable def multiFinitePriorPosteriorMean (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ)
    (kT : τ → τ → ℝ) (x : ι → α) (t : κ → τ) (Y : ι × κ → ℝ) (z : α) (s : τ) : ℝ :=
  dotProduct (kroneckerVec (finitePriorVec k₀ b ke x z) (outputVec kT t s))
    (((finitePriorGram k₀ b ke x).kroneckerMap (· * ·) (outputGram kT t))⁻¹ *ᵥ Y)

/-- The limiting Gauss–Richardson multidimensional posterior mean $m_n[f](z, s)$ as
$k_0 \to \infty$. -/
noncomputable def greMultiPosteriorMean (b : α → ℝ) (ke : α → α → ℝ) (kT : τ → τ → ℝ)
    (x : ι → α) (t : κ → τ) (Y : ι × κ → ℝ) (z : α) (s : τ) : ℝ :=
  grePosteriorMean b ke x
    (fun i ↦ dotProduct (outputVec kT t s) ((outputGram kT t)⁻¹ *ᵥ fun l ↦ Y (i, l))) z

/-- Exact Kronecker factorization of `multiFinitePriorPosteriorMean` into the scalar
`finitePriorPosteriorMean` applied to the $\mathcal{T}$-kriged slice vector. -/
theorem multiFinitePriorPosteriorMean_eq (k₀ : ℝ)
    {b : α → ℝ} {ke : α → α → ℝ} {kT : τ → τ → ℝ} {x : ι → α} {t : κ → τ}
    (hKb : (scaledErrorGram b ke x).PosDef) (hKT : (outputGram kT t).det ≠ 0)
    (Y : ι × κ → ℝ) (z : α) (s : τ) :
    multiFinitePriorPosteriorMean k₀ b ke kT x t Y z s =
      finitePriorPosteriorMean k₀ b ke x
        (fun i ↦ dotProduct (outputVec kT t s) ((outputGram kT t)⁻¹ *ᵥ fun l ↦ Y (i, l))) z := by
  rw [multiFinitePriorPosteriorMean,
    kronecker_inv (posDef_finitePriorGram k₀ hKb).det_pos.ne' hKT,
    dotProduct_kroneckerVec_kroneckerMap_mulVec, finitePriorPosteriorMean_def]

/-- **$k_0 \to \infty$ convergence of the multidimensional posterior mean**: as $k_0 \to \infty$,
`multiFinitePriorPosteriorMean k₀ b ke kT x t Y z s` converges to
`greMultiPosteriorMean b ke kT x t Y z s`. -/
theorem tendsto_multiFinitePriorPosteriorMean_atTop [Nonempty ι]
    {b : α → ℝ} {ke : α → α → ℝ} {kT : τ → τ → ℝ} {x : ι → α} {t : κ → τ}
    (hKb : (scaledErrorGram b ke x).PosDef) (hKT : (outputGram kT t).det ≠ 0)
    (Y : ι × κ → ℝ) (z : α) (s : τ) :
    Tendsto (fun k₀ : ℝ ↦ multiFinitePriorPosteriorMean k₀ b ke kT x t Y z s) atTop
      (𝓝 (greMultiPosteriorMean b ke kT x t Y z s)) := by
  simp_rw [multiFinitePriorPosteriorMean_eq _ hKb hKT]
  exact tendsto_finitePriorPosteriorMean_atTop hKb _ z

/-- The finite-$k_0$ unscaled multidimensional posterior covariance on a Cartesian grid. -/
noncomputable def multiFinitePriorUnitPosteriorCov (k₀ : ℝ) (b : α → ℝ) (ke : α → α → ℝ)
    (kT : τ → τ → ℝ) (x : ι → α) (t : κ → τ) (z : α) (s : τ) (z' : α) (s' : τ) : ℝ :=
  (k₀ ^ 2 + scaledErrorKernel b ke z z') * kT s s' -
    dotProduct (kroneckerVec (finitePriorVec k₀ b ke x z) (outputVec kT t s))
      (((finitePriorGram k₀ b ke x).kroneckerMap (· * ·) (outputGram kT t))⁻¹ *ᵥ
        kroneckerVec (finitePriorVec k₀ b ke x z') (outputVec kT t s'))

/-- The limiting Gauss–Richardson unscaled multidimensional posterior covariance as
$k_0 \to \infty$. -/
noncomputable def greMultiUnitPosteriorCov (b : α → ℝ) (ke : α → α → ℝ)
    (kT : τ → τ → ℝ) (x : ι → α) (t : κ → τ) (z : α) (s : τ) (z' : α) (s' : τ) : ℝ :=
  let cT := dotProduct (outputVec kT t s) ((outputGram kT t)⁻¹ *ᵥ outputVec kT t s')
  scaledErrorKernel b ke z z' * kT s s' -
    cT * (dotProduct (scaledErrorVec b ke x z)
        ((scaledErrorGram b ke x)⁻¹ *ᵥ scaledErrorVec b ke x z') -
      (dotProduct (scaledErrorVec b ke x z) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) - 1) *
        (dotProduct (scaledErrorVec b ke x z') ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) - 1) /
        dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1))

/-- Exact decomposition of the finite-$k_0$ multidimensional posterior covariance. -/
theorem multiFinitePriorUnitPosteriorCov_eq (k₀ : ℝ)
    {b : α → ℝ} {ke : α → α → ℝ} {kT : τ → τ → ℝ} {x : ι → α} {t : κ → τ}
    (hKb : (scaledErrorGram b ke x).PosDef) (hKT : (outputGram kT t).det ≠ 0)
    (z : α) (s : τ) (z' : α) (s' : τ) :
    let cT := dotProduct (outputVec kT t s) ((outputGram kT t)⁻¹ *ᵥ outputVec kT t s')
    multiFinitePriorUnitPosteriorCov k₀ b ke kT x t z s z' s' =
      k₀ ^ 2 * (kT s s' - cT) + scaledErrorKernel b ke z z' * kT s s' -
        cT * (scaledErrorKernel b ke z z' - finitePriorUnitPosteriorCov k₀ b ke x z z') := by
  intro cT
  rw [multiFinitePriorUnitPosteriorCov,
    kronecker_inv (posDef_finitePriorGram k₀ hKb).det_pos.ne' hKT,
    kronecker_mulVec_kroneckerVec, dotProduct_kroneckerVec, finitePriorUnitPosteriorCov_def]
  dsimp [cT]; ring

/-- Vanishing of the output Schur complement
$k_{\mathcal{T}}(s, s') - \mathbf{k}_{\mathcal{T}}(s)^\top \mathbf{K}_{\mathcal{T}}^{-1}
\mathbf{k}_{\mathcal{T}}(s') = 0$ whenever $s = t_j$ belongs to the training output nodes. -/
theorem kT_schur_eq_zero_of_left_node {kT : τ → τ → ℝ} (hkT_symm : ∀ u v, kT u v = kT v u)
    {t : κ → τ} (hKT : (outputGram kT t).det ≠ 0) (j : κ) (s' : τ) :
    kT (t j) s' -
      dotProduct (outputVec kT t (t j)) ((outputGram kT t)⁻¹ *ᵥ outputVec kT t s') = 0 := by
  have hsymm : ((outputGram kT t)⁻¹)ᵀ = (outputGram kT t)⁻¹ :=
    (Matrix.IsSymm.ext fun a b ↦ hkT_symm (t b) (t a)).inv.eq
  have hcol : outputVec kT t (t j) = outputGram kT t *ᵥ Pi.single j 1 := by
    ext l; simp [Matrix.mulVec_single, outputVec, outputGram]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hcol, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hKT.isUnit, Matrix.one_mulVec]
  simp [outputVec]

/-- **$k_0 \to \infty$ convergence of the multidimensional posterior covariance at training
outputs**: whenever $k_{\mathcal{T}}(s, s') - \mathbf{k}_{\mathcal{T}}(s)^\top
\mathbf{K}_{\mathcal{T}}^{-1} \mathbf{k}_{\mathcal{T}}(s') = 0$, `multiFinitePriorUnitPosteriorCov
k₀ b ke kT x t z s z' s'` converges as $k_0 \to \infty$ to
`greMultiUnitPosteriorCov b ke kT x t z s z' s'`. -/
theorem tendsto_multiFinitePriorUnitPosteriorCov_atTop [Nonempty ι]
    {b : α → ℝ} {ke : α → α → ℝ} {kT : τ → τ → ℝ} {x : ι → α} {t : κ → τ}
    (hKb : (scaledErrorGram b ke x).PosDef) (hKT : (outputGram kT t).det ≠ 0)
    (z : α) {s : τ} (z' : α) {s' : τ}
    (hschur : kT s s' -
      dotProduct (outputVec kT t s) ((outputGram kT t)⁻¹ *ᵥ outputVec kT t s') = 0) :
    Tendsto (fun k₀ : ℝ ↦ multiFinitePriorUnitPosteriorCov k₀ b ke kT x t z s z' s') atTop
      (𝓝 (greMultiUnitPosteriorCov b ke kT x t z s z' s')) := by
  set cT := dotProduct (outputVec kT t s) ((outputGram kT t)⁻¹ *ᵥ outputVec kT t s')
  have hlim_eq : greMultiUnitPosteriorCov b ke kT x t z s z' s' =
      scaledErrorKernel b ke z z' * kT s s' -
        cT * (scaledErrorKernel b ke z z' - greUnitPosteriorCov b ke x z z') := by
    rw [greMultiUnitPosteriorCov, greUnitPosteriorCov_def]
    dsimp [cT]; ring
  rw [hlim_eq]
  refine (tendsto_const_nhds.sub
    ((tendsto_const_nhds.sub (tendsto_finitePriorUnitPosteriorCov_atTop hKb z z')).const_mul
      cT)).congr' ?_
  filter_upwards with k₀
  rw [multiFinitePriorUnitPosteriorCov_eq k₀ hKb hKT z s z' s', hschur, mul_zero, zero_add]

/-- At any left training output node $s = t_j$ and arbitrary $s' \in \mathcal{T}$, the
multidimensional posterior covariance factors as
$k_{\mathcal{T}}(t_j, s') \cdot \mathrm{greUnitPosteriorCov}(z, z')$. -/
theorem greMultiUnitPosteriorCov_nodes_eq {b : α → ℝ} {ke : α → α → ℝ} {kT : τ → τ → ℝ}
    (hkT_symm : ∀ u v, kT u v = kT v u) {x : ι → α} {t : κ → τ}
    (hKT : (outputGram kT t).det ≠ 0) (z : α) (j : κ) (z' : α) (s' : τ) :
    greMultiUnitPosteriorCov b ke kT x t z (t j) z' s' =
      kT (t j) s' * greUnitPosteriorCov b ke x z z' := by
  have hcT : dotProduct (outputVec kT t (t j)) ((outputGram kT t)⁻¹ *ᵥ outputVec kT t s') =
      kT (t j) s' :=
    (sub_eq_zero.mp (kT_schur_eq_zero_of_left_node hkT_symm hKT j s')).symm
  rw [greMultiUnitPosteriorCov, greUnitPosteriorCov_def, hcT]
  ring

end FintypeKronecker
end MultidimensionalOutput

end Papers.arxiv_2401_07562
