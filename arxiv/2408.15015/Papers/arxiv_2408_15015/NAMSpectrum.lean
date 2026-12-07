module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_15015.NAMJacobian

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Newton Approximation Method (NAM): Spectral Bounds, Invertibility, and Non-PD Counterexample

Gershgorin column-disc localization, symmetric diagonal similarity, Sylvester factorization,
real spectral lower bound $\ge 1$, determinant lower bound, invertibility of the NAM Jacobian,
and the counterexample refuting symmetry/positive-definiteness of $J_T$
(`\label{lemma: Newton-Jacobian}` and `\label{proof: Newton-Jacobian}` in
`main.tex` lines 402–419 and 1034–1046).

## Main declarations
* `namKMatrix`, `namKMatrix_def`, `namKMatrix_apply`, `namMMatrix_eq_mul_namKMatrix`.
* `namCMatrix_sub_namMMatrix_offDiagColSum`, `isColDiagDominant_namCMatrix_sub_namMMatrix`,
  `gershgorinColDisc_namCMatrix_sub_namMMatrix_re_nonneg`,
  `spectrum_namCMatrix_sub_namMMatrix_re_nonneg`.
* `isSymm_similarity_namCMatrix_sub_namMMatrix`,
  `posSemidef_similarity_namCMatrix_sub_namMMatrix`, `namGammaMatrix_diag_nonneg`.
* `eigenvalue_namJacobianMatrix_complex`, `mem_spectrum_namJacobianMatrix_complex`,
  `eigenvalue_namJacobianMatrix_real`, `one_le_det_namJacobianMatrix`,
  `isUnit_namJacobianMatrix`, `zero_notMem_spectrum_namJacobianMatrix`.
* `bool_pmf_sum_local`, `quad_gen_props`, `not_namJacobianMatrix_posDef`.

## Source correspondence (`main.tex`)
* `\label{lemma: Newton-Jacobian}` and `\label{proof: Newton-Jacobian}` (`lines 402–419,
  1034–1046`): Gershgorin localization, diagonal similarity to a symmetric PSD matrix, Sylvester
  factorization, real eigenvalues $\ge 1$, determinant $\ge 1$, and invertibility
  `isUnit_namJacobianMatrix`.

## Formalization notes
* In `\label{lemma: Newton-Jacobian}` (`lines 403, 1043`), $J_T$ is claimed positive definite
  ($x^\top J_T x > 0$). On `Bool` with $f(t) = (t-1)^2$, $J_T$ is neither symmetric nor positive
  definite (`not_namJacobianMatrix_posDef`), though all eigenvalues are real and $\ge 1$. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 2. Gershgorin Discs, Similarity Symmetry, Spectrum $\ge 1$, and Invertibility -/

section SpectralProperties
variable {X : Type*} [Fintype X]

section KMatrixDefs

/-- Symmetric kernel matrix
$K[h, u](i, j) = \sum_x p_X(x) \frac{A[u](x, i) A[u](x, j)}{(\sum_k h(k) A[u](x, k))^2}$
satisfying $M[h, u](i, j) = h(i) K[h, u](i, j)$. -/
def namKMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j ↦ ∑ x : X, (p_X x).toReal *
    (rdpfTiltA d f p_X s_D s_P u x i * rdpfTiltA d f p_X s_D s_P u x j) /
      (∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k) ^ 2

/-- Definitional unfolding of `namKMatrix`. -/
theorem namKMatrix_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) :
    namKMatrix d f p_X s_D s_P h u =
      Matrix.of fun i j ↦ ∑ x : X, (p_X x).toReal *
        (rdpfTiltA d f p_X s_D s_P u x i * rdpfTiltA d f p_X s_D s_P u x j) /
          (∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k) ^ 2 := by
  rfl

/-- Entrywise evaluation of `namKMatrix`. -/
@[simp, grind =]
theorem namKMatrix_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i j : X) :
    namKMatrix d f p_X s_D s_P h u i j =
      ∑ x : X, (p_X x).toReal *
        (rdpfTiltA d f p_X s_D s_P u x i * rdpfTiltA d f p_X s_D s_P u x j) /
          (∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k) ^ 2 := by
  rfl

/-- Factorization `namMMatrix ... i j = h i * namKMatrix ... i j`. -/
theorem namMMatrix_eq_mul_namKMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i j : X) :
    namMMatrix d f p_X s_D s_P h u i j = h i * namKMatrix d f p_X s_D s_P h u i j := by
  rw [namMMatrix_apply, namKMatrix_apply]

end KMatrixDefs

section GershgorinAndSimilarity
variable [DecidableEq X]

/-- Off-diagonal column sum of `C[h, u] - M[h, u]` equals its diagonal entry
`c(j) - M(j, j)` (`≥ 0`), so `C - M` is column diagonally dominant. -/
theorem namCMatrix_sub_namMMatrix_offDiagColSum (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_pos : ∃ i, 0 < h i)
    (u : X → ℝ) (j : X) :
    (namCMatrix d f p_X s_D s_P h u - namMMatrix d f p_X s_D s_P h u).offDiagColSum j =
      rdpfCoeffC d f p_X s_D s_P h u j - namMMatrix d f p_X s_D s_P h u j j := by
  rw [Matrix.offDiagColSum_def]
  have hterm : ∀ i ∈ Finset.univ.erase j,
      ‖(namCMatrix d f p_X s_D s_P h u - namMMatrix d f p_X s_D s_P h u) i j‖ =
        namMMatrix d f p_X s_D s_P h u i j := fun i hi ↦ by
    rw [Matrix.sub_apply, namCMatrix_apply,
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Finset.mem_erase.mp hi).1),
      zero_sub, norm_neg, Real.norm_of_nonneg (namMMatrix_nonneg d f p_X s_D s_P hh_nn u i j)]
  rw [Finset.sum_congr rfl hterm]
  have hadd := Finset.sum_erase_add Finset.univ (fun i ↦ namMMatrix d f p_X s_D s_P h u i j)
    (Finset.mem_univ j)
  linarith [sum_namMMatrix_col d f p_X s_D s_P hh_nn hh_pos u j]

/-- Column diagonal dominance of `C[h, u] - M[h, u]`. -/
theorem isColDiagDominant_namCMatrix_sub_namMMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_pos : ∃ i, 0 < h i) (u : X → ℝ) :
    (namCMatrix d f p_X s_D s_P h u - namMMatrix d f p_X s_D s_P h u).IsColDiagDominant := by
  intro j
  rw [namCMatrix_sub_namMMatrix_offDiagColSum d f p_X s_D s_P hh_nn hh_pos u j,
    Matrix.sub_apply, namCMatrix_apply, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
    Real.norm_of_nonneg
      (sub_nonneg.mpr (namMMatrix_diag_le_rdpfCoeffC d f p_X s_D s_P hh_nn hh_pos u j))]

/-- Every Gershgorin column disc of `(C - M).map Complex.ofReal` lies in `{z : ℂ | 0 ≤ z.re}`
(`\label{proof: Newton-Jacobian}`, lines 1034–1038). -/
theorem gershgorinColDisc_namCMatrix_sub_namMMatrix_re_nonneg (d : X → X → ℝ) (f : ℝ → ℝ)
    (p_X : PMF X) (s_D s_P : ℝ) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_pos : ∃ i, 0 < h i)
    (u : X → ℝ) (j : X) {z : ℂ}
    (hz : z ∈ ((namCMatrix d f p_X s_D s_P h u -
      namMMatrix d f p_X s_D s_P h u).map Complex.ofReal).gershgorinColDisc j) :
    0 ≤ z.re := by
  let B := namCMatrix d f p_X s_D s_P h u - namMMatrix d f p_X s_D s_P h u
  rw [Matrix.mem_gershgorinColDisc_iff] at hz
  have hoff : (B.map Complex.ofReal).offDiagColSum j = B.offDiagColSum j := by
    simp only [Matrix.offDiagColSum_def]; exact Finset.sum_congr rfl fun i _ ↦ Complex.norm_real _
  rw [show (B.map Complex.ofReal) j j = ((B j j : ℝ) : ℂ) from rfl, hoff,
    namCMatrix_sub_namMMatrix_offDiagColSum d f p_X s_D s_P hh_nn hh_pos u j] at hz
  have hre_le : (B j j : ℝ) - z.re ≤ ‖z - ((B j j : ℝ) : ℂ)‖ := by
    rw [show (B j j : ℝ) - z.re = (-(z - ((B j j : ℝ) : ℂ))).re by simp]
    exact (Complex.re_le_norm _).trans (by rw [norm_neg])
  have hBjj : B j j = rdpfCoeffC d f p_X s_D s_P h u j - namMMatrix d f p_X s_D s_P h u j j := by
    simp [B]
  linarith

/-- Every complex eigenvalue of `C[h, u] - M[h, u]` has nonnegative real part by Gershgorin's
column-disc theorem. -/
theorem spectrum_namCMatrix_sub_namMMatrix_re_nonneg (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_pos : ∃ i, 0 < h i) (u : X → ℝ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((namCMatrix d f p_X s_D s_P h u -
      namMMatrix d f p_X s_D s_P h u).map Complex.ofReal)) :
    0 ≤ μ.re := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Matrix.spectrum_subset_iUnion_gershgorinColDisc _ hμ)
  exact gershgorinColDisc_namCMatrix_sub_namMMatrix_re_nonneg d f p_X s_D s_P hh_nn hh_pos u j hj

private lemma dKd_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i j : X) :
    (Matrix.diagonal (fun k ↦ Real.sqrt (h k)) * namKMatrix d f p_X s_D s_P h u *
      Matrix.diagonal (fun k ↦ Real.sqrt (h k))) i j =
      Real.sqrt (h i) * namKMatrix d f p_X s_D s_P h u i j * Real.sqrt (h j) := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma isSymm_namBSym (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) :
    let D := Matrix.diagonal (fun i ↦ Real.sqrt (h i))
    (namCMatrix d f p_X s_D s_P h u - D * namKMatrix d f p_X s_D s_P h u * D).IsSymm := by
  intro D; ext i j; dsimp [D]
  rw [namCMatrix_apply, namCMatrix_apply, dKd_apply, dKd_apply]
  have hdiag : (if j = i then rdpfCoeffC d f p_X s_D s_P h u j else 0) =
      if i = j then rdpfCoeffC d f p_X s_D s_P h u i else 0 := by
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hK : namKMatrix d f p_X s_D s_P h u j i = namKMatrix d f p_X s_D s_P h u i j := by
    simp only [namKMatrix_apply]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hdiag, hK]; ring

private lemma posSemidef_namBSym (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i) (hh_pos : ∃ i, 0 < h i) (u : X → ℝ) :
    let D := Matrix.diagonal (fun i ↦ Real.sqrt (h i))
    (namCMatrix d f p_X s_D s_P h u - D * namKMatrix d f p_X s_D s_P h u * D).PosSemidef := by
  intro D; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
    exact (isSymm_namBSym d f p_X s_D s_P h u).apply i j
  let Z (x : X) : ℝ := ∑ k : X, h k * rdpfTiltA d f p_X s_D s_P u x k
  let q (x i : X) : ℝ := rdpfTiltA d f p_X s_D s_P u x i / Z x
  have hfirst : star z ⬝ᵥ (namCMatrix d f p_X s_D s_P h u -
      D * namKMatrix d f p_X s_D s_P h u * D) *ᵥ z =
      (∑ i : X, rdpfCoeffC d f p_X s_D s_P h u i * z i ^ 2) -
        ∑ x : X, (p_X x).toReal * (∑ i : X, Real.sqrt (h i) * q x i * z i) ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial]; congr 1
    · rw [namCMatrix_def, dotProduct]; simp_rw [Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · have hdkd : z ⬝ᵥ (D * namKMatrix d f p_X s_D s_P h u * D) *ᵥ z =
          ∑ i : X, ∑ j : X, z i *
            (Real.sqrt (h i) * namKMatrix d f p_X s_D s_P h u i j * Real.sqrt (h j) * z j) := by
        rw [dotProduct]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; dsimp [D]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dKd_apply]
      rw [hdkd]; simp_rw [namKMatrix_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      symm; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [q, Z]; ring
  rw [hfirst, sub_nonneg]
  have hcs (x : X) : (∑ i : X, Real.sqrt (h i) * q x i * z i) ^ 2 ≤ ∑ i : X, q x i * z i ^ 2 := by
    have hZx : 0 < Z x := sum_mul_rdpfTiltA_pos_local hh_nn hh_pos d f p_X s_D s_P u x
    have hq_nn (i : X) : 0 ≤ q x i := div_nonneg (rdpfTiltA_pos d f p_X s_D s_P u x i).le hZx.le
    let a : X → ℝ := fun i ↦ Real.sqrt (h i * q x i)
    let b : X → ℝ := fun i ↦ Real.sqrt (q x i) * z i
    have hab (i : X) : a i * b i = Real.sqrt (h i) * q x i * z i := by
      dsimp [a, b]; rw [Real.sqrt_mul (hh_nn i), mul_assoc, ← mul_assoc (Real.sqrt (q x i)),
        Real.mul_self_sqrt (hq_nn i)]; ring
    have ha_sum : ∑ i : X, a i ^ 2 = 1 := by
      have ha2 (i : X) : a i ^ 2 = h i * rdpfTiltA d f p_X s_D s_P u x i / Z x := by
        dsimp [a, q]; rw [Real.sq_sqrt (mul_nonneg (hh_nn i) (hq_nn i)), mul_div_assoc]
      simp_rw [ha2, ← Finset.sum_div]; exact div_self hZx.ne'
    have hb_sum : ∑ i : X, b i ^ 2 = ∑ i : X, q x i * z i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [b]; rw [mul_pow, Real.sq_sqrt (hq_nn i)]
    have hle := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    simp_rw [hab] at hle; rwa [ha_sum, one_mul, hb_sum] at hle
  calc (∑ x : X, (p_X x).toReal * (∑ i : X, Real.sqrt (h i) * q x i * z i) ^ 2)
      ≤ ∑ x : X, (p_X x).toReal * ∑ i : X, q x i * z i ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hcs x) ENNReal.toReal_nonneg
    _ = ∑ i : X, rdpfCoeffC d f p_X s_D s_P h u i * z i ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [rdpfCoeffC_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by dsimp [q, Z]; ring

private lemma similarity_namCMatrix_sub_namMMatrix_eq (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) {h : X → ℝ} (hh_pos : ∀ i, 0 < h i) (u : X → ℝ) :
    let S := Matrix.diagonal (fun i ↦ Real.sqrt (h i))
    S⁻¹ * (namCMatrix d f p_X s_D s_P h u - namMMatrix d f p_X s_D s_P h u) * S =
      namCMatrix d f p_X s_D s_P h u - S * namKMatrix d f p_X s_D s_P h u * S := by
  intro S
  have hsq : ∀ k, Real.sqrt (h k) ≠ 0 := fun k ↦ (Real.sqrt_pos.mpr (hh_pos k)).ne'
  have hS_inv : S⁻¹ = Matrix.diagonal (fun i ↦ (Real.sqrt (h i))⁻¹) :=
    Matrix.inv_eq_right_inv <| by
      dsimp [S]; rw [Matrix.diagonal_mul_diagonal]; ext i j
      rw [Matrix.diagonal_apply, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij, hsq]
  rw [Matrix.mul_sub, Matrix.sub_mul]; ext i j; dsimp [S]
  rw [hS_inv, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul, namCMatrix_apply, namMMatrix_eq_mul_namKMatrix]
  have hi_sq : (Real.sqrt (h i))⁻¹ * h i = Real.sqrt (h i) := by
    conv_lhs => rhs; rw [← Real.mul_self_sqrt (hh_pos i).le]
    rw [← mul_assoc, inv_mul_cancel₀ (hsq i), one_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [mul_assoc (Real.sqrt (h i))⁻¹, mul_comm (rdpfCoeffC ..), ← mul_assoc,
      inv_mul_cancel₀ (hsq i), one_mul, ← mul_assoc (Real.sqrt (h i))⁻¹ (h i), hi_sq]
  · simp [hij, ← mul_assoc (Real.sqrt (h i))⁻¹ (h i), hi_sq]

/-- For $h > 0$, setting $S = \mathrm{diag}(\sqrt{h_i})$, the similarity transform
$S^{-1}(C[h, u] - M[h, u]) S$ is symmetric. -/
theorem isSymm_similarity_namCMatrix_sub_namMMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) {h : X → ℝ} (hh_pos : ∀ i, 0 < h i) (u : X → ℝ) :
    let S := Matrix.diagonal (fun i ↦ Real.sqrt (h i))
    (S⁻¹ * (namCMatrix d f p_X s_D s_P h u - namMMatrix d f p_X s_D s_P h u) * S).IsSymm := by
  intro S; rw [similarity_namCMatrix_sub_namMMatrix_eq d f p_X s_D s_P hh_pos u]
  exact isSymm_namBSym d f p_X s_D s_P h u

/-- For $h > 0$, setting $S = \mathrm{diag}(\sqrt{h_i})$, the similarity transform
$S^{-1}(C[h, u] - M[h, u]) S$ is symmetric positive semidefinite. -/
theorem posSemidef_similarity_namCMatrix_sub_namMMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) {h : X → ℝ} (hh_pos : ∀ i, 0 < h i) (u : X → ℝ) :
    let S := Matrix.diagonal (fun i ↦ Real.sqrt (h i))
    (S⁻¹ * (namCMatrix d f p_X s_D s_P h u - namMMatrix d f p_X s_D s_P h u) * S).PosSemidef := by
  intro S; rw [similarity_namCMatrix_sub_namMMatrix_eq d f p_X s_D s_P hh_pos u]
  obtain ⟨i₀⟩ := p_X.support_nonempty
  exact posSemidef_namBSym d f p_X s_D s_P (fun i ↦ (hh_pos i).le) ⟨i₀, hh_pos i₀⟩ u

omit [Fintype X] [DecidableEq X] in
private lemma namGamma0_nonneg {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {u : X → ℝ} (hu : ∀ i, 0 < u i) (i : X) :
    0 ≤ s_P * ((p_X i).toReal ^ 2 / u i ^ 3) * deriv (deriv f) ((p_X i).toReal / u i) := by
  have hpi := ENNReal.toReal_pos (hp i) (p_X.apply_ne_top i)
  have hdn := deriv_fDivDualTilt_right_nonneg hf_cvx hf_c2 hpi (hu i)
  rw [(deriv_fDivDualTilt_right hf_c2 hpi (hu i)).deriv] at hdn
  rw [mul_assoc]; exact mul_nonneg hsP hdn

omit [Fintype X] in
/-- Nonnegativity of every diagonal entry of `namGammaMatrix` when $f$ is convex and $C^2$ on
$(0, \infty)$, $s_P \ge 0$, $h \ge 0$, and $u > 0$. -/
theorem namGammaMatrix_diag_nonneg {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    {u : X → ℝ} (hu : ∀ i, 0 < u i) (i : X) :
    0 ≤ namGammaMatrix f p_X s_P h u i i := by
  rw [namGammaMatrix_apply, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
  simpa [mul_assoc, mul_left_comm] using
    mul_nonneg (hh_nn i) (namGamma0_nonneg hf_cvx hf_c2 hp hsP hu i)

private lemma namJacobian_sylvester_decomp {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    (hh_pos : ∃ i, 0 < h i) {u : X → ℝ} (hu : ∀ i, 0 < u i) :
    ∃ P G : Matrix X X ℝ,
      namJacobianMatrix d f p_X s_D s_P h u = 1 + P * G ∧ (G * P).PosSemidef := by
  let D := Matrix.diagonal (fun i ↦ Real.sqrt (h i))
  let γ₀ : X → ℝ := fun i ↦
    s_P * ((p_X i).toReal ^ 2 / u i ^ 3) * deriv (deriv f) ((p_X i).toReal / u i)
  let G := Matrix.diagonal (fun i ↦ Real.sqrt (γ₀ i))
  let Bsym := namCMatrix d f p_X s_D s_P h u - D * namKMatrix d f p_X s_D s_P h u * D
  let P := D * Bsym * D * G
  refine ⟨P, G, ?_, ?_⟩
  · rw [namJacobianMatrix_def]; congr 1
    have hG_sq : G * G = Matrix.diagonal γ₀ := by
      dsimp [G]; rw [Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun k ↦
        Real.mul_self_sqrt (namGamma0_nonneg hf_cvx hf_c2 hp hsP hu k))
    have hΓ : namGammaMatrix f p_X s_P h u = Matrix.diagonal h * (G * G) := by
      rw [hG_sq, namGammaMatrix_def, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun k ↦ by dsimp [γ₀]; ring)
    have hid_left : (namCMatrix d f p_X s_D s_P h u - namMMatrix d f p_X s_D s_P h u) *
        Matrix.diagonal h = D * Bsym * D := by
      ext a b
      have hBsym_ab : Bsym a b =
          namCMatrix d f p_X s_D s_P h u a b - (D * namKMatrix d f p_X s_D s_P h u * D) a b :=
        rfl
      rw [Matrix.mul_diagonal, Matrix.sub_apply, namCMatrix_apply, namMMatrix_eq_mul_namKMatrix,
        show (D * Bsym * D) a b = Real.sqrt (h a) * Bsym a b * Real.sqrt (h b) by
          dsimp [D]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul],
        hBsym_ab, namCMatrix_apply, dKd_apply]
      have hsqa := Real.mul_self_sqrt (hh_nn a); have hsqb := Real.mul_self_sqrt (hh_nn b)
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, sub_mul, mul_sub]
        have h1 : rdpfCoeffC d f p_X s_D s_P h u a * h a =
            Real.sqrt (h a) * rdpfCoeffC d f p_X s_D s_P h u a * Real.sqrt (h a) := by
          calc rdpfCoeffC d f p_X s_D s_P h u a * h a
              = rdpfCoeffC d f p_X s_D s_P h u a * (Real.sqrt (h a) * Real.sqrt (h a)) := by
                rw [hsqa]
            _ = Real.sqrt (h a) * rdpfCoeffC d f p_X s_D s_P h u a * Real.sqrt (h a) := by
                ring
        have h2 : h a * namKMatrix d f p_X s_D s_P h u a a * h a = Real.sqrt (h a) *
            (Real.sqrt (h a) * namKMatrix d f p_X s_D s_P h u a a * Real.sqrt (h a)) *
            Real.sqrt (h a) := by
          have : Real.sqrt (h a) * (Real.sqrt (h a) * namKMatrix d f p_X s_D s_P h u a a *
              Real.sqrt (h a)) * Real.sqrt (h a) = (Real.sqrt (h a) * Real.sqrt (h a)) *
              namKMatrix d f p_X s_D s_P h u a a * (Real.sqrt (h a) * Real.sqrt (h a)) := by ring
          rw [this, hsqa]
        rw [h1, h2]
      · simp only [hab, ↓reduceIte, zero_sub, neg_mul, mul_neg]
        have h2 : h a * namKMatrix d f p_X s_D s_P h u a b * h b = Real.sqrt (h a) *
            (Real.sqrt (h a) * namKMatrix d f p_X s_D s_P h u a b * Real.sqrt (h b)) *
            Real.sqrt (h b) := by
          have : Real.sqrt (h a) * (Real.sqrt (h a) * namKMatrix d f p_X s_D s_P h u a b *
              Real.sqrt (h b)) * Real.sqrt (h b) = (Real.sqrt (h a) * Real.sqrt (h a)) *
              namKMatrix d f p_X s_D s_P h u a b * (Real.sqrt (h b) * Real.sqrt (h b)) := by ring
          rw [this, hsqa, hsqb]
        rw [h2]
    rw [hΓ, show P * G = (D * Bsym * D) * (G * G) by dsimp [P]; simp only [Matrix.mul_assoc],
      ← Matrix.mul_assoc _ (Matrix.diagonal h) (G * G), hid_left]
  · have hDBD : (D * Bsym * D).PosSemidef := by
      simpa [D] using
        (posSemidef_namBSym d f p_X s_D s_P hh_nn hh_pos u).mul_mul_conjTranspose_same D
    simpa [P, G, Matrix.mul_assoc] using hDBD.mul_mul_conjTranspose_same G

/-- **Every complex eigenvalue of `namJacobianMatrix` is real and $\ge 1$** when
$f \in C^2(0, \infty)$ is convex, $p_X > 0$, $s_P \ge 0$, $h \ge 0$ with $h \not\equiv 0$, and
$u > 0$. -/
theorem eigenvalue_namJacobianMatrix_complex {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    (hh_pos : ∃ i, 0 < h i) {u : X → ℝ} (hu : ∀ i, 0 < u i)
    {μ : ℂ} {v : X → ℂ} (hv : v ≠ 0)
    (heig : (namJacobianMatrix d f p_X s_D s_P h u).map Complex.ofReal *ᵥ v = μ • v) :
    μ.im = 0 ∧ 1 ≤ μ.re := by
  obtain ⟨P, G, hdecomp, hGP⟩ :=
    namJacobian_sylvester_decomp hf_cvx hf_c2 d hp s_D hsP hh_nn hh_pos hu
  let Pc := P.map Complex.ofReal; let Gc := G.map Complex.ofReal
  have hJ_map : (namJacobianMatrix d f p_X s_D s_P h u).map Complex.ofReal = 1 + Pc * Gc := by
    rw [hdecomp, Matrix.map_add _ Complex.ofReal_add,
      Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
    congr 1; exact (Matrix.map_mul (f := Complex.ofRealHom))
  have hPQv : (Pc * Gc) *ᵥ v = (μ - 1) • v := by
    rw [hJ_map, Matrix.add_mulVec, Matrix.one_mulVec] at heig
    rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' heig
  set w := Gc *ᵥ v
  by_cases hw : w = 0
  · have hzero : (Pc * Gc) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec]; simp [w, hw]
    rw [hzero] at hPQv
    have hμ1 : μ - 1 = 0 := by
      by_contra hne
      have : v = (μ - 1)⁻¹ • ((μ - 1) • v) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [← hPQv, smul_zero] at this; exact hv this
    simp [sub_eq_zero.mp hμ1]
  · have hGPw : ((G * P).map Complex.ofReal) *ᵥ w = (μ - 1) • w := by
      rw [show (G * P).map Complex.ofReal = Gc * Pc from Matrix.map_mul (f := Complex.ofRealHom)]
      calc (Gc * Pc) *ᵥ w = Gc *ᵥ (Pc *ᵥ w) := (Matrix.mulVec_mulVec w Gc Pc).symm
        _ = Gc *ᵥ ((Pc * Gc) *ᵥ v) := by dsimp [w]; rw [Matrix.mulVec_mulVec v Pc Gc]
        _ = (μ - 1) • w := by rw [hPQv, Matrix.mulVec_smul]
    have hsym : (G * P).IsSymm := by ext i j; exact (hGP.isHermitian.apply j i).symm
    have hdot := congrArg (fun z ↦ star w ⬝ᵥ z) hGPw
    rw [hsym.star_dotProduct_map_ofReal_mulVec_eq_ofReal w, dotProduct_smul,
      Matrix.star_dotProduct_self_eq_ofReal_complexNormSq w, smul_eq_mul] at hdot
    have hnorm_pos : 0 < Matrix.complexNormSq w := Matrix.complexNormSq_pos_iff.mpr hw
    have him := congrArg Complex.im hdot
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero,
      Complex.sub_im, Complex.one_im, sub_zero, zero_add] at him
    have hre := congrArg Complex.re hdot
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re, Complex.one_re] at hre
    exact ⟨(mul_eq_zero.mp him.symm).resolve_right hnorm_pos.ne',
      sub_nonneg.mp (nonneg_of_mul_nonneg_left (hre ▸ hGP.complexQuadForm_nonneg w) hnorm_pos)⟩

/-- Every complex spectral value of `namJacobianMatrix` is real and $\ge 1$. -/
theorem mem_spectrum_namJacobianMatrix_complex {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    (hh_pos : ∃ i, 0 < h i) {u : X → ℝ} (hu : ∀ i, 0 < u i)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((namJacobianMatrix d f p_X s_D s_P h u).map Complex.ofReal)) :
    μ.im = 0 ∧ 1 ≤ μ.re := by
  obtain ⟨v, hv, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact eigenvalue_namJacobianMatrix_complex hf_cvx hf_c2 d hp s_D hsP hh_nn hh_pos hu hv heig

/-- Every real eigenvalue of `namJacobianMatrix` is $\ge 1$. -/
theorem eigenvalue_namJacobianMatrix_real {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    (hh_pos : ∃ i, 0 < h i) {u : X → ℝ} (hu : ∀ i, 0 < u i)
    {μ : ℝ} {v : X → ℝ} (hv : v ≠ 0)
    (heig : namJacobianMatrix d f p_X s_D s_P h u *ᵥ v = μ • v) : 1 ≤ μ := by
  let vc : X → ℂ := Complex.ofReal ∘ v
  have hvc : vc ≠ 0 := fun h0 ↦ hv (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i))
  have heigc :
      (namJacobianMatrix d f p_X s_D s_P h u).map Complex.ofReal *ᵥ vc = (μ : ℂ) • vc := by
    ext i; rw [show ((namJacobianMatrix d f p_X s_D s_P h u).map Complex.ofReal *ᵥ vc) i =
      ((namJacobianMatrix d f p_X s_D s_P h u *ᵥ v) i : ℂ) from
      (Complex.ofRealHom.map_mulVec _ v i).symm, congrFun heig i]; simp [vc]
  exact (eigenvalue_namJacobianMatrix_complex hf_cvx hf_c2 d hp s_D hsP hh_nn hh_pos hu hvc
    heigc).2

omit [Fintype X] [DecidableEq X] in
private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {g : ι → ℝ} (hg : ∀ i ∈ s, 1 ≤ g i) :
    1 ≤ ∏ i ∈ s, g i := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Determinant lower bound**: `1 ≤ (namJacobianMatrix d f p_X s_D s_P h u).det`
via Weinstein–Aronszajn `det(1 + P G) = det(1 + G P) = ∏ i, (1 + eig_i(G P)) ≥ 1`. -/
theorem one_le_det_namJacobianMatrix {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    (hh_pos : ∃ i, 0 < h i) {u : X → ℝ} (hu : ∀ i, 0 < u i) :
    1 ≤ (namJacobianMatrix d f p_X s_D s_P h u).det := by
  obtain ⟨P, G, hdecomp, hGP⟩ :=
    namJacobian_sylvester_decomp hf_cvx hf_c2 d hp s_D hsP hh_nn hh_pos hu
  rw [hdecomp, Matrix.det_one_add_mul_comm]
  have h1GP : (1 + G * P).PosSemidef := Matrix.PosSemidef.one.add hGP
  rw [h1GP.isHermitian.det_eq_prod_eigenvalues]
  refine one_le_prod_real Finset.univ fun i _ ↦ ?_
  rw [h1GP.isHermitian.eigenvalues_eq i]
  set b := h1GP.isHermitian.eigenvectorBasis i
  change 1 ≤ RCLike.re (star b.ofLp ⬝ᵥ (1 + G * P) *ᵥ b.ofLp)
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, map_add, RCLike.re_to_real,
    RCLike.re_to_real]
  have hnorm1 : star b.ofLp ⬝ᵥ b.ofLp = 1 := by
    have hin : inner ℝ b b = ‖b‖ ^ 2 := real_inner_self_eq_norm_sq b
    rw [OrthonormalBasis.norm_eq_one, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at hin
    simpa [dotProduct_comm] using hin
  linarith [hGP.dotProduct_mulVec_nonneg b.ofLp]

/-- **Invertibility of `namJacobianMatrix` (`\label{lemma: Newton-Jacobian}`)**:
`IsUnit (namJacobianMatrix d f p_X s_D s_P h u)`. -/
theorem isUnit_namJacobianMatrix {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    (hh_pos : ∃ i, 0 < h i) {u : X → ℝ} (hu : ∀ i, 0 < u i) :
    IsUnit (namJacobianMatrix d f p_X s_D s_P h u) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact (lt_of_lt_of_le zero_lt_one
    (one_le_det_namJacobianMatrix hf_cvx hf_c2 d hp s_D hsP hh_nn hh_pos hu)).ne'

/-- Zero is never in the real or complex spectrum of `namJacobianMatrix` on $(0, \infty)^X$. -/
theorem zero_notMem_spectrum_namJacobianMatrix {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) {h : X → ℝ} (hh_nn : ∀ i, 0 ≤ h i)
    (hh_pos : ∃ i, 0 < h i) {u : X → ℝ} (hu : ∀ i, 0 < u i) :
    (0 : ℝ) ∉ spectrum ℝ (namJacobianMatrix d f p_X s_D s_P h u) ∧
      (0 : ℂ) ∉ spectrum ℂ ((namJacobianMatrix d f p_X s_D s_P h u).map Complex.ofReal) := by
  have huR := isUnit_namJacobianMatrix hf_cvx hf_c2 d hp s_D hsP hh_nn hh_pos hu
  exact ⟨(spectrum.zero_notMem_iff ℝ).mpr huR,
    (spectrum.zero_notMem_iff ℂ).mpr (Matrix.isUnit_map_ofReal_iff.mpr huR)⟩

end GershgorinAndSimilarity
end SpectralProperties

/-! ### 3. Counterexample: $J_T$ Is Neither Symmetric Nor Positive Definite (`lines 403, 1043`) -/

section CounterexampleHelpers

/-- Normalization helper for constructing two-point `PMF Bool` distributions. -/
theorem bool_pmf_sum_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∑ x : Bool, (if x then ENNReal.ofReal a else ENNReal.ofReal b) = 1 := by
  rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

/-- Convexity, normalization, $C^2$ smoothness, and explicit derivatives of the quadratic
$f$-divergence generator $t \mapsto (t - 1)^2$. -/
theorem quad_gen_props :
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ ContDiff ℝ 2 f ∧
      (∀ t : ℝ, deriv f t = 2 * (t - 1)) ∧ (∀ t : ℝ, deriv (deriv f) t = 2) := by
  intro f
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f :=
    ((Even.convexOn_pow (by decide : Even 2)).comp_affineMap
      (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1)).subset (Set.subset_univ _) (convex_Ioi 0)
  have hd1 : ∀ t : ℝ, deriv f t = 2 * (t - 1) := fun t ↦ by
    simp [f]
  have hd2 : ∀ t : ℝ, deriv (deriv f) t = 2 := fun t ↦ by
    rw [funext hd1, (((hasDerivAt_id' t).sub_const 1).const_mul 2).deriv]; simp
  exact ⟨hf_cvx, by simp [f], (contDiff_id.sub contDiff_const).pow 2, hd1, hd2⟩

end CounterexampleHelpers

section NonPDJacobianCounterexample

/-- **Counterexample (`main.tex` lines 403, 1043)**: `namJacobianMatrix` is in general neither
symmetric nor positive definite (`x ⬝ᵥ (J_T *ᵥ x) > 0`), even for smooth convex $f(t)=(t-1)^2$,
full-support PMFs $p_X, h, u$, and nonnegative $(s_D, s_P)$.
Explicitly, on `Bool` with $p_X = u = (1/10, 9/10)$, $h = (1/2, 1/2)$, $s_D = 0$, $s_P = 2$,
and $x = (1, 3)$ (`false ↦ 1`, `true ↦ 3`), we have $J_T \neq J_T^{\mathsf{T}}$ and
$x^\top J_T x = -10/3 < 0$. -/
theorem not_namJacobianMatrix_posDef :
    ∃ (f : ℝ → ℝ) (d : Bool → Bool → ℝ) (p_X h u : PMF Bool) (s_D s_P : ℝ) (x : Bool → ℝ),
      ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ ContDiff ℝ 2 f ∧ (∀ x y, 0 ≤ d x y) ∧
      (∀ y, p_X y ≠ 0) ∧ (∀ y, h y ≠ 0) ∧ (∀ y, u y ≠ 0) ∧ 0 ≤ s_D ∧ 0 ≤ s_P ∧
      let J := namJacobianMatrix d f p_X s_D s_P (fun y ↦ (h y).toReal) (fun y ↦ (u y).toReal)
      J ≠ Jᵀ ∧ x ⬝ᵥ (J *ᵥ x) < 0 := by
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  obtain ⟨hf_cvx, hf1, hf_c2, hd1, hd2⟩ := quad_gen_props
  let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  have hd_nn : ∀ x y : Bool, 0 ≤ d x y := fun x y ↦ by dsimp [d]; split_ifs <;> norm_num
  let p_X : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (9 / 10) else ENNReal.ofReal (1 / 10))
    (bool_pmf_sum_local (by norm_num) (by norm_num) (by norm_num))
  let h : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2))
    (bool_pmf_sum_local (by norm_num) (by norm_num) (by norm_num))
  let x : Bool → ℝ := fun b ↦ if b then 3 else 1
  have hp_ne : ∀ y, p_X y ≠ 0 := by rintro (_ | _) <;> simp [p_X]
  have hh_ne : ∀ y, h y ≠ 0 := by rintro (_ | _) <;> simp [h]
  have hpF : (p_X false).toReal = 1 / 10 := by simp [p_X]
  have hpT : (p_X true).toReal = 9 / 10 := by simp [p_X]; norm_num
  have hhB (y : Bool) : (h y).toReal = 1 / 2 := by simp [h]
  have hA1 (a b : Bool) : rdpfTiltA d f p_X 0 2 (fun y ↦ (p_X y).toReal) a b = 1 := by
    rw [rdpfTiltA_def, neg_zero, zero_mul, zero_sub, fDivDualTilt_def, hd1,
      div_self (ENNReal.toReal_pos (hp_ne b) (p_X.apply_ne_top b)).ne']
    dsimp [f]; norm_num
  have hZ1 (a : Bool) :
      ∑ k : Bool, (h k).toReal * rdpfTiltA d f p_X 0 2 (fun y ↦ (p_X y).toReal) a k = 1 := by
    rw [Fintype.sum_bool, hhB, hhB, hA1, hA1]; norm_num
  have hc1 (i : Bool) :
      rdpfCoeffC d f p_X 0 2 (fun y ↦ (h y).toReal) (fun y ↦ (p_X y).toReal) i = 1 := by
    rw [rdpfCoeffC_def, Fintype.sum_bool, hA1, hA1, hZ1, hZ1, hpF, hpT]; norm_num
  have hMhalf (i j : Bool) :
      namMMatrix d f p_X 0 2 (fun y ↦ (h y).toReal) (fun y ↦ (p_X y).toReal) i j = 1 / 2 := by
    rw [namMMatrix_apply, Fintype.sum_bool, hA1, hA1, hA1, hA1, hZ1, hZ1, hhB, hpF, hpT]; norm_num
  let J := namJacobianMatrix d f p_X 0 2 (fun y ↦ (h y).toReal) (fun y ↦ (p_X y).toReal)
  have hJ : J false true = -(10 / 9 : ℝ) ∧ J true false = -10 ∧
      J false false = 11 ∧ J true true = 19 / 9 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · dsimp [J]; rw [namJacobianMatrix_apply, hMhalf, hhB, hd2]
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, hc1, hpF, hpT]; norm_num
  have hne : J ≠ Jᵀ := fun heq ↦ by
    have h1 := congrFun (congrFun heq false) true
    rw [Matrix.transpose_apply, hJ.1, hJ.2.1] at h1; norm_num at h1
  have hquad : x ⬝ᵥ (J *ᵥ x) < 0 := by
    rw [dotProduct, Fintype.sum_bool]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2]
    dsimp [x]; norm_num
  exact ⟨f, d, p_X, h, p_X, 0, 2, x, hf_cvx, hf1, hf_c2, hd_nn, hp_ne, hh_ne, hp_ne,
    le_rfl, by norm_num, hne, hquad⟩

end NonPDJacobianCounterexample

end Papers.arxiv_2408_15015
end
