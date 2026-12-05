module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charita Dellaporta, Patrick O'Hara,
   Theodoros Damoulas, "Decision Making under the Exponential Family: Distributionally Robust
   Optimisation with Bayesian Ambiguity Sets", arXiv:2411.16829 (v1),
   https://arxiv.org/abs/2411.16829. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2411_16829.GammaDigamma
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Multivariate Digamma, Rank-One Determinant Perturbations, and Jacobi Log-Det Calculus

This module formalizes the multivariate digamma function and the matrix calculus prerequisites
from Appendix A.3 of `arXiv:2411.16829v1` under standard Lean axioms:

1. **Multivariate Digamma Function**: `multivariateDigamma`, `hasDerivAt_multivariateGamma`,
   `hasDerivAt_log_multivariateGamma`, and `multivariateDigamma_le_card_mul_log`.
2. **Matrix Vectorization and Euclidean Linear Map Identities**: `matToVec`, `vecToMat`,
   `symmPart`, `outerVec`, `mvnNIW_schur_eq_psi`, and `toEuclideanLin_apply_ofLp` helper
   identities for `toEuclideanLin`.
3. **Jacobi Determinant Formula and Rank-One Determinant Gradient Lemma**:
   `hasFDerivAt_det_one`, `hasFDerivAt_det_of_isUnit`, `hasFDerivAt_log_det`,
   `det_sub_smul_outerVec`, `toEuclideanLin_inv_sub_outerVec_apply`,
   `hasGradientAt_log_det_sub_outerVec`, `hasGradientAt_log_det_sub_outerVec_of_isSymm`, and the
   non-symmetric $2 \times 2$ counterexample `exists_nonsymm_grad_log_det_sub_outerVec_ne`.

## Main declarations

- `Papers.arxiv_2411_16829.multivariateDigamma`,
  `Papers.arxiv_2411_16829.hasDerivAt_log_multivariateGamma`,
  `Papers.arxiv_2411_16829.multivariateDigamma_le_card_mul_log`.
- `Papers.arxiv_2411_16829.matToVec`, `Papers.arxiv_2411_16829.vecToMat`,
  `Papers.arxiv_2411_16829.symmPart`, `Papers.arxiv_2411_16829.outerVec`,
  `Papers.arxiv_2411_16829.mvnNIW_schur_eq_psi`.
- `Papers.arxiv_2411_16829.hasFDerivAt_det_one`,
  `Papers.arxiv_2411_16829.hasFDerivAt_det_of_isUnit`,
  `Papers.arxiv_2411_16829.hasFDerivAt_log_det`.
- `Papers.arxiv_2411_16829.det_sub_outerVec`,
  `Papers.arxiv_2411_16829.hasGradientAt_log_det_sub_outerVec`,
  `Papers.arxiv_2411_16829.hasGradientAt_log_det_sub_outerVec_of_isSymm`,
  `Papers.arxiv_2411_16829.exists_nonsymm_grad_log_det_sub_outerVec_ne`.

## Source correspondence

- Appendix A.3 (`dro_bas.tex`, lines 1261, 1278, 1290, 1306–1341): `multivariateDigamma`,
  `hasDerivAt_log_multivariateGamma`, `hasFDerivAt_log_det`,
  `hasGradientAt_log_det_sub_outerVec_of_isSymm`.

## Formalization Notes

1. **Appendix A.3, unnumbered Rank-One Determinant Gradient Lemma (`dro_bas.tex`,
   lines 1306–1308)**: step (iv) (`line 1318`) equates
   $\mathrm{tr}(-(A - x x^\top)^{-1}(\partial x)x^\top)$ with
   $\mathrm{tr}(-(A - x x^\top)^{-1} x (\partial x)^\top)$, which requires $A^\top = A$.
   For general invertible $A$, the gradient is $-((A - x x^\top)^{-1} + (A - x x^\top)^{-\top})x$
   (`hasGradientAt_log_det_sub_outerVec`); `exists_nonsymm_grad_log_det_sub_outerVec_ne`
   exhibits a $2 \times 2$ counterexample under standard Lean axioms.
-/

public section

open Filter Function InnerProductSpace Matrix Real Set TauCeti
open scoped ENNReal Gradient Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_16829

section MultivariateDigamma

/-- The **multivariate digamma function** $\psi_D(a) = \sum_{i=0}^{D-1} \psi(a - i / 2)$. -/
noncomputable def multivariateDigamma (D : ℕ) (a : ℝ) : ℝ :=
  ∑ i : Fin D, Real.digamma (a - (i.1 : ℝ) / 2)
theorem multivariateDigamma_def (D : ℕ) (a : ℝ) :
    multivariateDigamma D a = ∑ i : Fin D, Real.digamma (a - (i.1 : ℝ) / 2) := by rfl
@[simp, grind =] theorem multivariateDigamma_zero (a : ℝ) : multivariateDigamma 0 a = 0 := by
  simp [multivariateDigamma_def]
@[simp, grind =] theorem multivariateDigamma_one (a : ℝ) :
    multivariateDigamma 1 a = Real.digamma a := by simp [multivariateDigamma_def]

/-- Dimension recurrence $\psi_{D+1}(a) = \psi_D(a) + \psi(a - D / 2)$. -/
theorem multivariateDigamma_succ (D : ℕ) (a : ℝ) :
    multivariateDigamma (D + 1) a =
      multivariateDigamma D a + Real.digamma (a - (D : ℝ) / 2) := by
  rw [multivariateDigamma_def, multivariateDigamma_def, Fin.sum_univ_castSucc]; simp

/-- Derivative $\frac{d}{da}\Gamma_D(a) = \Gamma_D(a)\psi_D(a)$ for $\frac{D - 1}{2} < a$. -/
theorem hasDerivAt_multivariateGamma {D : ℕ} {a : ℝ} (ha : ((D : ℝ) - 1) / 2 < a) :
    HasDerivAt (TauCeti.multivariateGamma D)
      (TauCeti.multivariateGamma D a * multivariateDigamma D a) a := by
  induction D with
  | zero =>
    rw [show TauCeti.multivariateGamma 0 = fun _ ↦ (1 : ℝ) from
      funext TauCeti.multivariateGamma_zero, multivariateDigamma_zero, mul_zero]
    exact hasDerivAt_const a 1
  | succ D ih =>
    have haD : ((D : ℝ) - 1) / 2 < a := by push_cast at ha; linarith
    have ha0 : 0 < a - (D : ℝ) / 2 := by push_cast at ha; linarith
    have h1 := (ih haD).const_mul (π ^ ((D : ℝ) / 2))
    have h2 := (hasDerivAt_gamma_of_pos ha0).comp a ((hasDerivAt_id a).sub_const ((D : ℝ) / 2))
    refine ((h1.mul h2).congr_of_eventuallyEq
      (Eventually.of_forall (TauCeti.multivariateGamma_succ D))).congr_deriv ?_
    change π ^ ((D : ℝ) / 2) * (TauCeti.multivariateGamma D a * multivariateDigamma D a) *
        Real.Gamma (a - (D : ℝ) / 2) + π ^ ((D : ℝ) / 2) * TauCeti.multivariateGamma D a *
        (Real.Gamma (a - (D : ℝ) / 2) * Real.digamma (a - (D : ℝ) / 2) * 1) = _
    rw [TauCeti.multivariateGamma_succ, multivariateDigamma_succ]; ring

/-- Logarithmic derivative $\frac{d}{da}\ln \Gamma_D(a) = \psi_D(a)$ for $\frac{D - 1}{2} < a$. -/
theorem hasDerivAt_log_multivariateGamma {D : ℕ} {a : ℝ} (ha : ((D : ℝ) - 1) / 2 < a) :
    HasDerivAt (fun x ↦ Real.log (TauCeti.multivariateGamma D x)) (multivariateDigamma D a) a :=
  ((hasDerivAt_multivariateGamma ha).log (TauCeti.multivariateGamma_ne_zero ha)).congr_deriv
    (mul_div_cancel_left₀ _ (TauCeti.multivariateGamma_ne_zero ha))

/-- For $\frac{D - 1}{2} < a$, $\psi_D(a) \le D \ln a$. -/
theorem multivariateDigamma_le_card_mul_log {D : ℕ} {a : ℝ} (ha : ((D : ℝ) - 1) / 2 < a) :
    multivariateDigamma D a ≤ (D : ℝ) * Real.log a := by
  rw [multivariateDigamma_def]
  calc ∑ i : Fin D, Real.digamma (a - (i.1 : ℝ) / 2)
      ≤ ∑ _i : Fin D, Real.log a := Finset.sum_le_sum fun i _ ↦ by
        have hi : (i.1 : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast i.2
        have hpos : 0 < a - (i.1 : ℝ) / 2 := by linarith
        exact (Real.digamma_le_log_le hpos).1.trans (Real.log_le_log hpos (by linarith))
    _ = (D : ℝ) * Real.log a := by simp

/-- For $\frac{D - 1}{2} < a$, the excess $D \ln a - \psi_D(a)$ is nonnegative. -/
theorem sub_multivariateDigamma_nonneg {D : ℕ} {a : ℝ} (ha : ((D : ℝ) - 1) / 2 < a) :
    0 ≤ (D : ℝ) * Real.log a - multivariateDigamma D a :=
  sub_nonneg.mpr (multivariateDigamma_le_card_mul_log ha)

end MultivariateDigamma

section MatrixVectorizationAndOuterVec
variable {ι : Type*}

/-- Vectorization sending $M \in \mathbb{R}^{\iota \times \iota}$ into
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\iota \times \iota)$. -/
def matToVec (M : Matrix ι ι ℝ) : EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 (fun p : ι × ι ↦ M p.1 p.2)
theorem matToVec_def (M : Matrix ι ι ℝ) :
    matToVec M = WithLp.toLp 2 (fun p : ι × ι ↦ M p.1 p.2) := by rfl
@[simp, grind =] theorem matToVec_apply (M : Matrix ι ι ℝ) (p : ι × ι) :
    (matToVec M).ofLp p = M p.1 p.2 := by rfl

/-- Inverse vectorization reshaping $v$ into a square matrix. -/
def vecToMat (v : EuclideanSpace ℝ (ι × ι)) : Matrix ι ι ℝ := Matrix.of fun i j ↦ v.ofLp (i, j)
theorem vecToMat_def (v : EuclideanSpace ℝ (ι × ι)) :
    vecToMat v = Matrix.of fun i j ↦ v.ofLp (i, j) := by rfl
@[simp, grind =] theorem vecToMat_apply (v : EuclideanSpace ℝ (ι × ι)) (i j : ι) :
    vecToMat v i j = v.ofLp (i, j) := by rfl
@[simp, grind =] theorem vecToMat_matToVec (M : Matrix ι ι ℝ) : vecToMat (matToVec M) = M := by
  ext i j; simp
@[simp, grind =] theorem matToVec_vecToMat (v : EuclideanSpace ℝ (ι × ι)) :
    matToVec (vecToMat v) = v := by ext ⟨i, j⟩; simp

/-- Symmetric part $\frac{1}{2}(M + M^\top)$ of a square real matrix $M$. -/
noncomputable def symmPart (M : Matrix ι ι ℝ) : Matrix ι ι ℝ := (2⁻¹ : ℝ) • (M + Mᵀ)
theorem symmPart_def (M : Matrix ι ι ℝ) : symmPart M = (2⁻¹ : ℝ) • (M + Mᵀ) := by rfl
@[simp, grind =] theorem symmPart_apply (M : Matrix ι ι ℝ) (i j : ι) :
    symmPart M i j = 2⁻¹ * (M i j + M j i) := by simp [symmPart_def]

/-- `symmPart M` is always symmetric. -/
theorem isSymm_symmPart (M : Matrix ι ι ℝ) : (symmPart M).IsSymm := by
  ext i j; simp [symmPart_apply, add_comm]

/-- A symmetric matrix equals its own symmetric part. -/
theorem symmPart_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) : symmPart M = M := by
  ext i j; rw [symmPart_apply, show M j i = M i j from congrFun (congrFun hM i) j]; ring

/-- Rank-one outer product matrix $x x^\top$ of $x$. -/
def outerVec (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ := Matrix.vecMulVec x.ofLp x.ofLp
theorem outerVec_def (x : EuclideanSpace ℝ ι) :
    outerVec x = Matrix.vecMulVec x.ofLp x.ofLp := by rfl
@[simp, grind =] theorem outerVec_apply (x : EuclideanSpace ℝ ι) (i j : ι) :
    outerVec x i j = x.ofLp i * x.ofLp j := by rfl

/-- The outer product $x x^\top$ is symmetric. -/
theorem isSymm_outerVec (x : EuclideanSpace ℝ ι) : (outerVec x).IsSymm := by
  ext i j; simp [outerVec_apply, mul_comm]

/-- Homogeneity $(c x)(c x)^\top = c^2 x x^\top$ of the rank-one outer product. -/
theorem outerVec_smul (c : ℝ) (x : EuclideanSpace ℝ ι) :
    outerVec (c • x) = (c ^ 2) • outerVec x := by ext i j; simp [outerVec_apply]; ring

/-- Schur-complement identity $(\kappa \mu \mu^\top + \Psi) - \kappa^{-1}(\kappa \mu)(\kappa
\mu)^\top = \Psi$. -/
theorem mvnNIW_schur_eq_psi {κ : ℝ} (hκ : κ ≠ 0) (μ : EuclideanSpace ℝ ι) (Ψ : Matrix ι ι ℝ) :
    (κ • outerVec μ + Ψ) - κ⁻¹ • outerVec (κ • μ) = Ψ := by
  rw [outerVec_smul, smul_smul, show κ⁻¹ * κ ^ 2 = κ by field_simp [hκ], add_sub_cancel_left]

end MatrixVectorizationAndOuterVec

section RankOneAndJacobiDerivative
variable {ι : Type*} [Fintype ι]

/-- Frobenius inner product $\langle \mathrm{vec}(A), v \rangle = \mathrm{tr}(A^\top
\mathrm{mat}(v))$. -/
theorem inner_matToVec_eq_trace_mul (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ (ι × ι)) :
    ⟪matToVec A, v⟫ = (Aᵀ * vecToMat v).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Continuous linear map $H \mapsto \mathrm{tr}(M H)$ on $\mathbb{R}^{\iota \times \iota}$. -/
noncomputable def matrixMulTraceCLM (M : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ (M * H).trace
      map_add' := fun H₁ H₂ ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun c H ↦ by rw [mul_smul_comm, Matrix.trace_smul, RingHom.id_apply] }
theorem matrixMulTraceCLM_def (M : Matrix ι ι ℝ) :
    (matrixMulTraceCLM M : Matrix ι ι ℝ → ℝ) = fun H ↦ (M * H).trace := by rfl
@[simp, grind =] theorem matrixMulTraceCLM_apply (M H : Matrix ι ι ℝ) :
    matrixMulTraceCLM M H = (M * H).trace := by rfl

private noncomputable def matrixEntryCLM (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ H i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Continuous linear map reshaping a vectorized matrix `EuclideanSpace ℝ (ι × ι)` back to
`Matrix ι ι ℝ`. -/
noncomputable def vecToMatCLM : EuclideanSpace ℝ (ι × ι) →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := vecToMat, map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
theorem vecToMatCLM_def : (vecToMatCLM (ι := ι) : _ → _) = vecToMat := by rfl
@[simp, grind =] theorem vecToMatCLM_apply (v : EuclideanSpace ℝ (ι × ι)) :
    vecToMatCLM v = vecToMat v := by rfl

variable [DecidableEq ι]

/-- **Fréchet derivative of the determinant at the identity**:
$D(\det)(I)[H] = \mathrm{tr}(H)$. -/
theorem hasFDerivAt_det_one :
    HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ)
      (matrixMulTraceCLM (1 : Matrix ι ι ℝ)) (1 : Matrix ι ι ℝ) := by
  have hprod : ∀ σ : Equiv.Perm ι,
      HasFDerivAt (fun Y : Matrix ι ι ℝ ↦ ∏ i : ι, Y (σ i) i)
        (∑ j : ι, (∏ i ∈ Finset.univ.erase j, (1 : Matrix ι ι ℝ) (σ i) i) •
          matrixEntryCLM (σ j) j) (1 : Matrix ι ι ℝ) := fun σ ↦
    HasFDerivAt.finsetProd (𝕜 := ℝ) (u := Finset.univ)
      (g := fun i (Y : Matrix ι ι ℝ) ↦ Y (σ i) i) (g' := fun i ↦ matrixEntryCLM (σ i) i)
      fun i _ ↦ (matrixEntryCLM (σ i) i).hasFDerivAt
  have hsum : HasFDerivAt
      (fun Y : Matrix ι ι ℝ ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, Y (σ i) i)
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) • ∑ j : ι,
        (∏ i ∈ Finset.univ.erase j, (1 : Matrix ι ι ℝ) (σ i) i) • matrixEntryCLM (σ j) j)
      (1 : Matrix ι ι ℝ) :=
    (HasFDerivAt.sum (u := Finset.univ)
      (A := fun σ (Y : Matrix ι ι ℝ) ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, Y (σ i) i)
      fun σ _ ↦ (hprod σ).const_mul (Equiv.Perm.sign σ : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun Y ↦ by rw [Finset.sum_apply])
  refine ((hsum.congr_of_eventuallyEq (Eventually.of_forall fun Y ↦ by
    rw [Matrix.det_apply]; exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [Units.smul_def, zsmul_eq_mul]))).congr_fderiv ?_
  ext H; rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul, FunLike.coe_sum,
      Finset.sum_apply, Equiv.Perm.coe_one, id_eq, matrixMulTraceCLM_apply, Matrix.one_mul,
      Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_eq_one fun i _ ↦ by rw [Equiv.Perm.one_apply, Matrix.one_apply_eq], one_smul]
    rfl
  · intro σ _ hσ
    obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ι, σ j₁ ≠ j₁ := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    have hj₂ : σ (σ j₁) ≠ σ j₁ := fun heq ↦ hj₁ (σ.injective heq)
    have hzero : ∀ j : ι, ∏ i ∈ Finset.univ.erase j, (1 : Matrix ι ι ℝ) (σ i) i = 0 := fun j ↦ by
      by_cases hj : j = j₁
      · subst hj; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ _⟩)
          (Matrix.one_apply_ne hj₂)
      · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩)
          (Matrix.one_apply_ne hj₁)
    simp [hzero]
  · intro h1; exact absurd (Finset.mem_univ _) h1

/-- **Jacobi's Formula for the Matrix Determinant**: at invertible $X$,
$D(\det)(X)[H] = (\det X)\,\mathrm{tr}(X^{-1} H)$. -/
theorem hasFDerivAt_det_of_isUnit {X : Matrix ι ι ℝ} (hX : IsUnit X.det) :
    HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ) (X.det • matrixMulTraceCLM X⁻¹) X := by
  let L : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ X⁻¹ * Y, map_add' := fun Y₁ Y₂ ↦ mul_add X⁻¹ Y₁ Y₂
      map_smul' := fun c Y ↦ by rw [mul_smul_comm, RingHom.id_apply] }
  have h1 : HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ)
      (matrixMulTraceCLM (1 : Matrix ι ι ℝ)) (L X) := by
    change HasFDerivAt Matrix.det _ (X⁻¹ * X); rw [Matrix.nonsing_inv_mul X hX]
    exact hasFDerivAt_det_one
  refine (((h1.comp X L.hasFDerivAt).const_mul X.det).congr_of_eventuallyEq
    (Eventually.of_forall fun Y ↦ by
      change Y.det = X.det * (X⁻¹ * Y).det
      rw [← Matrix.det_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv X hX,
        Matrix.one_mul])).congr_fderiv ?_
  ext H; change X.det * (1 * (X⁻¹ * H)).trace = X.det * (X⁻¹ * H).trace; rw [Matrix.one_mul]

/-- **Jacobi's Log-Determinant Formula**: at invertible $X$,
$D(\ln \det)(X)[H] = \mathrm{tr}(X^{-1} H)$. -/
theorem hasFDerivAt_log_det {X : Matrix ι ι ℝ} (hX : IsUnit X.det) :
    HasFDerivAt (fun Y : Matrix ι ι ℝ ↦ Real.log Y.det) (matrixMulTraceCLM X⁻¹) X :=
  ((hasFDerivAt_det_of_isUnit hX).log (isUnit_iff_ne_zero.mp hX)).congr_fderiv (by
    ext H; exact inv_mul_cancel_left₀ (isUnit_iff_ne_zero.mp hX) _)

/-- Coordinate action $(B.\mathrm{toEuclideanLin}\,x).\mathrm{ofLp} = B *ᵥ x.\mathrm{ofLp}$. -/
theorem toEuclideanLin_apply_ofLp (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (B.toEuclideanLin x).ofLp = B *ᵥ x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) B x

/-- Composition identity $A.\mathrm{toEuclideanLin}\,(B.\mathrm{toEuclideanLin}\,x) =
(A * B).\mathrm{toEuclideanLin}\,x$. -/
theorem toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext i; change (A.toEuclideanLin (B.toEuclideanLin x)).ofLp i = _
  rw [toEuclideanLin_apply_ofLp, toEuclideanLin_apply_ofLp, toEuclideanLin_apply_ofLp,
    Matrix.mulVec_mulVec]

/-- Identity matrix acts trivially under `toEuclideanLin`. -/
theorem toEuclideanLin_one_apply (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i; change ((1 : Matrix ι ι ℝ).toEuclideanLin x).ofLp i = x.ofLp i
  rw [toEuclideanLin_apply_ofLp, Matrix.one_mulVec]

/-- Outer-product linear action $(x x^\top) y = \langle x, y \rangle x$. -/
theorem toEuclideanLin_outerVec_apply (x y : EuclideanSpace ℝ ι) :
    (outerVec x).toEuclideanLin y = ⟪x, y⟫ • x := by
  ext i; change ((outerVec x).toEuclideanLin y).ofLp i = ⟪x, y⟫ * x.ofLp i
  rw [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, PiLp.inner_apply]
  simp only [outerVec_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Euclidean inner product with `B.toEuclideanLin` as `dotProduct`. -/
theorem inner_toEuclideanLin_eq_dotProduct (B : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, B.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (B *ᵥ y.ofLp) := by
  rw [PiLp.inner_apply]
  change ∑ i, (B.toEuclideanLin y).ofLp i * x.ofLp i = ∑ i, x.ofLp i * (B *ᵥ y.ofLp) i
  rw [toEuclideanLin_apply_ofLp]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Adjoint identity $\langle x, B y \rangle = \langle B^\top x, y \rangle$. -/
theorem inner_toEuclideanLin_left_eq_transpose (B : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) : ⟪x, B.toEuclideanLin y⟫ = ⟪Bᵀ.toEuclideanLin x, y⟫ := by
  rw [real_inner_comm y (Bᵀ.toEuclideanLin x), inner_toEuclideanLin_eq_dotProduct,
    inner_toEuclideanLin_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm]

/-- **Rank-one matrix determinant perturbation identity**:
$\det(A - c\,x x^\top) = (\det A)\bigl(1 - c\langle x, A^{-1}x\rangle\bigr)$. -/
theorem det_sub_smul_outerVec {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (c : ℝ)
    (x : EuclideanSpace ℝ ι) :
    (A - c • outerVec x).det = A.det * (1 - c * ⟪x, A⁻¹.toEuclideanLin x⟫) := by
  have hrep : A - c • outerVec x =
      A + Matrix.replicateCol Unit ((-c) • x.ofLp) * Matrix.replicateRow Unit x.ofLp := by
    ext i j; simp [Matrix.mul_apply, outerVec_apply, sub_eq_add_neg]; ring
  rw [hrep, Matrix.det_add_replicateCol_mul_replicateRow hA]
  congr 1; rw [Matrix.det_unique, inner_toEuclideanLin_eq_dotProduct]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum, PUnit.default_eq_unit]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rank-one determinant identity ($c = 1$):
$\det(A - x x^\top) = (\det A)\bigl(1 - \langle x, A^{-1}x\rangle\bigr)$. -/
theorem det_sub_outerVec {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (x : EuclideanSpace ℝ ι) :
    (A - outerVec x).det = A.det * (1 - ⟪x, A⁻¹.toEuclideanLin x⟫) := by
  simpa using det_sub_smul_outerVec hA 1 x

/-- **Sherman–Morrison rank-one inverse action**:
$(A - x x^\top)^{-1} x = (1 - \langle x, A^{-1}x\rangle)^{-1} A^{-1} x$. -/
theorem toEuclideanLin_inv_sub_outerVec_apply {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    {x : EuclideanSpace ℝ ι} (hx : 1 - ⟪x, A⁻¹.toEuclideanLin x⟫ ≠ 0) :
    (A - outerVec x)⁻¹.toEuclideanLin x =
      (1 - ⟪x, A⁻¹.toEuclideanLin x⟫)⁻¹ • A⁻¹.toEuclideanLin x := by
  have hdet : IsUnit (A - outerVec x).det :=
    (det_sub_outerVec hA x).symm ▸ hA.mul (isUnit_iff_ne_zero.mpr hx)
  have hact : (A - outerVec x).toEuclideanLin (A⁻¹.toEuclideanLin x) =
      (1 - ⟪x, A⁻¹.toEuclideanLin x⟫) • x := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hA,
      toEuclideanLin_one_apply, toEuclideanLin_outerVec_apply, sub_smul, one_smul]
  have hleft : (A - outerVec x)⁻¹.toEuclideanLin
      ((A - outerVec x).toEuclideanLin (A⁻¹.toEuclideanLin x)) = A⁻¹.toEuclideanLin x := by
    rw [toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hdet, toEuclideanLin_one_apply]
  rw [hact, LinearMap.map_smul] at hleft
  have hsmul := congrArg ((1 - ⟪x, A⁻¹.toEuclideanLin x⟫)⁻¹ • ·) hleft
  rwa [smul_smul, inv_mul_cancel₀ hx, one_smul] at hsmul

/-- Transpose Sherman–Morrison rank-one inverse action. -/
theorem toEuclideanLin_transpose_inv_sub_outerVec_apply {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    {x : EuclideanSpace ℝ ι} (hx : 1 - ⟪x, A⁻¹.toEuclideanLin x⟫ ≠ 0) :
    ((A - outerVec x)⁻¹)ᵀ.toEuclideanLin x =
      (1 - ⟪x, A⁻¹.toEuclideanLin x⟫)⁻¹ • (A⁻¹)ᵀ.toEuclideanLin x := by
  have hA_tr : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  have hq_tr : ⟪x, (Aᵀ)⁻¹.toEuclideanLin x⟫ = ⟪x, A⁻¹.toEuclideanLin x⟫ := by
    rw [← Matrix.transpose_nonsing_inv, inner_toEuclideanLin_left_eq_transpose A⁻¹ᵀ x x,
      Matrix.transpose_transpose, real_inner_comm]
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, (isSymm_outerVec x).eq,
    toEuclideanLin_inv_sub_outerVec_apply hA_tr (hq_tr ▸ hx), hq_tr, Matrix.transpose_nonsing_inv]

/-- Fréchet derivative of $x \mapsto \langle x, B x \rangle$: gradient $(B + B^\top)x$. -/
theorem hasFDerivAt_inner_toEuclideanLin (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y, B.toEuclideanLin y⟫)
      (toDual ℝ (EuclideanSpace ℝ ι) ((B + Bᵀ).toEuclideanLin x)) x := by
  refine ((hasFDerivAt_id x).inner ℝ
    B.toEuclideanLin.toContinuousLinearMap.hasFDerivAt).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', fderivInnerCLM_apply]
  change ⟪x, B.toEuclideanLin v⟫ + ⟪v, B.toEuclideanLin x⟫ = _
  rw [toDual_apply_apply, map_add, LinearMap.add_apply, inner_add_left,
    inner_toEuclideanLin_left_eq_transpose B x v, real_inner_comm (B.toEuclideanLin x) v,
    add_comm]

/-- **General Rank-One Determinant Gradient Theorem**: for invertible $A$ and
$1 - \langle x, A^{-1}x\rangle \ne 0$, the gradient of $y \mapsto \ln \det(A - y y^\top)$
at $x$ is $-\bigl((A - x x^\top)^{-1} + ((A - x x^\top)^{-1})^\top\bigr)x$. -/
theorem hasGradientAt_log_det_sub_outerVec {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    {x : EuclideanSpace ℝ ι} (hx : 1 - ⟪x, A⁻¹.toEuclideanLin x⟫ ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ Real.log (A - outerVec y).det)
      (-(((A - outerVec x)⁻¹ + ((A - outerVec x)⁻¹)ᵀ).toEuclideanLin x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdet : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (A - outerVec y).det) _ x :=
    (((hasFDerivAt_inner_toEuclideanLin A⁻¹ x).const_sub (1 : ℝ)).const_mul
      A.det).congr_of_eventuallyEq (Eventually.of_forall (det_sub_outerVec hA))
  have hA_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp hA
  refine (hdet.log (by rw [det_sub_outerVec hA x]; exact mul_ne_zero hA_ne hx)).congr_fderiv ?_
  ext v; simp only [FunLike.coe_smul, Pi.smul_apply, neg_apply, smul_eq_mul, toDual_apply_apply]
  rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
    toEuclideanLin_inv_sub_outerVec_apply hA hx,
    toEuclideanLin_transpose_inv_sub_outerVec_apply hA hx, ← smul_add, inner_neg_left,
    inner_smul_left, RCLike.conj_to_real, det_sub_outerVec hA x]
  field_simp [hA_ne, hx]

/-- **Symmetric Rank-One Determinant Gradient**: for symmetric invertible $A$, the gradient
of $y \mapsto \ln \det(A - y y^\top)$ at $x$ is $-2(A - x x^\top)^{-1}x$. -/
theorem hasGradientAt_log_det_sub_outerVec_of_isSymm {A : Matrix ι ι ℝ} (hAsym : A.IsSymm)
    (hA : IsUnit A.det) {x : EuclideanSpace ℝ ι} (hx : 1 - ⟪x, A⁻¹.toEuclideanLin x⟫ ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ Real.log (A - outerVec y).det)
      ((-2 : ℝ) • (A - outerVec x)⁻¹.toEuclideanLin x) x := by
  rw [← show -(((A - outerVec x)⁻¹ + ((A - outerVec x)⁻¹)ᵀ).toEuclideanLin x) =
      (-2 : ℝ) • (A - outerVec x)⁻¹.toEuclideanLin x by
    rw [(hAsym.sub (isSymm_outerVec x)).inv, map_add, LinearMap.add_apply, ← two_smul ℝ,
      neg_smul]]
  exact hasGradientAt_log_det_sub_outerVec hA hx

/-- Gradient form of `hasGradientAt_log_det_sub_outerVec_of_isSymm`. -/
theorem gradient_log_det_sub_outerVec_of_isSymm {A : Matrix ι ι ℝ} (hAsym : A.IsSymm)
    (hA : IsUnit A.det) {x : EuclideanSpace ℝ ι} (hx : 1 - ⟪x, A⁻¹.toEuclideanLin x⟫ ≠ 0) :
    gradient (fun y : EuclideanSpace ℝ ι ↦ Real.log (A - outerVec y).det) x =
      (-2 : ℝ) • (A - outerVec x)⁻¹.toEuclideanLin x :=
  (hasGradientAt_log_det_sub_outerVec_of_isSymm hAsym hA hx).gradient

/-- Counterexample showing symmetry of $A$ is necessary in the rank-one determinant gradient. -/
theorem exists_nonsymm_grad_log_det_sub_outerVec_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      IsUnit A.det ∧ 0 < (A - outerVec x).det ∧
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (A - outerVec y).det) x ≠
        (-2 : ℝ) • (A - outerVec x)⁻¹.toEuclideanLin x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (2⁻¹ : ℝ) else 0
  have hAdet : A.det = 1 := by simp [A, Matrix.det_fin_two]
  have hA : IsUnit A.det := hAdet ▸ isUnit_one
  have hAinv : A⁻¹ = B := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two])
  have hq : ⟪x, A⁻¹.toEuclideanLin x⟫ = 4⁻¹ := by
    rw [inner_toEuclideanLin_eq_dotProduct, hAinv]
    simp [B, x, dotProduct, Matrix.mulVec]; norm_num
  have hx : 1 - ⟪x, A⁻¹.toEuclideanLin x⟫ ≠ 0 := by rw [hq]; norm_num
  refine ⟨A, x, hA, by rw [det_sub_outerVec hA x, hAdet, hq]; norm_num, ?_⟩
  rw [(hasGradientAt_log_det_sub_outerVec hA hx).gradient]; intro heq
  rw [map_add, LinearMap.add_apply, toEuclideanLin_inv_sub_outerVec_apply hA hx,
    toEuclideanLin_transpose_inv_sub_outerVec_apply hA hx, hq] at heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  change -((1 - (4⁻¹ : ℝ))⁻¹ * (A⁻¹.toEuclideanLin x).ofLp 1 +
      (1 - (4⁻¹ : ℝ))⁻¹ * ((A⁻¹)ᵀ.toEuclideanLin x).ofLp 1) =
    (-2 : ℝ) * ((1 - (4⁻¹ : ℝ))⁻¹ * (A⁻¹.toEuclideanLin x).ofLp 1) at h1
  rw [toEuclideanLin_apply_ofLp, toEuclideanLin_apply_ofLp, hAinv] at h1
  simp [B, x, Matrix.mulVec, dotProduct] at h1; norm_num at h1

end RankOneAndJacobiDerivative

end Papers.arxiv_2411_16829
