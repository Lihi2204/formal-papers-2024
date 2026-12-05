module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Batselier, "Constructing structured
   tensor priors for Bayesian inverse problems", arXiv:2406.17597 (v1),
   https://arxiv.org/abs/2406.17597. Original paper copyright (c) 2024 Kim Batselier, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Shared Notation and Core Carriers for Structured Tensor Priors (`arXiv:2406.17597v1`)

This module establishes the shared notation and canonical mathematical carriers for Kim Batselier,
*Constructing structured tensor priors for Bayesian inverse problems*, `arXiv:2406.17597v1`
(`ex_article.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_17597.TensorArray`, `Papers.arxiv_2406_17597.UniformTensor`,
  `Papers.arxiv_2406_17597.multiIndexEquiv`, `Papers.arxiv_2406_17597.tensorVec`,
  `Papers.arxiv_2406_17597.tensorVecEuclidean`: real $D$-way tensors indexed by mode dimensions
  `J : Fin D → ℕ`, mixed-radix column-major index merger
  $\overline{j_1 \dots j_D} = j_1 + (j_2 - 1) J_1 + \dots + (j_D - 1) J_1 \dots J_{D-1}$
  via `Matrix.colMajorEquiv`, and vectorization `Matrix.colMajorVecEquiv`.
* `Papers.arxiv_2406_17597.IsLinearConstrained`,
  `Papers.arxiv_2406_17597.IsConstrainedTensor`,
  `Papers.arxiv_2406_17597.constrainedEuclideanSet`:
  $(\boldsymbol{A}, \boldsymbol{b})$-constrained vectors and $D$-way tensors satisfying
  $\boldsymbol{A}\,\mathrm{vec}(\mathcal{W}) = \boldsymbol{b}$.
* `Papers.arxiv_2406_17597.IsCovSqrtFactor`, `Papers.arxiv_2406_17597.psdSqrt`,
  `Papers.arxiv_2406_17597.isCovSqrtFactor_psdSqrt_of_posSemidef`,
  `Papers.arxiv_2406_17597.map_stdGaussian_of_isCovSqrtFactor`: rectangular covariance
  square-root factorization $\boldsymbol{P}_0 = \boldsymbol{B}\boldsymbol{B}^T$, canonical positive
  semidefinite square root `CFC.sqrt`, and pushforward law onto
  `ProbabilityTheory.multivariateGaussian`.
* `Papers.arxiv_2406_17597.IsPermInvariant`, `Papers.arxiv_2406_17597.IsSkewPermInvariant`,
  `Papers.arxiv_2406_17597.IsPermInvariantTensor`,
  `Papers.arxiv_2406_17597.IsSkewPermInvariantTensor`: $\boldsymbol{P}$-invariant and
  skew-$\boldsymbol{P}$-invariant vectors and tensors.
* `Papers.arxiv_2406_17597.permOrder`, `Papers.arxiv_2406_17597.permCovMatrix`,
  `Papers.arxiv_2406_17597.skewPermCovMatrix`: order $K$ of a permutation matrix and explicit
  power-averaged covariance matrices
  $\boldsymbol{P}_0 = \frac{1}{K}\sum_{k=1}^K \boldsymbol{P}^k$ and
  $\boldsymbol{P}_{0,\mathrm{skew}} = \frac{1}{K}\sum_{k=1}^K (-1)^k \boldsymbol{P}^k$.

## Source correspondence

* Section 1 & Subsection 1.1 (`\label{subsec:notation}`, `ex_article.tex:59-131`):
  `TensorArray`, `UniformTensor`, `multiIndexEquiv`, `val_multiIndexEquiv`,
  `val_multiIndexEquiv_succ`, `oneBased_multiIndexEquiv`, `tensorVec`, `tensorVecEuclidean`,
  `IsLinearConstrained`, `IsConstrainedTensor`, `constrainedEuclideanSet`, `IsCovSqrtFactor`,
  `psdSqrt`, `isCovSqrtFactor_psdSqrt_of_posSemidef`, `posSemidef_of_isCovSqrtFactor`,
  `map_stdGaussian_of_isCovSqrtFactor`.
* Definition 2.6 (`\label{def:Pinvar}`, `ex_article.tex:290-302`):
  `IsPermInvariant`, `IsSkewPermInvariant`, `one_sub_mulVec_eq_zero_iff_isPermInvariant`,
  `neg_one_sub_mulVec_eq_zero_iff_isSkewPermInvariant`, `IsPermInvariantTensor`,
  `IsSkewPermInvariantTensor`.
* Section 4 (`\label{sec:explicit}`, `ex_article.tex:500-502, 533, 661`):
  `permOrder`, `one_le_permOrder`, `pow_permOrder_eq_one`, `permMatrix_pow`,
  `permOrder_permMatrix`, `permCovMatrix`, `skewPermCovMatrix`.

## Formalization Notes

None in this module (shared definitions and notation).
-/

public section

namespace Papers.arxiv_2406_17597

open Matrix ProbabilityTheory MeasureTheory
open scoped BigOperators MatrixOrder

/-! ### 1. Multi-way tensors, mixed-radix index merger, and vectorization -/

/-- A real $D$-way tensor with mode dimensions `J : Fin D → ℕ`, represented on the canonical
coordinate-array carrier `((d : Fin D) → Fin (J d)) → ℝ`. -/
abbrev TensorArray {D : ℕ} (J : Fin D → ℕ) : Type :=
  ((d : Fin D) → Fin (J d)) → ℝ

/-- A real $D$-way cubical tensor in $\mathbb{R}^{J \times \cdots \times J}$ with uniform mode
dimension `J : ℕ` across all `D` modes. -/
abbrev UniformTensor (D J : ℕ) : Type :=
  (Fin D → Fin J) → ℝ

/-- Zero-based column-major mixed-radix equivalence between multi-indices `(d : Fin D) → Fin (J d)`
and flat linear indices `Fin (∏ d, J d)`. -/
def multiIndexEquiv {D : ℕ} (J : Fin D → ℕ) : ((d : Fin D) → Fin (J d)) ≃ Fin (∏ d, J d) :=
  Matrix.colMajorEquiv J

theorem multiIndexEquiv_def {D : ℕ} (J : Fin D → ℕ) :
    multiIndexEquiv J = Matrix.colMajorEquiv J := by rfl

@[simp, grind =]
theorem multiIndexEquiv_apply {D : ℕ} (J : Fin D → ℕ) (j : (d : Fin D) → Fin (J d)) :
    multiIndexEquiv J j = Matrix.colMajorEquiv J j := by rfl

@[simp, grind =]
theorem multiIndexEquiv_symm_apply {D : ℕ} (J : Fin D → ℕ) (p : Fin (∏ d, J d)) :
    (multiIndexEquiv J).symm p = (Matrix.colMajorEquiv J).symm p := by rfl

/-- Zero-based mixed-radix formula for the linear index $\overline{j_1 \dots j_D} - 1$:
$\sum_{d=0}^{D-1} j_d \prod_{k < d} J_k$. -/
theorem val_multiIndexEquiv {D : ℕ} (J : Fin D → ℕ) (j : (d : Fin D) → Fin (J d)) :
    (multiIndexEquiv J j : ℕ) =
      ∑ d : Fin D, (j d : ℕ) * ∏ k : Fin d, J (Fin.castLE d.is_lt.le k) := by
  rw [multiIndexEquiv_apply]
  exact Matrix.val_colMajorEquiv J j

/-- Recursive mixed-radix step splitting off the last mode `Fin.last d` of `multiIndexEquiv`. -/
theorem val_multiIndexEquiv_succ {d : ℕ} (J : Fin (d + 1) → ℕ)
    (j : (k : Fin (d + 1)) → Fin (J k)) :
    (multiIndexEquiv J j : ℕ) =
      (multiIndexEquiv (fun k : Fin d ↦ J k.castSucc) (fun k : Fin d ↦ j k.castSucc) : ℕ) +
        (∏ k : Fin d, J k.castSucc) * (j (Fin.last d) : ℕ) := by
  rw [val_multiIndexEquiv, val_multiIndexEquiv, Fin.sum_univ_castSucc]
  have hcast (k : Fin d) : (∏ m : Fin k.castSucc, J (Fin.castLE k.castSucc.is_lt.le m)) =
      ∏ m : Fin k, J (Fin.castSucc (Fin.castLE k.is_lt.le m)) := rfl
  have hlast : (∏ m : Fin (Fin.last d), J (Fin.castLE (Fin.last d).is_lt.le m)) =
      ∏ m : Fin d, J m.castSucc :=
    Fintype.prod_equiv (finCongr (Fin.val_last d)) _ _ fun _ ↦ rfl
  simp_rw [hcast, hlast]
  ring

/-- Exact 1-based mixed-radix formula matching Subsection 1.1: adding $1$ to the zero-based flat
index gives $1 + \sum_{d=0}^{D-1} j_d \prod_{k < d} J_k$, where each coordinate satisfies
$j_d = j_d^{\mathrm{1-based}} - 1$. -/
theorem oneBased_multiIndexEquiv {D : ℕ} (J : Fin D → ℕ) (j : (d : Fin D) → Fin (J d)) :
    (multiIndexEquiv J j : ℕ) + 1 =
      1 + ∑ d : Fin D, (j d : ℕ) * ∏ k : Fin d, J (Fin.castLE d.is_lt.le k) := by
  rw [val_multiIndexEquiv, add_comm]

/-- Column-major vectorization linear equivalence
$\mathrm{vec} : \mathbb{R}^{J_1 \times \cdots \times J_D} \simeq_{\mathbb{R}}
\mathbb{R}^{J_1 \cdots J_D}$. -/
def tensorVec {D : ℕ} (J : Fin D → ℕ) : TensorArray J ≃ₗ[ℝ] (Fin (∏ d, J d) → ℝ) :=
  Matrix.colMajorVecEquiv ℝ J

theorem tensorVec_def {D : ℕ} (J : Fin D → ℕ) :
    tensorVec J = Matrix.colMajorVecEquiv ℝ J := by rfl

@[simp, grind =]
theorem tensorVec_apply {D : ℕ} (J : Fin D → ℕ) (W : TensorArray J) (p : Fin (∏ d, J d)) :
    tensorVec J W p = W ((multiIndexEquiv J).symm p) := by
  rw [tensorVec_def, multiIndexEquiv_symm_apply]
  exact Matrix.colMajorVecEquiv_apply J W p

@[simp, grind =]
theorem tensorVec_symm_apply {D : ℕ} (J : Fin D → ℕ) (w : Fin (∏ d, J d) → ℝ)
    (j : (d : Fin D) → Fin (J d)) :
    (tensorVec J).symm w j = w (multiIndexEquiv J j) := by
  rw [tensorVec_def, multiIndexEquiv_apply]
  exact Matrix.colMajorVecEquiv_symm_apply J w j

theorem tensorVec_multiIndexEquiv {D : ℕ} (J : Fin D → ℕ) (W : TensorArray J)
    (j : (d : Fin D) → Fin (J d)) :
    tensorVec J W (multiIndexEquiv J j) = W j := by
  rw [tensorVec_def, multiIndexEquiv_apply]
  exact Matrix.colMajorVecEquiv_colMajorEquiv J W j

/-- Column-major vectorization transported into `EuclideanSpace ℝ (Fin (∏ d, J d))` for Gaussian
measure statements. -/
noncomputable def tensorVecEuclidean {D : ℕ} (J : Fin D → ℕ) :
    TensorArray J ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (∏ d, J d)) :=
  (tensorVec J).trans (WithLp.linearEquiv 2 ℝ (Fin (∏ d, J d) → ℝ)).symm

theorem tensorVecEuclidean_def {D : ℕ} (J : Fin D → ℕ) :
    tensorVecEuclidean J =
      (tensorVec J).trans (WithLp.linearEquiv 2 ℝ (Fin (∏ d, J d) → ℝ)).symm := by rfl

@[simp, grind =]
theorem ofLp_tensorVecEuclidean {D : ℕ} (J : Fin D → ℕ) (W : TensorArray J) :
    (tensorVecEuclidean J W).ofLp = tensorVec J W := by rfl

theorem tensorVecEuclidean_apply {D : ℕ} (J : Fin D → ℕ) (W : TensorArray J)
    (p : Fin (∏ d, J d)) :
    (tensorVecEuclidean J W).ofLp p = W ((multiIndexEquiv J).symm p) := by
  rw [ofLp_tensorVecEuclidean, tensorVec_apply]

/-! ### 2. `(A, b)`-constrained vectors and tensors -/

/-- A vector `w : n → ℝ` satisfies the linear $(\boldsymbol{A}, \boldsymbol{b})$-constraint if
`A *ᵥ w = b`. -/
def IsLinearConstrained {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (w : n → ℝ) : Prop :=
  A *ᵥ w = b

theorem isLinearConstrained_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (w : n → ℝ) :
    IsLinearConstrained A b w ↔ A *ᵥ w = b := by rfl

@[simp, grind =]
theorem isLinearConstrained_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {w : n → ℝ} :
    IsLinearConstrained A b w ↔ A *ᵥ w = b := by rfl

/-- A $D$-way tensor `W : TensorArray J` is $(\boldsymbol{A}, \boldsymbol{b})$-constrained if its
vectorization `tensorVec J W` satisfies `A *ᵥ tensorVec J W = b`. -/
def IsConstrainedTensor {D : ℕ} (J : Fin D → ℕ) {m : Type*}
    (A : Matrix m (Fin (∏ d, J d)) ℝ) (b : m → ℝ) (W : TensorArray J) : Prop :=
  IsLinearConstrained A b (tensorVec J W)

theorem isConstrainedTensor_def {D : ℕ} (J : Fin D → ℕ) {m : Type*}
    (A : Matrix m (Fin (∏ d, J d)) ℝ) (b : m → ℝ) (W : TensorArray J) :
    IsConstrainedTensor J A b W ↔ A *ᵥ tensorVec J W = b := by rfl

@[simp, grind =]
theorem isConstrainedTensor_iff {D : ℕ} {J : Fin D → ℕ} {m : Type*}
    {A : Matrix m (Fin (∏ d, J d)) ℝ} {b : m → ℝ} {W : TensorArray J} :
    IsConstrainedTensor J A b W ↔ A *ᵥ tensorVec J W = b := by rfl

/-- The affine subset of `EuclideanSpace ℝ n` consisting of
$(\boldsymbol{A}, \boldsymbol{b})$-constrained vectors. -/
def constrainedEuclideanSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Set (EuclideanSpace ℝ n) :=
  {w | A *ᵥ w.ofLp = b}

theorem constrainedEuclideanSet_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    constrainedEuclideanSet A b = {w | A *ᵥ w.ofLp = b} := by rfl

@[simp, grind =]
theorem mem_constrainedEuclideanSet_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {w : EuclideanSpace ℝ n} :
    w ∈ constrainedEuclideanSet A b ↔ A *ᵥ w.ofLp = b := by rfl

/-! ### 3. Rectangular covariance square-root factors and Gaussian pushforwards -/

/-- A (possibly rectangular) matrix `B : Matrix n r ℝ` is a *covariance square-root factor* of
`P₀ : Matrix n n ℝ` when `B * Bᵀ = P₀`, matching the definition
$\boldsymbol{P} = \sqrt{\boldsymbol{P}} (\sqrt{\boldsymbol{P}})^T$ in Subsection 1.1. -/
def IsCovSqrtFactor {n r : Type*} [Fintype r] (P₀ : Matrix n n ℝ) (B : Matrix n r ℝ) : Prop :=
  B * Bᵀ = P₀

theorem isCovSqrtFactor_def {n r : Type*} [Fintype r] (P₀ : Matrix n n ℝ) (B : Matrix n r ℝ) :
    IsCovSqrtFactor P₀ B ↔ B * Bᵀ = P₀ := by rfl

@[simp, grind =]
theorem isCovSqrtFactor_iff {n r : Type*} [Fintype r] {P₀ : Matrix n n ℝ} {B : Matrix n r ℝ} :
    IsCovSqrtFactor P₀ B ↔ B * Bᵀ = P₀ := by rfl

/-- Every matrix admitting a real covariance square-root factor `B * Bᵀ = P₀` is positive
semidefinite. -/
theorem posSemidef_of_isCovSqrtFactor {n r : Type*} [Finite n] [Fintype r]
    {P₀ : Matrix n n ℝ} {B : Matrix n r ℝ} (hB : IsCovSqrtFactor P₀ B) :
    P₀.PosSemidef := by
  rw [← isCovSqrtFactor_iff.mp hB, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose B

/-- Canonical symmetric positive semidefinite matrix square root $\sqrt{\boldsymbol{P}_0}$ of a
real square matrix `P₀`, given by `CFC.sqrt P₀`. -/
noncomputable def psdSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (P₀ : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt P₀

theorem psdSqrt_def {n : Type*} [Fintype n] [DecidableEq n] (P₀ : Matrix n n ℝ) :
    psdSqrt P₀ = CFC.sqrt P₀ := by rfl

/-- For any positive semidefinite matrix `P₀`, its canonical square root `psdSqrt P₀` is a
covariance square-root factor of `P₀`. -/
theorem isCovSqrtFactor_psdSqrt_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) :
    IsCovSqrtFactor P₀ (psdSqrt P₀) := by
  rw [isCovSqrtFactor_iff, psdSqrt_def]
  exact hP₀.sqrt_mul_transpose_sqrt

/-- Any symmetric idempotent matrix `P₀` equals its own covariance square-root factor
(`P₀ * P₀ᵀ = P₀`). -/
theorem isCovSqrtFactor_self_of_isSymm_of_idempotent {n : Type*} [Fintype n]
    {P₀ : Matrix n n ℝ} (hsymm : P₀.IsSymm) (hidem : P₀ * P₀ = P₀) :
    IsCovSqrtFactor P₀ P₀ := by
  rw [isCovSqrtFactor_iff, hsymm.eq, hidem]

/-- Pushing forward the standard Gaussian `stdGaussian (EuclideanSpace ℝ r)` along the affine
sampling map `x ↦ w₀ + B.toEuclideanLin x` yields `multivariateGaussian w₀ P₀` for any rectangular
covariance square-root factor `B` satisfying `B * Bᵀ = P₀`. -/
theorem map_stdGaussian_of_isCovSqrtFactor {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (w₀ : EuclideanSpace ℝ n) {P₀ : Matrix n n ℝ}
    {B : Matrix n r ℝ} (hB : IsCovSqrtFactor P₀ B) :
    (stdGaussian (EuclideanSpace ℝ r)).map (fun x ↦ w₀ + B.toEuclideanLin x) =
      multivariateGaussian w₀ P₀ := by
  have h1 : (1 : Matrix r r ℝ).PosSemidef := Matrix.PosSemidef.one
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ r) h1 B w₀
  rw [multivariateGaussian_zero_one] at hmap
  simp only [map_zero, zero_add, Matrix.mul_one, isCovSqrtFactor_iff.mp hB] at hmap
  have hfun : (fun x : EuclideanSpace ℝ r ↦ w₀ + B.toEuclideanLin x) =
      (fun x : EuclideanSpace ℝ r ↦ B.toEuclideanLin x + w₀) := by
    ext x i
    exact add_comm _ _
  rw [hfun, hmap]

/-! ### 4. Permutation-invariant and skew-permutation-invariant structures -/

/-- A vector `w : ι → ℝ` is $\boldsymbol{P}$-invariant if `P *ᵥ w = w`. -/
def IsPermInvariant {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (w : ι → ℝ) : Prop :=
  P *ᵥ w = w

theorem isPermInvariant_def {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (w : ι → ℝ) :
    IsPermInvariant P w ↔ P *ᵥ w = w := by rfl

@[simp, grind =]
theorem isPermInvariant_iff {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} {w : ι → ℝ} :
    IsPermInvariant P w ↔ P *ᵥ w = w := by rfl

/-- Equivalence `(I - P) w = 0 ↔ P w = w` from Definition 2.6. -/
theorem one_sub_mulVec_eq_zero_iff_isPermInvariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (w : ι → ℝ) :
    (1 - P) *ᵥ w = 0 ↔ IsPermInvariant P w := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm, isPermInvariant_iff]

/-- A vector `w : ι → ℝ` is skew-$\boldsymbol{P}$-invariant if `P *ᵥ w = -w`. -/
def IsSkewPermInvariant {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (w : ι → ℝ) : Prop :=
  P *ᵥ w = -w

theorem isSkewPermInvariant_def {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (w : ι → ℝ) :
    IsSkewPermInvariant P w ↔ P *ᵥ w = -w := by rfl

@[simp, grind =]
theorem isSkewPermInvariant_iff {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} {w : ι → ℝ} :
    IsSkewPermInvariant P w ↔ P *ᵥ w = -w := by rfl

/-- Equivalence `(-I - P) w = 0 ↔ P w = -w` from Definition 2.6. -/
theorem neg_one_sub_mulVec_eq_zero_iff_isSkewPermInvariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (w : ι → ℝ) :
    (-1 - P) *ᵥ w = 0 ↔ IsSkewPermInvariant P w := by
  rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_zero,
    isSkewPermInvariant_iff, eq_comm]

/-- A $D$-way tensor `W : TensorArray J` is $\boldsymbol{P}$-invariant if `tensorVec J W` is
$\boldsymbol{P}$-invariant. -/
def IsPermInvariantTensor {D : ℕ} (J : Fin D → ℕ)
    (P : Matrix (Fin (∏ d, J d)) (Fin (∏ d, J d)) ℝ) (W : TensorArray J) : Prop :=
  IsPermInvariant P (tensorVec J W)

theorem isPermInvariantTensor_def {D : ℕ} (J : Fin D → ℕ)
    (P : Matrix (Fin (∏ d, J d)) (Fin (∏ d, J d)) ℝ) (W : TensorArray J) :
    IsPermInvariantTensor J P W ↔ P *ᵥ tensorVec J W = tensorVec J W := by rfl

@[simp, grind =]
theorem isPermInvariantTensor_iff {D : ℕ} {J : Fin D → ℕ}
    {P : Matrix (Fin (∏ d, J d)) (Fin (∏ d, J d)) ℝ} {W : TensorArray J} :
    IsPermInvariantTensor J P W ↔ P *ᵥ tensorVec J W = tensorVec J W := by rfl

/-- A $D$-way tensor `W : TensorArray J` is skew-$\boldsymbol{P}$-invariant if `tensorVec J W` is
skew-$\boldsymbol{P}$-invariant. -/
def IsSkewPermInvariantTensor {D : ℕ} (J : Fin D → ℕ)
    (P : Matrix (Fin (∏ d, J d)) (Fin (∏ d, J d)) ℝ) (W : TensorArray J) : Prop :=
  IsSkewPermInvariant P (tensorVec J W)

theorem isSkewPermInvariantTensor_def {D : ℕ} (J : Fin D → ℕ)
    (P : Matrix (Fin (∏ d, J d)) (Fin (∏ d, J d)) ℝ) (W : TensorArray J) :
    IsSkewPermInvariantTensor J P W ↔ P *ᵥ tensorVec J W = -tensorVec J W := by rfl

@[simp, grind =]
theorem isSkewPermInvariantTensor_iff {D : ℕ} {J : Fin D → ℕ}
    {P : Matrix (Fin (∏ d, J d)) (Fin (∏ d, J d)) ℝ} {W : TensorArray J} :
    IsSkewPermInvariantTensor J P W ↔ P *ᵥ tensorVec J W = -tensorVec J W := by rfl

/-! ### 5. Order of a permutation matrix and power-averaged covariance matrices -/

/-- The multiplicative order $K \in \mathbb{N}$ of a square matrix `P`, equal for any permutation
matrix on a finite index set to the smallest positive natural number $K \ge 1$ with `P ^ K = 1`. -/
noncomputable def permOrder {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) : ℕ :=
  orderOf P

theorem permOrder_def {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) :
    permOrder P = orderOf P := by rfl

/-- Every permutation matrix on a finite index set has positive order $1 \le K$. -/
theorem one_le_permOrder {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.IsPermutationMatrix) :
    1 ≤ permOrder P := by
  rw [permOrder_def, Nat.one_le_iff_ne_zero]
  obtain ⟨m, hm1, hm⟩ := hP.exists_pow_eq_one
  exact (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm1, hm⟩)).ne'

/-- Every matrix `P` satisfies `P ^ permOrder P = 1`. -/
@[simp, grind =]
theorem pow_permOrder_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) :
    P ^ permOrder P = 1 := by
  rw [permOrder_def]
  exact pow_orderOf_eq_one P

/-- Powers of a real permutation matrix coincide with the permutation matrices of powers of the
underlying permutation: `(σ.permMatrix ℝ) ^ k = (σ ^ k).permMatrix ℝ`. -/
theorem permMatrix_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (k : ℕ) :
    (σ.permMatrix ℝ) ^ k = (σ ^ k).permMatrix ℝ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← Matrix.permMatrix_mul, pow_succ']

private lemma permMatrix_injective_real {ι : Type*} [DecidableEq ι] :
    Function.Injective (fun σ : Equiv.Perm ι ↦ σ.permMatrix ℝ) := by
  intro σ τ h
  ext i
  have hij : σ.permMatrix ℝ i (τ i) = τ.permMatrix ℝ i (τ i) :=
    congr_fun (congr_fun h i) (τ i)
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, ↓reduceIte] at hij
  by_contra hne
  simp only [hne, ↓reduceIte] at hij
  exact one_ne_zero hij.symm

/-- The matrix order `permOrder (σ.permMatrix ℝ)` equals the group-theoretic order
`orderOf σ`. -/
@[simp, grind =]
theorem permOrder_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    permOrder (σ.permMatrix ℝ) = orderOf σ := by
  rw [permOrder_def, orderOf_eq_orderOf_iff]
  intro n
  rw [permMatrix_pow, ← Matrix.permMatrix_one]
  exact permMatrix_injective_real.eq_iff

/-- Explicit power-averaged covariance matrix
$\boldsymbol{P}_0 = \frac{1}{K}\sum_{k=1}^K \boldsymbol{P}^k$ of $\boldsymbol{P}$-invariant
tensors from Section 4. -/
noncomputable def permCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (permOrder P : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 (permOrder P), P ^ k

theorem permCovMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) :
    permCovMatrix P = (permOrder P : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 (permOrder P), P ^ k := by rfl

@[simp, grind =]
theorem permCovMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (i j : ι) :
    permCovMatrix P i j =
      (permOrder P : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (permOrder P), (P ^ k) i j := by
  simp [permCovMatrix, Matrix.sum_apply]

/-- Explicit alternating power-averaged covariance matrix
$\boldsymbol{P}_0 = \frac{1}{K}\sum_{k=1}^K (-1)^k \boldsymbol{P}^k$ of
skew-$\boldsymbol{P}$-invariant tensors from Section 4. -/
noncomputable def skewPermCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (permOrder P : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 (permOrder P), (-1 : ℝ) ^ k • P ^ k

theorem skewPermCovMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) :
    skewPermCovMatrix P =
      (permOrder P : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 (permOrder P), (-1 : ℝ) ^ k • P ^ k := by rfl

@[simp, grind =]
theorem skewPermCovMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (i j : ι) :
    skewPermCovMatrix P i j =
      (permOrder P : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (permOrder P), (-1 : ℝ) ^ k * (P ^ k) i j := by
  simp [skewPermCovMatrix, Matrix.sum_apply]

end Papers.arxiv_2406_17597
