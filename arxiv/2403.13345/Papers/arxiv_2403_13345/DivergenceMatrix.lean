module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Approximation of Secrecy Capacity",
   arXiv:2403.13345 (v1), https://arxiv.org/abs/2403.13345v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13345.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Divergence Transfer Matrices and Linearized Secrecy Optimization Carriers

Channel transition matrices, serial channel composition, the divergence transfer matrix (DTM) and
its symmetric positive-semidefinite Gram matrix, and the feasible sets and objectives of the
linearized secrecy optimization problems for `arXiv:2403.13345v1` (*Local Approximation of Secrecy
Capacity*).

## Main declarations

- `Papers.arxiv_2403_13345.channelComp`, `Papers.arxiv_2403_13345.channelMatrix`.
- `Papers.arxiv_2403_13345.divergenceTransferMatrix`,
  `Papers.arxiv_2403_13345.divergenceTransferMatrix_eq_diag_mul`,
  `Papers.arxiv_2403_13345.divergenceTransferMatrix_mulVec_sqrtPMF`,
  `Papers.arxiv_2403_13345.divergenceTransferMatrix_channelComp`.
- `Papers.arxiv_2403_13345.dtmGramMatrix`, `Papers.arxiv_2403_13345.posSemidef_dtmGramMatrix`,
  `Papers.arxiv_2403_13345.dtmGramMatrix_mulVec_sqrtPMF`,
  `Papers.arxiv_2403_13345.sum_sq_divergenceTransferMatrix_mulVec_le`.
- `Papers.arxiv_2403_13345.quadFormVal`,
  `Papers.arxiv_2403_13345.IsLinearizedSecrecyFeasible`,
  `Papers.arxiv_2403_13345.linearizedSecrecyObjective`,
  `Papers.arxiv_2403_13345.IsQCQPFeasible`, `Papers.arxiv_2403_13345.qcqpCost`.

## Source correspondence

In `manath_LIC.tex` (`arXiv:2403.13345v1`, Section II & Section IV):
- ,  (Definition 2): `channelMatrix`,
  `divergenceTransferMatrix`, `divergenceTransferMatrix_eq_diag_mul`, `dtmGramMatrix`,
  `divergenceTransferMatrix_mulVec_sqrtPMF`, `dtmGramMatrix_mulVec_sqrtPMF`,
  `posSemidef_dtmGramMatrix`, `sum_sq_divergenceTransferMatrix_mulVec_le`.
- , : `quadFormVal`, `IsLinearizedSecrecyFeasible`,
  `linearizedSecrecyObjective`, `IsQCQPFeasible`, `qcqpCost`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory

namespace Papers.arxiv_2403_13345

/-! ### Channel matrices, serial composition, and the divergence transfer matrix -/

section DivergenceTransferMatrix

/-- Serial composition `(W₁ ∘ W₂)(z | x) = ∑_y W₁(y | x) W₂(z | y)` of two discrete memoryless
channels. -/
def channelComp {X Y Z : Type*} (W₁ : DiscreteChannel X Y) (W₂ : DiscreteChannel Y Z) :
    DiscreteChannel X Z :=
  fun x ↦ (W₁ x).bind W₂

/-- Definitional unfolding of `channelComp`. -/
lemma channelComp_def {X Y Z : Type*} (W₁ : DiscreteChannel X Y) (W₂ : DiscreteChannel Y Z) :
    channelComp W₁ W₂ = fun x ↦ (W₁ x).bind W₂ := by rfl

/-- Pointwise evaluation of `channelComp W₁ W₂` at `x`. -/
@[simp, grind =]
theorem channelComp_apply {X Y Z : Type*} (W₁ : DiscreteChannel X Y) (W₂ : DiscreteChannel Y Z)
    (x : X) :
    channelComp W₁ W₂ x = (W₁ x).bind W₂ := by rfl

/-- Output distribution through `channelComp W₁ W₂` equals iterated `channelOutputPMF`. -/
@[simp, grind =]
theorem channelOutputPMF_channelComp {X Y Z : Type*} (p : PMF X) (W₁ : DiscreteChannel X Y)
    (W₂ : DiscreteChannel Y Z) :
    channelOutputPMF p (channelComp W₁ W₂) = channelOutputPMF (channelOutputPMF p W₁) W₂ := by
  simp [channelOutputPMF_def, channelComp_def, PMF.bind_bind]

/-- Real transition probability of `channelComp W₁ W₂` on a finite intermediate alphabet `Y`. -/
theorem toReal_channelComp_apply {X Y Z : Type*} [Fintype Y] (W₁ : DiscreteChannel X Y)
    (W₂ : DiscreteChannel Y Z) (x : X) (z : Z) :
    (channelComp W₁ W₂ x z).toReal = ∑ y : Y, (W₁ x y).toReal * (W₂ y z).toReal := by
  simpa [channelOutputPMF_def] using toReal_channelOutputPMF_apply (W₁ x) W₂ z

/-- Left-stochastic $|Y| \times |X|$ channel transition matrix $P_{Y|X}(y, x) = W(y \mid x)$ of a
discrete channel `W : DiscreteChannel X Y`. -/
def channelMatrix {X Y : Type*} (W : DiscreteChannel X Y) : Matrix Y X ℝ :=
  Matrix.of fun y x ↦ (W x y).toReal

/-- Definitional unfolding of `channelMatrix`. -/
lemma channelMatrix_def {X Y : Type*} (W : DiscreteChannel X Y) :
    channelMatrix W = Matrix.of fun y x ↦ (W x y).toReal := by rfl

/-- Entry evaluation of `channelMatrix W` at `(y, x)`. -/
@[simp, grind =]
theorem channelMatrix_apply {X Y : Type*} (W : DiscreteChannel X Y) (y : Y) (x : X) :
    channelMatrix W y x = (W x y).toReal := by rfl

/-- Entries of `channelMatrix W` are nonnegative. -/
theorem channelMatrix_apply_nonneg {X Y : Type*} (W : DiscreteChannel X Y) (y : Y) (x : X) :
    0 ≤ channelMatrix W y x := by
  rw [channelMatrix_apply]
  exact ENNReal.toReal_nonneg

/-- Columns of `channelMatrix W` sum to `1` (left stochasticity). -/
theorem sum_col_channelMatrix {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) (x : X) :
    (∑ y : Y, channelMatrix W y x) = 1 := by
  simp_rw [channelMatrix_apply]
  exact (W x).sum_toReal_eq_one

/-- Matrix-vector product of `channelMatrix W` with the input probability vector produces the
output probability vector `(channelOutputPMF p W ·).toReal`. -/
theorem channelMatrix_mulVec_toReal {X Y : Type*} [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    (channelMatrix W *ᵥ fun x ↦ (p x).toReal) y = (channelOutputPMF p W y).toReal := by
  rw [Matrix.mulVec, dotProduct, toReal_channelOutputPMF_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]

/-- Transition matrix of `channelComp W₁ W₂` equals the reverse matrix product
`channelMatrix W₂ * channelMatrix W₁`. -/
theorem channelMatrix_channelComp {X Y Z : Type*} [Fintype Y] (W₁ : DiscreteChannel X Y)
    (W₂ : DiscreteChannel Y Z) :
    channelMatrix (channelComp W₁ W₂) = channelMatrix W₂ * channelMatrix W₁ := by
  ext z x
  rw [channelMatrix_apply, toReal_channelComp_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun y _ ↦ by simp [mul_comm]

/-- Divergence transfer matrix (DTM) $B_{Y|X} = [\sqrt{P_Y}]^{-1} P_{Y|X} [\sqrt{P_X}]$ associated
with an input distribution `pX : PMF X` and discrete channel `W : DiscreteChannel X Y`, with
entries `W(y | x) √(pX x) / √(pY y)` where `pY = channelOutputPMF pX W`. -/
def divergenceTransferMatrix {X Y : Type*} (pX : PMF X) (W : DiscreteChannel X Y) :
    Matrix Y X ℝ :=
  Matrix.of fun y x ↦
    (W x y).toReal * √(pX x).toReal / √(channelOutputPMF pX W y).toReal

/-- Definitional unfolding of `divergenceTransferMatrix`. -/
lemma divergenceTransferMatrix_def {X Y : Type*} (pX : PMF X) (W : DiscreteChannel X Y) :
    divergenceTransferMatrix pX W =
      Matrix.of fun y x ↦
        (W x y).toReal * √(pX x).toReal / √(channelOutputPMF pX W y).toReal := by rfl

/-- Entry evaluation of `divergenceTransferMatrix pX W` at `(y, x)`. -/
@[simp, grind =]
theorem divergenceTransferMatrix_apply {X Y : Type*} (pX : PMF X) (W : DiscreteChannel X Y)
    (y : Y) (x : X) :
    divergenceTransferMatrix pX W y x =
      (W x y).toReal * √(pX x).toReal / √(channelOutputPMF pX W y).toReal := by rfl

/-- Diagonal-matrix factorization $B_{Y|X} = [\sqrt{P_Y}]^{-1} P_{Y|X} [\sqrt{P_X}]$ of
`divergenceTransferMatrix pX W`. -/
theorem divergenceTransferMatrix_eq_diag_mul {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (pX : PMF X) (W : DiscreteChannel X Y) :
    divergenceTransferMatrix pX W =
      invSqrtDiagMatrix (channelOutputPMF pX W) * channelMatrix W * sqrtDiagMatrix pX := by
  ext y x
  simp [invSqrtDiagMatrix_def, sqrtDiagMatrix_def, div_eq_inv_mul, mul_assoc]

/-- Action of `divergenceTransferMatrix pX W` on `sqrtPMF pX` produces `sqrtPMF pY` where
`pY = channelOutputPMF pX W`. -/
theorem divergenceTransferMatrix_mulVec_sqrtPMF {X Y : Type*} [Fintype X] (pX : PMF X)
    (W : DiscreteChannel X Y) :
    divergenceTransferMatrix pX W *ᵥ (sqrtPMF pX).ofLp =
      (sqrtPMF (channelOutputPMF pX W)).ofLp := by
  ext y
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ x : X,
      divergenceTransferMatrix pX W y x * (sqrtPMF pX).ofLp x =
        ((pX x).toReal * (W x y).toReal) / √(channelOutputPMF pX W y).toReal := fun x ↦ by
    rw [divergenceTransferMatrix_apply, sqrtPMF_apply, div_mul_eq_mul_div, mul_assoc,
      Real.mul_self_sqrt ENNReal.toReal_nonneg, mul_comm]
  simp_rw [hterm, ← Finset.sum_div, ← toReal_channelOutputPMF_apply]
  rw [sqrtPMF_apply]
  exact Real.div_sqrt

/-- Action of `(divergenceTransferMatrix pX W)ᵀ` on `sqrtPMF pY` recovers `sqrtPMF pX` when the
output distribution `pY = channelOutputPMF pX W` is strictly positive. -/
theorem transpose_divergenceTransferMatrix_mulVec_sqrtPMF {X Y : Type*} [Fintype Y] {pX : PMF X}
    {W : DiscreteChannel X Y} (hpY : IsStrictlyPositivePMF (channelOutputPMF pX W)) :
    (divergenceTransferMatrix pX W)ᵀ *ᵥ (sqrtPMF (channelOutputPMF pX W)).ofLp =
      (sqrtPMF pX).ofLp := by
  ext x
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ y : Y,
      (divergenceTransferMatrix pX W)ᵀ x y * (sqrtPMF (channelOutputPMF pX W)).ofLp y =
        (W x y).toReal * √(pX x).toReal := fun y ↦ by
    rw [Matrix.transpose_apply, divergenceTransferMatrix_apply, sqrtPMF_apply]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hpY.toReal_pos y)).ne'
  simp_rw [hterm, ← Finset.sum_mul, (W x).sum_toReal_eq_one, one_mul, sqrtPMF_apply]

/-- Multiplicativity of divergence transfer matrices along a serial channel cascade:
$B_{Z|X} = B_{Z|Y} B_{Y|X}$ when the intermediate output distribution `channelOutputPMF pX W₁`
is strictly positive. -/
theorem divergenceTransferMatrix_channelComp {X Y Z : Type*} [Fintype Y] {pX : PMF X}
    {W₁ : DiscreteChannel X Y} {W₂ : DiscreteChannel Y Z}
    (hpY : IsStrictlyPositivePMF (channelOutputPMF pX W₁)) :
    divergenceTransferMatrix pX (channelComp W₁ W₂) =
      divergenceTransferMatrix (channelOutputPMF pX W₁) W₂ * divergenceTransferMatrix pX W₁ := by
  ext z x
  rw [divergenceTransferMatrix_apply, channelOutputPMF_channelComp, Matrix.mul_apply]
  have hterm : ∀ y : Y,
      divergenceTransferMatrix (channelOutputPMF pX W₁) W₂ z y *
          divergenceTransferMatrix pX W₁ y x =
        ((W₁ x y).toReal * (W₂ y z).toReal) * √(pX x).toReal /
          √(channelOutputPMF (channelOutputPMF pX W₁) W₂ z).toReal := fun y ↦ by
    rw [divergenceTransferMatrix_apply, divergenceTransferMatrix_apply]
    have hy : √(channelOutputPMF pX W₁ y).toReal ≠ 0 :=
      (Real.sqrt_pos.mpr (hpY.toReal_pos y)).ne'
    field_simp [hy]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_mul, ← toReal_channelComp_apply]

/-- Symmetric Gram matrix $V = B_{Y|X}^\top B_{Y|X}$ of `divergenceTransferMatrix pX W`. -/
def dtmGramMatrix {X Y : Type*} [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y) :
    Matrix X X ℝ :=
  (divergenceTransferMatrix pX W)ᵀ * divergenceTransferMatrix pX W

/-- Definitional unfolding of `dtmGramMatrix`. -/
lemma dtmGramMatrix_def {X Y : Type*} [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y) :
    dtmGramMatrix pX W = (divergenceTransferMatrix pX W)ᵀ * divergenceTransferMatrix pX W := by
  rfl

/-- `dtmGramMatrix pX W` is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_dtmGramMatrix {X Y : Type*} [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y) :
    (dtmGramMatrix pX W).IsSymm := by
  rw [Matrix.IsSymm, dtmGramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `dtmGramMatrix pX W` is Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_dtmGramMatrix {X Y : Type*} [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) :
    (dtmGramMatrix pX W).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isSymm_dtmGramMatrix pX W).eq

/-- Quadratic form of `dtmGramMatrix pX W` equals the squared $\ell_2$ norm of
`divergenceTransferMatrix pX W *ᵥ v`. -/
theorem dotProduct_dtmGramMatrix_mulVec {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (v : X → ℝ) :
    dotProduct v (dtmGramMatrix pX W *ᵥ v) =
      ∑ y : Y, (divergenceTransferMatrix pX W *ᵥ v) y ^ 2 := by
  rw [dtmGramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- `dtmGramMatrix pX W` is positive semidefinite (`Matrix.PosSemidef`). -/
theorem posSemidef_dtmGramMatrix {X Y : Type*} [Finite X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) :
    (dtmGramMatrix pX W).PosSemidef := by
  have _ : Fintype X := Fintype.ofFinite X
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_dtmGramMatrix pX W) fun v ↦ ?_
  rw [star_trivial, dotProduct_dtmGramMatrix_mulVec]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `sqrtPMF pX` is a unit eigenvector of `dtmGramMatrix pX W` with eigenvalue `1` whenever
`channelOutputPMF pX W` is strictly positive. -/
theorem dtmGramMatrix_mulVec_sqrtPMF {X Y : Type*} [Fintype X] [Fintype Y] {pX : PMF X}
    {W : DiscreteChannel X Y} (hpY : IsStrictlyPositivePMF (channelOutputPMF pX W)) :
    dtmGramMatrix pX W *ᵥ (sqrtPMF pX).ofLp = (sqrtPMF pX).ofLp := by
  rw [dtmGramMatrix_def, ← Matrix.mulVec_mulVec, divergenceTransferMatrix_mulVec_sqrtPMF pX W,
    transpose_divergenceTransferMatrix_mulVec_sqrtPMF hpY]

/-- Contraction bound $\|B_{Y|X} v\|_2^2 \le \|v\|_2^2$ for the divergence transfer matrix. -/
theorem sum_sq_divergenceTransferMatrix_mulVec_le {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) (v : X → ℝ) :
    (∑ y : Y, (divergenceTransferMatrix pX W *ᵥ v) y ^ 2) ≤ ∑ x : X, v x ^ 2 := by
  have hy_le : ∀ y : Y,
      (divergenceTransferMatrix pX W *ᵥ v) y ^ 2 ≤
        ∑ x : X, (W x y).toReal * v x ^ 2 := fun y ↦ by
    by_cases hpy : (channelOutputPMF pX W y).toReal = 0
    · have hz : (divergenceTransferMatrix pX W *ᵥ v) y = 0 := by
        simp [Matrix.mulVec, dotProduct, hpy]
      rw [hz, sq]
      simp only [mul_zero]
      exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    · have hpy_pos : 0 < (channelOutputPMF pX W y).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpy)
      have hnum : (divergenceTransferMatrix pX W *ᵥ v) y =
          (∑ x : X, (√((pX x).toReal * (W x y).toReal)) *
            (√((W x y).toReal) * v x)) / √(channelOutputPMF pX W y).toReal := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [divergenceTransferMatrix_apply, div_mul_eq_mul_div,
          Real.sqrt_mul ENNReal.toReal_nonneg]
        congr 1
        have hw : √(W x y).toReal * √(W x y).toReal = (W x y).toReal :=
          Real.mul_self_sqrt ENNReal.toReal_nonneg
        calc (W x y).toReal * √(pX x).toReal * v x
            = (√(W x y).toReal * √(W x y).toReal) * √(pX x).toReal * v x := by rw [hw]
          _ = √(pX x).toReal * √(W x y).toReal * (√(W x y).toReal * v x) := by ring
      rw [hnum, div_pow, Real.sq_sqrt hpy_pos.le, div_le_iff₀ hpy_pos]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
        (fun x ↦ √((pX x).toReal * (W x y).toReal)) (fun x ↦ √((W x y).toReal) * v x)
      have h1 : (∑ x : X, √((pX x).toReal * (W x y).toReal) ^ 2) =
          (channelOutputPMF pX W y).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact Finset.sum_congr rfl fun x _ ↦
          Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      have h2 : (∑ x : X, (√((W x y).toReal) * v x) ^ 2) =
          ∑ x : X, (W x y).toReal * v x ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      rw [h1, h2, mul_comm] at hcs
      exact hcs
  calc (∑ y : Y, (divergenceTransferMatrix pX W *ᵥ v) y ^ 2)
      ≤ ∑ y : Y, ∑ x : X, (W x y).toReal * v x ^ 2 := Finset.sum_le_sum fun y _ ↦ hy_le y
    _ = ∑ x : X, (∑ y : Y, (W x y).toReal) * v x ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ x : X, v x ^ 2 := by simp_rw [(W _).sum_toReal_eq_one, one_mul]

end DivergenceTransferMatrix

/-! ### Linearized secrecy optimization and matrix-quadratic formulations -/

section LinearizedOptimization

/-- Matrix quadratic form $v^\top M v = \mathrm{dotProduct}\,v\,(M v)$ on `EuclideanSpace ℝ X`. -/
def quadFormVal {X : Type*} [Fintype X] (M : Matrix X X ℝ) (v : EuclideanSpace ℝ X) : ℝ :=
  dotProduct v.ofLp (M *ᵥ v.ofLp)

/-- Definitional unfolding of `quadFormVal`. -/
lemma quadFormVal_def {X : Type*} [Fintype X] (M : Matrix X X ℝ) (v : EuclideanSpace ℝ X) :
    quadFormVal M v = dotProduct v.ofLp (M *ᵥ v.ofLp) := by rfl

/-- `quadFormVal M 0 = 0`. -/
@[simp, grind =]
theorem quadFormVal_zero {X : Type*} [Fintype X] (M : Matrix X X ℝ) :
    quadFormVal M 0 = 0 := by
  simp [quadFormVal_def]

/-- `quadFormVal 1 v = ‖v‖ ^ 2`. -/
@[simp, grind =]
theorem quadFormVal_one {X : Type*} [Fintype X] [DecidableEq X] (v : EuclideanSpace ℝ X) :
    quadFormVal (1 : Matrix X X ℝ) v = ‖v‖ ^ 2 := by
  rw [quadFormVal_def, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    ring

/-- Feasible set of the linearized secrecy capacity problem in Euclidean norm coordinates:
rate constraint $\sum_u P_U(u) \|L_u\|^2 \le 2R / \varepsilon^2$, leakage constraint
$\sum_u P_U(u) \|B_{Z|X} L_u\|^2 \le 2\Theta / \varepsilon^2$, orthogonality
$\langle \sqrt{P_X}, L_u \rangle = 0$, and marginal preservation
$\sum_u P_U(u) \sqrt{P_X(x)} L_u(x) = 0$. -/
def IsLinearizedSecrecyFeasible {U X Z : Type*} [Fintype U] [Fintype X] [Fintype Z]
    (pX : PMF X) (We : DiscreteChannel X Z) (R Θ ε : ℝ)
    (pU : PMF U) (L : U → EuclideanSpace ℝ X) : Prop :=
  (∑ u : U, (pU u).toReal * ‖L u‖ ^ 2 ≤ 2 * R / ε ^ 2) ∧
    (∑ u : U, (pU u).toReal * (∑ z : Z, (divergenceTransferMatrix pX We *ᵥ (L u).ofLp) z ^ 2) ≤
      2 * Θ / ε ^ 2) ∧
    (∀ u : U, inner ℝ (sqrtPMF pX) (L u) = 0) ∧
    (∀ x : X, ∑ u : U, (pU u).toReal * (√(pX x).toReal * L u x) = 0)

/-- Definitional unfolding of `IsLinearizedSecrecyFeasible`. -/
lemma isLinearizedSecrecyFeasible_def {U X Z : Type*} [Fintype U] [Fintype X] [Fintype Z]
    (pX : PMF X) (We : DiscreteChannel X Z) (R Θ ε : ℝ)
    (pU : PMF U) (L : U → EuclideanSpace ℝ X) :
    IsLinearizedSecrecyFeasible pX We R Θ ε pU L =
      ((∑ u : U, (pU u).toReal * ‖L u‖ ^ 2 ≤ 2 * R / ε ^ 2) ∧
        (∑ u : U, (pU u).toReal * (∑ z : Z, (divergenceTransferMatrix pX We *ᵥ (L u).ofLp) z ^ 2) ≤
          2 * Θ / ε ^ 2) ∧
        (∀ u : U, inner ℝ (sqrtPMF pX) (L u) = 0) ∧
        (∀ x : X, ∑ u : U, (pU u).toReal * (√(pX x).toReal * L u x) = 0)) := by rfl

/-- Objective $\sum_u P_U(u) \|B_{Y|X} L_u\|^2$ of the linearized secrecy maximization problem. -/
def linearizedSecrecyObjective {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y] (pX : PMF X)
    (Wm : DiscreteChannel X Y) (pU : PMF U) (L : U → EuclideanSpace ℝ X) : ℝ :=
  ∑ u : U, (pU u).toReal * (∑ y : Y, (divergenceTransferMatrix pX Wm *ᵥ (L u).ofLp) y ^ 2)

/-- Definitional unfolding of `linearizedSecrecyObjective`. -/
lemma linearizedSecrecyObjective_def {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (pX : PMF X) (Wm : DiscreteChannel X Y) (pU : PMF U) (L : U → EuclideanSpace ℝ X) :
    linearizedSecrecyObjective pX Wm pU L =
      ∑ u : U, (pU u).toReal * (∑ y : Y, (divergenceTransferMatrix pX Wm *ᵥ (L u).ofLp) y ^ 2) :=
  by rfl

/-- Feasible set of the matrix-quadratic formulation with leakage matrix `Λ`, reference
distribution `pX`, scaled rate threshold `rBound`, and scaled leakage threshold `θBound`. -/
def IsQCQPFeasible {U X : Type*} [Fintype U] [Fintype X] (Λ : Matrix X X ℝ) (pX : PMF X)
    (rBound θBound : ℝ) (pU : PMF U) (L : U → EuclideanSpace ℝ X) : Prop :=
  (∑ u : U, (pU u).toReal * dotProduct (L u).ofLp (L u).ofLp ≤ rBound) ∧
    (∑ u : U, (pU u).toReal * quadFormVal Λ (L u) ≤ θBound) ∧
    (∀ u : U, inner ℝ (sqrtPMF pX) (L u) = 0) ∧
    (∀ x : X, ∑ u : U, (pU u).toReal * (√(pX x).toReal * L u x) = 0)

/-- Definitional unfolding of `IsQCQPFeasible`. -/
lemma isQCQPFeasible_def {U X : Type*} [Fintype U] [Fintype X] (Λ : Matrix X X ℝ) (pX : PMF X)
    (rBound θBound : ℝ) (pU : PMF U) (L : U → EuclideanSpace ℝ X) :
    IsQCQPFeasible Λ pX rBound θBound pU L =
      ((∑ u : U, (pU u).toReal * dotProduct (L u).ofLp (L u).ofLp ≤ rBound) ∧
        (∑ u : U, (pU u).toReal * quadFormVal Λ (L u) ≤ θBound) ∧
        (∀ u : U, inner ℝ (sqrtPMF pX) (L u) = 0) ∧
        (∀ x : X, ∑ u : U, (pU u).toReal * (√(pX x).toReal * L u x) = 0)) := by rfl

/-- Minimization objective $-\sum_u P_U(u) L_u^\top V L_u$ of the matrix-quadratic problem. -/
def qcqpCost {U X : Type*} [Fintype U] [Fintype X] (V : Matrix X X ℝ) (pU : PMF U)
    (L : U → EuclideanSpace ℝ X) : ℝ :=
  - ∑ u : U, (pU u).toReal * quadFormVal V (L u)

/-- Definitional unfolding of `qcqpCost`. -/
lemma qcqpCost_def {U X : Type*} [Fintype U] [Fintype X] (V : Matrix X X ℝ) (pU : PMF U)
    (L : U → EuclideanSpace ℝ X) :
    qcqpCost V pU L = - ∑ u : U, (pU u).toReal * quadFormVal V (L u) := by rfl

end LinearizedOptimization

end Papers.arxiv_2403_13345

end
