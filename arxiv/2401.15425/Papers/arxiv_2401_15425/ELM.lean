module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muideen Adegoke, Lateef O. Jolaoso,
   Mardiyyah Oduwole, "A robust regularized extreme learning machine for regression problems
   based on self-adaptive accelerated extra-gradient algorithm", arXiv:2401.15425 (v1),
   https://arxiv.org/abs/2401.15425. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15425.Tools
public import PaperLib.Analysis.SigmoidalNetwork
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex

/-!
# Extreme Learning Machine Formulation and Variational Inequality Equivalence

Formalizes Section 2 of Adegoke, Jolaoso, and Oduwole (`arXiv:2401.15425v1`):

1. **Single-hidden-layer Extreme Learning Machine (ELM) architecture**: affine pre-activation
   `elmPreActivation W b x j = ∑ d, x d * W d j + b j`, logistic sigmoid hidden node output
   `elmHiddenNode W b x j = Real.logisticSigmoid (∑ d, x d * W d j + b j)` with strict bounds
   `0 < elmHiddenNode W b x j < 1`, hidden-layer output matrix `elmHiddenMatrix W b X`, and
   network output `elmNetworkOutput H β = H *ᵥ β`.
2. **Squared training error, normal equations, and $\ell_1$-regularized ELM objective**:
   squared training loss `elmSquaredLoss H y β = ‖WithLp.toLp 2 (y - H *ᵥ β)‖ ^ 2`, equivalence
   between global minimization on `Set.univ` and the normal equation `(Hᵀ * H) *ᵥ βStar = Hᵀ *ᵥ y`
   (together with the invertible closed form `βStar = (Hᵀ * H)⁻¹ *ᵥ (Hᵀ *ᵥ y)`), and convexity of
   the $\ell_1$-regularized objective `elmL1Objective H y lam`.
3. **Constrained $\ell_1$-ball reformulation and variational inequality equivalence**:
   the unit $\ell_1$-ball constraint domain `elmConstraintSet m = Optimization.l1Ball 1`, smooth
   quadratic loss `elmSmoothLoss H y`, gradient operator
   `elmGrad H y β = WithLp.toLp 2 (Hᵀ *ᵥ (H *ᵥ β.ofLp - y))`, monotonicity on `Set.univ`,
   Lipschitz continuity with constant `‖(Matrix.toEuclideanLin (Hᵀ * H)).toContinuousLinearMap‖`,
   equivalence between constrained minimization of `elmSmoothLoss H y` over `elmConstraintSet m`
   and solving `GameTheory.IsVariationalInequalitySol (elmConstraintSet m) (elmGrad H y)`, and
   existence of a variational inequality solution via Hartman–Stampacchia.

## Main declarations

- **ELM network architecture**: `Papers.«arxiv-2401.15425».elmPreActivation`,
  `Papers.«arxiv-2401.15425».elmPreActivation_def`,
  `Papers.«arxiv-2401.15425».elmPreActivation_apply`,
  `Papers.«arxiv-2401.15425».elmPreActivation_eq_inner`, `Papers.«arxiv-2401.15425».elmHiddenNode`,
  `Papers.«arxiv-2401.15425».elmHiddenNode_def`, `Papers.«arxiv-2401.15425».elmHiddenNode_apply`,
  `Papers.«arxiv-2401.15425».elmHiddenNode_eq_logisticSigmoid_inner`,
  `Papers.«arxiv-2401.15425».elmHiddenNode_pos`, `Papers.«arxiv-2401.15425».elmHiddenNode_nonneg`,
  `Papers.«arxiv-2401.15425».elmHiddenNode_lt_one`, `Papers.«arxiv-2401.15425».elmHiddenMatrix`,
  `Papers.«arxiv-2401.15425».elmHiddenMatrix_def`,
  `Papers.«arxiv-2401.15425».elmHiddenMatrix_apply`,
  `Papers.«arxiv-2401.15425».elmHiddenMatrix_pos`,
  `Papers.«arxiv-2401.15425».elmHiddenMatrix_lt_one`,
  `Papers.«arxiv-2401.15425».elmNetworkOutput`, `Papers.«arxiv-2401.15425».elmNetworkOutput_def`,
  `Papers.«arxiv-2401.15425».elmNetworkOutput_apply`,
  `Papers.«arxiv-2401.15425».elmNetworkOutput_elmHiddenMatrix_apply`.
- **Squared loss, normal equations & $\ell_1$-regularized objective**:
  `Papers.«arxiv-2401.15425».elmSquaredLoss`, `Papers.«arxiv-2401.15425».elmSquaredLoss_def`,
  `Papers.«arxiv-2401.15425».elmSquaredLoss_nonneg`,
  `Papers.«arxiv-2401.15425».elmSquaredLoss_eq_sum`,
  `Papers.«arxiv-2401.15425».elmSquaredLoss_sub_eq`,
  `Papers.«arxiv-2401.15425».isMinOn_elmSquaredLoss_iff_normalEq`,
  `Papers.«arxiv-2401.15425».isMinOn_elmSquaredLoss_iff_eq_inv_mulVec`,
  `Papers.«arxiv-2401.15425».elmL1Objective`, `Papers.«arxiv-2401.15425».elmL1Objective_def`,
  `Papers.«arxiv-2401.15425».elmL1Objective_eq_sum`,
  `Papers.«arxiv-2401.15425».convexOn_elmSquaredLoss_lp`,
  `Papers.«arxiv-2401.15425».convexOn_elmL1Objective`.
- **Constrained $\ell_1$-ball reformulation & variational inequality**:
  `Papers.«arxiv-2401.15425».elmConstraintSet`, `Papers.«arxiv-2401.15425».elmConstraintSet_def`,
  `Papers.«arxiv-2401.15425».mem_elmConstraintSet_iff`,
  `Papers.«arxiv-2401.15425».zero_mem_elmConstraintSet`,
  `Papers.«arxiv-2401.15425».elmConstraintSet_nonempty`,
  `Papers.«arxiv-2401.15425».convex_elmConstraintSet`,
  `Papers.«arxiv-2401.15425».isClosed_elmConstraintSet`,
  `Papers.«arxiv-2401.15425».isCompact_elmConstraintSet`,
  `Papers.«arxiv-2401.15425».isComplete_elmConstraintSet`,
  `Papers.«arxiv-2401.15425».elmSmoothLoss`, `Papers.«arxiv-2401.15425».elmSmoothLoss_def`,
  `Papers.«arxiv-2401.15425».elmSmoothLoss_eq_elmSquaredLoss`,
  `Papers.«arxiv-2401.15425».elmSmoothLoss_nonneg`,
  `Papers.«arxiv-2401.15425».convexOn_elmSmoothLoss`,
  `Papers.«arxiv-2401.15425».elmGrad`, `Papers.«arxiv-2401.15425».elmGrad_def`,
  `Papers.«arxiv-2401.15425».elmGrad_apply`, `Papers.«arxiv-2401.15425».elmGrad_sub_eq`,
  `Papers.«arxiv-2401.15425».inner_elmGrad_sub_eq`,
  `Papers.«arxiv-2401.15425».elmGrad_monotone`, `Papers.«arxiv-2401.15425».elmGrad_lipschitz`,
  `Papers.«arxiv-2401.15425».elmGrad_lipschitzWith`,
  `Papers.«arxiv-2401.15425».continuous_elmGrad`,
  `Papers.«arxiv-2401.15425».elmSmoothLoss_sub_eq_two_inner_add`,
  `Papers.«arxiv-2401.15425».elmSmoothLoss_sub_ge_two_inner`,
  `Papers.«arxiv-2401.15425».isMinOn_elmSmoothLoss_iff_isVariationalInequalitySol`,
  `Papers.«arxiv-2401.15425».exists_elm_viSol`,
  `Papers.«arxiv-2401.15425».exists_isMinOn_elmSmoothLoss`.

## Source correspondence

Anchored to `New_article.tex` (`arXiv:2401.15425v1`):

- Section 2, opening & Section 2.1 (lines 105–168, Eqs. `(108)`–`(167)` /
  `\label{eq1}`–`\label{eq4}`): affine transformation `elmPreActivation`, logistic sigmoid
  activation `elmHiddenNode` (via `Real.logisticSigmoid`), hidden-layer output matrix
  `elmHiddenMatrix`, and single-layer feedforward output `elmNetworkOutput`.
- Section 2.1 (lines 169–183, Eqs. `(172)`–`(180)` / `\label{eq5}`, `\label{eq6}`,
  `\label{eq11}`): squared training set error `elmSquaredLoss`, normal equation characterization
  `isMinOn_elmSquaredLoss_iff_normalEq` and invertible least-squares formula
  `isMinOn_elmSquaredLoss_iff_eq_inv_mulVec`, and $\ell_1$-regularized ELM objective
  `elmL1Objective`.
- Section 2.2 (lines 184–196, Eqs. `(189)`–`(196)` / `\label{min}`, `\label{vip}`) & Section 3
  (line 274): unit $\ell_1$-ball domain `elmConstraintSet`, smooth objective `elmSmoothLoss`,
  gradient operator `elmGrad`, monotonicity `elmGrad_monotone`,
  `‖(Matrix.toEuclideanLin (Hᵀ * H)).toContinuousLinearMap‖`-Lipschitz continuity
  `elmGrad_lipschitz`, constrained minimization to variational inequality equivalence
  `isMinOn_elmSmoothLoss_iff_isVariationalInequalitySol`, and existence `exists_elm_viSol`.
-/

public section

namespace Papers.arxiv_2401_15425

open scoped Matrix RealInnerProductSpace Topology

/-! ### Private Euclidean inner-product and matrix-transpose helpers -/

private lemma norm_toLp2_sq {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ i, u i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toLp2_eq_sum {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = ∑ i, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sum_mulVec_eq_sum_transpose_mulVec {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ)
    (u : Fin N → ℝ) (v : Fin m → ℝ) :
    ∑ n, u n * (H *ᵥ v) n = ∑ j, (Hᵀ *ᵥ u) j * v j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma inner_toLp2_mulVec {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ)
    (u : Fin N → ℝ) (v : Fin m → ℝ) :
    inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 (H *ᵥ v)) =
      inner ℝ (WithLp.toLp 2 (Hᵀ *ᵥ u)) (WithLp.toLp 2 v) := by
  rw [inner_toLp2_eq_sum, inner_toLp2_eq_sum, sum_mulVec_eq_sum_transpose_mulVec]

/-! ### 1. Single-hidden-layer Extreme Learning Machine architecture -/

section Architecture

/-- Affine pre-activation `∑ d, x d * W d j + b j` at hidden node `j` of a single-hidden-layer
ELM with input weights `W : Matrix (Fin D) (Fin m) ℝ` and biases `b : Fin m → ℝ`. -/
@[expose] def elmPreActivation {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) : ℝ :=
  ∑ d, x d * W d j + b j

/-- Definitional equation for `elmPreActivation`. -/
theorem elmPreActivation_def {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) :
    elmPreActivation W b x j = ∑ d, x d * W d j + b j :=
  rfl

/-- Evaluation formula for `elmPreActivation`. -/
@[simp]
theorem elmPreActivation_apply {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) :
    elmPreActivation W b x j = ∑ d, x d * W d j + b j :=
  rfl

/-- Inner-product form `⟪aⱼ, x⟫ + bⱼ` of `elmPreActivation`, where `aⱼ` is column `j` of `W`. -/
theorem elmPreActivation_eq_inner {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) :
    elmPreActivation W b x j = inner ℝ (WithLp.toLp 2 (fun d ↦ W d j)) x + b j := by
  rw [elmPreActivation_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- Output of the `j`-th hidden node under the logistic sigmoid activation function
`Real.logisticSigmoid`: `hⱼ(x) = σ(∑ d, x d * W d j + b j)`. -/
@[expose] noncomputable def elmHiddenNode {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) : ℝ :=
  Real.logisticSigmoid (∑ d, x d * W d j + b j)

/-- Definitional equation for `elmHiddenNode`. -/
theorem elmHiddenNode_def {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) :
    elmHiddenNode W b x j = Real.logisticSigmoid (∑ d, x d * W d j + b j) :=
  rfl

/-- Evaluation formula for `elmHiddenNode`. -/
@[simp]
theorem elmHiddenNode_apply {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) :
    elmHiddenNode W b x j = Real.logisticSigmoid (∑ d, x d * W d j + b j) :=
  rfl

/-- Inner-product representation `Real.logisticSigmoid (⟪aⱼ, x⟫ + bⱼ)` of `elmHiddenNode`. -/
theorem elmHiddenNode_eq_logisticSigmoid_inner {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ)
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) :
    elmHiddenNode W b x j =
      Real.logisticSigmoid (inner ℝ (WithLp.toLp 2 (fun d ↦ W d j)) x + b j) := by
  rw [elmHiddenNode_def, ← elmPreActivation_def, elmPreActivation_eq_inner]

/-- Every hidden node output of a sigmoid ELM is strictly positive. -/
theorem elmHiddenNode_pos {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) :
    0 < elmHiddenNode W b x j :=
  Real.logisticSigmoid_pos _

/-- Every hidden node output of a sigmoid ELM is nonnegative. -/
theorem elmHiddenNode_nonneg {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) :
    0 ≤ elmHiddenNode W b x j :=
  (elmHiddenNode_pos W b x j).le

/-- Every hidden node output of a sigmoid ELM is strictly less than `1`. -/
theorem elmHiddenNode_lt_one {D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j : Fin m) :
    elmHiddenNode W b x j < 1 :=
  Real.logisticSigmoid_lt_one _

/-- Hidden-layer output matrix `H ∈ ℝ^{N × m}` with `(n, j)` entry `elmHiddenNode W b (X n) j`. -/
@[expose] noncomputable def elmHiddenMatrix {N D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ)
    (b : Fin m → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin D)) : Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun n j ↦ elmHiddenNode W b (X n) j

/-- Definitional equation for `elmHiddenMatrix`. -/
theorem elmHiddenMatrix_def {N D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) :
    elmHiddenMatrix W b X = Matrix.of fun n j ↦ elmHiddenNode W b (X n) j :=
  rfl

/-- Entrywise evaluation of `elmHiddenMatrix`. -/
@[simp]
theorem elmHiddenMatrix_apply {N D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) (j : Fin m) :
    elmHiddenMatrix W b X n j = elmHiddenNode W b (X n) j :=
  rfl

/-- Every entry of `elmHiddenMatrix` is strictly positive. -/
theorem elmHiddenMatrix_pos {N D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) (j : Fin m) :
    0 < elmHiddenMatrix W b X n j :=
  elmHiddenNode_pos W b (X n) j

/-- Every entry of `elmHiddenMatrix` is strictly less than `1`. -/
theorem elmHiddenMatrix_lt_one {N D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ) (b : Fin m → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (n : Fin N) (j : Fin m) :
    elmHiddenMatrix W b X n j < 1 :=
  elmHiddenNode_lt_one W b (X n) j

/-- Network prediction vector `H *ᵥ β ∈ ℝ^N` produced by hidden-layer matrix `H` and output
weights `β`. -/
@[expose] def elmNetworkOutput {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (β : Fin m → ℝ) :
    Fin N → ℝ :=
  H *ᵥ β

/-- Definitional equation for `elmNetworkOutput`. -/
theorem elmNetworkOutput_def {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (β : Fin m → ℝ) :
    elmNetworkOutput H β = H *ᵥ β :=
  rfl

/-- Samplewise evaluation `(elmNetworkOutput H β) n = ∑ j, H n j * β j`. -/
@[simp]
theorem elmNetworkOutput_apply {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (β : Fin m → ℝ)
    (n : Fin N) :
    elmNetworkOutput H β n = ∑ j, H n j * β j :=
  rfl

/-- Expanded prediction `gₘ(xₙ) = ∑ j, elmHiddenNode W b (X n) j * β j` on sample `X n`. -/
theorem elmNetworkOutput_elmHiddenMatrix_apply {N D m : ℕ} (W : Matrix (Fin D) (Fin m) ℝ)
    (b : Fin m → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin D)) (β : Fin m → ℝ) (n : Fin N) :
    elmNetworkOutput (elmHiddenMatrix W b X) β n = ∑ j, elmHiddenNode W b (X n) j * β j :=
  rfl

end Architecture

/-! ### 2. Training loss, least-squares normal equations, and $\ell_1$-regularized ELM -/

section LeastSquaresAndL1

/-- Squared training error `‖WithLp.toLp 2 (y - H *ᵥ β)‖ ^ 2`. -/
@[expose] noncomputable def elmSquaredLoss {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ)
    (y : Fin N → ℝ) (β : Fin m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (y - H *ᵥ β)‖ ^ 2

/-- Definitional equation for `elmSquaredLoss`. -/
theorem elmSquaredLoss_def {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β : Fin m → ℝ) :
    elmSquaredLoss H y β = ‖WithLp.toLp 2 (y - H *ᵥ β)‖ ^ 2 :=
  rfl

/-- Nonnegativity of `elmSquaredLoss`. -/
theorem elmSquaredLoss_nonneg {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β : Fin m → ℝ) :
    0 ≤ elmSquaredLoss H y β :=
  sq_nonneg _

/-- Coordinate sum formula `elmSquaredLoss H y β = ∑ n, (y n - (H *ᵥ β) n) ^ 2`. -/
theorem elmSquaredLoss_eq_sum {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β : Fin m → ℝ) :
    elmSquaredLoss H y β = ∑ n, (y n - (H *ᵥ β) n) ^ 2 := by
  rw [elmSquaredLoss_def, norm_toLp2_sq]
  rfl

/-- Quadratic expansion of `elmSquaredLoss H y β` around any reference point `βStar`. -/
theorem elmSquaredLoss_sub_eq {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β βStar : Fin m → ℝ) :
    elmSquaredLoss H y β =
      elmSquaredLoss H y βStar -
        2 * inner ℝ (WithLp.toLp 2 ((Hᵀ *ᵥ y) - (Hᵀ * H) *ᵥ βStar))
          (WithLp.toLp 2 (β - βStar)) +
        ‖WithLp.toLp 2 (H *ᵥ (β - βStar))‖ ^ 2 := by
  have hvec : WithLp.toLp 2 (y - H *ᵥ β) =
      WithLp.toLp 2 (y - H *ᵥ βStar) - WithLp.toLp 2 (H *ᵥ (β - βStar)) := by
    ext n
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, dotProduct]
    have hsum : ∑ j, H n j * (β j - βStar j) = ∑ j, H n j * β j - ∑ j, H n j * βStar j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  rw [elmSquaredLoss_def, hvec, norm_sub_sq_real, ← elmSquaredLoss_def, inner_toLp2_mulVec]
  congr 2
  have htr : Hᵀ *ᵥ (y - H *ᵥ βStar) = (Hᵀ *ᵥ y) - (Hᵀ * H) *ᵥ βStar := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [htr]

/-- **Least-squares normal equation characterization**: `βStar : Fin m → ℝ` globally minimizes
`elmSquaredLoss H y` over `Set.univ` if and only if `(Hᵀ * H) *ᵥ βStar = Hᵀ *ᵥ y`. -/
theorem isMinOn_elmSquaredLoss_iff_normalEq {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ)
    (y : Fin N → ℝ) (βStar : Fin m → ℝ) :
    IsMinOn (elmSquaredLoss H y) Set.univ βStar ↔ (Hᵀ * H) *ᵥ βStar = Hᵀ *ᵥ y := by
  constructor
  · intro hmin
    let g : Fin m → ℝ := (Hᵀ *ᵥ y) - (Hᵀ * H) *ᵥ βStar
    let S : ℝ := ∑ j, g j ^ 2
    let C : ℝ := ‖WithLp.toLp 2 (H *ᵥ g)‖ ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg (g j)
    have hC_nonneg : 0 ≤ C := sq_nonneg _
    have hC1_pos : 0 < C + 1 := by linarith
    let t : ℝ := S / (C + 1)
    let β : Fin m → ℝ := βStar + t • g
    have hstep : elmSquaredLoss H y βStar ≤ elmSquaredLoss H y β := hmin (Set.mem_univ β)
    rw [elmSquaredLoss_sub_eq H y β βStar] at hstep
    have hdiff : β - βStar = t • g := add_sub_cancel_left βStar (t • g)
    have hinner :
        inner ℝ (WithLp.toLp 2 g) (WithLp.toLp 2 (β - βStar)) = t * S := by
      rw [hdiff, inner_toLp2_eq_sum]
      simp only [Pi.smul_apply, smul_eq_mul, S, sq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hnorm : ‖WithLp.toLp 2 (H *ᵥ (β - βStar))‖ ^ 2 = t ^ 2 * C := by
      rw [hdiff, Matrix.mulVec_smul]
      have hlp : WithLp.toLp 2 (t • (H *ᵥ g)) = t • WithLp.toLp 2 (H *ᵥ g) := rfl
      rw [hlp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hinner, hnorm] at hstep
    have hquad : S ^ 2 * (C + 2) ≤ 0 := by
      have hid :
          (-2 * (t * S) + t ^ 2 * C) * (C + 1) ^ 2 = -(S ^ 2 * (C + 2)) := by
        dsimp only [t]
        field_simp [hC1_pos.ne']
        ring
      have hmul : 0 ≤ (-2 * (t * S) + t ^ 2 * C) * (C + 1) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hS_sq : S ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hquad (by linarith)
    have hS0 : S = 0 := by nlinarith
    have hg0 : ∀ j, g j = 0 := by
      intro j
      have hj : g j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (g i)).mp hS0 j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    ext j
    exact (sub_eq_zero.mp (hg0 j)).symm
  · intro hnorm β _
    change elmSquaredLoss H y βStar ≤ elmSquaredLoss H y β
    rw [elmSquaredLoss_sub_eq H y β βStar, hnorm, sub_self]
    have h0 : WithLp.toLp 2 (0 : Fin m → ℝ) = (0 : EuclideanSpace ℝ (Fin m)) := rfl
    rw [h0, inner_zero_left]
    linarith [sq_nonneg ‖WithLp.toLp 2 (H *ᵥ (β - βStar))‖]

/-- **Invertible least-squares formula**: when `Hᵀ * H` is invertible (`IsUnit (Hᵀ * H)`),
`βStar` minimizes `elmSquaredLoss H y` on `Set.univ` if and only if
`βStar = (Hᵀ * H)⁻¹ *ᵥ (Hᵀ *ᵥ y)`. -/
theorem isMinOn_elmSquaredLoss_iff_eq_inv_mulVec {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ)
    (y : Fin N → ℝ) (hunit : IsUnit (Hᵀ * H)) (βStar : Fin m → ℝ) :
    IsMinOn (elmSquaredLoss H y) Set.univ βStar ↔ βStar = (Hᵀ * H)⁻¹ *ᵥ (Hᵀ *ᵥ y) := by
  rw [isMinOn_elmSquaredLoss_iff_normalEq]
  have hdet : IsUnit (Hᵀ * H).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  constructor
  · intro h
    calc βStar = ((Hᵀ * H)⁻¹ * (Hᵀ * H)) *ᵥ βStar := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (Hᵀ * H)⁻¹ *ᵥ ((Hᵀ * H) *ᵥ βStar) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Hᵀ * H)⁻¹ *ᵥ (Hᵀ *ᵥ y) := by rw [h]
  · intro h
    calc (Hᵀ * H) *ᵥ βStar = (Hᵀ * H) *ᵥ ((Hᵀ * H)⁻¹ *ᵥ (Hᵀ *ᵥ y)) := by rw [h]
      _ = ((Hᵀ * H) * (Hᵀ * H)⁻¹) *ᵥ (Hᵀ *ᵥ y) := Matrix.mulVec_mulVec _ _ _
      _ = Hᵀ *ᵥ y := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Unconstrained $\ell_1$-regularized ELM objective
`J_elm(β) = ‖WithLp.toLp 2 (y - H *ᵥ β.ofLp)‖ ^ 2 + Optimization.weightedL1 lam β`. -/
@[expose] noncomputable def elmL1Objective {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (lam : ℝ) (β : EuclideanSpace ℝ (Fin m)) : ℝ :=
  elmSquaredLoss H y β.ofLp + Optimization.weightedL1 lam β

/-- Definitional equation for `elmL1Objective`. -/
theorem elmL1Objective_def {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (lam : ℝ) (β : EuclideanSpace ℝ (Fin m)) :
    elmL1Objective H y lam β = elmSquaredLoss H y β.ofLp + Optimization.weightedL1 lam β :=
  rfl

/-- Coordinate sum formula for `elmL1Objective`. -/
theorem elmL1Objective_eq_sum {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (lam : ℝ) (β : EuclideanSpace ℝ (Fin m)) :
    elmL1Objective H y lam β = ∑ n, (y n - (H *ᵥ β.ofLp) n) ^ 2 + lam * ∑ j, |β j| := by
  rw [elmL1Objective_def, elmSquaredLoss_eq_sum, Optimization.weightedL1_def]

/-- Convexity of `β ↦ elmSquaredLoss H y β.ofLp` on `Set.univ : Set (EuclideanSpace ℝ (Fin m))`. -/
theorem convexOn_elmSquaredLoss_lp {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
      (fun β : EuclideanSpace ℝ (Fin m) ↦ elmSquaredLoss H y β.ofLp) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb_eq
  let u₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (y - H *ᵥ β₁.ofLp)
  let u₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (y - H *ᵥ β₂.ofLp)
  have hcomb :
      WithLp.toLp 2 (y - H *ᵥ (a • β₁ + (1 - a) • β₂).ofLp) = a • u₁ + (1 - a) • u₂ := by
    ext n
    simp only [u₁, u₂, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hsum :
        ∑ j, H n j * (a * β₁ j + (1 - a) * β₂ j) =
          a * ∑ j, H n j * β₁ j + (1 - a) * ∑ j, H n j * β₂ j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring
  simp only [elmSquaredLoss_def, smul_eq_mul]
  rw [hcomb, norm_affine_comb_sq]
  have hpen : 0 ≤ a * (1 - a) * ‖u₁ - u₂‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- For `0 ≤ lam`, the $\ell_1$-regularized ELM objective `elmL1Objective H y lam` is convex on
`Set.univ`. -/
theorem convexOn_elmL1Objective {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin m))) (elmL1Objective H y lam) := by
  have hfun : elmL1Objective H y lam =
      (fun β : EuclideanSpace ℝ (Fin m) ↦ elmSquaredLoss H y β.ofLp) +
        Optimization.weightedL1 lam :=
    funext (elmL1Objective_def H y lam)
  rw [hfun]
  exact (convexOn_elmSquaredLoss_lp H y).add (Optimization.convexOn_weightedL1 hlam)

end LeastSquaresAndL1

/-! ### 3. Constrained $\ell_1$-ball reformulation and variational inequality equivalence -/

section VariationalInequalityFormulation

/-- Unit $\ell_1$-ball feasible domain `K = {β : EuclideanSpace ℝ (Fin m) | ∑ j, |β j| ≤ 1}`
for the constrained ELM reformulation. -/
@[expose] def elmConstraintSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  Optimization.l1Ball 1

/-- Definitional equation for `elmConstraintSet`. -/
theorem elmConstraintSet_def (m : ℕ) :
    elmConstraintSet m = Optimization.l1Ball 1 :=
  rfl

/-- Membership criterion `β ∈ elmConstraintSet m ↔ ∑ j, |β j| ≤ 1`. -/
@[simp]
theorem mem_elmConstraintSet_iff {m : ℕ} {β : EuclideanSpace ℝ (Fin m)} :
    β ∈ elmConstraintSet m ↔ ∑ j, |β j| ≤ 1 :=
  Iff.rfl

/-- The origin belongs to `elmConstraintSet m`. -/
theorem zero_mem_elmConstraintSet (m : ℕ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ elmConstraintSet m := by
  simp

/-- `elmConstraintSet m` is nonempty for every `m : ℕ`. -/
theorem elmConstraintSet_nonempty (m : ℕ) : (elmConstraintSet m).Nonempty :=
  ⟨0, zero_mem_elmConstraintSet m⟩

/-- `elmConstraintSet m` is convex over `ℝ`. -/
theorem convex_elmConstraintSet (m : ℕ) : Convex ℝ (elmConstraintSet m) :=
  Optimization.convex_l1Ball 1

/-- `elmConstraintSet m` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_elmConstraintSet (m : ℕ) : IsClosed (elmConstraintSet m) :=
  Optimization.isClosed_l1Ball 1

/-- `elmConstraintSet m` is compact in `EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_elmConstraintSet (m : ℕ) : IsCompact (elmConstraintSet m) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_elmConstraintSet m, ?_⟩
  refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin m)))
    (r := Real.sqrt (m : ℝ)).subset fun β hβ ↦ ?_
  rw [mem_elmConstraintSet_iff] at hβ
  rw [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ j : Fin m, ‖β j‖ ^ 2 ≤ 1 := by
    intro j
    have hle1 : |β j| ≤ 1 :=
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (β i)) (Finset.mem_univ j)).trans hβ
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (β j)]
  calc ∑ j : Fin m, ‖β j‖ ^ 2 ≤ ∑ _ : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (m : ℝ) := by simp

/-- `elmConstraintSet m` is complete in `EuclideanSpace ℝ (Fin m)`. -/
theorem isComplete_elmConstraintSet (m : ℕ) : IsComplete (elmConstraintSet m) :=
  (isCompact_elmConstraintSet m).isComplete

/-- Smooth quadratic objective `‖WithLp.toLp 2 (y - H *ᵥ β.ofLp)‖ ^ 2` on
`EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def elmSmoothLoss {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖WithLp.toLp 2 (y - H *ᵥ β.ofLp)‖ ^ 2

/-- Definitional equation for `elmSmoothLoss`. -/
theorem elmSmoothLoss_def {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin m)) :
    elmSmoothLoss H y β = ‖WithLp.toLp 2 (y - H *ᵥ β.ofLp)‖ ^ 2 :=
  rfl

/-- Agreement of `elmSmoothLoss` with `elmSquaredLoss`. -/
theorem elmSmoothLoss_eq_elmSquaredLoss {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin m)) :
    elmSmoothLoss H y β = elmSquaredLoss H y β.ofLp :=
  rfl

/-- Nonnegativity of `elmSmoothLoss`. -/
theorem elmSmoothLoss_nonneg {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin m)) :
    0 ≤ elmSmoothLoss H y β :=
  sq_nonneg _

/-- Convexity of `elmSmoothLoss H y` on `Set.univ`. -/
theorem convexOn_elmSmoothLoss {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin m))) (elmSmoothLoss H y) :=
  convexOn_elmSquaredLoss_lp H y

/-- Variational inequality gradient operator
`∇ℰ(β) = Hᵀ (H β - y)` on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def elmGrad {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Hᵀ *ᵥ (H *ᵥ β.ofLp - y))

/-- Definitional equation for `elmGrad`. -/
theorem elmGrad_def {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin m)) :
    elmGrad H y β = WithLp.toLp 2 (Hᵀ *ᵥ (H *ᵥ β.ofLp - y)) :=
  rfl

/-- Coordinate evaluation of `elmGrad`. -/
@[simp]
theorem elmGrad_apply {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    elmGrad H y β j = (Hᵀ *ᵥ (H *ᵥ β.ofLp - y)) j :=
  rfl

/-- Linear difference identity
`elmGrad H y β₁ - elmGrad H y β₂ = Matrix.toEuclideanLin (Hᵀ * H) (β₁ - β₂)`. -/
theorem elmGrad_sub_eq {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin m)) :
    elmGrad H y β₁ - elmGrad H y β₂ = Matrix.toEuclideanLin (Hᵀ * H) (β₁ - β₂) := by
  ext j
  simp only [elmGrad_def, WithLp.ofLp_sub, Pi.sub_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  ring

/-- Quadratic inner-product identity for `elmGrad`:
`inner ℝ (elmGrad H y β₁ - elmGrad H y β₂) (β₁ - β₂)` equals
`‖WithLp.toLp 2 (H *ᵥ (β₁.ofLp - β₂.ofLp))‖ ^ 2`. -/
theorem inner_elmGrad_sub_eq {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (elmGrad H y β₁ - elmGrad H y β₂) (β₁ - β₂) =
      ‖WithLp.toLp 2 (H *ᵥ (β₁.ofLp - β₂.ofLp))‖ ^ 2 := by
  have hlp : β₁ - β₂ = WithLp.toLp 2 (β₁.ofLp - β₂.ofLp) := rfl
  rw [elmGrad_sub_eq, hlp]
  have hlin : Matrix.toEuclideanLin (Hᵀ * H) (WithLp.toLp 2 (β₁.ofLp - β₂.ofLp)) =
      WithLp.toLp 2 (Hᵀ *ᵥ (H *ᵥ (β₁.ofLp - β₂.ofLp))) := by
    ext j
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hlin, ← inner_toLp2_mulVec, real_inner_self_eq_norm_sq]

/-- Monotonicity of `elmGrad H y` on `Set.univ : Set (EuclideanSpace ℝ (Fin m))`. -/
theorem elmGrad_monotone {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ) :
    GameTheory.IsMonotoneOperatorOn (Set.univ : Set (EuclideanSpace ℝ (Fin m))) (elmGrad H y) := by
  intro β₁ _ β₂ _
  rw [inner_elmGrad_sub_eq]
  exact sq_nonneg _

/-- Global Lipschitz bound for `elmGrad H y` with constant
`‖(Matrix.toEuclideanLin (Hᵀ * H)).toContinuousLinearMap‖`. -/
theorem elmGrad_lipschitz {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin m)) :
    ‖elmGrad H y β₁ - elmGrad H y β₂‖ ≤
      ‖(Matrix.toEuclideanLin (Hᵀ * H)).toContinuousLinearMap‖ * ‖β₁ - β₂‖ := by
  rw [elmGrad_sub_eq]
  exact ((Matrix.toEuclideanLin (Hᵀ * H)).toContinuousLinearMap).le_opNorm (β₁ - β₂)

/-- `LipschitzWith` witness for `elmGrad H y`. -/
theorem elmGrad_lipschitzWith {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ) :
    LipschitzWith ‖(Matrix.toEuclideanLin (Hᵀ * H)).toContinuousLinearMap‖₊ (elmGrad H y) := by
  refine LipschitzWith.of_dist_le_mul fun β₁ β₂ ↦ ?_
  simpa only [dist_eq_norm, coe_nnNorm] using elmGrad_lipschitz H y β₁ β₂

/-- Global continuity of `elmGrad H y`. -/
theorem continuous_elmGrad {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ) :
    Continuous (elmGrad H y) :=
  (elmGrad_lipschitzWith H y).continuous

/-- Exact quadratic Taylor identity for `elmSmoothLoss H y` with gradient `2 • elmGrad H y`:
`elmSmoothLoss H y β₁ - elmSmoothLoss H y β₂ = 2 * inner ℝ (elmGrad H y β₂) (β₁ - β₂) +
‖WithLp.toLp 2 (H *ᵥ (β₁.ofLp - β₂.ofLp))‖ ^ 2`. -/
theorem elmSmoothLoss_sub_eq_two_inner_add {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ)
    (y : Fin N → ℝ) (β₁ β₂ : EuclideanSpace ℝ (Fin m)) :
    elmSmoothLoss H y β₁ - elmSmoothLoss H y β₂ =
      2 * inner ℝ (elmGrad H y β₂) (β₁ - β₂) +
        ‖WithLp.toLp 2 (H *ᵥ (β₁.ofLp - β₂.ofLp))‖ ^ 2 := by
  have hexp := elmSquaredLoss_sub_eq H y β₁.ofLp β₂.ofLp
  have hneg :
      inner ℝ (WithLp.toLp 2 ((Hᵀ *ᵥ y) - (Hᵀ * H) *ᵥ β₂.ofLp))
        (WithLp.toLp 2 (β₁.ofLp - β₂.ofLp)) =
        -inner ℝ (elmGrad H y β₂) (β₁ - β₂) := by
    have hlp : β₁ - β₂ = WithLp.toLp 2 (β₁.ofLp - β₂.ofLp) := rfl
    have hgrad : WithLp.toLp 2 ((Hᵀ *ᵥ y) - (Hᵀ * H) *ᵥ β₂.ofLp) = -elmGrad H y β₂ := by
      ext j
      simp [elmGrad_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [hlp, hgrad, inner_neg_left]
  simp only [elmSmoothLoss_eq_elmSquaredLoss]
  linarith

/-- Convexity first-order lower bound
`2 * inner ℝ (elmGrad H y β₂) (β₁ - β₂) ≤ elmSmoothLoss H y β₁ - elmSmoothLoss H y β₂`. -/
theorem elmSmoothLoss_sub_ge_two_inner {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin m)) :
    2 * inner ℝ (elmGrad H y β₂) (β₁ - β₂) ≤ elmSmoothLoss H y β₁ - elmSmoothLoss H y β₂ := by
  linarith [elmSmoothLoss_sub_eq_two_inner_add H y β₁ β₂,
    sq_nonneg ‖WithLp.toLp 2 (H *ᵥ (β₁.ofLp - β₂.ofLp))‖]

/-- **Constrained minimization and Stampacchia variational inequality equivalence**: for any
feasible `βStar ∈ elmConstraintSet m`, `βStar` minimizes `elmSmoothLoss H y` over
`elmConstraintSet m` if and only if `βStar` solves the variational inequality
`GameTheory.IsVariationalInequalitySol (elmConstraintSet m) (elmGrad H y) βStar`. -/
theorem isMinOn_elmSmoothLoss_iff_isVariationalInequalitySol {N m : ℕ}
    (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ)
    {βStar : EuclideanSpace ℝ (Fin m)} (hβStar : βStar ∈ elmConstraintSet m) :
    IsMinOn (elmSmoothLoss H y) (elmConstraintSet m) βStar ↔
      GameTheory.IsVariationalInequalitySol (elmConstraintSet m) (elmGrad H y) βStar := by
  refine ⟨fun hmin ↦ ⟨hβStar, fun β hβ ↦ ?_⟩, fun hvi β hβ ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    set I : ℝ := -inner ℝ (elmGrad H y βStar) (β - βStar)
    have hI_pos : 0 < I := neg_pos.mpr hlt
    set C : ℝ := ‖WithLp.toLp 2 (H *ᵥ (β.ofLp - βStar.ofLp))‖ ^ 2
    have hC_nonneg : 0 ≤ C := sq_nonneg _
    have hC1_pos : 0 < C + 1 := by linarith
    set t : ℝ := min 1 (I / (C + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hI_pos hC1_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ I / (C + 1) := min_le_right _ _
    let βt : EuclideanSpace ℝ (Fin m) := (1 - t) • βStar + t • β
    have hβt_mem : βt ∈ elmConstraintSet m :=
      convex_elmConstraintSet m hβStar hβ (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
    have hβt_sub : βt - βStar = t • (β - βStar) := by
      dsimp only [βt]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hβt_ofLp : βt.ofLp - βStar.ofLp = t • (β.ofLp - βStar.ofLp) := by
      ext j
      exact congrFun (congrArg WithLp.ofLp hβt_sub) j
    have hstep : 0 ≤ elmSmoothLoss H y βt - elmSmoothLoss H y βStar :=
      sub_nonneg.mpr (hmin hβt_mem)
    rw [elmSmoothLoss_sub_eq_two_inner_add H y βt βStar, hβt_sub, hβt_ofLp,
      real_inner_smul_right, Matrix.mulVec_smul] at hstep
    have hlp : WithLp.toLp 2 (t • (H *ᵥ (β.ofLp - βStar.ofLp))) =
        t • WithLp.toLp 2 (H *ᵥ (β.ofLp - βStar.ofLp)) := rfl
    rw [hlp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hstep
    have hinner_eq : inner ℝ (elmGrad H y βStar) (β - βStar) = -I := by
      dsimp only [I]
      ring
    rw [hinner_eq] at hstep
    have htC_le : t * C ≤ I * C / (C + 1) := by
      calc t * C ≤ (I / (C + 1)) * C := mul_le_mul_of_nonneg_right ht_le_div hC_nonneg
        _ = I * C / (C + 1) := div_mul_eq_mul_div I (C + 1) C
    have hIC_lt : I * C / (C + 1) < I := by
      rw [div_lt_iff₀ hC1_pos]
      nlinarith
    have hneg_prod : t * (-2 * I + t * C) < 0 :=
      mul_neg_of_pos_of_neg ht_pos (by linarith)
    linarith
  · change elmSmoothLoss H y βStar ≤ elmSmoothLoss H y β
    have hinner_nonneg : 0 ≤ inner ℝ (elmGrad H y βStar) (β - βStar) := hvi.2 β hβ
    have hge := elmSmoothLoss_sub_ge_two_inner H y β βStar
    linarith

/-- **Existence of variational inequality solution for constrained ELM**: by the
Hartman–Stampacchia theorem on the nonempty compact convex unit $\ell_1$-ball
`elmConstraintSet m`, there exists `βStar` solving `VI(elmConstraintSet m, elmGrad H y)`. -/
theorem exists_elm_viSol {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ) :
    ∃ βStar, GameTheory.IsVariationalInequalitySol (elmConstraintSet m) (elmGrad H y) βStar :=
  GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    (elmConstraintSet_nonempty m)
    (isCompact_elmConstraintSet m)
    (convex_elmConstraintSet m)
    (continuous_elmGrad H y).continuousOn

/-- Existence of a global minimizer of `elmSmoothLoss H y` on `elmConstraintSet m`. -/
theorem exists_isMinOn_elmSmoothLoss {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → ℝ) :
    ∃ βStar ∈ elmConstraintSet m, IsMinOn (elmSmoothLoss H y) (elmConstraintSet m) βStar := by
  obtain ⟨βStar, hvi⟩ := exists_elm_viSol H y
  exact ⟨βStar, hvi.1, (isMinOn_elmSmoothLoss_iff_isVariationalInequalitySol H y hvi.1).mpr hvi⟩

end VariationalInequalityFormulation

end Papers.arxiv_2401_15425
