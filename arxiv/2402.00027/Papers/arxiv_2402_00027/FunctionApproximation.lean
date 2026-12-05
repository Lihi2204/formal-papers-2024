module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Wacker, "Perspectives on locally
   weighted ensemble Kalman methods", arXiv:2402.00027, https://arxiv.org/abs/2402.00027.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00027.EnsembleDerivatives

/-!
# Ensemble-Based Function Approximation and Weighted Least-Squares Optimality

First- and second-order ensemble-based function approximations $A_x$, $\widetilde{A}_x$,
$A_x^{(2)}$, and $\widetilde{A}_x^{(2)}$, pointwise interpolation $\widetilde{A}_x(\mu^\kappa(x)) =
A(\mu^\kappa(x))$, Pythagorean weighted least-squares decomposition proving global and unique
optimality of $A_x$ among affine regression maps, and the exact bias-variance identity
$V(\widetilde{A}_x) = V(A_x) + \frac{1}{2} \|A(\mu^\kappa(x)) - \mu_A^\kappa(x)\|^2$.

## Main declarations

* `Papers.arxiv_2402_00027.ensembleLinApprox`,
  `Papers.arxiv_2402_00027.ensembleCenteredLinApprox`,
  `Papers.arxiv_2402_00027.ensembleQuadApprox`,
  `Papers.arxiv_2402_00027.ensembleCenteredQuadApprox`: first- and second-order ensemble-based
  local function approximations.
* `Papers.arxiv_2402_00027.ensembleLeastSquaresLoss`,
  `Papers.arxiv_2402_00027.affineRegressionMap`: weighted least-squares loss functional $V(L)$
  and affine regression family $\mathcal{A}$.
* `Papers.arxiv_2402_00027.ensembleCenteredLinApprox_at_weightedMean`: pointwise agreement
  $\widetilde{A}_x(\mu^\kappa(x)) = A(\mu^\kappa(x))$.
* `Papers.arxiv_2402_00027.ensembleLeastSquaresLoss_affineRegressionMap_eq`,
  `Papers.arxiv_2402_00027.ensembleLinApprox_minimizes_leastSquares`,
  `Papers.arxiv_2402_00027.ensembleLinApprox_unique_minimizer`: orthogonal decomposition and
  unique global optimality of $A_x$ for $V(L)$.
* `Papers.arxiv_2402_00027.ensembleLeastSquaresLoss_centeredLinApprox`: exact bias-variance
  trade-off identity $V(\widetilde{A}_x) = V(A_x) + \frac{1}{2}\|A(\mu^\kappa(x)) -
  \mu_A^\kappa(x)\|^2$.

## Source correspondence

Corresponds to `article_v4.tex` (`arXiv:2402.00027v3`):
* Section 3.3 (`sec:func_approx`, lines 447–494, 527–529, Lemma `Properties of the ensemble
  approximation`, Remark 2): `ensembleLinApprox`, `ensembleCenteredLinApprox`, `ensembleQuadApprox`,
  `ensembleCenteredQuadApprox`, `ensembleCenteredLinApprox_sub_ensembleLinApprox`,
  `ensembleLeastSquaresLoss`, `affineRegressionMap`,
  `ensembleCenteredLinApprox_at_weightedMean`,
  `ensembleLeastSquaresLoss_affineRegressionMap_eq`, `ensembleLinApprox_minimizes_leastSquares`,
  `ensembleLinApprox_unique_minimizer`, `ensembleLeastSquaresLoss_centeredLinApprox`,
  `exists_bias_variance_factor_half_counterexample`.

## Formalization notes

* In Section 3.3 (`Properties of the ensemble approximation`, item 3, `article_v4.tex`, line 472),
  the source states `V(\widetilde{A}_x) = V(A_x) + \|A(\mu^\kappa(x)) - \mu_A^\kappa(x)\|^2`,
  omitting the factor `1/2` inherited from `V(L) = \frac{1}{2}\sum_i \kappa^i(x)\|A(u^{(i)}) -
  L(u^{(i)})\|^2`. Formalized with the exact factor `1/2` in
  `ensembleLeastSquaresLoss_centeredLinApprox` and witnessed under the normalized Gaussian kernel
  weights of line 460 by `exists_bias_variance_factor_half_counterexample`.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2402_00027

section FunctionApprox

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]

/-- First-order least-squares ensemble approximation
`A_x(ξ) = μ_A^κ(x) + D_κ A(x)(ξ - μ^κ(x))`. -/
def ensembleLinApprox (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x ξ : E) : F :=
  weightedFeatureMean κ A u x + weightedApproxDeriv κ u A x (ξ - weightedMean κ u x)

/-- Definitional equation for `ensembleLinApprox`. -/
theorem ensembleLinApprox_def (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) :
    ensembleLinApprox κ u A x =
      fun ξ ↦ weightedFeatureMean κ A u x + weightedApproxDeriv κ u A x (ξ - weightedMean κ u x) :=
  rfl

@[simp, grind =]
theorem ensembleLinApprox_apply (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x ξ : E) :
    ensembleLinApprox κ u A x ξ =
      weightedFeatureMean κ A u x + weightedApproxDeriv κ u A x (ξ - weightedMean κ u x) :=
  rfl

/-- Centered first-order ensemble approximation
`Ã_x(ξ) = A(μ^κ(x)) + D_κ A(x)(ξ - μ^κ(x))`. -/
def ensembleCenteredLinApprox (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x ξ : E) : F :=
  A (weightedMean κ u x) + weightedApproxDeriv κ u A x (ξ - weightedMean κ u x)

/-- Definitional equation for `ensembleCenteredLinApprox`. -/
theorem ensembleCenteredLinApprox_def (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) :
    ensembleCenteredLinApprox κ u A x =
      fun ξ ↦ A (weightedMean κ u x) + weightedApproxDeriv κ u A x (ξ - weightedMean κ u x) :=
  rfl

@[simp, grind =]
theorem ensembleCenteredLinApprox_apply (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x ξ : E) :
    ensembleCenteredLinApprox κ u A x ξ =
      A (weightedMean κ u x) + weightedApproxDeriv κ u A x (ξ - weightedMean κ u x) :=
  rfl

/-- Second-order ensemble approximation
`A_x^{(2)}(ξ) = μ_A^κ(x) + D_κ A(x)(ξ - μ^κ(x)) + (1 / 2) D^2_κ A(x)[ξ - μ^κ(x), ξ - μ^κ(x)]`. -/
def ensembleQuadApprox (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x ξ : E) : F :=
  weightedFeatureMean κ A u x + weightedApproxDeriv κ u A x (ξ - weightedMean κ u x) +
    (1 / 2 : ℝ) • weightedSecondApproxDeriv κ u A x
      (ξ - weightedMean κ u x) (ξ - weightedMean κ u x)

@[simp, grind =]
theorem ensembleQuadApprox_apply (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x ξ : E) :
    ensembleQuadApprox κ u A x ξ =
      weightedFeatureMean κ A u x + weightedApproxDeriv κ u A x (ξ - weightedMean κ u x) +
        (1 / 2 : ℝ) • weightedSecondApproxDeriv κ u A x
          (ξ - weightedMean κ u x) (ξ - weightedMean κ u x) :=
  rfl

/-- Centered second-order ensemble approximation
`Ã_x^{(2)}(ξ) = A(μ^κ(x)) + D_κ A(x)(ξ - μ^κ(x)) +
(1 / 2) D^2_κ A(x)[ξ - μ^κ(x), ξ - μ^κ(x)]`. -/
def ensembleCenteredQuadApprox (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x ξ : E) : F :=
  A (weightedMean κ u x) + weightedApproxDeriv κ u A x (ξ - weightedMean κ u x) +
    (1 / 2 : ℝ) • weightedSecondApproxDeriv κ u A x
      (ξ - weightedMean κ u x) (ξ - weightedMean κ u x)

@[simp, grind =]
theorem ensembleCenteredQuadApprox_apply (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x ξ : E) :
    ensembleCenteredQuadApprox κ u A x ξ =
      A (weightedMean κ u x) + weightedApproxDeriv κ u A x (ξ - weightedMean κ u x) +
        (1 / 2 : ℝ) • weightedSecondApproxDeriv κ u A x
          (ξ - weightedMean κ u x) (ξ - weightedMean κ u x) :=
  rfl

/-- `Ã_x(ξ)` and `A_x(ξ)` differ by the constant shift `A(μ^κ(x)) - μ_A^κ(x)`. -/
theorem ensembleCenteredLinApprox_sub_ensembleLinApprox (κ : ι → E → ℝ) (u : ι → E)
    (A : E → F) (x ξ : E) :
    ensembleCenteredLinApprox κ u A x ξ - ensembleLinApprox κ u A x ξ =
      A (weightedMean κ u x) - weightedFeatureMean κ A u x := by
  simp only [ensembleCenteredLinApprox_apply, ensembleLinApprox_apply]
  abel

/-- Pointwise evaluation property `Ã_x(μ^κ(x)) = A(μ^κ(x))`. -/
theorem ensembleCenteredLinApprox_at_weightedMean (κ : ι → E → ℝ) (u : ι → E) (A : E → F)
    (x : E) :
    ensembleCenteredLinApprox κ u A x (weightedMean κ u x) = A (weightedMean κ u x) := by
  simp [ensembleCenteredLinApprox_apply]

/-- Weighted least-squares functional
`V(L) = (1 / 2) ∑_i κ^{(i)}(x) ‖A(u^{(i)}) - L(u^{(i)})‖^2`. -/
def ensembleLeastSquaresLoss (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) (L : E → F) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, κ i x * ‖A (u i) - L (u i)‖ ^ 2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- Definitional equation for `ensembleLeastSquaresLoss`. -/
theorem ensembleLeastSquaresLoss_def (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E)
    (L : E → F) :
    ensembleLeastSquaresLoss κ u A x L = (1 / 2 : ℝ) * ∑ i, κ i x * ‖A (u i) - L (u i)‖ ^ 2 :=
  rfl

/-- Affine-linear regression candidate `ξ ↦ M(ξ - μ^κ(x)) + b`. -/
def affineRegressionMap (κ : ι → E → ℝ) (u : ι → E) (x : E) (M : E →L[ℝ] F) (b : F)
    (ξ : E) : F :=
  M (ξ - weightedMean κ u x) + b

@[simp, grind =]
theorem affineRegressionMap_apply (κ : ι → E → ℝ) (u : ι → E) (x : E) (M : E →L[ℝ] F) (b : F)
    (ξ : E) :
    affineRegressionMap κ u x M b ξ = M (ξ - weightedMean κ u x) + b := rfl

/-- `A_x` belongs to the affine regression family with `M = D_κ A(x)` and `b = μ_A^κ(x)`. -/
theorem affineRegressionMap_eq_ensembleLinApprox (κ : ι → E → ℝ) (u : ι → E) (A : E → F)
    (x : E) :
    affineRegressionMap κ u x (weightedApproxDeriv κ u A x) (weightedFeatureMean κ A u x) =
      ensembleLinApprox κ u A x := by
  ext ξ
  simp [affineRegressionMap_apply, ensembleLinApprox_apply, add_comm]

/-- `Ã_x` belongs to the affine regression family with `M = D_κ A(x)` and `b = A(μ^κ(x))`. -/
theorem affineRegressionMap_eq_ensembleCenteredLinApprox (κ : ι → E → ℝ) (u : ι → E) (A : E → F)
    (x : E) :
    affineRegressionMap κ u x (weightedApproxDeriv κ u A x) (A (weightedMean κ u x)) =
      ensembleCenteredLinApprox κ u A x := by
  ext ξ
  simp [affineRegressionMap_apply, ensembleCenteredLinApprox_apply, add_comm]

private lemma sum_weighted_residual_eq_zero {κ : ι → E → ℝ} {x : E}
    (hsum : ∑ i, κ i x = 1) (u : ι → E) (A : E → F) :
    ∑ i, κ i x • (A (u i) - ensembleLinApprox κ u A x (u i)) = 0 := by
  have hterm : ∀ i,
      κ i x • (A (u i) - ensembleLinApprox κ u A x (u i)) =
        (κ i x • A (u i) - κ i x • weightedFeatureMean κ A u x) -
          weightedApproxDeriv κ u A x (κ i x • (u i - weightedMean κ u x)) := by
    intro i
    rw [ensembleLinApprox_apply, smul_sub, smul_add, map_smul]
    abel
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul,
    weightedFeatureMean_apply, sub_self, zero_sub, ← map_sum,
    sum_weighted_sub_weightedMean_eq_zero hsum u, map_zero, neg_zero]

section CompleteBase

variable [CompleteSpace E]

private lemma sum_weighted_inner_residual_eq_zero {κ : ι → E → ℝ} {x : E} {u : ι → E}
    (hnonneg : ∀ i, 0 ≤ κ i x)
    (hframe : FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i x))
    (A : E → F) (v : E) :
    ∑ i, κ i x • ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) v⟫_ℝ •
      (A (u i) - ensembleLinApprox κ u A x (u i)) = 0 := by
  have hterm : ∀ i,
      κ i x • ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) v⟫_ℝ •
        (A (u i) - ensembleLinApprox κ u A x (u i)) =
      κ i x • ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) v⟫_ℝ •
        (A (u i) - weightedFeatureMean κ A u x) -
      weightedApproxDeriv κ u A x
        (κ i x • ⟪u i - weightedMean κ u x, Ring.inverse (weightedCovOp κ u x) v⟫_ℝ •
          (u i - weightedMean κ u x)) := by
    intro i
    rw [ensembleLinApprox_apply, smul_sub, smul_sub, smul_add, smul_add, smul_sub,
      map_smul, map_smul]
    module
  simp_rw [hterm, Finset.sum_sub_distrib, ← weightedApproxDeriv_apply, ← map_sum,
    weightedFrame_reconstruct hnonneg hframe v, sub_self]

/-- Exact Pythagorean orthogonal decomposition of the weighted least-squares loss around `A_x`:
for every affine map `L(ξ) = M(ξ - μ^κ(x)) + b`,
`V(L) = V(A_x) + (1 / 2) ∑_i κ^{(i)}(x) ‖(M - D_κ A(x))(u^{(i)} - μ^κ(x)) +
(b - μ_A^κ(x))‖^2`. -/
theorem ensembleLeastSquaresLoss_affineRegressionMap_eq {κ : ι → E → ℝ} {x : E} {u : ι → E}
    (hsum : ∑ i, κ i x = 1) (hnonneg : ∀ i, 0 ≤ κ i x)
    (hframe : FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i x))
    (A : E → F) (M : E →L[ℝ] F) (b : F) :
    ensembleLeastSquaresLoss κ u A x (affineRegressionMap κ u x M b) =
      ensembleLeastSquaresLoss κ u A x (ensembleLinApprox κ u A x) +
        (1 / 2 : ℝ) * ∑ i, κ i x *
          ‖(M - weightedApproxDeriv κ u A x) (u i - weightedMean κ u x) +
            (b - weightedFeatureMean κ A u x)‖ ^ 2 := by
  set μ := weightedMean κ u x
  set μA := weightedFeatureMean κ A u x
  set D := weightedApproxDeriv κ u A x
  set Cinv := Ring.inverse (weightedCovOp κ u x)
  set φ : ι → E := fun i ↦ u i - μ
  set r : ι → F := fun i ↦ A (u i) - ensembleLinApprox κ u A x (u i)
  set δ : ι → F := fun i ↦ (D - M) (φ i) + (μA - b)
  have hnorm_sq : ∀ i,
      ‖A (u i) - affineRegressionMap κ u x M b (u i)‖ ^ 2 =
        ‖r i‖ ^ 2 + 2 * ⟪r i, δ i⟫_ℝ + ‖δ i‖ ^ 2 := by
    intro i
    have hsplit : A (u i) - affineRegressionMap κ u x M b (u i) = r i + δ i := by
      simp only [r, δ, ensembleLinApprox_apply, affineRegressionMap_apply, sub_apply, φ, μ, μA, D]
      abel
    rw [hsplit, norm_add_sq_real]
  have hcross_zero : ∑ i, κ i x * ⟪r i, δ i⟫_ℝ = 0 := by
    have hsplit_inner : ∀ i,
        κ i x * ⟪r i, δ i⟫_ℝ =
          ⟪κ i x • r i, μA - b⟫_ℝ + κ i x * ⟪r i, (D - M) (φ i)⟫_ℝ := by
      intro i
      dsimp [δ]
      rw [inner_add_right, inner_smul_left, RCLike.conj_to_real]
      ring
    simp_rw [hsplit_inner, Finset.sum_add_distrib, ← sum_inner]
    have hconst_part : ⟪∑ i, κ i x • r i, μA - b⟫_ℝ = 0 := by
      rw [sum_weighted_residual_eq_zero hsum u A, inner_zero_left]
    rw [hconst_part, zero_add]
    have hlin_expand : ∀ i,
        κ i x * ⟪r i, (D - M) (φ i)⟫_ℝ =
          ∑ j, κ j x *
            ⟪(κ i x • ⟪φ i, Cinv (φ j)⟫_ℝ • r i), (D - M) (φ j)⟫_ℝ := by
      intro i
      have hφ_rec : φ i = ∑ j, κ j x • ⟪φ j, Cinv (φ i)⟫_ℝ • φ j :=
        (weightedFrame_reconstruct hnonneg hframe (φ i)).symm
      have hsp := FiniteFrame.isFrame_iff_isStrictlyPositive_frameOp.mp hframe
      have hS : FiniteFrame.frameOp ℝ (fun k ↦ weightedFrameVec κ u k x) =
          weightedCovOp κ u x := by
        rw [← weightedFrameOpField_def]
        exact weightedFrameOpField_eq_weightedCovOp hnonneg u
      have hinv : Cinv =
          (FiniteFrame.frameOp ℝ (fun k ↦ weightedFrameVec κ u k x)).invSqrt ∘L
            (FiniteFrame.frameOp ℝ (fun k ↦ weightedFrameVec κ u k x)).invSqrt := by
        dsimp only [Cinv]
        rw [← hS]
        exact (ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hsp).symm
      have hadj : ∀ a c : E, ⟪a, Cinv c⟫_ℝ = ⟪c, Cinv a⟫_ℝ := by
        intro a c
        rw [hinv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_invSqrt,
          ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_invSqrt,
          real_inner_comm]
      calc κ i x * ⟪r i, (D - M) (φ i)⟫_ℝ
          = κ i x * ⟪r i, (D - M) (∑ j, κ j x • ⟪φ j, Cinv (φ i)⟫_ℝ • φ j)⟫_ℝ := by
              nth_rw 1 [hφ_rec]
        _ = ∑ j, κ j x * ⟪(κ i x • ⟪φ i, Cinv (φ j)⟫_ℝ • r i), (D - M) (φ j)⟫_ℝ := by
              simp only [map_sum, map_smul, inner_sum, inner_smul_right, inner_smul_left,
                RCLike.conj_to_real, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hadj (φ j) (φ i)]
              ring
    simp_rw [hlin_expand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [← Finset.mul_sum, ← sum_inner]
    rw [sum_weighted_inner_residual_eq_zero hnonneg hframe A (φ j), inner_zero_left, mul_zero]
  simp only [ensembleLeastSquaresLoss_def, hnorm_sq, mul_add, Finset.sum_add_distrib]
  have hcross_term :
      (1 / 2 : ℝ) * ∑ i, κ i x * (2 * ⟪r i, δ i⟫_ℝ) = 0 := by
    have hrew : ∀ i, κ i x * (2 * ⟪r i, δ i⟫_ℝ) = 2 * (κ i x * ⟪r i, δ i⟫_ℝ) := fun i ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum, hcross_zero, mul_zero]
  rw [hcross_term, add_zero]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : ‖(M - D) (φ i) + (b - μA)‖ = ‖δ i‖ := by
    rw [← norm_neg]
    congr 1
    simp only [δ, sub_apply]
    abel
  rw [hneg]

/-- Global optimality of `A_x`: for every affine regression map `L(ξ) = M(ξ - μ^κ(x)) + b`,
`V(A_x) ≤ V(L)`. -/
theorem ensembleLinApprox_minimizes_leastSquares {κ : ι → E → ℝ} {x : E} {u : ι → E}
    (hsum : ∑ i, κ i x = 1) (hnonneg : ∀ i, 0 ≤ κ i x)
    (hframe : FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i x))
    (A : E → F) (M : E →L[ℝ] F) (b : F) :
    ensembleLeastSquaresLoss κ u A x (ensembleLinApprox κ u A x) ≤
      ensembleLeastSquaresLoss κ u A x (affineRegressionMap κ u x M b) := by
  rw [ensembleLeastSquaresLoss_affineRegressionMap_eq hsum hnonneg hframe A M b]
  have hnonneg_sum : 0 ≤ (1 / 2 : ℝ) * ∑ i, κ i x *
      ‖(M - weightedApproxDeriv κ u A x) (u i - weightedMean κ u x) +
        (b - weightedFeatureMean κ A u x)‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnonneg i) (sq_nonneg _))
  linarith

/-- Uniqueness of the affine least-squares minimizer: when the weighted ensemble forms a frame
at `x`, an affine regression map `L(ξ) = M(ξ - μ^κ(x)) + b` achieves `V(L) = V(A_x)` if and only
if `M = D_κ A(x)` and `b = μ_A^κ(x)`. -/
theorem ensembleLinApprox_unique_minimizer {κ : ι → E → ℝ} {x : E} {u : ι → E}
    (hsum : ∑ i, κ i x = 1) (hnonneg : ∀ i, 0 ≤ κ i x)
    (hframe : FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i x))
    (A : E → F) (M : E →L[ℝ] F) (b : F) :
    ensembleLeastSquaresLoss κ u A x (affineRegressionMap κ u x M b) =
        ensembleLeastSquaresLoss κ u A x (ensembleLinApprox κ u A x) ↔
      M = weightedApproxDeriv κ u A x ∧ b = weightedFeatureMean κ A u x := by
  constructor
  · intro heq
    rw [ensembleLeastSquaresLoss_affineRegressionMap_eq hsum hnonneg hframe A M b] at heq
    have hsum_zero : ∑ i, κ i x *
        ‖(M - weightedApproxDeriv κ u A x) (u i - weightedMean κ u x) +
          (b - weightedFeatureMean κ A u x)‖ ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hnonneg i) (sq_nonneg _)] at hsum_zero
    have hvec_zero : ∀ i, κ i x •
        ((M - weightedApproxDeriv κ u A x) (u i - weightedMean κ u x) +
          (b - weightedFeatureMean κ A u x)) = 0 := by
      intro i
      rcases mul_eq_zero.mp (hsum_zero i (Finset.mem_univ i)) with hκ | hn
      · rw [hκ, zero_smul]
      · rw [sq_eq_zero_iff, norm_eq_zero] at hn
        rw [hn, smul_zero]
    have hb : b = weightedFeatureMean κ A u x := by
      have htot : ∑ i, κ i x •
          ((M - weightedApproxDeriv κ u A x) (u i - weightedMean κ u x) +
            (b - weightedFeatureMean κ A u x)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hvec_zero i
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, one_smul] at htot
      simp_rw [← map_smul] at htot
      rw [← map_sum, sum_weighted_sub_weightedMean_eq_zero hsum u, map_zero, zero_add,
        sub_eq_zero] at htot
      exact htot
    refine ⟨?_, hb⟩
    ext v
    have hM_zero : (M - weightedApproxDeriv κ u A x) v = 0 := by
      rw [← weightedFrame_reconstruct hnonneg hframe v, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, map_smul, smul_comm]
      have hi := hvec_zero i
      rw [hb, sub_self, add_zero] at hi
      rw [hi, smul_zero]
    exact sub_eq_zero.mp hM_zero
  · rintro ⟨rfl, rfl⟩
    rw [affineRegressionMap_eq_ensembleLinApprox]

/-- Exact bias-variance trade-off relating the centered estimator `Ã_x` and the least-squares
estimator `A_x`: `V(Ã_x) = V(A_x) + (1 / 2) ‖A(μ^κ(x)) - μ_A^κ(x)‖^2`. -/
theorem ensembleLeastSquaresLoss_centeredLinApprox {κ : ι → E → ℝ} {x : E} {u : ι → E}
    (hsum : ∑ i, κ i x = 1) (hnonneg : ∀ i, 0 ≤ κ i x)
    (hframe : FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i x))
    (A : E → F) :
    ensembleLeastSquaresLoss κ u A x (ensembleCenteredLinApprox κ u A x) =
      ensembleLeastSquaresLoss κ u A x (ensembleLinApprox κ u A x) +
        (1 / 2 : ℝ) * ‖A (weightedMean κ u x) - weightedFeatureMean κ A u x‖ ^ 2 := by
  rw [← affineRegressionMap_eq_ensembleCenteredLinApprox,
    ensembleLeastSquaresLoss_affineRegressionMap_eq hsum hnonneg hframe A
      (weightedApproxDeriv κ u A x) (A (weightedMean κ u x))]
  simp only [sub_self, zero_apply, zero_add, ← Finset.sum_mul, hsum, one_mul]

end CompleteBase

/-- Explicit 1D counterexample verifying the `1 / 2` prefactor in the bias-variance identity under
the normalized Gaussian kernel weights `κ = ensembleWeights (normalizedGaussianKernel 1 1) u`: for
`u = ![-1, 1]` and `A(t) = t ^ 2`, `(κ, u)` satisfies normalization, strict positivity, and the
finite-frame condition at `x = 0`, yet `V(Ã_0) = 1 / 2` while
`V(A_0) + ‖A(μ^κ(0)) - μ_A^κ(0)‖ ^ 2 = 1`. -/
theorem exists_bias_variance_factor_half_counterexample :
    let u : Fin 2 → ℝ := ![-1, 1]
    let κ : Fin 2 → ℝ → ℝ := ensembleWeights (normalizedGaussianKernel (E := ℝ) 1 1) u
    let A : ℝ → ℝ := fun t ↦ t ^ 2
    (∑ i, κ i 0 = 1) ∧
    (∀ i, 0 < κ i 0) ∧
    FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i 0) ∧
    ensembleLeastSquaresLoss κ u A 0 (ensembleCenteredLinApprox κ u A 0) = 1 / 2 ∧
    ensembleLeastSquaresLoss κ u A 0 (ensembleLinApprox κ u A 0) +
      ‖A (weightedMean κ u 0) - weightedFeatureMean κ A u 0‖ ^ 2 = 1 ∧
    ensembleLeastSquaresLoss κ u A 0 (ensembleCenteredLinApprox κ u A 0) ≠
      ensembleLeastSquaresLoss κ u A 0 (ensembleLinApprox κ u A 0) +
        ‖A (weightedMean κ u 0) - weightedFeatureMean κ A u 0‖ ^ 2 := by
  intro u κ A
  have hk_eq : ∀ i : Fin 2,
      normalizedGaussianKernel (E := ℝ) 1 1 0 (u i) =
        normalizedGaussianKernel (E := ℝ) 1 1 0 1 := by
    intro i
    fin_cases i <;> simp [u, normalizedGaussianKernel_apply]
  have hk_pos : 0 < normalizedGaussianKernel (E := ℝ) 1 1 0 1 := by
    rw [normalizedGaussianKernel_apply]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hκ_val : ∀ i : Fin 2, κ i 0 = 1 / 2 := by
    intro i
    simp only [κ, ensembleWeights_apply, Fin.sum_univ_two, hk_eq 0, hk_eq 1, hk_eq i]
    have hne : normalizedGaussianKernel (E := ℝ) 1 1 0 1 ≠ 0 := hk_pos.ne'
    field_simp
    ring
  have hsum : ∑ i, κ i 0 = 1 := by
    simp only [Fin.sum_univ_two, hκ_val]
    norm_num
  have hpos : ∀ i, 0 < κ i 0 := fun i ↦ by
    rw [hκ_val i]
    norm_num
  have hderiv : weightedApproxDeriv κ u A 0 = 0 := by
    ext
    simp [weightedApproxDeriv_apply, Fin.sum_univ_two, hκ_val, A, u]
  have hframe : FiniteFrame.IsFrame ℝ (fun i ↦ weightedFrameVec κ u i 0) := by
    rw [FiniteFrame.isFrame_iff_span_range_eq_top, eq_top_iff]
    intro r _
    have h1 : (1 : ℝ) = (Real.sqrt (1 / 2 : ℝ))⁻¹ • weightedFrameVec κ u 1 0 := by
      simp [weightedFrameVec_apply, weightedMean_apply, Fin.sum_univ_two, hκ_val, u]
    have hr : r = (r * (Real.sqrt (1 / 2 : ℝ))⁻¹) • weightedFrameVec κ u 1 0 := by
      simpa [smul_eq_mul, mul_assoc] using congr_arg (fun t : ℝ ↦ r * t) h1
    rw [hr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  have hV1 : ensembleLeastSquaresLoss κ u A 0 (ensembleCenteredLinApprox κ u A 0) = 1 / 2 := by
    simp [ensembleLeastSquaresLoss_def, ensembleCenteredLinApprox_apply, Fin.sum_univ_two,
      hκ_val, hderiv, A, u]
    norm_num
  have hV2 : ensembleLeastSquaresLoss κ u A 0 (ensembleLinApprox κ u A 0) +
      ‖A (weightedMean κ u 0) - weightedFeatureMean κ A u 0‖ ^ 2 = 1 := by
    simp [ensembleLeastSquaresLoss_def, ensembleLinApprox_apply, Fin.sum_univ_two,
      hκ_val, hderiv, A, u]
    norm_num
  refine ⟨hsum, hpos, hframe, hV1, hV2, ?_⟩
  rw [hV1, hV2]
  norm_num

end FunctionApprox

end Papers.arxiv_2402_00027
