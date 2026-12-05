module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julianne Chung, Scot M. Miller, Malena
   Sabate Landman, Arvind K. Saibaba, "Efficient hyperparameter estimation in Bayesian inverse
   problems using sample average approximation", arXiv:2412.02773,
   https://arxiv.org/abs/2412.02773v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.ODE.ParametricLinear
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hierarchical Bayesian Linear Inverse Problems and Marginal Posterior Gradient

This module formalizes the mathematical background for hierarchical Bayesian linear inverse
problems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Weighted quadratic energy `weightedSqNorm` (`x ↦ x ⬝ᵥ K *ᵥ x`) and its positivity, symmetry,
  Euclidean inner-product form, and time derivative;
- Gamma hyperprior `gammaHyperprior` and normalized density `gammaHyperpriorNormalized`, with
  positivity and coordinate derivatives;
- Marginal covariance `marginalCovariance` (`A * Q * Aᵀ + R`), positive definiteness, and
  differentiability;
- Joint likelihood-prior density `jointLikelihoodPrior`, marginal density
  `marginalLikelihoodPrior`, and the exact Gaussian marginalization theorems
  `integral_jointLikelihoodPrior_euclideanSpace_eq_marginal` and
  `integral_jointLikelihoodPrior_eq_marginal` via posterior precision `Q⁻¹ + Aᵀ * R⁻¹ * A`,
  Woodbury inversion, and determinant factorization;
- Marginal MAP objective `marginalMAPObjective`, equivalence with maximizing the marginal
  posterior density `marginalLikelihoodPrior_eq_exp_neg_marginalMAPObjective`, analytical
  gradient `marginalMAPObjectiveGrad`, curve derivative `hasDerivAt_marginalMAPObjective`, and
  hyperparameter partial derivatives `hasDerivAt_marginalMAPObjective_update`;
- A concrete non-diagonal `2 × 2` positive-definite witness satisfying marginalization and the
  analytical gradient identity.
-/

public section

namespace Papers.arxiv_2412_02773

noncomputable section

open MeasureTheory Topology
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace

/-! ### 1. Weighted Quadratic Energy and Gamma Hyperprior -/

section WeightedSqNorm

variable {ι : Type*} [Fintype ι]

/-- Matrix-weighted squared Euclidean norm `x ⬝ᵥ (K *ᵥ x)`. -/
def weightedSqNorm (K : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (K *ᵥ x)

/-- Unapplied definition of `weightedSqNorm`. -/
theorem weightedSqNorm_def (K : Matrix ι ι ℝ) :
    weightedSqNorm K = fun x ↦ x ⬝ᵥ (K *ᵥ x) := by
  rfl

/-- Applied unfolding of `weightedSqNorm`. -/
@[simp, grind =]
theorem weightedSqNorm_apply (K : Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedSqNorm K x = x ⬝ᵥ (K *ᵥ x) := by
  rfl

/-- Zero-vector value of `weightedSqNorm`. -/
theorem weightedSqNorm_zero (K : Matrix ι ι ℝ) : weightedSqNorm K 0 = 0 := by
  simp [weightedSqNorm_apply]

/-- Evenness of `weightedSqNorm` under negation. -/
theorem weightedSqNorm_neg (K : Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedSqNorm K (-x) = weightedSqNorm K x := by
  simp [weightedSqNorm_apply, Matrix.mulVec_neg]

/-- Quadratic homogeneity of `weightedSqNorm` under scalar multiplication. -/
theorem weightedSqNorm_smul (K : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    weightedSqNorm K (c • x) = c ^ 2 * weightedSqNorm K x := by
  simp [weightedSqNorm_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

/-- Invariance of `weightedSqNorm` under matrix transposition. -/
theorem weightedSqNorm_transpose (K : Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedSqNorm Kᵀ x = weightedSqNorm K x := by
  rw [weightedSqNorm_apply, weightedSqNorm_apply, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Symmetry of `x ⬝ᵥ (K *ᵥ y)` for a real symmetric (`IsHermitian`) matrix `K`. -/
theorem dotProduct_mulVec_comm_of_isHermitian {K : Matrix ι ι ℝ} (hK : K.IsHermitian)
    (x y : ι → ℝ) : x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := by
  have hKT : Kᵀ = K := by simpa [Matrix.IsHermitian] using hK.eq
  calc x ⬝ᵥ (K *ᵥ y)
      = (x ᵥ* K) ⬝ᵥ y := Matrix.dotProduct_mulVec x K y
    _ = (Kᵀ *ᵥ x) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
    _ = (K *ᵥ x) ⬝ᵥ y := by rw [hKT]
    _ = y ⬝ᵥ (K *ᵥ x) := dotProduct_comm _ _

/-- Binomial expansion of `weightedSqNorm K (x + y)` for a symmetric matrix `K`. -/
theorem weightedSqNorm_add_of_isHermitian {K : Matrix ι ι ℝ} (hK : K.IsHermitian)
    (x y : ι → ℝ) :
    weightedSqNorm K (x + y) =
      weightedSqNorm K x + 2 * (x ⬝ᵥ (K *ᵥ y)) + weightedSqNorm K y := by
  simp only [weightedSqNorm_apply, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  rw [dotProduct_mulVec_comm_of_isHermitian hK y x]; ring

/-- Nonnegativity of `weightedSqNorm` for a positive-semidefinite matrix. -/
theorem weightedSqNorm_nonneg {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (x : ι → ℝ) :
    0 ≤ weightedSqNorm K x := by
  simpa [weightedSqNorm_apply] using hK.dotProduct_mulVec_nonneg x

/-- Strict positivity of `weightedSqNorm` on nonzero vectors for a positive-definite matrix. -/
theorem weightedSqNorm_pos {K : Matrix ι ι ℝ} (hK : K.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < weightedSqNorm K x := by
  simpa [weightedSqNorm_apply] using hK.dotProduct_mulVec_pos hx

/-- `EuclideanSpace` inner-product representation of `weightedSqNorm` via `toEuclideanLin`. -/
theorem weightedSqNorm_eq_inner_toEuclideanLin [DecidableEq ι] (K : Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedSqNorm K x = ⟪WithLp.toLp 2 x, K.toEuclideanLin (WithLp.toLp 2 x)⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [weightedSqNorm_apply, Matrix.toLin'_apply, dotProduct_comm]

section MatrixNormDeriv

attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma matrix_entry_hasDerivAt {p q : Type*} [Fintype p] [Fintype q]
    {F : ℝ → Matrix p q ℝ} {F' : Matrix p q ℝ} {t₀ : ℝ}
    (hF : HasDerivAt F F' t₀) (i : p) (j : q) :
    HasDerivAt (fun t ↦ F t i j) (F' i j) t₀ := by
  let ev : Matrix p q ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let evC : Matrix p q ℝ →L[ℝ] ℝ := ev.toContinuousLinearMap
  exact evC.hasFDerivAt.comp_hasDerivAt t₀ hF

private lemma mulVec_hasDerivAt {p q : Type*} [Fintype p] [Fintype q]
    {K : ℝ → Matrix p q ℝ} {K' : Matrix p q ℝ} {x : ℝ → q → ℝ} {x' : q → ℝ} {t₀ : ℝ}
    (hK : HasDerivAt K K' t₀) (hx : HasDerivAt x x' t₀) :
    HasDerivAt (fun t ↦ K t *ᵥ x t) (K' *ᵥ x t₀ + K t₀ *ᵥ x') t₀ := by
  rw [hasDerivAt_pi]
  intro i
  have hKij : ∀ j, HasDerivAt (fun t ↦ K t i j) (K' i j) t₀ :=
    fun j ↦ matrix_entry_hasDerivAt hK i j
  have hxj : ∀ j, HasDerivAt (fun t ↦ x t j) (x' j) t₀ :=
    fun j ↦ (hasDerivAt_pi.mp hx) j
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ ↦ (hKij j).mul (hxj j))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private lemma dotProduct_hasDerivAt {p : Type*} [Fintype p]
    {x y : ℝ → p → ℝ} {x' y' : p → ℝ} {t₀ : ℝ}
    (hx : HasDerivAt x x' t₀) (hy : HasDerivAt y y' t₀) :
    HasDerivAt (fun t ↦ x t ⬝ᵥ y t) (x' ⬝ᵥ y t₀ + x t₀ ⬝ᵥ y') t₀ := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ ((hasDerivAt_pi.mp hx) i).mul ((hasDerivAt_pi.mp hy) i))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp [dotProduct]
  · simp [dotProduct, Finset.sum_add_distrib]

/-- Derivative of `t ↦ weightedSqNorm (K t) (x t)` along differentiable matrix and vector
curves. -/
theorem hasDerivAt_weightedSqNorm {K : ℝ → Matrix ι ι ℝ} {K' : Matrix ι ι ℝ}
    {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t₀ : ℝ}
    (hK : HasDerivAt K K' t₀) (hx : HasDerivAt x x' t₀) :
    HasDerivAt (fun t ↦ weightedSqNorm (K t) (x t))
      (x' ⬝ᵥ (K t₀ *ᵥ x t₀) + x t₀ ⬝ᵥ (K' *ᵥ x t₀) + x t₀ ⬝ᵥ (K t₀ *ᵥ x')) t₀ := by
  have h := dotProduct_hasDerivAt hx (mulVec_hasDerivAt hK hx)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
  simp only [dotProduct_add]
  ring

/-- Symmetric derivative formula for `t ↦ weightedSqNorm (K t) (x t)` when `K t₀` is
Hermitian. -/
theorem hasDerivAt_weightedSqNorm_of_isHermitian {K : ℝ → Matrix ι ι ℝ} {K' : Matrix ι ι ℝ}
    {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t₀ : ℝ}
    (hK : HasDerivAt K K' t₀) (hx : HasDerivAt x x' t₀) (hHerm : (K t₀).IsHermitian) :
    HasDerivAt (fun t ↦ weightedSqNorm (K t) (x t))
      (x t₀ ⬝ᵥ (K' *ᵥ x t₀) + 2 * (x' ⬝ᵥ (K t₀ *ᵥ x t₀))) t₀ := by
  refine (hasDerivAt_weightedSqNorm hK hx).congr_deriv ?_
  rw [dotProduct_mulVec_comm_of_isHermitian hHerm (x t₀) x']
  ring

end MatrixNormDeriv

end WeightedSqNorm

section Hyperprior

variable {K : ℕ}

/-- Unnormalized Gamma hyperprior density `exp (-∑ j, γ * θ j)`. -/
def gammaHyperprior (γ : ℝ) (θ : Fin K → ℝ) : ℝ :=
  Real.exp (-∑ j : Fin K, γ * θ j)

/-- Unapplied definition of `gammaHyperprior`. -/
theorem gammaHyperprior_def (γ : ℝ) :
    gammaHyperprior γ = fun θ : Fin K → ℝ ↦ Real.exp (-∑ j : Fin K, γ * θ j) := by
  rfl

/-- Applied unfolding of `gammaHyperprior`. -/
@[simp, grind =]
theorem gammaHyperprior_apply (γ : ℝ) (θ : Fin K → ℝ) :
    gammaHyperprior γ θ = Real.exp (-∑ j : Fin K, γ * θ j) := by
  rfl

/-- Strict positivity of `gammaHyperprior`. -/
theorem gammaHyperprior_pos (γ : ℝ) (θ : Fin K → ℝ) : 0 < gammaHyperprior γ θ := by
  rw [gammaHyperprior_apply]
  exact Real.exp_pos _

/-- Nonvanishing of `gammaHyperprior`. -/
theorem gammaHyperprior_ne_zero (γ : ℝ) (θ : Fin K → ℝ) : gammaHyperprior γ θ ≠ 0 :=
  (gammaHyperprior_pos γ θ).ne'

/-- Normalized independent exponential/Gamma(1, γ) hyperprior density
`γ ^ K * exp (-∑ j, γ * θ j)` on the positive orthant. -/
def gammaHyperpriorNormalized (γ : ℝ) (θ : Fin K → ℝ) : ℝ :=
  γ ^ K * Real.exp (-∑ j : Fin K, γ * θ j)

/-- Unapplied definition of `gammaHyperpriorNormalized`. -/
theorem gammaHyperpriorNormalized_def (γ : ℝ) :
    gammaHyperpriorNormalized γ =
      fun θ : Fin K → ℝ ↦ γ ^ K * Real.exp (-∑ j : Fin K, γ * θ j) := by
  rfl

/-- Applied unfolding of `gammaHyperpriorNormalized`. -/
@[simp, grind =]
theorem gammaHyperpriorNormalized_apply (γ : ℝ) (θ : Fin K → ℝ) :
    gammaHyperpriorNormalized γ θ = γ ^ K * Real.exp (-∑ j : Fin K, γ * θ j) := by
  rfl

/-- Proportionality relation between `gammaHyperpriorNormalized` and `gammaHyperprior`. -/
theorem gammaHyperpriorNormalized_eq_mul_gammaHyperprior (γ : ℝ) (θ : Fin K → ℝ) :
    gammaHyperpriorNormalized γ θ = γ ^ K * gammaHyperprior γ θ := by
  rw [gammaHyperpriorNormalized_apply, gammaHyperprior_apply]

/-- Product factorization of `gammaHyperpriorNormalized` into univariate exponential densities. -/
theorem gammaHyperpriorNormalized_eq_prod (γ : ℝ) (θ : Fin K → ℝ) :
    gammaHyperpriorNormalized γ θ = ∏ j : Fin K, γ * Real.exp (-γ * θ j) := by
  simp only [gammaHyperpriorNormalized_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Strict positivity of `gammaHyperpriorNormalized` for rate `0 < γ`. -/
theorem gammaHyperpriorNormalized_pos {γ : ℝ} (hγ : 0 < γ) (θ : Fin K → ℝ) :
    0 < gammaHyperpriorNormalized γ θ := by
  rw [gammaHyperpriorNormalized_apply]
  exact mul_pos (pow_pos hγ K) (Real.exp_pos _)

/-- Chain-rule derivative of `gammaHyperprior` along a differentiable curve `θ`. -/
theorem hasDerivAt_gammaHyperprior (γ : ℝ) {θ : ℝ → Fin K → ℝ} {θ' : Fin K → ℝ} {t₀ : ℝ}
    (hθ : HasDerivAt θ θ' t₀) :
    HasDerivAt (fun t ↦ gammaHyperprior γ (θ t))
      ((-∑ j : Fin K, γ * θ' j) * gammaHyperprior γ (θ t₀)) t₀ := by
  have hcomp : ∀ j : Fin K, HasDerivAt (fun t ↦ γ * θ t j) (γ * θ' j) t₀ :=
    fun j ↦ ((hasDerivAt_pi.mp hθ) j).const_mul γ
  have hsum : HasDerivAt (fun t ↦ -∑ j : Fin K, γ * θ t j) (-∑ j : Fin K, γ * θ' j) t₀ :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hcomp j).neg
  simpa [gammaHyperprior_apply, mul_comm] using hsum.exp

/-- Partial derivative of `gammaHyperprior` with respect to coordinate `θ i`. -/
theorem hasDerivAt_gammaHyperprior_update (γ : ℝ) (θ : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun t ↦ gammaHyperprior γ (Function.update θ i t))
      (-γ * gammaHyperprior γ θ) (θ i) := by
  have hupd : HasDerivAt (fun t ↦ Function.update θ i t) (Pi.single i 1) (θ i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hij : j = i
    · subst hij
      simpa [Function.update_self] using (hasDerivAt_id' (θ j))
    · simpa [Function.update_of_ne hij, Pi.single_eq_of_ne hij] using
        hasDerivAt_const (θ i) (θ j)
  have h := hasDerivAt_gammaHyperprior γ hupd
  refine h.congr_deriv ?_
  rw [Function.update_eq_self]
  have hsum : ∑ j : Fin K, γ * (Pi.single (M := fun _ ↦ ℝ) i 1 j) = γ := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]

/-- Partial derivative of `gammaHyperpriorNormalized` with respect to coordinate `θ i`. -/
theorem hasDerivAt_gammaHyperpriorNormalized_update (γ : ℝ) (θ : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun t ↦ gammaHyperpriorNormalized γ (Function.update θ i t))
      (-γ * gammaHyperpriorNormalized γ θ) (θ i) := by
  have h := (hasDerivAt_gammaHyperprior_update γ θ i).const_mul (γ ^ K)
  refine h.congr_deriv ?_
  simp only [gammaHyperpriorNormalized_eq_mul_gammaHyperprior]
  ring

end Hyperprior

/-! ### 2. Marginal Covariance and Positive Definiteness -/

section MarginalCovariance

variable {m n : Type*}

/-- Marginal data covariance `Ψ = A * Q * Aᵀ + R`. -/
def marginalCovariance [Fintype n] (A : Matrix m n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    Matrix m m ℝ :=
  A * Q * Aᵀ + R

/-- Unapplied definition of `marginalCovariance`. -/
theorem marginalCovariance_def [Fintype n] (A : Matrix m n ℝ) (Q : Matrix n n ℝ) :
    marginalCovariance A Q = fun R ↦ A * Q * Aᵀ + R := by
  rfl

/-- Applied unfolding of `marginalCovariance`. -/
@[simp, grind =]
theorem marginalCovariance_apply [Fintype n] (A : Matrix m n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) :
    marginalCovariance A Q R = A * Q * Aᵀ + R := by
  rfl

/-- Symmetry (`IsHermitian`) of `marginalCovariance` when `Q` and `R` are symmetric. -/
theorem marginalCovariance_isHermitian [Fintype n] {A : Matrix m n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.IsHermitian) (hR : R.IsHermitian) :
    (marginalCovariance A Q R).IsHermitian := by
  rw [marginalCovariance_apply, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ.eq, hR.eq,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- Positive definiteness of `marginalCovariance` when `Q` is positive semidefinite and `R` is
positive definite. -/
theorem posDef_marginalCovariance [Finite m] [Fintype n] {A : Matrix m n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (marginalCovariance A Q R).PosDef := by
  let _ := Fintype.ofFinite m
  rw [marginalCovariance_apply, add_comm]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hR.add_mul_posSemidef_mul_conjTranspose hQ A

/-- Positive definiteness of `marginalCovariance` when both `Q` and `R` are positive definite. -/
theorem posDef_marginalCovariance_of_posDef [Finite m] [Fintype n] {A : Matrix m n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) :
    (marginalCovariance A Q R).PosDef :=
  posDef_marginalCovariance hQ.posSemidef hR

section MarginalCovarianceDeriv

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Derivative of `t ↦ marginalCovariance A (Q t) (R t)` along differentiable matrix paths. -/
theorem marginalCovariance_hasDerivAt [Finite m] [Fintype n] (A : Matrix m n ℝ)
    {Q : ℝ → Matrix n n ℝ} {Q' : Matrix n n ℝ}
    {R : ℝ → Matrix m m ℝ} {R' : Matrix m m ℝ} {t₀ : ℝ}
    (hQ : HasDerivAt Q Q' t₀) (hR : HasDerivAt R R' t₀) :
    HasDerivAt (fun t ↦ marginalCovariance A (Q t) (R t)) (A * Q' * Aᵀ + R') t₀ := by
  let _ := Fintype.ofFinite m
  let L : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ :=
    { toFun := fun M ↦ A * M * Aᵀ
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  let LC : Matrix n n ℝ →L[ℝ] Matrix m m ℝ := L.toContinuousLinearMap
  have hLQ : HasDerivAt (fun t ↦ A * Q t * Aᵀ) (A * Q' * Aᵀ) t₀ :=
    LC.hasFDerivAt.comp_hasDerivAt t₀ hQ
  exact (hLQ.add hR).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)

end MarginalCovarianceDeriv

end MarginalCovariance

/-! ### 3. Joint Posterior and Exact Gaussian Marginalization -/

section Marginalization

variable {m n : Type*}

/-- Posterior precision matrix `Λ = Q⁻¹ + Aᵀ * R⁻¹ * A`. -/
def posteriorPrecision [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    Matrix n n ℝ :=
  Q⁻¹ + Aᵀ * R⁻¹ * A

/-- Unapplied definition of `posteriorPrecision`. -/
theorem posteriorPrecision_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (Q : Matrix n n ℝ) :
    posteriorPrecision A Q = fun R ↦ Q⁻¹ + Aᵀ * R⁻¹ * A := by
  rfl

/-- Applied unfolding of `posteriorPrecision`. -/
@[simp, grind =]
theorem posteriorPrecision_apply [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    posteriorPrecision A Q R = Q⁻¹ + Aᵀ * R⁻¹ * A := by
  rfl

/-- Posterior covariance matrix `(Q⁻¹ + Aᵀ * R⁻¹ * A)⁻¹`. -/
def posteriorCovariance [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    Matrix n n ℝ :=
  (posteriorPrecision A Q R)⁻¹

/-- Unapplied definition of `posteriorCovariance`. -/
theorem posteriorCovariance_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (Q : Matrix n n ℝ) :
    posteriorCovariance A Q = fun R ↦ (posteriorPrecision A Q R)⁻¹ := by
  rfl

/-- Applied unfolding of `posteriorCovariance`. -/
@[simp, grind =]
theorem posteriorCovariance_apply [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    posteriorCovariance A Q R = (posteriorPrecision A Q R)⁻¹ := by
  rfl

/-- Posterior mean `s₀ = μ + posteriorCovariance A Q R *ᵥ (Aᵀ *ᵥ (R⁻¹ *ᵥ (d - A *ᵥ μ)))`. -/
def posteriorMean [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (μ : n → ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : m → ℝ) : n → ℝ :=
  μ + posteriorCovariance A Q R *ᵥ (Aᵀ *ᵥ (R⁻¹ *ᵥ (d - A *ᵥ μ)))

/-- Unapplied definition of `posteriorMean`. -/
theorem posteriorMean_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (μ : n → ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    posteriorMean A μ Q R = fun d ↦
      μ + posteriorCovariance A Q R *ᵥ (Aᵀ *ᵥ (R⁻¹ *ᵥ (d - A *ᵥ μ))) := by
  rfl

/-- Applied unfolding of `posteriorMean`. -/
@[simp, grind =]
theorem posteriorMean_apply [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (μ : n → ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : m → ℝ) :
    posteriorMean A μ Q R d =
      μ + posteriorCovariance A Q R *ᵥ (Aᵀ *ᵥ (R⁻¹ *ᵥ (d - A *ᵥ μ))) := by
  rfl

/-- Positive definiteness of `posteriorPrecision` for positive-definite `Q` and `R`. -/
theorem posDef_posteriorPrecision [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) : (posteriorPrecision A Q R).PosDef := by
  rw [posteriorPrecision_apply]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hQ.inv.add_conjTranspose_mul_posSemidef_mul hR.inv.posSemidef A

/-- Positive definiteness of `posteriorCovariance` for positive-definite `Q` and `R`. -/
theorem posDef_posteriorCovariance [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) : (posteriorCovariance A Q R).PosDef :=
  (posDef_posteriorPrecision A hQ hR).inv

/-- Woodbury inverse formula for `(marginalCovariance A Q R)⁻¹`. -/
theorem marginalCovariance_inv_eq_sub [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) :
    (marginalCovariance A Q R)⁻¹ =
      R⁻¹ - R⁻¹ * A * posteriorCovariance A Q R * Aᵀ * R⁻¹ := by
  rw [marginalCovariance_apply, add_comm, posteriorCovariance_apply, posteriorPrecision_apply]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.woodbury_inv_eq_sub' hQ A

/-- Matrix determinant lemma factoring `(marginalCovariance A Q R).det`. -/
theorem det_marginalCovariance_eq_mul_det
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) :
    (marginalCovariance A Q R).det = R.det * Q.det * (posteriorPrecision A Q R).det := by
  rw [marginalCovariance_apply, add_comm, posteriorPrecision_apply]
  exact Matrix.det_add_mul_mul_eq_mul_det A Aᵀ hR.isUnit hQ.isUnit

/-- Completing-the-square identity decomposing the joint data-misfit and prior quadratic energy
into the posterior quadratic energy around `posteriorMean` plus the marginal data energy. -/
theorem completing_the_square_posterior [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (μ : n → ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (d : m → ℝ) (s : n → ℝ) :
    (d - A *ᵥ s) ⬝ᵥ (R⁻¹ *ᵥ (d - A *ᵥ s)) + (s - μ) ⬝ᵥ (Q⁻¹ *ᵥ (s - μ)) =
      (s - posteriorMean A μ Q R d) ⬝ᵥ
          (posteriorPrecision A Q R *ᵥ (s - posteriorMean A μ Q R d)) +
        (A *ᵥ μ - d) ⬝ᵥ ((marginalCovariance A Q R)⁻¹ *ᵥ (A *ᵥ μ - d)) := by
  set Λ := posteriorPrecision A Q R
  set postCov := posteriorCovariance A Q R
  set r := d - A *ᵥ μ
  set u := s - μ
  set b := Aᵀ *ᵥ (R⁻¹ *ᵥ r)
  set v := postCov *ᵥ b
  have hΛ : Λ.PosDef := posDef_posteriorPrecision A hQ hR
  have hRinvHerm : R⁻¹.IsHermitian := hR.inv.isHermitian
  have hΛHerm : Λ.IsHermitian := hΛ.isHermitian
  have hΛv : Λ *ᵥ v = b := by
    simp only [v, postCov, posteriorCovariance_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne')]
    simp
  have hds : d - A *ᵥ s = r - A *ᵥ u := by
    simp only [r, u, Matrix.mulVec_sub]
    abel
  have hss0 : s - posteriorMean A μ Q R d = u - v := by
    simp only [posteriorMean_apply, u, v, b, r]
    abel
  have hAT : ∀ (x : n → ℝ) (y : m → ℝ), (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := fun x y ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hcross1 : r ⬝ᵥ (R⁻¹ *ᵥ (A *ᵥ u)) = u ⬝ᵥ b := by
    rw [dotProduct_mulVec_comm_of_isHermitian hRinvHerm r (A *ᵥ u), hAT]
  have hcross2 : (A *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ r) = u ⬝ᵥ b := hAT u (R⁻¹ *ᵥ r)
  have hquad1 : (A *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ (A *ᵥ u)) = u ⬝ᵥ ((Aᵀ * R⁻¹ * A) *ᵥ u) := by
    rw [hAT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hLHS :
      (d - A *ᵥ s) ⬝ᵥ (R⁻¹ *ᵥ (d - A *ᵥ s)) + (s - μ) ⬝ᵥ (Q⁻¹ *ᵥ (s - μ)) =
        u ⬝ᵥ (Λ *ᵥ u) - 2 * (u ⬝ᵥ b) + r ⬝ᵥ (R⁻¹ *ᵥ r) := by
    rw [hds, show s - μ = u from rfl]
    have hexpR : (r - A *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ (r - A *ᵥ u)) =
        r ⬝ᵥ (R⁻¹ *ᵥ r) - r ⬝ᵥ (R⁻¹ *ᵥ (A *ᵥ u)) - (A *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ r) +
          (A *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ (A *ᵥ u)) := by
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      ring
    rw [hexpR, hcross1, hcross2, hquad1]
    have hΛu : Λ *ᵥ u = Q⁻¹ *ᵥ u + (Aᵀ * R⁻¹ * A) *ᵥ u := by
      simp [Λ, posteriorPrecision_apply, Matrix.add_mulVec]
    rw [hΛu, dotProduct_add]
    ring
  have hquadS : (u - v) ⬝ᵥ (Λ *ᵥ (u - v)) =
      u ⬝ᵥ (Λ *ᵥ u) - 2 * (u ⬝ᵥ b) + v ⬝ᵥ b := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [dotProduct_mulVec_comm_of_isHermitian hΛHerm v u, hΛv]
    ring
  have hvb : v ⬝ᵥ b = r ⬝ᵥ ((R⁻¹ * A * postCov * Aᵀ * R⁻¹) *ᵥ r) := by
    have h1 : v ⬝ᵥ (Aᵀ *ᵥ (R⁻¹ *ᵥ r)) = (A *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ r) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have h2 : (A *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ r) = r ⬝ᵥ (R⁻¹ *ᵥ (A *ᵥ v)) :=
      (dotProduct_mulVec_comm_of_isHermitian hRinvHerm r (A *ᵥ v)).symm
    rw [show b = Aᵀ *ᵥ (R⁻¹ *ᵥ r) from rfl, h1, h2]
    simp [v, b, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hΨr : (A *ᵥ μ - d) ⬝ᵥ ((marginalCovariance A Q R)⁻¹ *ᵥ (A *ᵥ μ - d)) =
      r ⬝ᵥ (R⁻¹ *ᵥ r) - r ⬝ᵥ ((R⁻¹ * A * postCov * Aᵀ * R⁻¹) *ᵥ r) := by
    have hneg : A *ᵥ μ - d = -r := by simp [r]
    rw [hneg, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg]
    rw [marginalCovariance_inv_eq_sub A hQ hR,
      show posteriorCovariance A Q R = postCov from rfl]
    simp [Matrix.sub_mulVec, dotProduct_sub]
  rw [hLHS, hss0, hquadS, hvb, hΨr]
  ring

/-- Joint unnormalized density `π_hyp * N(d | A s, R) * N(s | μ, Q)`. -/
def jointLikelihoodPrior [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (d : m → ℝ) (s : n → ℝ) : ℝ :=
  πHyp *
    (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (A *ᵥ s)) R
        (WithLp.toLp 2 d) *
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) Q
        (WithLp.toLp 2 s))

/-- Unapplied definition of `jointLikelihoodPrior`. -/
theorem jointLikelihoodPrior_def [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (d : m → ℝ) :
    jointLikelihoodPrior πHyp A μ Q R d = fun s ↦
      πHyp *
        (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (A *ᵥ s)) R
            (WithLp.toLp 2 d) *
          TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) Q
            (WithLp.toLp 2 s)) := by
  rfl

/-- Applied unfolding of `jointLikelihoodPrior`. -/
@[simp, grind =]
theorem jointLikelihoodPrior_apply [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (d : m → ℝ) (s : n → ℝ) :
    jointLikelihoodPrior πHyp A μ Q R d s =
      πHyp *
        (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (A *ᵥ s)) R
            (WithLp.toLp 2 d) *
          TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 μ) Q
            (WithLp.toLp 2 s)) := by
  rfl

/-- Marginal density `π_hyp * N(d | A μ, A Q Aᵀ + R)`. -/
def marginalLikelihoodPrior [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (d : m → ℝ) : ℝ :=
  πHyp *
    TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (A *ᵥ μ))
      (marginalCovariance A Q R) (WithLp.toLp 2 d)

/-- Unapplied definition of `marginalLikelihoodPrior`. -/
theorem marginalLikelihoodPrior_def [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    marginalLikelihoodPrior πHyp A μ Q R = fun d ↦
      πHyp *
        TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (A *ᵥ μ))
          (marginalCovariance A Q R) (WithLp.toLp 2 d) := by
  rfl

/-- Applied unfolding of `marginalLikelihoodPrior`. -/
@[simp, grind =]
theorem marginalLikelihoodPrior_apply [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (d : m → ℝ) :
    marginalLikelihoodPrior πHyp A μ Q R d =
      πHyp *
        TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (A *ᵥ μ))
          (marginalCovariance A Q R) (WithLp.toLp 2 d) := by
  rfl

private lemma inner_toLp_sub_mulVec {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℝ) (x y : p → ℝ) :
    ⟪WithLp.toLp 2 x - WithLp.toLp 2 y,
      M.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 y)⟫ =
      (x - y) ⬝ᵥ (M *ᵥ (x - y)) := by
  have hsub : WithLp.toLp 2 x - WithLp.toLp 2 y = WithLp.toLp 2 (x - y) := rfl
  rw [hsub, ← weightedSqNorm_eq_inner_toEuclideanLin M (x - y), weightedSqNorm_apply]

/-- Explicit exponential formula for `jointLikelihoodPrior` in terms of `weightedSqNorm`. -/
theorem jointLikelihoodPrior_eq_exp [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (d : m → ℝ) (s : n → ℝ) :
    jointLikelihoodPrior πHyp A μ Q R d s =
      πHyp * (2 * Real.pi) ^ (-((Fintype.card m + Fintype.card n : ℕ) : ℝ) / 2) *
        R.det ^ (-(1 : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-weightedSqNorm R⁻¹ (d - A *ᵥ s) / 2 -
          weightedSqNorm Q⁻¹ (s - μ) / 2) := by
  rw [jointLikelihoodPrior_apply,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ R) _,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ Q) _]
  rw [inner_toLp_sub_mulVec, inner_toLp_sub_mulVec]
  have hpi : (2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) =
      (2 * Real.pi) ^ (-((Fintype.card m + Fintype.card n : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    ring
  have hexp : Real.exp (-((d - A *ᵥ s) ⬝ᵥ (R⁻¹ *ᵥ (d - A *ᵥ s))) / 2) *
      Real.exp (-((s - μ) ⬝ᵥ (Q⁻¹ *ᵥ (s - μ))) / 2) =
      Real.exp (-weightedSqNorm R⁻¹ (d - A *ᵥ s) / 2 -
        weightedSqNorm Q⁻¹ (s - μ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    simp only [weightedSqNorm_apply]
    ring
  calc πHyp *
        (((2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-((d - A *ᵥ s) ⬝ᵥ (R⁻¹ *ᵥ (d - A *ᵥ s))) / 2)) *
          ((2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-((s - μ) ⬝ᵥ (Q⁻¹ *ᵥ (s - μ))) / 2)))
      = πHyp * ((2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2)) *
          R.det ^ (-(1 : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
          (Real.exp (-((d - A *ᵥ s) ⬝ᵥ (R⁻¹ *ᵥ (d - A *ᵥ s))) / 2) *
            Real.exp (-((s - μ) ⬝ᵥ (Q⁻¹ *ᵥ (s - μ))) / 2)) := by ring
    _ = πHyp * (2 * Real.pi) ^ (-((Fintype.card m + Fintype.card n : ℕ) : ℝ) / 2) *
          R.det ^ (-(1 : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-weightedSqNorm R⁻¹ (d - A *ᵥ s) / 2 -
            weightedSqNorm Q⁻¹ (s - μ) / 2) := by rw [hpi, hexp]

private lemma integral_multivariateGaussianPDFReal_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ ι, TauCeti.Probability.multivariateGaussianPDFReal m₀ S x = 1 := by
  have hmeas := TauCeti.Probability.measurable_multivariateGaussianPDFReal m₀ S
  have hnn : ∀ x, 0 ≤ TauCeti.Probability.multivariateGaussianPDFReal m₀ S x :=
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₀ S
  have hlint : ∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m₀ S x)
      ∂volume = 1 := by
    have heq :
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m₀ S x)) =
          TauCeti.Probability.multivariateGaussianPDF m₀ S :=
      (TauCeti.Probability.multivariateGaussianPDF_def m₀ S).symm
    rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m₀, measure_univ]
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m₀ S) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm : (fun x ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal m₀ S x‖ₑ) =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m₀ S x) := by
      ext x
      exact Real.eNorm_eq_ofReal (hnn x)
    rw [henorm, hlint]
    exact ENNReal.one_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hmeas.aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- Exact Gaussian marginalization over `EuclideanSpace ℝ n`: integrating the joint
likelihood-prior density over `s` yields `marginalLikelihoodPrior`. -/
theorem integral_jointLikelihoodPrior_euclideanSpace_eq_marginal
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (d : m → ℝ) :
    (∫ s : EuclideanSpace ℝ n, jointLikelihoodPrior πHyp A μ Q R d s.ofLp) =
      marginalLikelihoodPrior πHyp A μ Q R d := by
  set Λ := posteriorPrecision A Q R
  set postCov := posteriorCovariance A Q R
  set s₀ := posteriorMean A μ Q R d
  set Ψ := marginalCovariance A Q R
  have hΛ : Λ.PosDef := posDef_posteriorPrecision A hQ hR
  have hpostCov : postCov.PosDef := posDef_posteriorCovariance A hQ hR
  have hdetΨ : Ψ.det = R.det * Q.det * Λ.det := det_marginalCovariance_eq_mul_det A hQ hR
  have hdetPost : postCov.det = Λ.det⁻¹ := by
    rw [show postCov = Λ⁻¹ from posteriorCovariance_apply A Q R, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
  have hpostInv : postCov⁻¹ = Λ := by
    rw [show postCov = Λ⁻¹ from posteriorCovariance_apply A Q R,
      Matrix.nonsing_inv_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne')]
  have hdet_rpow :
      R.det ^ (-(1 : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) =
        Ψ.det ^ (-(1 : ℝ) / 2) * postCov.det ^ (-(1 : ℝ) / 2) := by
    rw [hdetΨ, hdetPost, Real.mul_rpow (mul_nonneg hR.det_pos.le hQ.det_pos.le) hΛ.det_pos.le,
      Real.mul_rpow hR.det_pos.le hQ.det_pos.le, Real.inv_rpow hΛ.det_pos.le, mul_assoc,
      mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hΛ.det_pos _).ne', mul_one]
  have hpi :
      (2 * Real.pi) ^ (-((Fintype.card m + Fintype.card n : ℕ) : ℝ) / 2) =
        (2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    ring
  have hfact : ∀ s : EuclideanSpace ℝ n,
      jointLikelihoodPrior πHyp A μ Q R d s.ofLp =
        marginalLikelihoodPrior πHyp A μ Q R d *
          TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 s₀) postCov s := by
    intro s
    have hs_eq : WithLp.toLp 2 s.ofLp = s := rfl
    rw [jointLikelihoodPrior_eq_exp, marginalLikelihoodPrior_apply,
      congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ Ψ) _,
      congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ postCov) s]
    rw [← hs_eq, inner_toLp_sub_mulVec, inner_toLp_sub_mulVec]
    have hd_neg : (d - A *ᵥ μ) ⬝ᵥ (Ψ⁻¹ *ᵥ (d - A *ᵥ μ)) =
        (A *ᵥ μ - d) ⬝ᵥ (Ψ⁻¹ *ᵥ (A *ᵥ μ - d)) := by
      have hsub_neg : d - A *ᵥ μ = -(A *ᵥ μ - d) := by abel
      rw [hsub_neg, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg]
    have hcomp := completing_the_square_posterior A μ hQ hR d s.ofLp
    have hexp_eq :
        Real.exp (-weightedSqNorm R⁻¹ (d - A *ᵥ s.ofLp) / 2 -
            weightedSqNorm Q⁻¹ (s.ofLp - μ) / 2) =
          Real.exp (-((d - A *ᵥ μ) ⬝ᵥ (Ψ⁻¹ *ᵥ (d - A *ᵥ μ))) / 2) *
            Real.exp (-((s.ofLp - s₀) ⬝ᵥ (postCov⁻¹ *ᵥ (s.ofLp - s₀))) / 2) := by
      rw [← Real.exp_add, hpostInv, hd_neg]
      congr 1
      simp only [weightedSqNorm_apply]
      linarith [hcomp]
    rw [hpi, hexp_eq]
    calc πHyp *
          ((2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2)) *
          R.det ^ (-(1 : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) *
          (Real.exp (-((d - A *ᵥ μ) ⬝ᵥ (Ψ⁻¹ *ᵥ (d - A *ᵥ μ))) / 2) *
            Real.exp (-((s.ofLp - s₀) ⬝ᵥ (postCov⁻¹ *ᵥ (s.ofLp - s₀))) / 2))
        = πHyp * (2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) *
            (R.det ^ (-(1 : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2)) *
            (Real.exp (-((d - A *ᵥ μ) ⬝ᵥ (Ψ⁻¹ *ᵥ (d - A *ᵥ μ))) / 2) *
              Real.exp (-((s.ofLp - s₀) ⬝ᵥ (postCov⁻¹ *ᵥ (s.ofLp - s₀))) / 2)) := by ring
      _ = πHyp * (2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) *
            (Ψ.det ^ (-(1 : ℝ) / 2) * postCov.det ^ (-(1 : ℝ) / 2)) *
            (Real.exp (-((d - A *ᵥ μ) ⬝ᵥ (Ψ⁻¹ *ᵥ (d - A *ᵥ μ))) / 2) *
              Real.exp (-((s.ofLp - s₀) ⬝ᵥ (postCov⁻¹ *ᵥ (s.ofLp - s₀))) / 2)) := by
          rw [hdet_rpow]
      _ = πHyp *
            ((2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) * Ψ.det ^ (-(1 : ℝ) / 2) *
              Real.exp (-((d - A *ᵥ μ) ⬝ᵥ (Ψ⁻¹ *ᵥ (d - A *ᵥ μ))) / 2)) *
            ((2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) * postCov.det ^ (-(1 : ℝ) / 2) *
              Real.exp (-((s.ofLp - s₀) ⬝ᵥ (postCov⁻¹ *ᵥ (s.ofLp - s₀))) / 2)) := by ring
  simp_rw [hfact, integral_const_mul, integral_multivariateGaussianPDFReal_eq_one _ hpostCov,
    mul_one]

/-- Exact Gaussian marginalization over `n → ℝ` with Lebesgue measure. -/
theorem integral_jointLikelihoodPrior_eq_marginal
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (d : m → ℝ) :
    (∫ s : n → ℝ, jointLikelihoodPrior πHyp A μ Q R d s) =
      marginalLikelihoodPrior πHyp A μ Q R d := by
  have hvol := (PiLp.volume_preserving_toLp n).integral_comp
    (MeasurableEquiv.toLp 2 (n → ℝ)).measurableEmbedding
    (fun s : EuclideanSpace ℝ n ↦ jointLikelihoodPrior πHyp A μ Q R d s.ofLp)
  exact hvol.trans (integral_jointLikelihoodPrior_euclideanSpace_eq_marginal πHyp A μ hQ hR d)

end Marginalization

/-! ### 4. Marginal MAP Objective and Analytical Gradient -/

section MarginalMAP

variable {m n : Type*}

/-- Empirical Bayes marginal MAP negative log-posterior objective
`F = -log π_hyp + (1 / 2) * log det(Ψ) + (1 / 2) * ‖A μ - d‖_{Ψ⁻¹}^2`. -/
def marginalMAPObjective [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (d : m → ℝ) : ℝ :=
  -Real.log πHyp + (1 / 2) * Real.log (marginalCovariance A Q R).det +
    (1 / 2) * weightedSqNorm (marginalCovariance A Q R)⁻¹ (A *ᵥ μ - d)

/-- Unapplied definition of `marginalMAPObjective`. -/
theorem marginalMAPObjective_def [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    marginalMAPObjective πHyp A μ Q R = fun d ↦
      -Real.log πHyp + (1 / 2) * Real.log (marginalCovariance A Q R).det +
        (1 / 2) * weightedSqNorm (marginalCovariance A Q R)⁻¹ (A *ᵥ μ - d) := by
  rfl

/-- Applied unfolding of `marginalMAPObjective`. -/
@[simp, grind =]
theorem marginalMAPObjective_apply [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp : ℝ) (A : Matrix m n ℝ) (μ : n → ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (d : m → ℝ) :
    marginalMAPObjective πHyp A μ Q R d =
      -Real.log πHyp + (1 / 2) * Real.log (marginalCovariance A Q R).det +
        (1 / 2) * weightedSqNorm (marginalCovariance A Q R)⁻¹ (A *ᵥ μ - d) := by
  rfl

/-- Equivalence between maximizing `marginalLikelihoodPrior` and minimizing
`marginalMAPObjective`. -/
theorem marginalLikelihoodPrior_eq_exp_neg_marginalMAPObjective
    [Fintype m] [DecidableEq m] [Fintype n]
    {πHyp : ℝ} (hπ : 0 < πHyp) (A : Matrix m n ℝ) (μ : n → ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (d : m → ℝ) :
    marginalLikelihoodPrior πHyp A μ Q R d =
      (2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) *
        Real.exp (-marginalMAPObjective πHyp A μ Q R d) := by
  set Ψ := marginalCovariance A Q R
  have hΨ : Ψ.PosDef := posDef_marginalCovariance hQ hR
  rw [marginalLikelihoodPrior_apply, marginalMAPObjective_apply,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ Ψ) _,
    inner_toLp_sub_mulVec]
  have hd_neg : (d - A *ᵥ μ) ⬝ᵥ (Ψ⁻¹ *ᵥ (d - A *ᵥ μ)) = weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d) := by
    have hsub : d - A *ᵥ μ = -(A *ᵥ μ - d) := by abel
    rw [hsub, ← weightedSqNorm_apply, weightedSqNorm_neg]
  have hdet : Ψ.det ^ (-(1 : ℝ) / 2) = Real.exp (-(1 / 2) * Real.log Ψ.det) := by
    rw [Real.rpow_def_of_pos hΨ.det_pos]
    congr 1
    ring
  have hneg :
      -(-Real.log πHyp + (1 / 2) * Real.log Ψ.det +
          (1 / 2) * weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d)) =
        Real.log πHyp + (-(1 / 2) * Real.log Ψ.det) +
          (-weightedSqNorm Ψ⁻¹ (A *ᵥ μ - d) / 2) := by
    ring
  rw [hd_neg, hdet, hneg, Real.exp_add, Real.exp_add, Real.exp_log hπ]
  ring

/-- Analytical directional/coordinate derivative expression for `marginalMAPObjective`. -/
def marginalMAPObjectiveGrad [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp πHyp' : ℝ) (A : Matrix m n ℝ) (μ μ' : n → ℝ)
    (Ψ Ψ' : Matrix m m ℝ) (d : m → ℝ) : ℝ :=
  -(πHyp' / πHyp) + (1 / 2) * (Ψ⁻¹ * Ψ').trace -
    (1 / 2) * (Ψ⁻¹ *ᵥ (A *ᵥ μ - d)) ⬝ᵥ (Ψ' *ᵥ (Ψ⁻¹ *ᵥ (A *ᵥ μ - d)) - 2 • (A *ᵥ μ'))

/-- Unapplied definition of `marginalMAPObjectiveGrad`. -/
theorem marginalMAPObjectiveGrad_def [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp πHyp' : ℝ) (A : Matrix m n ℝ) (μ μ' : n → ℝ)
    (Ψ Ψ' : Matrix m m ℝ) :
    marginalMAPObjectiveGrad πHyp πHyp' A μ μ' Ψ Ψ' = fun d ↦
      -(πHyp' / πHyp) + (1 / 2) * (Ψ⁻¹ * Ψ').trace -
        (1 / 2) * (Ψ⁻¹ *ᵥ (A *ᵥ μ - d)) ⬝ᵥ (Ψ' *ᵥ (Ψ⁻¹ *ᵥ (A *ᵥ μ - d)) - 2 • (A *ᵥ μ')) := by
  rfl

/-- Applied unfolding of `marginalMAPObjectiveGrad`. -/
@[simp, grind =]
theorem marginalMAPObjectiveGrad_apply [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp πHyp' : ℝ) (A : Matrix m n ℝ) (μ μ' : n → ℝ)
    (Ψ Ψ' : Matrix m m ℝ) (d : m → ℝ) :
    marginalMAPObjectiveGrad πHyp πHyp' A μ μ' Ψ Ψ' d =
      -(πHyp' / πHyp) + (1 / 2) * (Ψ⁻¹ * Ψ').trace -
        (1 / 2) * (Ψ⁻¹ *ᵥ (A *ᵥ μ - d)) ⬝ᵥ (Ψ' *ᵥ (Ψ⁻¹ *ᵥ (A *ᵥ μ - d)) - 2 • (A *ᵥ μ')) := by
  rfl

/-- Pre-solved linear-system form of `marginalMAPObjectiveGrad` (`Ψ *ᵥ z = A *ᵥ μ - d`),
reusing the forward solve `z` without additional `Ψ` linear solves. -/
theorem marginalMAPObjectiveGrad_eq_solve_form [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp πHyp' : ℝ) (A : Matrix m n ℝ) (μ μ' : n → ℝ)
    {Ψ : Matrix m m ℝ} (hΨ : Ψ.PosDef) (Ψ' : Matrix m m ℝ) (d z : m → ℝ)
    (hz : Ψ *ᵥ z = A *ᵥ μ - d) :
    marginalMAPObjectiveGrad πHyp πHyp' A μ μ' Ψ Ψ' d =
      -(πHyp' / πHyp) + (1 / 2) * (Ψ⁻¹ * Ψ').trace -
        (1 / 2) * (z ⬝ᵥ (Ψ' *ᵥ z) - 2 * ((Aᵀ *ᵥ z) ⬝ᵥ μ')) := by
  have hinv_z : Ψ⁻¹ *ᵥ (A *ᵥ μ - d) = z := by
    rw [← hz, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul Ψ (isUnit_iff_ne_zero.mpr hΨ.det_pos.ne'), Matrix.one_mulVec]
  have hAT : z ⬝ᵥ (A *ᵥ μ') = (Aᵀ *ᵥ z) ⬝ᵥ μ' := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [marginalMAPObjectiveGrad_apply, hinv_z, dotProduct_sub, dotProduct_smul, nsmul_eq_mul,
    hAT]
  norm_num

section MarginalMAPDeriv

attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem hasDerivAt_matrix_inv_of_posDef [Fintype m] [DecidableEq m]
    {Ψ : ℝ → Matrix m m ℝ} {Ψ' : Matrix m m ℝ} {t₀ : ℝ}
    (hΨ : HasDerivAt Ψ Ψ' t₀) (hpd : (Ψ t₀).PosDef) :
    HasDerivAt (fun t ↦ (Ψ t)⁻¹) (-(Ψ t₀)⁻¹ * Ψ' * (Ψ t₀)⁻¹) t₀ := by
  have h := (Matrix.hasFDerivAt_inv_of_isUnit hpd.isUnit).comp_hasDerivAt t₀ hΨ
  refine h.congr_deriv ?_
  simp [ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_assoc]

/-- Curve derivative of `marginalMAPObjective` along differentiable hyperparameter-induced
paths `πHyp`, `μ`, `Q`, and `R`. -/
theorem hasDerivAt_marginalMAPObjective [Fintype m] [DecidableEq m] [Fintype n]
    {πHyp : ℝ → ℝ} {πHyp' : ℝ} (A : Matrix m n ℝ)
    {μ : ℝ → n → ℝ} {μ' : n → ℝ}
    {Q : ℝ → Matrix n n ℝ} {Q' : Matrix n n ℝ}
    {R : ℝ → Matrix m m ℝ} {R' : Matrix m m ℝ}
    (d : m → ℝ) {t₀ : ℝ}
    (hπpos : 0 < πHyp t₀) (hQpd : (Q t₀).PosSemidef) (hRpd : (R t₀).PosDef)
    (hπ : HasDerivAt πHyp πHyp' t₀) (hμ : HasDerivAt μ μ' t₀)
    (hQ : HasDerivAt Q Q' t₀) (hR : HasDerivAt R R' t₀) :
    HasDerivAt (fun t ↦ marginalMAPObjective (πHyp t) A (μ t) (Q t) (R t) d)
      (marginalMAPObjectiveGrad (πHyp t₀) πHyp' A (μ t₀) μ'
        (marginalCovariance A (Q t₀) (R t₀)) (A * Q' * Aᵀ + R') d) t₀ := by
  set Ψ : ℝ → Matrix m m ℝ := fun t ↦ marginalCovariance A (Q t) (R t)
  set Ψ' : Matrix m m ℝ := A * Q' * Aᵀ + R'
  have hΨ_pd : (Ψ t₀).PosDef := posDef_marginalCovariance hQpd hRpd
  have hΨ_deriv : HasDerivAt Ψ Ψ' t₀ := marginalCovariance_hasDerivAt A hQ hR
  have hterm1 : HasDerivAt (fun t ↦ -Real.log (πHyp t)) (-(πHyp' / πHyp t₀)) t₀ :=
    (hπ.log hπpos.ne').neg
  have hlogdet : HasDerivAt (fun t ↦ Real.log (Ψ t).det) (((Ψ t₀)⁻¹ * Ψ').trace) t₀ :=
    ((Matrix.hasFDerivAt_log_det_of_posDef hΨ_pd).comp_hasDerivAt t₀ hΨ_deriv).congr_deriv rfl
  have hterm2 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log (Ψ t).det)
      ((1 / 2) * ((Ψ t₀)⁻¹ * Ψ').trace) t₀ :=
    hlogdet.const_mul (1 / 2)
  have hAμd : HasDerivAt (fun t ↦ A *ᵥ μ t - d) (A *ᵥ μ') t₀ := by
    have hAμ := mulVec_hasDerivAt (hasDerivAt_const t₀ A) hμ
    simp only [Matrix.zero_mulVec, zero_add] at hAμ
    exact hAμ.sub_const d
  have hΨinv : HasDerivAt (fun t ↦ (Ψ t)⁻¹) (-(Ψ t₀)⁻¹ * Ψ' * (Ψ t₀)⁻¹) t₀ :=
    hasDerivAt_matrix_inv_of_posDef hΨ_deriv hΨ_pd
  have hquad := hasDerivAt_weightedSqNorm_of_isHermitian hΨinv hAμd hΨ_pd.inv.isHermitian
  have hterm3 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * weightedSqNorm (Ψ t)⁻¹ (A *ᵥ μ t - d))
      (-(1 / 2) * ((Ψ t₀)⁻¹ *ᵥ (A *ᵥ μ t₀ - d)) ⬝ᵥ
        (Ψ' *ᵥ ((Ψ t₀)⁻¹ *ᵥ (A *ᵥ μ t₀ - d)) - 2 • (A *ᵥ μ'))) t₀ := by
    refine (hquad.const_mul (1 / 2)).congr_deriv ?_
    set r₀ := A *ᵥ μ t₀ - d
    set z₀ := (Ψ t₀)⁻¹ *ᵥ r₀
    have hHerm : (Ψ t₀)⁻¹.IsHermitian := hΨ_pd.inv.isHermitian
    have hz1 : r₀ ⬝ᵥ ((-(Ψ t₀)⁻¹ * Ψ' * (Ψ t₀)⁻¹) *ᵥ r₀) = -(z₀ ⬝ᵥ (Ψ' *ᵥ z₀)) := by
      have hm : (-(Ψ t₀)⁻¹ * Ψ' * (Ψ t₀)⁻¹) *ᵥ r₀ = -((Ψ t₀)⁻¹ *ᵥ (Ψ' *ᵥ z₀)) := by
        simp [z₀, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hm, dotProduct_neg, dotProduct_mulVec_comm_of_isHermitian hHerm r₀ (Ψ' *ᵥ z₀),
        dotProduct_comm]
    have hz2 : (A *ᵥ μ') ⬝ᵥ z₀ = z₀ ⬝ᵥ (A *ᵥ μ') := dotProduct_comm _ _
    rw [hz1, hz2, dotProduct_sub, dotProduct_smul, nsmul_eq_mul]
    ring
  have htotal := (hterm1.add hterm2).add hterm3
  refine htotal.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [Ψ])
    |>.congr_deriv ?_
  rw [marginalMAPObjectiveGrad_apply]
  ring

/-- Partial derivative of `marginalMAPObjective` with respect to the `i`-th hyperparameter
coordinate `θ i`. -/
theorem hasDerivAt_marginalMAPObjective_update {K : ℕ}
    [Fintype m] [DecidableEq m] [Fintype n]
    (πHyp : (Fin K → ℝ) → ℝ) {πHyp_i' : ℝ} (A : Matrix m n ℝ)
    (μ : (Fin K → ℝ) → n → ℝ) {μ_i' : n → ℝ}
    (Q : (Fin K → ℝ) → Matrix n n ℝ) {Q_i' : Matrix n n ℝ}
    (R : (Fin K → ℝ) → Matrix m m ℝ) {R_i' : Matrix m m ℝ}
    (d : m → ℝ) (θ : Fin K → ℝ) (i : Fin K)
    (hπpos : 0 < πHyp θ) (hQpd : (Q θ).PosSemidef) (hRpd : (R θ).PosDef)
    (hπ : HasDerivAt (fun t ↦ πHyp (Function.update θ i t)) πHyp_i' (θ i))
    (hμ : HasDerivAt (fun t ↦ μ (Function.update θ i t)) μ_i' (θ i))
    (hQ : HasDerivAt (fun t ↦ Q (Function.update θ i t)) Q_i' (θ i))
    (hR : HasDerivAt (fun t ↦ R (Function.update θ i t)) R_i' (θ i)) :
    HasDerivAt
      (fun t ↦ marginalMAPObjective (πHyp (Function.update θ i t)) A
        (μ (Function.update θ i t)) (Q (Function.update θ i t)) (R (Function.update θ i t)) d)
      (marginalMAPObjectiveGrad (πHyp θ) πHyp_i' A (μ θ) μ_i'
        (marginalCovariance A (Q θ) (R θ)) (A * Q_i' * Aᵀ + R_i') d) (θ i) := by
  have h := hasDerivAt_marginalMAPObjective A d
    (by simpa [Function.update_eq_self] using hπpos)
    (by simpa [Function.update_eq_self] using hQpd)
    (by simpa [Function.update_eq_self] using hRpd)
    hπ hμ hQ hR
  simpa [Function.update_eq_self] using h

end MarginalMAPDeriv

end MarginalMAP

/-! ### 5. Concrete Non-Diagonal `2 × 2` Positive-Definite Witness -/

section Witness

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Concrete non-diagonal `2 × 2` positive-definite prior and noise covariances
`Q = Matrix.of ![![2, 1], ![1, 2]]` and `R = Matrix.of ![![3, 1], ![1, 2]]` together with forward
operator `A = Matrix.of ![![1, 2], ![0, 1]]` and smooth hyperparameter curves on `Fin 2`, jointly
verifying non-diagonality, positive definiteness, exact Gaussian marginalization, and
`hasDerivAt_marginalMAPObjective`. -/
theorem exists_finTwo_nonDiagonal_marginalPosterior_witness :
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 2]]
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μPath : ℝ → Fin 2 → ℝ := fun t ↦ ![1 + t, 2 - t]
    let QPath : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Q₀ + t • I₂
    let RPath : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ R₀ + t • I₂
    let πPath : ℝ → ℝ := fun t ↦ gammaHyperprior (1 : ℝ) ![1 + t, 2]
    let d₀ : Fin 2 → ℝ := ![3, 1]
    Q₀ 0 1 ≠ 0 ∧ R₀ 0 1 ≠ 0 ∧ A₀ 0 1 ≠ 0 ∧
      Q₀.PosDef ∧ R₀.PosDef ∧ (marginalCovariance A₀ Q₀ R₀).PosDef ∧
      (∫ s : Fin 2 → ℝ, jointLikelihoodPrior (πPath 0) A₀ (μPath 0) Q₀ R₀ d₀ s) =
        marginalLikelihoodPrior (πPath 0) A₀ (μPath 0) Q₀ R₀ d₀ ∧
      HasDerivAt
        (fun t ↦ marginalMAPObjective (πPath t) A₀ (μPath t) (QPath t) (RPath t) d₀)
        (marginalMAPObjectiveGrad (πPath 0) (-πPath 0) A₀ (μPath 0) ![1, -1]
          (marginalCovariance A₀ Q₀ R₀) (A₀ * I₂ * A₀ᵀ + I₂) d₀) 0 := by
  set Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  set R₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 2]]
  set A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
  set I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set μPath : ℝ → Fin 2 → ℝ := fun t ↦ ![1 + t, 2 - t]
  set QPath : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Q₀ + t • I₂
  set RPath : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ R₀ + t • I₂
  set πPath : ℝ → ℝ := fun t ↦ gammaHyperprior (1 : ℝ) ![1 + t, 2]
  set d₀ : Fin 2 → ℝ := ![3, 1]
  have hQ₀ : Q₀.PosDef := by
    let U₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    have hD₁ : (Matrix.diagonal (![1, 1] : Fin 2 → ℝ)).PosDef :=
      Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hpd := hD₁.add_conjTranspose_mul_posSemidef_mul
      (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).posSemidef U₁
    have heq : Matrix.diagonal (![1, 1] : Fin 2 → ℝ) +
        U₁ᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * U₁ = Q₀ := by
      rw [Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U₁, Q₀, Matrix.mul_apply] <;> norm_num
    rwa [heq] at hpd
  have hR₀ : R₀.PosDef := by
    let U₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    have hD₂ : (Matrix.diagonal (![2, 1] : Fin 2 → ℝ)).PosDef :=
      Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hpd := hD₂.add_conjTranspose_mul_posSemidef_mul
      (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).posSemidef U₂
    have heq : Matrix.diagonal (![2, 1] : Fin 2 → ℝ) +
        U₂ᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * U₂ = R₀ := by
      rw [Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U₂, R₀, Matrix.mul_apply] <;> norm_num
    rwa [heq] at hpd
  have hΨ₀ : (marginalCovariance A₀ Q₀ R₀).PosDef :=
    posDef_marginalCovariance_of_posDef hQ₀ hR₀
  have hπ : HasDerivAt πPath (-πPath 0) 0 := by
    have hθ : HasDerivAt (fun t : ℝ ↦ (![1 + t, 2] : Fin 2 → ℝ)) ![1, 0] 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa using (hasDerivAt_id' (0 : ℝ)).const_add 1
      · simpa using hasDerivAt_const (0 : ℝ) (2 : ℝ)
    refine (hasDerivAt_gammaHyperprior 1 hθ).congr_deriv ?_
    simp [πPath, Fin.sum_univ_two]
  have hμ : HasDerivAt μPath ![1, -1] 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [μPath] using (hasDerivAt_id' (0 : ℝ)).const_add 1
    · simpa [μPath, sub_eq_add_neg] using ((hasDerivAt_id' (0 : ℝ)).neg).const_add 2
  have hQ : HasDerivAt QPath I₂ 0 := by
    simpa [QPath, one_smul] using
      HasDerivAt.const_add Q₀ ((hasDerivAt_id' (0 : ℝ)).smul_const I₂)
  have hR : HasDerivAt RPath I₂ 0 := by
    simpa [RPath, one_smul] using
      HasDerivAt.const_add R₀ ((hasDerivAt_id' (0 : ℝ)).smul_const I₂)
  have hQ0_eq : QPath 0 = Q₀ := by simp [QPath]
  have hR0_eq : RPath 0 = R₀ := by simp [RPath]
  have hderiv := hasDerivAt_marginalMAPObjective (πHyp := πPath) A₀ (μ := μPath)
    (Q := QPath) (R := RPath) d₀ (gammaHyperprior_pos 1 _)
    (hQ0_eq ▸ hQ₀.posSemidef) (hR0_eq ▸ hR₀) hπ hμ hQ hR
  rw [hQ0_eq, hR0_eq] at hderiv
  refine ⟨by norm_num [Q₀], by norm_num [R₀], by norm_num [A₀], hQ₀, hR₀, hΨ₀,
    integral_jointLikelihoodPrior_eq_marginal (πPath 0) A₀ (μPath 0) hQ₀ hR₀ d₀, hderiv⟩

end Witness

end

end Papers.arxiv_2412_02773
