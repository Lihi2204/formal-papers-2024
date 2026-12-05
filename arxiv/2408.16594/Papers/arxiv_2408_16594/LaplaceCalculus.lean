module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Flock, Y Dong, F Uribe, O Zahm,
   "Continuous Gaussian mixture solution for linear Bayesian inversion with application to
   Laplace priors", arXiv:2408.16594, https://arxiv.org/abs/2408.16594, DOI:
   https://doi.org/10.1088/1361-6420/add6cf. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Calculus.Deriv.Inv
import PaperLib.Statistics.Bayesian.RidgePrecision
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Laplace Prior Mixture Formulas, Log Posterior Mixing Density, Gradient, and Hessian

This module formalizes Section 3.1 (Equations `(16)`--`(18)`) and Appendix C.1 (Equations
`(32)`--`(33)` and the Hessian formula) of Flock, Dong, Uribe, and Zahm (`arXiv:2408.16594v7`)
under standard Lean axioms:

1. **Product-form Laplace prior and exponential mixing density (`Section 3.1`)**:
   Defines the unnormalized and normalized product-form Laplace prior densities
   `laplacePriorUnnorm` and `laplacePriorDensity`, the exponential mixing rate
   `expMixingRate δ i = δ i ^ 2 / 2`, the product-form exponential mixing density
   `expMixingDensity`, and the unnormalized Laplace posterior density `laplacePosteriorUnnorm`.
2. **Exact log posterior mixing density (`Appendix C.1`, Equation `(32)`)**:
   Defines the whitened Gram matrix
   `whitenedGram A Sigma_obs w = Λ_w^{1/2} Aᵀ Sigma_obs⁻¹ A Λ_w^{1/2} + I_d`
   and unnormalized log posterior mixing density `logPosteriorMixingUnnorm`, proves positive
   definiteness of `whitenedGram A Sigma_obs w` for `Sigma_obs.PosDef`, and
   establishes the exact determinant and quadratic-form identities connecting Proposition 3's
   precision matrix `Aᵀ Sigma_obs⁻¹ A + Λ_w⁻¹` to `whitenedGram A Sigma_obs w`.
3. **Exact coordinate gradient and Hessian (`Appendix C.1`, Equation `(33)`)**:
   Derives the exact first and second partial derivatives of `logPosteriorMixingUnnorm` both in
   the capacitance-matrix formulation (`(Aᵀ Sigma_obs⁻¹ A)⁻¹ + Λ_w`, when `Aᵀ Sigma_obs⁻¹ A` is
   positive definite) and in the general posterior covariance formulation
   `Σ(w) = (Aᵀ Sigma_obs⁻¹ A + Λ_w⁻¹)⁻¹` (valid for arbitrary forward operators `A`).
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2408_16594

section LaplacePriorFormulation

/-- Exponential scale-mixture rate parameter $\lambda_i = \delta_i^2 / 2$ for a Laplace prior
with rate $\delta_i > 0$ (Section 3.1, Equation `(18)`). -/
def expMixingRate {d : Type*} (δ : d → ℝ) (i : d) : ℝ :=
  (δ i) ^ 2 / 2

/-- Unfolding lemma for `expMixingRate`. -/
theorem expMixingRate_def {d : Type*} (δ : d → ℝ) (i : d) :
    expMixingRate δ i = (δ i) ^ 2 / 2 := by
  unfold expMixingRate
  rfl

variable {m d : Type*} [Fintype m] [Fintype d]

/-- Unnormalized product-form Laplace prior density
$\exp(-\sum_{i=1}^d \delta_i |x_i|)$ from Section 3.1, Equation `(16)`. -/
def laplacePriorUnnorm (δ : d → ℝ) (x : d → ℝ) : ℝ :=
  Real.exp (-∑ i, δ i * |x i|)

/-- Unfolding lemma for `laplacePriorUnnorm`. -/
theorem laplacePriorUnnorm_def (δ : d → ℝ) (x : d → ℝ) :
    laplacePriorUnnorm δ x = Real.exp (-∑ i, δ i * |x i|) := by
  unfold laplacePriorUnnorm
  rfl

/-- Normalized product-form Laplace prior density
$\prod_{i=1}^d \frac{\delta_i}{2} \exp(-\delta_i |x_i|)$ from Section 3.1. -/
def laplacePriorDensity (δ : d → ℝ) (x : d → ℝ) : ℝ :=
  ∏ i, (δ i / 2) * Real.exp (-δ i * |x i|)

/-- Unfolding lemma for `laplacePriorDensity`. -/
theorem laplacePriorDensity_def (δ : d → ℝ) (x : d → ℝ) :
    laplacePriorDensity δ x = ∏ i, (δ i / 2) * Real.exp (-δ i * |x i|) := by
  unfold laplacePriorDensity
  rfl

/-- Unnormalized product-form exponential mixing density
$\exp(-\sum_{i=1}^d \lambda_i w_i)$ from Section 3.1, Equation `(18)`. -/
def expMixingUnnorm (lam : d → ℝ) (w : d → ℝ) : ℝ :=
  Real.exp (-∑ i, lam i * w i)

/-- Unfolding lemma for `expMixingUnnorm`. -/
theorem expMixingUnnorm_def (lam : d → ℝ) (w : d → ℝ) :
    expMixingUnnorm lam w = Real.exp (-∑ i, lam i * w i) := by
  unfold expMixingUnnorm
  rfl

/-- Normalized product-form exponential mixing density
$\prod_{i=1}^d \lambda_i \exp(-\lambda_i w_i)$ on $w \in \mathbb{R}_{>0}^d$. -/
def expMixingDensity (lam : d → ℝ) (w : d → ℝ) : ℝ :=
  ∏ i, lam i * Real.exp (-lam i * w i)

/-- Unfolding lemma for `expMixingDensity`. -/
theorem expMixingDensity_def (lam : d → ℝ) (w : d → ℝ) :
    expMixingDensity lam w = ∏ i, lam i * Real.exp (-lam i * w i) := by
  unfold expMixingDensity
  rfl

/-- Unnormalized posterior density
$\exp(-\frac{1}{2} \|A x - y\|_{\Sigma_{\mathrm{obs}}^{-1}}^2) \exp(-\sum_{i=1}^d \delta_i |x_i|)$
under a linear-Gaussian likelihood and product-form Laplace prior
(Section 3.1, Equation `(17)`). -/
def laplacePosteriorUnnorm [DecidableEq m] (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ)
    (y : m → ℝ) (δ : d → ℝ) (x : d → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ((A *ᵥ x - y) ⬝ᵥ (Sigma_obs⁻¹ *ᵥ (A *ᵥ x - y)))) *
    laplacePriorUnnorm δ x

/-- Unfolding lemma for `laplacePosteriorUnnorm`. -/
theorem laplacePosteriorUnnorm_def [DecidableEq m] (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ)
    (y : m → ℝ) (δ : d → ℝ) (x : d → ℝ) :
    laplacePosteriorUnnorm A Sigma_obs y δ x =
      Real.exp (-(1 / 2 : ℝ) * ((A *ᵥ x - y) ⬝ᵥ (Sigma_obs⁻¹ *ᵥ (A *ᵥ x - y)))) *
        laplacePriorUnnorm δ x := by
  unfold laplacePosteriorUnnorm
  rfl

/-- The normalized product-form Laplace prior density factors as the strictly positive normalizing
constant $\prod_{i=1}^d (\delta_i / 2) > 0$ times `laplacePriorUnnorm δ x` when $\delta_i > 0$. -/
theorem laplacePriorDensity_eq_const_mul_unnorm {δ : d → ℝ} (hδ : ∀ i, 0 < δ i) (x : d → ℝ) :
    laplacePriorDensity δ x = (∏ i, δ i / 2) * laplacePriorUnnorm δ x ∧ 0 < ∏ i, δ i / 2 := by
  refine ⟨?_, Finset.prod_pos fun i _ ↦ half_pos (hδ i)⟩
  rw [laplacePriorDensity_def, laplacePriorUnnorm_def, Finset.prod_mul_distrib, ← Real.exp_sum]
  simp only [neg_mul, Finset.sum_neg_distrib]

/-- The normalized product-form exponential mixing density factors as
$\prod_{i=1}^d \lambda_i$ times `expMixingUnnorm lam w`. -/
theorem expMixingDensity_eq_const_mul_unnorm (lam : d → ℝ) (w : d → ℝ) :
    expMixingDensity lam w = (∏ i, lam i) * expMixingUnnorm lam w := by
  rw [expMixingDensity_def, expMixingUnnorm_def, Finset.prod_mul_distrib, ← Real.exp_sum]
  simp only [neg_mul, Finset.sum_neg_distrib]

/-- When every Laplace rate parameter $\delta_i$ is strictly positive, the product of induced
exponential mixing rates $\prod_{i=1}^d (\delta_i^2 / 2)$ is strictly positive. -/
theorem prod_expMixingRate_pos {δ : d → ℝ} (hδ : ∀ i, 0 < δ i) :
    0 < ∏ i, expMixingRate δ i :=
  Finset.prod_pos fun i _ ↦ by
    rw [expMixingRate_def]
    exact half_pos (sq_pos_of_pos (hδ i))

end LaplacePriorFormulation

section WhitenedGramAndLogMixing

/-- Diagonal square-root matrix
$\Lambda_w^{1/2} := \mathrm{diag}(\sqrt{w_1}, \dots, \sqrt{w_d})$. -/
def sqrtDiag {d : Type*} [DecidableEq d] (w : d → ℝ) : Matrix d d ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (w i))

/-- Unfolding lemma for `sqrtDiag`. -/
theorem sqrtDiag_def {d : Type*} [DecidableEq d] (w : d → ℝ) :
    sqrtDiag w = Matrix.diagonal (fun i ↦ Real.sqrt (w i)) := by
  unfold sqrtDiag
  rfl

/-- Entrywise evaluation of `sqrtDiag`. -/
@[simp]
theorem sqrtDiag_apply {d : Type*} [DecidableEq d] (w : d → ℝ) (i j : d) :
    sqrtDiag w i j = Matrix.diagonal (fun k ↦ Real.sqrt (w k)) i j := by
  unfold sqrtDiag
  rfl

section ObsGramAndProj

variable {m d : Type*} [Fintype m] [DecidableEq m]

/-- Observation-weighted Gram matrix $\hat{A} := A^\top \Sigma_{\mathrm{obs}}^{-1} A$. -/
def gramObs (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) : Matrix d d ℝ :=
  Aᵀ * Sigma_obs⁻¹ * A

/-- Unfolding lemma for `gramObs`. -/
theorem gramObs_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) :
    gramObs A Sigma_obs = Aᵀ * Sigma_obs⁻¹ * A := by
  unfold gramObs
  rfl

/-- Entrywise evaluation of `gramObs`. -/
@[simp]
theorem gramObs_apply (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (i j : d) :
    gramObs A Sigma_obs i j = (Aᵀ * Sigma_obs⁻¹ * A) i j := by
  unfold gramObs
  rfl

/-- Observation-weighted back-projected data vector
$\tilde{y} := A^\top \Sigma_{\mathrm{obs}}^{-1} y$. -/
def projObs (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ) : d → ℝ :=
  Aᵀ *ᵥ (Sigma_obs⁻¹ *ᵥ y)

/-- Unfolding lemma for `projObs`. -/
theorem projObs_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ) :
    projObs A Sigma_obs y = Aᵀ *ᵥ (Sigma_obs⁻¹ *ᵥ y) := by
  unfold projObs
  rfl

/-- Coordinate evaluation of `projObs`. -/
@[simp]
theorem projObs_apply (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ) (i : d) :
    projObs A Sigma_obs y i = (Aᵀ *ᵥ (Sigma_obs⁻¹ *ᵥ y)) i := by
  unfold projObs
  rfl

/-- When $\Sigma_{\mathrm{obs}}$ is positive definite, the observation-weighted Gram matrix
$\hat{A} = A^\top \Sigma_{\mathrm{obs}}^{-1} A$ is positive semidefinite. -/
theorem gramObs_posSemidef [Finite d] (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) :
    (gramObs A Sigma_obs).PosSemidef := by
  rw [gramObs_def]
  have h := hSigma.inv.posSemidef.conjTranspose_mul_mul_same A
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

end ObsGramAndProj

private lemma posDef_isSymm {n : Type*} {M : Matrix n n ℝ} (hM : M.PosDef) :
    M.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1

private lemma posDef_isUnit_det {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr hM.det_pos.ne'

private lemma diagonal_update_eq_add_single {n : Type*} [DecidableEq n]
    (f : n → ℝ) (i : n) (v : ℝ) :
    Matrix.diagonal (Function.update f i v) =
      Matrix.diagonal f + Matrix.single i i (v - f i) := by
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.single_apply, Function.update_apply]
  by_cases ha : a = i <;> by_cases hb : b = i
  · subst ha hb; simp
  · subst ha; simp [Ne.symm hb]
  · subst hb; simp [ha, Ne.symm ha]
  · simp [ha, Ne.symm ha, Ne.symm hb]

variable {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]

/-- Whitened Gram matrix
$W(w) := \Lambda_w^{1/2} A^\top \Sigma_{\mathrm{obs}}^{-1} A \Lambda_w^{1/2} + I_d$
from Appendix C.1, Equation `(32)`. -/
def whitenedGram (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (w : d → ℝ) : Matrix d d ℝ :=
  sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w + 1

/-- Unfolding lemma for `whitenedGram`. -/
theorem whitenedGram_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (w : d → ℝ) :
    whitenedGram A Sigma_obs w = sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w + 1 := by
  unfold whitenedGram
  rfl

/-- Entrywise evaluation of `whitenedGram`. -/
@[simp]
theorem whitenedGram_apply (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (w : d → ℝ) (i j : d) :
    whitenedGram A Sigma_obs w i j =
      (sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w + 1) i j := by
  unfold whitenedGram
  rfl

/-- Unnormalized log posterior mixing density for a product-form Laplace prior
(Appendix C.1, Equation `(32)`, omitting the additive normalizing constant $-\log c_{W|Y=y}$). -/
def logPosteriorMixingUnnorm (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ)
    (lam : d → ℝ) (w : d → ℝ) : ℝ :=
  -∑ i, lam i * w i - (1 / 2 : ℝ) * Real.log (whitenedGram A Sigma_obs w).det +
    (1 / 2 : ℝ) *
      ((sqrtDiag w *ᵥ projObs A Sigma_obs y) ⬝ᵥ
        ((whitenedGram A Sigma_obs w)⁻¹ *ᵥ (sqrtDiag w *ᵥ projObs A Sigma_obs y)))

/-- Unfolding lemma for `logPosteriorMixingUnnorm`. -/
theorem logPosteriorMixingUnnorm_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ)
    (lam : d → ℝ) (w : d → ℝ) :
    logPosteriorMixingUnnorm A Sigma_obs y lam w =
      -∑ i, lam i * w i - (1 / 2 : ℝ) * Real.log (whitenedGram A Sigma_obs w).det +
        (1 / 2 : ℝ) *
          ((sqrtDiag w *ᵥ projObs A Sigma_obs y) ⬝ᵥ
            ((whitenedGram A Sigma_obs w)⁻¹ *ᵥ (sqrtDiag w *ᵥ projObs A Sigma_obs y))) := by
  unfold logPosteriorMixingUnnorm
  rfl

/-- For $\Sigma_{\mathrm{obs}} \succ 0$, the whitened Gram matrix
$\Lambda_w^{1/2} A^\top \Sigma_{\mathrm{obs}}^{-1} A \Lambda_w^{1/2} + I_d$ is positive
definite for every $w : d \to \mathbb{R}$. -/
theorem whitenedGram_posDef (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) (w : d → ℝ) :
    (whitenedGram A Sigma_obs w).PosDef := by
  rw [whitenedGram_def, add_comm]
  have hS_symm : (sqrtDiag w)ᴴ = sqrtDiag w := by
    rw [sqrtDiag_def, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isSymm_diagonal _
  have hconj : (sqrtDiag w * gramObs A Sigma_obs * sqrtDiag w).PosSemidef := by
    have h := (gramObs_posSemidef A hSigma).conjTranspose_mul_mul_same (sqrtDiag w)
    rw [hS_symm] at h
    exact h
  exact Matrix.PosDef.one.add_posSemidef hconj

/-- For $\Sigma_{\mathrm{obs}} \succ 0$, the whitened Gram matrix has strictly positive
determinant for every $w : d \to \mathbb{R}$. -/
theorem det_whitenedGram_pos (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) (w : d → ℝ) :
    0 < (whitenedGram A Sigma_obs w).det :=
  (whitenedGram_posDef A hSigma w).det_pos

private lemma sqrtDiag_mul_sqrtDiag {w : d → ℝ} (hw : ∀ i, 0 ≤ w i) :
    sqrtDiag w * sqrtDiag w = Matrix.diagonal w := by
  rw [sqrtDiag_def]
  ext i j
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij; exact Real.mul_self_sqrt (hw i)
  · rfl

private lemma sqrtDiag_mul_inv_mul_sqrtDiag {w : d → ℝ} (hw : ∀ i, 0 < w i) :
    sqrtDiag w * Matrix.diagonal (fun i ↦ (w i)⁻¹) * sqrtDiag w = 1 := by
  rw [sqrtDiag_def]
  ext i j
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    calc
      Real.sqrt (w i) * (w i)⁻¹ * Real.sqrt (w i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (w i)⁻¹ := by ring
      _ = w i * (w i)⁻¹ := by rw [Real.mul_self_sqrt (hw i).le]
      _ = 1 := mul_inv_cancel₀ (hw i).ne'
  · simp

private lemma whitenedGram_eq_conj {A : Matrix m d ℝ} {Sigma_obs : Matrix m m ℝ}
    {w : d → ℝ} (hw : ∀ i, 0 < w i) :
    whitenedGram A Sigma_obs w =
      sqrtDiag w * (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹)) * sqrtDiag w := by
  rw [whitenedGram_def, Matrix.mul_add, Matrix.add_mul, sqrtDiag_mul_inv_mul_sqrtDiag hw]

private lemma inv_posteriorPrecision_eq_conj (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) {w : d → ℝ} (hw : ∀ i, 0 < w i) :
    (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹))⁻¹ =
      sqrtDiag w * (whitenedGram A Sigma_obs w)⁻¹ * sqrtDiag w := by
  have hW : (whitenedGram A Sigma_obs w).PosDef := whitenedGram_posDef A hSigma w
  have hS : (sqrtDiag w).PosDef := by
    rw [sqrtDiag_def]
    exact Matrix.PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hw i)
  have hS_unit : IsUnit (sqrtDiag w) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (posDef_isUnit_det hS)
  have hW_inv : whitenedGram A Sigma_obs w * (whitenedGram A Sigma_obs w)⁻¹ = 1 :=
    (whitenedGram A Sigma_obs w).mul_nonsing_inv (posDef_isUnit_det hW)
  have hmul :
      sqrtDiag w * ((gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹)) *
        (sqrtDiag w * (whitenedGram A Sigma_obs w)⁻¹ * sqrtDiag w)) =
      sqrtDiag w * 1 := by
    calc
      sqrtDiag w * ((gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹)) *
          (sqrtDiag w * (whitenedGram A Sigma_obs w)⁻¹ * sqrtDiag w))
        = (sqrtDiag w *
            (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹)) * sqrtDiag w) *
            (whitenedGram A Sigma_obs w)⁻¹ * sqrtDiag w := by
          simp only [Matrix.mul_assoc]
      _ = whitenedGram A Sigma_obs w * (whitenedGram A Sigma_obs w)⁻¹ * sqrtDiag w := by
          rw [← whitenedGram_eq_conj hw]
      _ = sqrtDiag w * 1 := by rw [hW_inv, Matrix.one_mul, Matrix.mul_one]
  exact Matrix.inv_eq_right_inv (hS_unit.mul_left_cancel hmul)

/-- Exact determinant and quadratic-form identities for $w \in \mathbb{R}_{>0}^d$ connecting
Proposition 3's posterior precision
$\Sigma(w)^{-1} = A^\top \Sigma_{\mathrm{obs}}^{-1} A + \Lambda_w^{-1}$ to the whitened Gram
matrix $W(w) = \Lambda_w^{1/2} A^\top \Sigma_{\mathrm{obs}}^{-1} A \Lambda_w^{1/2} + I_d$,
deriving Equation `(32)` (`logPosteriorMixingUnnorm`) directly from Equation `(11)`. -/
theorem posteriorPrecision_det_and_quad_eq_whitenedGram (A : Matrix m d ℝ)
    {Sigma_obs : Matrix m m ℝ} (hSigma : Sigma_obs.PosDef) (y : m → ℝ)
    {w : d → ℝ} (hw : ∀ i, 0 < w i) :
    (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹)).det * (Matrix.diagonal w).det =
        (whitenedGram A Sigma_obs w).det ∧
      (projObs A Sigma_obs y) ⬝ᵥ
          ((gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹))⁻¹ *ᵥ projObs A Sigma_obs y) =
        (sqrtDiag w *ᵥ projObs A Sigma_obs y) ⬝ᵥ
          ((whitenedGram A Sigma_obs w)⁻¹ *ᵥ (sqrtDiag w *ᵥ projObs A Sigma_obs y)) := by
  refine ⟨?_, ?_⟩
  · calc
      (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹)).det * (Matrix.diagonal w).det
        = ((gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹)) * Matrix.diagonal w).det := by
          rw [Matrix.det_mul]
      _ = (gramObs A Sigma_obs * Matrix.diagonal w +
            Matrix.diagonal (fun i ↦ (w i)⁻¹) * Matrix.diagonal w).det := by
          rw [Matrix.add_mul]
      _ = (gramObs A Sigma_obs * (sqrtDiag w * sqrtDiag w) + 1).det := by
          have hinv : Matrix.diagonal (fun i ↦ (w i)⁻¹) * Matrix.diagonal w = 1 := by
            ext i j
            simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with hij
            · subst hij; exact inv_mul_cancel₀ (hw i).ne'
            · rfl
          rw [hinv, sqrtDiag_mul_sqrtDiag fun i ↦ (hw i).le]
      _ = ((gramObs A Sigma_obs * sqrtDiag w) * sqrtDiag w + 1).det := by
          rw [Matrix.mul_assoc]
      _ = (sqrtDiag w * (gramObs A Sigma_obs * sqrtDiag w) + 1).det :=
          Matrix.det_mul_add_one_comm (gramObs A Sigma_obs * sqrtDiag w) (sqrtDiag w)
      _ = (whitenedGram A Sigma_obs w).det := by
          rw [whitenedGram_def, Matrix.mul_assoc]
  · rw [inv_posteriorPrecision_eq_conj A hSigma hw]
    have hsymm : (sqrtDiag w).IsSymm := by
      rw [sqrtDiag_def]
      exact Matrix.isSymm_diagonal _
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq]

end WhitenedGramAndLogMixing

section FullRankGradientAndHessian

variable {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]

/-- Capacitance matrix $C(w) := (A^\top \Sigma_{\mathrm{obs}}^{-1} A)^{-1} + \Lambda_w$ appearing
in the gradient and Hessian formulas of Appendix C.1, Equation `(33)`. -/
def capacitanceMat (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (w : d → ℝ) : Matrix d d ℝ :=
  (gramObs A Sigma_obs)⁻¹ + Matrix.diagonal w

/-- Unfolding lemma for `capacitanceMat`. -/
theorem capacitanceMat_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (w : d → ℝ) :
    capacitanceMat A Sigma_obs w = (gramObs A Sigma_obs)⁻¹ + Matrix.diagonal w := by
  unfold capacitanceMat
  rfl

/-- Entrywise evaluation of `capacitanceMat`. -/
@[simp]
theorem capacitanceMat_apply (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (w : d → ℝ) (i j : d) :
    capacitanceMat A Sigma_obs w i j = ((gramObs A Sigma_obs)⁻¹ + Matrix.diagonal w) i j := by
  unfold capacitanceMat
  rfl

/-- Auxiliary vector
$z(w) := C(w)^{-1} (A^\top \Sigma_{\mathrm{obs}}^{-1} A)^{-1} A^\top \Sigma_{\mathrm{obs}}^{-1} y$
appearing in the gradient and Hessian formulas of Appendix C.1. -/
def zVec (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ) (w : d → ℝ) : d → ℝ :=
  (capacitanceMat A Sigma_obs w)⁻¹ *ᵥ ((gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y)

/-- Unfolding lemma for `zVec`. -/
theorem zVec_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ) (w : d → ℝ) :
    zVec A Sigma_obs y w =
      (capacitanceMat A Sigma_obs w)⁻¹ *ᵥ ((gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y) := by
  unfold zVec
  rfl

/-- Coordinate evaluation of `zVec`. -/
@[simp]
theorem zVec_apply (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ) (w : d → ℝ) (i : d) :
    zVec A Sigma_obs y w i =
      ((capacitanceMat A Sigma_obs w)⁻¹ *ᵥ
        ((gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y)) i := by
  unfold zVec
  rfl

/-- Coordinate partial derivative formula for $\log \pi(w|y)$ from Appendix C.1, Equation `(33)`:
$(\nabla \log \pi(w|y))_i = -\lambda_i - \frac{1}{2} (C(w)^{-1})_{i, i} + \frac{1}{2} z(w)_i^2$. -/
def gradLogPosteriorMixingUnnorm (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ)
    (lam : d → ℝ) (w : d → ℝ) (i : d) : ℝ :=
  -lam i - (1 / 2 : ℝ) * (capacitanceMat A Sigma_obs w)⁻¹ i i +
    (1 / 2 : ℝ) * (zVec A Sigma_obs y w i) ^ 2

/-- Unfolding lemma for `gradLogPosteriorMixingUnnorm`. -/
theorem gradLogPosteriorMixingUnnorm_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ)
    (lam : d → ℝ) (w : d → ℝ) (i : d) :
    gradLogPosteriorMixingUnnorm A Sigma_obs y lam w i =
      -lam i - (1 / 2 : ℝ) * (capacitanceMat A Sigma_obs w)⁻¹ i i +
        (1 / 2 : ℝ) * (zVec A Sigma_obs y w i) ^ 2 := by
  unfold gradLogPosteriorMixingUnnorm
  rfl

/-- For positive definite $\hat{A} = A^\top \Sigma_{\mathrm{obs}}^{-1} A$ and
$w \in \mathbb{R}_{>0}^d$, the capacitance matrix $C(w) = \hat{A}^{-1} + \Lambda_w$ is positive
definite. -/
theorem capacitanceMat_posDef {A : Matrix m d ℝ} {Sigma_obs : Matrix m m ℝ}
    (hAhat : (gramObs A Sigma_obs).PosDef) {w : d → ℝ} (hw : ∀ i, 0 < w i) :
    (capacitanceMat A Sigma_obs w).PosDef := by
  rw [capacitanceMat_def]
  exact hAhat.inv.add (Matrix.PosDef.diagonal hw)

private lemma inv_posteriorPrecision_eq_sub_capacitance {A : Matrix m d ℝ}
    {Sigma_obs : Matrix m m ℝ} (hAhat : (gramObs A Sigma_obs).PosDef)
    {w : d → ℝ} (hw : ∀ i, 0 < w i) :
    (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹))⁻¹ =
      (gramObs A Sigma_obs)⁻¹ -
        (gramObs A Sigma_obs)⁻¹ * (capacitanceMat A Sigma_obs w)⁻¹ * (gramObs A Sigma_obs)⁻¹ := by
  have hC : (capacitanceMat A Sigma_obs w).PosDef := capacitanceMat_posDef hAhat hw
  have hA_mul_inv : gramObs A Sigma_obs * (gramObs A Sigma_obs)⁻¹ = 1 :=
    (gramObs A Sigma_obs).mul_nonsing_inv (posDef_isUnit_det hAhat)
  have hC_mul_inv : capacitanceMat A Sigma_obs w * (capacitanceMat A Sigma_obs w)⁻¹ = 1 :=
    (capacitanceMat A Sigma_obs w).mul_nonsing_inv (posDef_isUnit_det hC)
  have hD_inv_D : Matrix.diagonal (fun i ↦ (w i)⁻¹) * Matrix.diagonal w = 1 := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact inv_mul_cancel₀ (hw i).ne'
    · rfl
  refine Matrix.inv_eq_right_inv ?_
  calc
    (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹)) *
        ((gramObs A Sigma_obs)⁻¹ -
          (gramObs A Sigma_obs)⁻¹ * (capacitanceMat A Sigma_obs w)⁻¹ * (gramObs A Sigma_obs)⁻¹)
      = (1 + Matrix.diagonal (fun i ↦ (w i)⁻¹) * (gramObs A Sigma_obs)⁻¹) -
          (1 + Matrix.diagonal (fun i ↦ (w i)⁻¹) * (gramObs A Sigma_obs)⁻¹) *
            ((capacitanceMat A Sigma_obs w)⁻¹ * (gramObs A Sigma_obs)⁻¹) := by
        simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (gramObs A Sigma_obs), hA_mul_inv, Matrix.one_mul]
    _ = (1 + Matrix.diagonal (fun i ↦ (w i)⁻¹) * (gramObs A Sigma_obs)⁻¹) -
          Matrix.diagonal (fun i ↦ (w i)⁻¹) *
            (capacitanceMat A Sigma_obs w * (capacitanceMat A Sigma_obs w)⁻¹) *
            (gramObs A Sigma_obs)⁻¹ := by
        have hfac :
            1 + Matrix.diagonal (fun i ↦ (w i)⁻¹) * (gramObs A Sigma_obs)⁻¹ =
              Matrix.diagonal (fun i ↦ (w i)⁻¹) * capacitanceMat A Sigma_obs w := by
          rw [capacitanceMat_def, add_comm ((gramObs A Sigma_obs)⁻¹), Matrix.mul_add, hD_inv_D]
        simp only [hfac, Matrix.mul_assoc]
    _ = 1 := by
        rw [hC_mul_inv, Matrix.mul_one, add_sub_cancel_right]

/-- Exact algebraic equivalence between the `whitenedGram` formulation (`eq:log_mix`) and the
`capacitanceMat` formulation when $\hat{A} = A^\top \Sigma_{\mathrm{obs}}^{-1} A \succ 0$ and
$w \in \mathbb{R}_{>0}^d$. -/
theorem whitenedGram_det_and_quad_eq_capacitance (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) (hAhat : (gramObs A Sigma_obs).PosDef) (y : m → ℝ)
    {w : d → ℝ} (hw : ∀ i, 0 < w i) :
    (whitenedGram A Sigma_obs w).det =
        (gramObs A Sigma_obs).det * (capacitanceMat A Sigma_obs w).det ∧
      (sqrtDiag w *ᵥ projObs A Sigma_obs y) ⬝ᵥ
          ((whitenedGram A Sigma_obs w)⁻¹ *ᵥ (sqrtDiag w *ᵥ projObs A Sigma_obs y)) =
        (projObs A Sigma_obs y) ⬝ᵥ ((gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y) -
          ((gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y) ⬝ᵥ
            ((capacitanceMat A Sigma_obs w)⁻¹ *ᵥ
              ((gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y)) := by
  refine ⟨?_, ?_⟩
  · have hA_mul_inv : gramObs A Sigma_obs * (gramObs A Sigma_obs)⁻¹ = 1 :=
      (gramObs A Sigma_obs).mul_nonsing_inv (posDef_isUnit_det hAhat)
    calc
      (whitenedGram A Sigma_obs w).det
        = (sqrtDiag w * (gramObs A Sigma_obs * sqrtDiag w) + 1).det := by
          rw [whitenedGram_def, Matrix.mul_assoc]
      _ = ((gramObs A Sigma_obs * sqrtDiag w) * sqrtDiag w + 1).det :=
          Matrix.det_mul_add_one_comm (sqrtDiag w) (gramObs A Sigma_obs * sqrtDiag w)
      _ = (gramObs A Sigma_obs * Matrix.diagonal w + 1).det := by
          rw [Matrix.mul_assoc, sqrtDiag_mul_sqrtDiag fun i ↦ (hw i).le]
      _ = (gramObs A Sigma_obs * capacitanceMat A Sigma_obs w).det := by
          rw [capacitanceMat_def, Matrix.mul_add, hA_mul_inv, add_comm]
      _ = (gramObs A Sigma_obs).det * (capacitanceMat A Sigma_obs w).det :=
          Matrix.det_mul (gramObs A Sigma_obs) (capacitanceMat A Sigma_obs w)
  · rw [← (posteriorPrecision_det_and_quad_eq_whitenedGram A hSigma y hw).2,
      inv_posteriorPrecision_eq_sub_capacitance hAhat hw, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (posDef_isSymm hAhat.inv).eq]

private lemma logPosteriorMixingUnnorm_eq_capacitance (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) (hAhat : (gramObs A Sigma_obs).PosDef) (y : m → ℝ) (lam : d → ℝ)
    {w : d → ℝ} (hw : ∀ i, 0 < w i) :
    logPosteriorMixingUnnorm A Sigma_obs y lam w =
      -∑ i, lam i * w i - (1 / 2 : ℝ) * Real.log (gramObs A Sigma_obs).det -
        (1 / 2 : ℝ) * Real.log (capacitanceMat A Sigma_obs w).det +
        (1 / 2 : ℝ) *
          ((projObs A Sigma_obs y) ⬝ᵥ ((gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y)) -
        (1 / 2 : ℝ) *
          (((gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y) ⬝ᵥ
            ((capacitanceMat A Sigma_obs w)⁻¹ *ᵥ
              ((gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y))) := by
  have heq := whitenedGram_det_and_quad_eq_capacitance A hSigma hAhat y hw
  have hC : (capacitanceMat A Sigma_obs w).PosDef := capacitanceMat_posDef hAhat hw
  rw [logPosteriorMixingUnnorm_def, heq.1, heq.2,
    Real.log_mul hAhat.det_pos.ne' hC.det_pos.ne']
  ring

private lemma capacitanceMat_update (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ)
    (w : d → ℝ) (i : d) (t : ℝ) :
    capacitanceMat A Sigma_obs (Function.update w i t) =
      capacitanceMat A Sigma_obs w + Matrix.single i i (t - w i) := by
  rw [capacitanceMat_def, capacitanceMat_def, diagonal_update_eq_add_single, add_assoc]

private lemma inv_capacitanceMat_update {A : Matrix m d ℝ} {Sigma_obs : Matrix m m ℝ}
    (hAhat : (gramObs A Sigma_obs).PosDef) {w : d → ℝ} (hw : ∀ k, 0 < w k) (i : d)
    {t : ℝ} (ht : 0 < t) :
    (capacitanceMat A Sigma_obs (Function.update w i t))⁻¹ =
      (capacitanceMat A Sigma_obs w)⁻¹ -
        ((t - w i) / (1 + (t - w i) * (capacitanceMat A Sigma_obs w)⁻¹ i i)) •
          Matrix.vecMulVec ((capacitanceMat A Sigma_obs w)⁻¹.col i)
            ((capacitanceMat A Sigma_obs w)⁻¹.row i) := by
  have hC : (capacitanceMat A Sigma_obs w).PosDef := capacitanceMat_posDef hAhat hw
  have hw_upd : ∀ k, 0 < Function.update w i t k := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simpa using ht
    · simpa [hk] using hw k
  have hCt : (capacitanceMat A Sigma_obs (Function.update w i t)).PosDef :=
    capacitanceMat_posDef hAhat hw_upd
  have hdet :
      (capacitanceMat A Sigma_obs (Function.update w i t)).det =
        (capacitanceMat A Sigma_obs w).det *
          (1 + (t - w i) * (capacitanceMat A Sigma_obs w)⁻¹ i i) := by
    rw [capacitanceMat_update]
    exact ProbabilityTheory.det_add_single_eq (posDef_isUnit_det hC) i (t - w i)
  have hden : 1 + (t - w i) * (capacitanceMat A Sigma_obs w)⁻¹ i i ≠ 0 := by
    intro hzero
    have hCt_det := hCt.det_pos
    rw [hdet, hzero, mul_zero] at hCt_det
    exact lt_irrefl 0 hCt_det
  rw [capacitanceMat_update]
  exact ProbabilityTheory.inv_add_single_eq (posDef_isUnit_det hC) i hden

private lemma hasDerivAt_linear_shift (c x₀ : ℝ) :
    HasDerivAt (fun t ↦ 1 + (t - x₀) * c) c x₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
  simpa using (h1.mul_const c).const_add (1 : ℝ)

private lemma hasDerivAt_ratio_shift (c x₀ : ℝ) :
    HasDerivAt (fun t ↦ (t - x₀) / (1 + (t - x₀) * c)) 1 x₀ := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
  have hden : HasDerivAt (fun t ↦ 1 + (t - x₀) * c) c x₀ := hasDerivAt_linear_shift c x₀
  have h := hnum.div hden (by norm_num : (1 + (x₀ - x₀) * c) ≠ 0)
  convert h using 1
  ring

private lemma hasDerivAt_log_shift (c x₀ : ℝ) :
    HasDerivAt (fun t ↦ Real.log (1 + (t - x₀) * c)) c x₀ := by
  have hlin := hasDerivAt_linear_shift c x₀
  have h := hlin.log (by norm_num : (1 + (x₀ - x₀) * c) ≠ 0)
  convert h using 1
  ring

/-- **Exact coordinate partial derivative of $\log \pi(w|y)$ (`Appendix C.1`, Equation `(33)`)**:
when $\hat{A} = A^\top \Sigma_{\mathrm{obs}}^{-1} A \succ 0$ and $w \in \mathbb{R}_{>0}^d$, the
$i$-th partial derivative of `logPosteriorMixingUnnorm` equals
$-\lambda_i - \frac{1}{2} ([(A^\top \Sigma_{\mathrm{obs}}^{-1} A)^{-1} + \Lambda_w]^{-1})_{i, i}
+ \frac{1}{2} z(w)_i^2$. -/
theorem hasDerivAt_logPosteriorMixingUnnorm_coord (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) (hAhat : (gramObs A Sigma_obs).PosDef) (y : m → ℝ) (lam : d → ℝ)
    {w : d → ℝ} (hw : ∀ k, 0 < w k) (i : d) :
    HasDerivAt (fun t ↦ logPosteriorMixingUnnorm A Sigma_obs y lam (Function.update w i t))
      (gradLogPosteriorMixingUnnorm A Sigma_obs y lam w i) (w i) := by
  set P : Matrix d d ℝ := capacitanceMat A Sigma_obs w
  set v : d → ℝ := (gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y
  have hP : P.PosDef := capacitanceMat_posDef hAhat hw
  have hPinvsymm : (capacitanceMat A Sigma_obs w)⁻¹.IsSymm := posDef_isSymm hP.inv
  have hrow : P⁻¹.row i ⬝ᵥ v = zVec A Sigma_obs y w i := rfl
  have hcol : v ⬝ᵥ P⁻¹.col i = zVec A Sigma_obs y w i := by
    change v ⬝ᵥ (capacitanceMat A Sigma_obs w)⁻¹.col i =
      ((capacitanceMat A Sigma_obs w)⁻¹ *ᵥ v) i
    simp only [dotProduct, mulVec, Matrix.col_apply, hPinvsymm.apply, mul_comm]
  have hev :
      (fun t ↦ logPosteriorMixingUnnorm A Sigma_obs y lam (Function.update w i t))
        =ᶠ[nhds (w i)]
      fun t ↦
        (-∑ k ∈ Finset.univ.erase i, lam k * w k -
          (1 / 2 : ℝ) * Real.log (gramObs A Sigma_obs).det -
          (1 / 2 : ℝ) * Real.log P.det +
          (1 / 2 : ℝ) * ((projObs A Sigma_obs y) ⬝ᵥ v) -
          (1 / 2 : ℝ) * (v ⬝ᵥ (P⁻¹ *ᵥ v))) +
        (-lam i * t - (1 / 2 : ℝ) * Real.log (1 + (t - w i) * P⁻¹ i i) +
          (1 / 2 : ℝ) * ((t - w i) / (1 + (t - w i) * P⁻¹ i i)) *
            (zVec A Sigma_obs y w i) ^ 2) := by
    filter_upwards [Ioi_mem_nhds (hw i)] with t (ht : 0 < t)
    have hw_upd : ∀ k, 0 < Function.update w i t k := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simpa using ht
      · simpa [hk] using hw k
    have hCt : (capacitanceMat A Sigma_obs (Function.update w i t)).PosDef :=
      capacitanceMat_posDef hAhat hw_upd
    have hdet :
        (capacitanceMat A Sigma_obs (Function.update w i t)).det =
          P.det * (1 + (t - w i) * P⁻¹ i i) := by
      rw [capacitanceMat_update]
      exact ProbabilityTheory.det_add_single_eq (posDef_isUnit_det hP) i (t - w i)
    have hden_pos : 0 < 1 + (t - w i) * P⁻¹ i i := by
      have hpos : 0 < P.det * (1 + (t - w i) * P⁻¹ i i) := hdet ▸ hCt.det_pos
      exact (mul_pos_iff_of_pos_left hP.det_pos).mp hpos
    have hquad :
        v ⬝ᵥ ((capacitanceMat A Sigma_obs (Function.update w i t))⁻¹ *ᵥ v) =
          v ⬝ᵥ (P⁻¹ *ᵥ v) -
            ((t - w i) / (1 + (t - w i) * P⁻¹ i i)) * (zVec A Sigma_obs y w i) ^ 2 := by
      rw [inv_capacitanceMat_update hAhat hw i ht, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hvmv : Matrix.vecMulVec (P⁻¹.col i) (P⁻¹.row i) *ᵥ v =
          (P⁻¹.row i ⬝ᵥ v) • P⁻¹.col i := by
        ext a
        simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hvmv, hrow, dotProduct_smul, hcol, smul_eq_mul]
      ring
    have hsum : ∑ k, lam k * Function.update w i t k =
        (∑ k ∈ Finset.univ.erase i, lam k * w k) + lam i * t := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [logPosteriorMixingUnnorm_eq_capacitance A hSigma hAhat y lam hw_upd, hdet,
      Real.log_mul hP.det_pos.ne' hden_pos.ne', hquad, hsum]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun t : ℝ ↦ -lam i * t) (-lam i) (w i) := by
    simpa using (hasDerivAt_id (w i)).const_mul (-lam i)
  have h2 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log (1 + (t - w i) * P⁻¹ i i))
      ((1 / 2 : ℝ) * P⁻¹ i i) (w i) :=
    (hasDerivAt_log_shift (P⁻¹ i i) (w i)).const_mul (1 / 2 : ℝ)
  have h3 :
      HasDerivAt
        (fun t ↦
          (1 / 2 : ℝ) * ((t - w i) / (1 + (t - w i) * P⁻¹ i i)) * (zVec A Sigma_obs y w i) ^ 2)
        ((1 / 2 : ℝ) * 1 * (zVec A Sigma_obs y w i) ^ 2) (w i) :=
    ((hasDerivAt_ratio_shift (P⁻¹ i i) (w i)).const_mul (1 / 2 : ℝ)).mul_const _
  have htot := ((h1.sub h2).add h3).const_add
    (-∑ k ∈ Finset.univ.erase i, lam k * w k -
      (1 / 2 : ℝ) * Real.log (gramObs A Sigma_obs).det -
      (1 / 2 : ℝ) * Real.log P.det +
      (1 / 2 : ℝ) * ((projObs A Sigma_obs y) ⬝ᵥ v) -
      (1 / 2 : ℝ) * (v ⬝ᵥ (P⁻¹ *ᵥ v)))
  convert htot using 1
  rw [gradLogPosteriorMixingUnnorm_def]
  ring

/-- **Exact Hessian entry of $\log \pi(w|y)$ (`Appendix C.1`, line 1212)**:
when $\hat{A} = A^\top \Sigma_{\mathrm{obs}}^{-1} A \succ 0$ and $w \in \mathbb{R}_{>0}^d$, the
$(i, j)$ Hessian entry $\partial_{w_j} (\nabla \log \pi(w|y))_i$ equals
$\frac{1}{2} ((C(w)^{-1})_{i, j})^2 - z(w)_i (C(w)^{-1})_{i, j} z(w)_j$. -/
theorem hasDerivAt_gradLogPosteriorMixingUnnorm_coord (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hAhat : (gramObs A Sigma_obs).PosDef) (y : m → ℝ) (lam : d → ℝ)
    {w : d → ℝ} (hw : ∀ k, 0 < w k) (i j : d) :
    HasDerivAt (fun t ↦ gradLogPosteriorMixingUnnorm A Sigma_obs y lam (Function.update w j t) i)
      ((1 / 2 : ℝ) * ((capacitanceMat A Sigma_obs w)⁻¹ i j) ^ 2 -
        zVec A Sigma_obs y w i * (capacitanceMat A Sigma_obs w)⁻¹ i j * zVec A Sigma_obs y w j)
      (w j) := by
  set P : Matrix d d ℝ := capacitanceMat A Sigma_obs w
  set v : d → ℝ := (gramObs A Sigma_obs)⁻¹ *ᵥ projObs A Sigma_obs y
  have hP : P.PosDef := capacitanceMat_posDef hAhat hw
  have hPinvsymm : (capacitanceMat A Sigma_obs w)⁻¹.IsSymm := posDef_isSymm hP.inv
  have hrow : P⁻¹.row j ⬝ᵥ v = zVec A Sigma_obs y w j := rfl
  have hev : (fun t ↦ gradLogPosteriorMixingUnnorm A Sigma_obs y lam (Function.update w j t) i)
      =ᶠ[nhds (w j)]
      fun t ↦
        -lam i -
          (1 / 2 : ℝ) * (P⁻¹ i i - ((t - w j) / (1 + (t - w j) * P⁻¹ j j)) * (P⁻¹ i j) ^ 2) +
          (1 / 2 : ℝ) *
            (zVec A Sigma_obs y w i -
              ((t - w j) / (1 + (t - w j) * P⁻¹ j j)) * P⁻¹ i j * zVec A Sigma_obs y w j) ^ 2 := by
    filter_upwards [Ioi_mem_nhds (hw j)] with t (ht : 0 < t)
    have hinv_t := inv_capacitanceMat_update hAhat hw j ht
    have hdiag : (capacitanceMat A Sigma_obs (Function.update w j t))⁻¹ i i =
        P⁻¹ i i - ((t - w j) / (1 + (t - w j) * P⁻¹ j j)) * (P⁻¹ i j) ^ 2 := by
      rw [hinv_t]
      dsimp only [P]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply,
        Matrix.row_apply, smul_eq_mul, hPinvsymm.apply j i]
      ring
    have hz_t : zVec A Sigma_obs y (Function.update w j t) i =
        zVec A Sigma_obs y w i -
          ((t - w j) / (1 + (t - w j) * P⁻¹ j j)) * P⁻¹ i j * zVec A Sigma_obs y w j := by
      change ((capacitanceMat A Sigma_obs (Function.update w j t))⁻¹ *ᵥ v) i =
        (P⁻¹ *ᵥ v) i - ((t - w j) / (1 + (t - w j) * P⁻¹ j j)) * P⁻¹ i j * (P⁻¹ *ᵥ v) j
      have hrow' : P⁻¹.row j ⬝ᵥ v = (P⁻¹ *ᵥ v) j := rfl
      rw [hinv_t, Matrix.sub_mulVec, Matrix.smul_mulVec]
      have hvmv : (Matrix.vecMulVec (P⁻¹.col j) (P⁻¹.row j) *ᵥ v) i =
          P⁻¹ i j * (P⁻¹ *ᵥ v) j := by
        rw [← hrow']
        simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.col_apply,
          Matrix.row_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hvmv]
      ring
    rw [gradLogPosteriorMixingUnnorm_def, hdiag, hz_t]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hr := hasDerivAt_ratio_shift (P⁻¹ j j) (w j)
  have hdiag_deriv :
      HasDerivAt
        (fun t ↦
          (1 / 2 : ℝ) * (P⁻¹ i i - ((t - w j) / (1 + (t - w j) * P⁻¹ j j)) * (P⁻¹ i j) ^ 2))
        ((1 / 2 : ℝ) * (0 - 1 * (P⁻¹ i j) ^ 2)) (w j) := by
    convert ((hr.mul_const ((P⁻¹ i j) ^ 2)).const_sub (P⁻¹ i i)).const_mul (1 / 2 : ℝ) using 1
    ring
  have hz_linear :
      HasDerivAt
        (fun t ↦ zVec A Sigma_obs y w i -
          ((t - w j) / (1 + (t - w j) * P⁻¹ j j)) * P⁻¹ i j * zVec A Sigma_obs y w j)
        (0 - 1 * P⁻¹ i j * zVec A Sigma_obs y w j) (w j) := by
    convert ((hr.mul_const (P⁻¹ i j)).mul_const (zVec A Sigma_obs y w j)).const_sub
      (zVec A Sigma_obs y w i) using 1
    ring
  have hz_sq_deriv :
      HasDerivAt
        (fun t ↦ (1 / 2 : ℝ) *
          (zVec A Sigma_obs y w i -
            ((t - w j) / (1 + (t - w j) * P⁻¹ j j)) * P⁻¹ i j * zVec A Sigma_obs y w j) ^ 2)
        ((1 / 2 : ℝ) *
          (2 * (zVec A Sigma_obs y w i -
              ((w j - w j) / (1 + (w j - w j) * P⁻¹ j j)) * P⁻¹ i j *
                zVec A Sigma_obs y w j) ^ 1 *
            (0 - 1 * P⁻¹ i j * zVec A Sigma_obs y w j))) (w j) :=
    (hz_linear.pow 2).const_mul (1 / 2 : ℝ)
  have htot := ((hasDerivAt_const (w j) (-lam i)).sub hdiag_deriv).add hz_sq_deriv
  convert htot using 1
  ring

end FullRankGradientAndHessian

section GeneralRankPosDef

private lemma posteriorPrecision_posDef {m d : Type*} [Fintype m] [Finite d]
    [DecidableEq m] [DecidableEq d] (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) {w : d → ℝ} (hw : ∀ k, 0 < w k) :
    (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).PosDef :=
  (Matrix.PosDef.diagonal fun k ↦ inv_pos.mpr (hw k)).posSemidef_add (gramObs_posSemidef A hSigma)

end GeneralRankPosDef

section GeneralRankGradientAndHessian

variable {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]

/-- Posterior component covariance
$\Sigma(w) := (A^\top \Sigma_{\mathrm{obs}}^{-1} A + \Lambda_w^{-1})^{-1}$ from Proposition 3,
Equation `(9)`, valid for arbitrary forward operators $A$ and $w \in \mathbb{R}_{>0}^d$. -/
def posteriorCov (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (w : d → ℝ) : Matrix d d ℝ :=
  (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹))⁻¹

/-- Unfolding lemma for `posteriorCov`. -/
theorem posteriorCov_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (w : d → ℝ) :
    posteriorCov A Sigma_obs w = (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (w i)⁻¹))⁻¹ := by
  unfold posteriorCov
  rfl

/-- Entrywise evaluation of `posteriorCov`. -/
@[simp]
theorem posteriorCov_apply (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (w : d → ℝ) (i j : d) :
    posteriorCov A Sigma_obs w i j =
      ((gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹))⁻¹) i j := by
  unfold posteriorCov
  rfl

/-- Posterior component mean $\mu(w, y) := \Sigma(w) A^\top \Sigma_{\mathrm{obs}}^{-1} y$
from Proposition 3, Equation `(10)`, for zero prior mean $\mu_0(w) = 0$. -/
def posteriorMean (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ) (w : d → ℝ) : d → ℝ :=
  posteriorCov A Sigma_obs w *ᵥ projObs A Sigma_obs y

/-- Unfolding lemma for `posteriorMean`. -/
theorem posteriorMean_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ) (w : d → ℝ) :
    posteriorMean A Sigma_obs y w = posteriorCov A Sigma_obs w *ᵥ projObs A Sigma_obs y := by
  unfold posteriorMean
  rfl

/-- Coordinate evaluation of `posteriorMean`. -/
@[simp]
theorem posteriorMean_apply (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ) (w : d → ℝ)
    (i : d) :
    posteriorMean A Sigma_obs y w i = (posteriorCov A Sigma_obs w *ᵥ projObs A Sigma_obs y) i := by
  unfold posteriorMean
  rfl

/-- General-$A$ coordinate partial derivative of $\log \pi(w|y)$ in terms of $\Sigma(w)$ and
$\mu(w, y)$ (no invertibility assumption on $A^\top \Sigma_{\mathrm{obs}}^{-1} A$ required). -/
def gradLogPosteriorMixingUnnormGeneral (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ)
    (lam : d → ℝ) (w : d → ℝ) (i : d) : ℝ :=
  -lam i - 1 / (2 * w i) +
    (posteriorCov A Sigma_obs w i i + (posteriorMean A Sigma_obs y w i) ^ 2) / (2 * (w i) ^ 2)

/-- Unfolding lemma for `gradLogPosteriorMixingUnnormGeneral`. -/
theorem gradLogPosteriorMixingUnnormGeneral_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ)
    (y : m → ℝ) (lam : d → ℝ) (w : d → ℝ) (i : d) :
    gradLogPosteriorMixingUnnormGeneral A Sigma_obs y lam w i =
      -lam i - 1 / (2 * w i) +
        (posteriorCov A Sigma_obs w i i + (posteriorMean A Sigma_obs y w i) ^ 2) /
          (2 * (w i) ^ 2) := by
  unfold gradLogPosteriorMixingUnnormGeneral
  rfl

private lemma logPosteriorMixingUnnorm_eq_general (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) (y : m → ℝ) (lam : d → ℝ) {w : d → ℝ} (hw : ∀ k, 0 < w k) :
    logPosteriorMixingUnnorm A Sigma_obs y lam w =
      -∑ k, lam k * w k -
        (1 / 2 : ℝ) * Real.log (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).det -
        (1 / 2 : ℝ) * ∑ k, Real.log (w k) +
        (1 / 2 : ℝ) *
          ((projObs A Sigma_obs y) ⬝ᵥ (posteriorCov A Sigma_obs w *ᵥ projObs A Sigma_obs y)) := by
  have heq := posteriorPrecision_det_and_quad_eq_whitenedGram A hSigma y hw
  have hQ : (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).PosDef :=
    posteriorPrecision_posDef A hSigma hw
  have hD : (Matrix.diagonal w).PosDef := Matrix.PosDef.diagonal hw
  rw [logPosteriorMixingUnnorm_def, ← heq.1, ← heq.2, posteriorCov_def,
    Real.log_mul hQ.det_pos.ne' hD.det_pos.ne', Matrix.det_diagonal,
    Real.log_prod fun k _ ↦ (hw k).ne']
  ring

private lemma inv_posteriorPrecision_update (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) {w : d → ℝ} (hw : ∀ k, 0 < w k) (j : d) {t : ℝ} (ht : 0 < t) :
    posteriorCov A Sigma_obs (Function.update w j t) =
      posteriorCov A Sigma_obs w -
        ((t⁻¹ - (w j)⁻¹) / (1 + (t⁻¹ - (w j)⁻¹) * posteriorCov A Sigma_obs w j j)) •
          Matrix.vecMulVec ((posteriorCov A Sigma_obs w).col j)
            ((posteriorCov A Sigma_obs w).row j) := by
  have hQ : (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).PosDef :=
    posteriorPrecision_posDef A hSigma hw
  have hQ_unit : IsUnit (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).det :=
    posDef_isUnit_det hQ
  have hw_upd : ∀ k, 0 < Function.update w j t k := fun k ↦ by
    by_cases hk : k = j
    · subst hk; simpa using ht
    · simpa [hk] using hw k
  have hQt :
      (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (Function.update w j t k)⁻¹)).PosDef :=
    posteriorPrecision_posDef A hSigma hw_upd
  have hupd_mat :
      gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (Function.update w j t k)⁻¹) =
        (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)) +
          Matrix.single j j (t⁻¹ - (w j)⁻¹) := by
    have hfun : (fun k ↦ (Function.update w j t k)⁻¹) =
        Function.update (fun k ↦ (w k)⁻¹) j t⁻¹ := by
      ext k
      by_cases hk : k = j <;> simp [hk]
    rw [hfun, diagonal_update_eq_add_single, add_assoc]
  have hdet :
      (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (Function.update w j t k)⁻¹)).det =
        (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).det *
          (1 + (t⁻¹ - (w j)⁻¹) * posteriorCov A Sigma_obs w j j) := by
    rw [hupd_mat, posteriorCov_def]
    exact ProbabilityTheory.det_add_single_eq hQ_unit j (t⁻¹ - (w j)⁻¹)
  have hden : 1 + (t⁻¹ - (w j)⁻¹) * posteriorCov A Sigma_obs w j j ≠ 0 := by
    intro hzero
    have hQt_det := hQt.det_pos
    rw [hdet, hzero, mul_zero] at hQt_det
    exact lt_irrefl 0 hQt_det
  rw [posteriorCov_def, hupd_mat, ProbabilityTheory.inv_add_single_eq hQ_unit j hden,
    ← posteriorCov_def]

private lemma hasDerivAt_inv_shift (c x₀ : ℝ) (hx₀ : x₀ ≠ 0) :
    HasDerivAt (fun t ↦ 1 + (t⁻¹ - x₀⁻¹) * c) (-x₀ ^ (-2 : ℤ) * c) x₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t⁻¹ - x₀⁻¹) (-x₀ ^ (-2 : ℤ)) x₀ :=
    (hasDerivAt_inv hx₀).sub_const x₀⁻¹
  simpa using (h1.mul_const c).const_add (1 : ℝ)

private lemma hasDerivAt_inv_ratio_shift (c x₀ : ℝ) (hx₀ : x₀ ≠ 0) :
    HasDerivAt (fun t ↦ (t⁻¹ - x₀⁻¹) / (1 + (t⁻¹ - x₀⁻¹) * c)) (-x₀ ^ (-2 : ℤ)) x₀ := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t⁻¹ - x₀⁻¹) (-x₀ ^ (-2 : ℤ)) x₀ :=
    (hasDerivAt_inv hx₀).sub_const x₀⁻¹
  have hden := hasDerivAt_inv_shift c x₀ hx₀
  have h := hnum.div hden (by norm_num : (1 + (x₀⁻¹ - x₀⁻¹) * c) ≠ 0)
  convert h using 1
  ring

private lemma hasDerivAt_inv_log_shift (c x₀ : ℝ) (hx₀ : x₀ ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (1 + (t⁻¹ - x₀⁻¹) * c)) (-x₀ ^ (-2 : ℤ) * c) x₀ := by
  have hlin := hasDerivAt_inv_shift c x₀ hx₀
  have h := hlin.log (by norm_num : (1 + (x₀⁻¹ - x₀⁻¹) * c) ≠ 0)
  convert h using 1
  ring

/-- **General-$A$ coordinate partial derivative of $\log \pi(w|y)$**:
without assuming invertibility of $A^\top \Sigma_{\mathrm{obs}}^{-1} A$, for
$\Sigma_{\mathrm{obs}} \succ 0$ and $w \in \mathbb{R}_{>0}^d$,
$\partial_{w_i} \log \pi(w|y) = -\lambda_i - \frac{1}{2 w_i}
+ \frac{\Sigma(w)_{i, i} + \mu(w, y)_i^2}{2 w_i^2}$. -/
theorem hasDerivAt_logPosteriorMixingUnnorm_coord_general (A : Matrix m d ℝ)
    {Sigma_obs : Matrix m m ℝ} (hSigma : Sigma_obs.PosDef) (y : m → ℝ) (lam : d → ℝ)
    {w : d → ℝ} (hw : ∀ k, 0 < w k) (i : d) :
    HasDerivAt (fun t ↦ logPosteriorMixingUnnorm A Sigma_obs y lam (Function.update w i t))
      (gradLogPosteriorMixingUnnormGeneral A Sigma_obs y lam w i) (w i) := by
  set SigmaW : Matrix d d ℝ := posteriorCov A Sigma_obs w
  set ytilde : d → ℝ := projObs A Sigma_obs y
  have hQ : (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).PosDef :=
    posteriorPrecision_posDef A hSigma hw
  have hQ_unit : IsUnit (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).det :=
    posDef_isUnit_det hQ
  have hSigmaWsymm : (posteriorCov A Sigma_obs w).IsSymm := posDef_isSymm hQ.inv
  have hrow : SigmaW.row i ⬝ᵥ ytilde = posteriorMean A Sigma_obs y w i := rfl
  have hcol : ytilde ⬝ᵥ SigmaW.col i = posteriorMean A Sigma_obs y w i := by
    change ytilde ⬝ᵥ (posteriorCov A Sigma_obs w).col i =
      (posteriorCov A Sigma_obs w *ᵥ ytilde) i
    simp only [dotProduct, mulVec, Matrix.col_apply, hSigmaWsymm.apply, mul_comm]
  have hev :
      (fun t ↦ logPosteriorMixingUnnorm A Sigma_obs y lam (Function.update w i t))
        =ᶠ[nhds (w i)]
      fun t ↦
        (-∑ k ∈ Finset.univ.erase i, lam k * w k -
          (1 / 2 : ℝ) * Real.log (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).det -
          (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase i, Real.log (w k) +
          (1 / 2 : ℝ) * (ytilde ⬝ᵥ (SigmaW *ᵥ ytilde))) +
        (-lam i * t -
          (1 / 2 : ℝ) * Real.log (1 + (t⁻¹ - (w i)⁻¹) * SigmaW i i) -
          (1 / 2 : ℝ) * Real.log t -
          (1 / 2 : ℝ) * ((t⁻¹ - (w i)⁻¹) / (1 + (t⁻¹ - (w i)⁻¹) * SigmaW i i)) *
            (posteriorMean A Sigma_obs y w i) ^ 2) := by
    filter_upwards [Ioi_mem_nhds (hw i)] with t (ht : 0 < t)
    have hw_upd : ∀ k, 0 < Function.update w i t k := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simpa using ht
      · simpa [hk] using hw k
    have hQt :
        (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (Function.update w i t k)⁻¹)).PosDef :=
      posteriorPrecision_posDef A hSigma hw_upd
    have hupd_mat :
        gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (Function.update w i t k)⁻¹) =
          (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)) +
            Matrix.single i i (t⁻¹ - (w i)⁻¹) := by
      have hfun : (fun k ↦ (Function.update w i t k)⁻¹) =
          Function.update (fun k ↦ (w k)⁻¹) i t⁻¹ := by
        ext k
        by_cases hk : k = i <;> simp [hk]
      rw [hfun, diagonal_update_eq_add_single, add_assoc]
    have hdet :
        (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (Function.update w i t k)⁻¹)).det =
          (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).det *
            (1 + (t⁻¹ - (w i)⁻¹) * SigmaW i i) := by
      rw [hupd_mat]
      exact ProbabilityTheory.det_add_single_eq hQ_unit i (t⁻¹ - (w i)⁻¹)
    have hden_pos : 0 < 1 + (t⁻¹ - (w i)⁻¹) * SigmaW i i := by
      have hpos :
          0 < (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).det *
            (1 + (t⁻¹ - (w i)⁻¹) * SigmaW i i) := hdet ▸ hQt.det_pos
      exact (mul_pos_iff_of_pos_left hQ.det_pos).mp hpos
    have hquad :
        ytilde ⬝ᵥ (posteriorCov A Sigma_obs (Function.update w i t) *ᵥ ytilde) =
          ytilde ⬝ᵥ (SigmaW *ᵥ ytilde) -
            ((t⁻¹ - (w i)⁻¹) / (1 + (t⁻¹ - (w i)⁻¹) * SigmaW i i)) *
              (posteriorMean A Sigma_obs y w i) ^ 2 := by
      rw [inv_posteriorPrecision_update A hSigma hw i ht, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hvmv : Matrix.vecMulVec (SigmaW.col i) (SigmaW.row i) *ᵥ ytilde =
          (SigmaW.row i ⬝ᵥ ytilde) • SigmaW.col i := by
        ext a
        simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hvmv, hrow, dotProduct_smul, hcol, smul_eq_mul]
      ring
    have hsum1 : ∑ k, lam k * Function.update w i t k =
        (∑ k ∈ Finset.univ.erase i, lam k * w k) + lam i * t := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hsum2 : ∑ k, Real.log (Function.update w i t k) =
        (∑ k ∈ Finset.univ.erase i, Real.log (w k)) + Real.log t := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [logPosteriorMixingUnnorm_eq_general A hSigma y lam hw_upd, hdet,
      Real.log_mul hQ.det_pos.ne' hden_pos.ne', hquad, hsum1, hsum2]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun t : ℝ ↦ -lam i * t) (-lam i) (w i) := by
    simpa using (hasDerivAt_id (w i)).const_mul (-lam i)
  have h2 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log (1 + (t⁻¹ - (w i)⁻¹) * SigmaW i i))
      ((1 / 2 : ℝ) * (-(w i) ^ (-2 : ℤ) * SigmaW i i)) (w i) :=
    (hasDerivAt_inv_log_shift (SigmaW i i) (w i) (hw i).ne').const_mul (1 / 2 : ℝ)
  have h3 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log t) ((1 / 2 : ℝ) * (w i)⁻¹) (w i) :=
    (Real.hasDerivAt_log (hw i).ne').const_mul (1 / 2 : ℝ)
  have h4 :
      HasDerivAt
        (fun t ↦ (1 / 2 : ℝ) * ((t⁻¹ - (w i)⁻¹) / (1 + (t⁻¹ - (w i)⁻¹) * SigmaW i i)) *
          (posteriorMean A Sigma_obs y w i) ^ 2)
        ((1 / 2 : ℝ) * (-(w i) ^ (-2 : ℤ)) * (posteriorMean A Sigma_obs y w i) ^ 2) (w i) :=
    ((hasDerivAt_inv_ratio_shift (SigmaW i i) (w i) (hw i).ne').const_mul (1 / 2 : ℝ)).mul_const _
  have htot := (((h1.sub h2).sub h3).sub h4).const_add
    (-∑ k ∈ Finset.univ.erase i, lam k * w k -
      (1 / 2 : ℝ) * Real.log (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).det -
      (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase i, Real.log (w k) +
      (1 / 2 : ℝ) * (ytilde ⬝ᵥ (SigmaW *ᵥ ytilde)))
  convert htot using 1
  rw [gradLogPosteriorMixingUnnormGeneral_def, _root_.zpow_neg, zpow_two]
  have hwi_ne : w i ≠ 0 := (hw i).ne'
  field_simp [hwi_ne]
  ring

/-- **General-$A$ Hessian entry of $\log \pi(w|y)$**:
without assuming invertibility of $A^\top \Sigma_{\mathrm{obs}}^{-1} A$, for
$\Sigma_{\mathrm{obs}} \succ 0$ and $w \in \mathbb{R}_{>0}^d$, the $(i, j)$ Hessian entry
$\partial_{w_j} (\nabla \log \pi(w|y))_i$ expressed via $\Sigma(w)$ and $\mu(w, y)$. -/
theorem hasDerivAt_gradLogPosteriorMixingUnnorm_coord_general (A : Matrix m d ℝ)
    {Sigma_obs : Matrix m m ℝ} (hSigma : Sigma_obs.PosDef) (y : m → ℝ) (lam : d → ℝ)
    {w : d → ℝ} (hw : ∀ k, 0 < w k) (i j : d) :
    HasDerivAt
      (fun t ↦ gradLogPosteriorMixingUnnormGeneral A Sigma_obs y lam (Function.update w j t) i)
      ((if i = j then
          1 / (2 * (w i) ^ 2) -
            (posteriorCov A Sigma_obs w i i + (posteriorMean A Sigma_obs y w i) ^ 2) / (w i) ^ 3
        else 0) +
        ((posteriorCov A Sigma_obs w i j) ^ 2 +
          2 * posteriorMean A Sigma_obs y w i * posteriorCov A Sigma_obs w i j *
            posteriorMean A Sigma_obs y w j) /
          (2 * (w i) ^ 2 * (w j) ^ 2)) (w j) := by
  set SigmaW : Matrix d d ℝ := posteriorCov A Sigma_obs w
  set ytilde : d → ℝ := projObs A Sigma_obs y
  have hQ : (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).PosDef :=
    posteriorPrecision_posDef A hSigma hw
  have hSigmaWsymm : (posteriorCov A Sigma_obs w).IsSymm := posDef_isSymm hQ.inv
  have hrow' : SigmaW.row j ⬝ᵥ ytilde = (SigmaW *ᵥ ytilde) j := rfl
  have hdiag_upd : ∀ t : ℝ, 0 < t →
      posteriorCov A Sigma_obs (Function.update w j t) i i =
        SigmaW i i - ((t⁻¹ - (w j)⁻¹) / (1 + (t⁻¹ - (w j)⁻¹) * SigmaW j j)) * (SigmaW i j) ^ 2 := by
    intro t ht
    rw [inv_posteriorPrecision_update A hSigma hw j ht]
    dsimp only [SigmaW]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply,
      Matrix.row_apply, smul_eq_mul, hSigmaWsymm.apply j i]
    ring
  have hmu_upd : ∀ t : ℝ, 0 < t →
      posteriorMean A Sigma_obs y (Function.update w j t) i =
        posteriorMean A Sigma_obs y w i -
          ((t⁻¹ - (w j)⁻¹) / (1 + (t⁻¹ - (w j)⁻¹) * SigmaW j j)) * SigmaW i j *
            posteriorMean A Sigma_obs y w j := by
    intro t ht
    change (posteriorCov A Sigma_obs (Function.update w j t) *ᵥ ytilde) i =
      (SigmaW *ᵥ ytilde) i -
        ((t⁻¹ - (w j)⁻¹) / (1 + (t⁻¹ - (w j)⁻¹) * SigmaW j j)) * SigmaW i j * (SigmaW *ᵥ ytilde) j
    rw [inv_posteriorPrecision_update A hSigma hw j ht, Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hvmv : (Matrix.vecMulVec (SigmaW.col j) (SigmaW.row j) *ᵥ ytilde) i =
        SigmaW i j * (SigmaW *ᵥ ytilde) j := by
      rw [← hrow']
      simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.col_apply,
        Matrix.row_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    dsimp only [SigmaW]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hvmv]
    ring
  have hr := hasDerivAt_inv_ratio_shift (SigmaW j j) (w j) (hw j).ne'
  have hnum_diag :
      HasDerivAt
        (fun t ↦
          SigmaW i i - ((t⁻¹ - (w j)⁻¹) / (1 + (t⁻¹ - (w j)⁻¹) * SigmaW j j)) * (SigmaW i j) ^ 2)
        (0 - (-(w j) ^ (-2 : ℤ)) * (SigmaW i j) ^ 2) (w j) := by
    convert (hr.mul_const ((SigmaW i j) ^ 2)).const_sub (SigmaW i i) using 1
    ring
  have hmu_lin :
      HasDerivAt
        (fun t ↦ posteriorMean A Sigma_obs y w i -
          ((t⁻¹ - (w j)⁻¹) / (1 + (t⁻¹ - (w j)⁻¹) * SigmaW j j)) * SigmaW i j *
            posteriorMean A Sigma_obs y w j)
        (0 - (-(w j) ^ (-2 : ℤ)) * SigmaW i j * posteriorMean A Sigma_obs y w j) (w j) := by
    convert ((hr.mul_const (SigmaW i j)).mul_const (posteriorMean A Sigma_obs y w j)).const_sub
      (posteriorMean A Sigma_obs y w i) using 1
    ring
  have hnum_sq :
      HasDerivAt
        (fun t ↦
          (posteriorMean A Sigma_obs y w i -
            ((t⁻¹ - (w j)⁻¹) / (1 + (t⁻¹ - (w j)⁻¹) * SigmaW j j)) * SigmaW i j *
              posteriorMean A Sigma_obs y w j) ^ 2)
        (2 * (posteriorMean A Sigma_obs y w i -
            (((w j)⁻¹ - (w j)⁻¹) / (1 + ((w j)⁻¹ - (w j)⁻¹) * SigmaW j j)) * SigmaW i j *
              posteriorMean A Sigma_obs y w j) ^ 1 *
          (0 - (-(w j) ^ (-2 : ℤ)) * SigmaW i j * posteriorMean A Sigma_obs y w j)) (w j) :=
    hmu_lin.pow 2
  have hnum := hnum_diag.add hnum_sq
  by_cases hij : i = j
  · subst hij
    have hev :
        (fun t ↦ gradLogPosteriorMixingUnnormGeneral A Sigma_obs y lam (Function.update w i t) i)
          =ᶠ[nhds (w i)]
        fun t ↦
          -lam i - (1 / 2 : ℝ) * t⁻¹ +
            ((SigmaW i i -
                ((t⁻¹ - (w i)⁻¹) / (1 + (t⁻¹ - (w i)⁻¹) * SigmaW i i)) * (SigmaW i i) ^ 2) +
              (posteriorMean A Sigma_obs y w i -
                ((t⁻¹ - (w i)⁻¹) / (1 + (t⁻¹ - (w i)⁻¹) * SigmaW i i)) * SigmaW i i *
                  posteriorMean A Sigma_obs y w i) ^ 2) *
              ((1 / 2 : ℝ) * (t ^ 2)⁻¹) := by
      filter_upwards [Ioi_mem_nhds (hw i)] with t (ht : 0 < t)
      rw [gradLogPosteriorMixingUnnormGeneral_def, Function.update_self, hdiag_upd t ht,
        hmu_upd t ht]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hterm1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t⁻¹)
        ((1 / 2 : ℝ) * (-(w i) ^ (-2 : ℤ))) (w i) :=
      (hasDerivAt_inv (hw i).ne').const_mul (1 / 2 : ℝ)
    have hden_inv : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t ^ 2)⁻¹)
        ((1 / 2 : ℝ) * (-(2 * (w i) ^ 1 * 1) / ((w i) ^ 2) ^ 2)) (w i) :=
      (((hasDerivAt_id (w i)).pow 2).inv (pow_ne_zero 2 (hw i).ne')).const_mul (1 / 2 : ℝ)
    have hprod := hnum.mul hden_inv
    have htot := ((hasDerivAt_const (w i) (-lam i)).sub hterm1).add hprod
    simp only [Pi.add_apply] at htot
    convert htot using 1
    simp only [_root_.zpow_neg, zpow_two, ite_true]
    have hwi_ne : w i ≠ 0 := (hw i).ne'
    field_simp [hwi_ne]
    ring
  · have hev :
        (fun t ↦ gradLogPosteriorMixingUnnormGeneral A Sigma_obs y lam (Function.update w j t) i)
          =ᶠ[nhds (w j)]
        fun t ↦
          -lam i - 1 / (2 * w i) +
            ((SigmaW i i -
                ((t⁻¹ - (w j)⁻¹) / (1 + (t⁻¹ - (w j)⁻¹) * SigmaW j j)) * (SigmaW i j) ^ 2) +
              (posteriorMean A Sigma_obs y w i -
                ((t⁻¹ - (w j)⁻¹) / (1 + (t⁻¹ - (w j)⁻¹) * SigmaW j j)) * SigmaW i j *
                  posteriorMean A Sigma_obs y w j) ^ 2) *
              (1 / (2 * (w i) ^ 2)) := by
      filter_upwards [Ioi_mem_nhds (hw j)] with t (ht : 0 < t)
      rw [gradLogPosteriorMixingUnnormGeneral_def, Function.update_of_ne hij, hdiag_upd t ht,
        hmu_upd t ht]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hprod := hnum.mul_const (1 / (2 * (w i) ^ 2))
    have htot := (hasDerivAt_const (w j) (-lam i - 1 / (2 * w i))).add hprod
    simp only [Pi.add_apply] at htot
    convert htot using 1
    simp only [_root_.zpow_neg, zpow_two, ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    have hwi_ne : w i ≠ 0 := (hw i).ne'
    have hwj_ne : w j ≠ 0 := (hw j).ne'
    field_simp [hwi_ne, hwj_ne]
    ring

end GeneralRankGradientAndHessian

end Papers.arxiv_2408_16594
