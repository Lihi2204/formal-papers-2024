module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Green, Jonathan Lindbloom, Anne Gelb,
   "Complex-Valued Signal Recovery using the Bayesian LASSO", arXiv:2403.16992,
   https://arxiv.org/abs/2403.16992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GaussianSum
public import Papers.arxiv_2403_16992.Preliminaries
public import Papers.arxiv_2403_16992.ProposedMethods

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Sampling by Perturbation-Optimization

This module formalizes the perturbation-optimization multivariate Gaussian sampling algorithm
(`alg:pert_bef_opt`, Papandreou and Yuille 2010) and its specializations to the conditional
Gaussian Gibbs steps of Green, Lindbloom, and Gelb (`arXiv:2403.16992v1`) under standard Lean
axioms.

## Main declarations

* **Linear-algebraic and variational structure (`alg:pert_bef_opt`)**:
  - `pertOptPrecision`, `pertOptRHS`, `pertOptMean`, `pertOptSample`, `pertOptObjective`.
  - `isSymm_pertOptPrecision`, `isHermitian_pertOptPrecision`, `posSemidef_pertOptPrecision`,
    `posDef_pertOptPrecision_of_ker_eq_bot`, `posDef_pertOptPrecision_of_ker_F_eq_bot`.
  - `pertOptPrecision_mulVec_pertOptSample`, `pertOptPrecision_mulVec_pertOptMean`,
    `pertOptPrecision_mulVec_eq_iff`, `pertOptObjective_completion_of_square`,
    `pertOptObjective_le_of_posDef`, `pertOptObjective_eq_min_iff`.
* **Exact Gaussian law and Bayesian posterior identification (`alg:pert_bef_opt`)**:
  - `hasLaw_pertOptRHS`, `hasLaw_pertOptSample`, `map_prod_pertOptSample`.
  - `pertOptPosterior_eq_const_mul_multivariateGaussianPDFReal`,
    `withDensity_pertOptPosterior_eq_multivariateGaussian`.
* **Specializations to RVBL and CVBL Gaussian updates (`subsec:numerics_efficiency`)**:
  - `pertOptPrecision_rvbl`, `pertOptMean_rvbl`, `hasLaw_pertOptSample_rvbl`.
  - `pertOptPrecision_cvblSparseMagA`, `pertOptMean_cvblSparseMagA`,
    `hasLaw_pertOptSample_cvblSparseMagA`.
  - `pertOptPrecision_cvblSparseMagB`, `pertOptMean_cvblSparseMagB`,
    `hasLaw_pertOptSample_cvblSparseMagB`.
  - `pertOptPrecision_cvblMag`, `pertOptMean_cvblMag`, `hasLaw_pertOptSample_cvblMag`.
  - `exists_hasLaw_pertOptSample_fin4`.

## Source correspondence

* `4_numerical_results.tex`:
  - `\label{subsec:numerics_efficiency}` and `\label{alg:pert_bef_opt}` (lines 97–115):
    perturbation-optimization Gaussian sampler and its application to `alg:gibbs_laplace`,
    `alg:gibbs_signalL1`, and `alg:propMethod`.

## Formalization notes

* In `4_numerical_results.tex` (`alg:pert_bef_opt`, line 106), the input specification writes
  `μ_p ∈ ℝ^n` and `f_X = N(L μ_p, Σ_p)`, whereas Steps 1 and 3 draw `μ̃_p ~ N(μ_p, Σ_p)` and form
  `Lᵀ Σ_p⁻¹ μ̃_p` for `L ∈ ℝ^{k × n}` and `Σ_p ∈ ℝ^{k × k}`, requiring `μ_p ∈ ℝ^k` and the
  transform-domain Gaussian prior `L X ~ N(μ_p, Σ_p)`. When a signal-space mean `μ_x ∈ ℝ^n` is
  given, passing `μ_p = L μ_x ∈ ℝ^k` recovers `L X ~ N(L μ_x, Σ_p)`.
-/

public section

namespace Papers.arxiv_2403_16992

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Core linear-algebraic and variational definitions -/

section PrecisionRHS

variable {m n k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- Normal-equation precision matrix `Lᵀ Sp⁻¹ L + Fᵀ Sl⁻¹ F` of the perturbation-optimization
linear system. -/
def pertOptPrecision (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) : Matrix n n ℝ :=
  Lᵀ * Sp⁻¹ * L + Fᵀ * Sl⁻¹ * F

/-- Defining formula for `pertOptPrecision`. -/
theorem pertOptPrecision_def (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) : pertOptPrecision Sp Sl L F = Lᵀ * Sp⁻¹ * L + Fᵀ * Sl⁻¹ * F := by
  rw [pertOptPrecision]

/-- `pertOptPrecision` vanishes when both linear operators `L` and `F` are zero. -/
@[simp]
theorem pertOptPrecision_zero_zero (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) :
    pertOptPrecision Sp Sl (0 : Matrix k n ℝ) (0 : Matrix m n ℝ) = 0 := by
  rw [pertOptPrecision_def]; simp

/-- Right-hand side vector `(Lᵀ Sp⁻¹) *ᵥ μp + (Fᵀ Sl⁻¹) *ᵥ y` of the perturbation-optimization
normal equations. -/
def pertOptRHS (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ) (F : Matrix m n ℝ)
    (μp : k → ℝ) (y : m → ℝ) : n → ℝ :=
  (Lᵀ * Sp⁻¹) *ᵥ μp + (Fᵀ * Sl⁻¹) *ᵥ y

/-- Defining formula for `pertOptRHS`. -/
theorem pertOptRHS_def (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) (μp : k → ℝ) (y : m → ℝ) :
    pertOptRHS Sp Sl L F μp y = (Lᵀ * Sp⁻¹) *ᵥ μp + (Fᵀ * Sl⁻¹) *ᵥ y := by
  rw [pertOptRHS]

/-- `pertOptRHS` vanishes at zero prior mean and zero observation vector. -/
@[simp]
theorem pertOptRHS_zero_zero (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) : pertOptRHS Sp Sl L F 0 0 = 0 := by
  rw [pertOptRHS_def]; simp

/-- Simplification of `pertOptRHS` when the transform-domain prior mean `μp` is zero. -/
theorem pertOptRHS_zero_left (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) (y : m → ℝ) : pertOptRHS Sp Sl L F 0 y = (Fᵀ * Sl⁻¹) *ᵥ y := by
  rw [pertOptRHS_def, mulVec_zero, zero_add]

/-- Symmetry of `pertOptPrecision` when `Sp` and `Sl` are symmetric. -/
theorem isSymm_pertOptPrecision {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    (hSp : Sp.IsSymm) (hSl : Sl.IsSymm) (L : Matrix k n ℝ) (F : Matrix m n ℝ) :
    (pertOptPrecision Sp Sl L F).IsSymm := by
  rw [pertOptPrecision_def, Matrix.IsSymm, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, hSp.eq, transpose_mul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, hSl.eq, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Hermitianness of the real precision matrix `pertOptPrecision` when `Sp` and `Sl` are
symmetric. -/
theorem isHermitian_pertOptPrecision {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    (hSp : Sp.IsSymm) (hSl : Sl.IsSymm) (L : Matrix k n ℝ) (F : Matrix m n ℝ) :
    (pertOptPrecision Sp Sl L F).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_pertOptPrecision hSp hSl L F)

/-- Positive semidefiniteness of `pertOptPrecision` whenever `Sp` and `Sl` are positive
definite. -/
theorem posSemidef_pertOptPrecision [Finite n] {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    (hSp : Sp.PosDef) (hSl : Sl.PosDef) (L : Matrix k n ℝ) (F : Matrix m n ℝ) :
    (pertOptPrecision Sp Sl L F).PosSemidef := by
  rw [pertOptPrecision_def]
  have hL : (Lᵀ * Sp⁻¹ * L).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hSp.inv.posSemidef.conjTranspose_mul_mul_same L
  have hF : (Fᵀ * Sl⁻¹ * F).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hSl.inv.posSemidef.conjTranspose_mul_mul_same F
  exact hL.add hF

/-- Positive definiteness of `pertOptPrecision` when `Sp` and `Sl` are positive definite and `L`
has trivial kernel (full column rank). -/
theorem posDef_pertOptPrecision_of_ker_eq_bot [Fintype n] {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    (hSp : Sp.PosDef) (hSl : Sl.PosDef) {L : Matrix k n ℝ}
    (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) (F : Matrix m n ℝ) :
    (pertOptPrecision Sp Sl L F).PosDef := by
  rw [pertOptPrecision_def]
  have hLinj : Function.Injective L.mulVec := by
    simpa [Matrix.coe_mulVecLin] using LinearMap.ker_eq_bot.mp hL
  have hLpos : (Lᵀ * Sp⁻¹ * L).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hSp.inv.conjTranspose_mul_mul_same hLinj
  have hFpsd : (Fᵀ * Sl⁻¹ * F).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hSl.inv.posSemidef.conjTranspose_mul_mul_same F
  exact hLpos.add_posSemidef hFpsd

/-- Positive definiteness of `pertOptPrecision` when `Sp` and `Sl` are positive definite and the
forward operator `F` has trivial kernel. -/
theorem posDef_pertOptPrecision_of_ker_F_eq_bot [Fintype n] {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    (hSp : Sp.PosDef) (hSl : Sl.PosDef) (L : Matrix k n ℝ) {F : Matrix m n ℝ}
    (hF : LinearMap.ker (Matrix.mulVecLin F) = ⊥) :
    (pertOptPrecision Sp Sl L F).PosDef := by
  rw [pertOptPrecision_def]
  have hFinj : Function.Injective F.mulVec := by
    simpa [Matrix.coe_mulVecLin] using LinearMap.ker_eq_bot.mp hF
  have hLpsd : (Lᵀ * Sp⁻¹ * L).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hSp.inv.posSemidef.conjTranspose_mul_mul_same L
  have hFpos : (Fᵀ * Sl⁻¹ * F).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hSl.inv.conjTranspose_mul_mul_same hFinj
  exact Matrix.PosDef.posSemidef_add hLpsd hFpos

/-- Perturbed quadratic MAP objective
`2⁻¹ * (L x - μp)ᵀ Sp⁻¹ (L x - μp) + 2⁻¹ * (F x - y)ᵀ Sl⁻¹ (F x - y)` minimized by
`pertOptSample` (and at `(μp, y)` by `pertOptMean`). -/
def pertOptObjective [Fintype n] (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) (μp : k → ℝ) (y : m → ℝ) (x : n → ℝ) : ℝ :=
  2⁻¹ * ((L *ᵥ x - μp) ⬝ᵥ (Sp⁻¹ *ᵥ (L *ᵥ x - μp))) +
    2⁻¹ * ((F *ᵥ x - y) ⬝ᵥ (Sl⁻¹ *ᵥ (F *ᵥ x - y)))

/-- Defining formula for `pertOptObjective`. -/
theorem pertOptObjective_def [Fintype n] (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ)
    (L : Matrix k n ℝ) (F : Matrix m n ℝ) (μp : k → ℝ) (y : m → ℝ) (x : n → ℝ) :
    pertOptObjective Sp Sl L F μp y x =
      2⁻¹ * ((L *ᵥ x - μp) ⬝ᵥ (Sp⁻¹ *ᵥ (L *ᵥ x - μp))) +
        2⁻¹ * ((F *ᵥ x - y) ⬝ᵥ (Sl⁻¹ *ᵥ (F *ᵥ x - y))) := by
  rw [pertOptObjective]

end PrecisionRHS

section MeanSampleAndLaw

variable {m n k : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k]

/-- Posterior mean vector `(Lᵀ Sp⁻¹ L + Fᵀ Sl⁻¹ F)⁻¹ *ᵥ ((Lᵀ Sp⁻¹) *ᵥ μp + (Fᵀ Sl⁻¹) *ᵥ y)`
associated with transform-domain prior `L X ~ N(μp, Sp)` and likelihood `Y | X ~ N(F X, Sl)`. -/
def pertOptMean (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ) (F : Matrix m n ℝ)
    (μp : k → ℝ) (y : m → ℝ) : n → ℝ :=
  (pertOptPrecision Sp Sl L F)⁻¹ *ᵥ pertOptRHS Sp Sl L F μp y

/-- Defining formula for `pertOptMean`. -/
theorem pertOptMean_def (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) (μp : k → ℝ) (y : m → ℝ) :
    pertOptMean Sp Sl L F μp y =
      (pertOptPrecision Sp Sl L F)⁻¹ *ᵥ pertOptRHS Sp Sl L F μp y := by
  rw [pertOptMean]

/-- `pertOptMean` vanishes at zero prior mean and zero observation vector. -/
@[simp]
theorem pertOptMean_zero_zero (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) : pertOptMean Sp Sl L F 0 0 = 0 := by
  rw [pertOptMean_def, pertOptRHS_zero_zero, mulVec_zero]

/-- Perturbation-optimization output vector obtained by solving the normal equations at perturbed
prior mean `μTilde` and perturbed data `yTilde`. -/
def pertOptSample (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ) (F : Matrix m n ℝ)
    (μTilde : k → ℝ) (yTilde : m → ℝ) : n → ℝ :=
  (pertOptPrecision Sp Sl L F)⁻¹ *ᵥ pertOptRHS Sp Sl L F μTilde yTilde

/-- Defining formula for `pertOptSample`. -/
theorem pertOptSample_def (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) (μTilde : k → ℝ) (yTilde : m → ℝ) :
    pertOptSample Sp Sl L F μTilde yTilde =
      (pertOptPrecision Sp Sl L F)⁻¹ *ᵥ pertOptRHS Sp Sl L F μTilde yTilde := by
  rw [pertOptSample]

/-- `pertOptSample` vanishes when both perturbed inputs vanish. -/
@[simp]
theorem pertOptSample_zero_zero (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) : pertOptSample Sp Sl L F 0 0 = 0 := by
  rw [pertOptSample_def, pertOptRHS_zero_zero, mulVec_zero]

/-- `pertOptSample` applies the posterior mean map `pertOptMean` to the perturbed pair
`(μTilde, yTilde)`. -/
theorem pertOptSample_eq_pertOptMean (Sp : Matrix k k ℝ) (Sl : Matrix m m ℝ) (L : Matrix k n ℝ)
    (F : Matrix m n ℝ) (μTilde : k → ℝ) (yTilde : m → ℝ) :
    pertOptSample Sp Sl L F μTilde yTilde = pertOptMean Sp Sl L F μTilde yTilde := by
  rw [pertOptSample_def, pertOptMean_def]

/-- When `pertOptPrecision` is positive definite, `pertOptSample` satisfies the normal-equation
linear system `(Lᵀ Sp⁻¹ L + Fᵀ Sl⁻¹ F) *ᵥ x_s = (Lᵀ Sp⁻¹) *ᵥ μTilde + (Fᵀ Sl⁻¹) *ᵥ yTilde`. -/
theorem pertOptPrecision_mulVec_pertOptSample {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    {L : Matrix k n ℝ} {F : Matrix m n ℝ} (hPrec : (pertOptPrecision Sp Sl L F).PosDef)
    (μTilde : k → ℝ) (yTilde : m → ℝ) :
    pertOptPrecision Sp Sl L F *ᵥ pertOptSample Sp Sl L F μTilde yTilde =
      (Lᵀ * Sp⁻¹) *ᵥ μTilde + (Fᵀ * Sl⁻¹) *ᵥ yTilde := by
  rw [pertOptSample_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPrec.isUnit),
    one_mulVec, pertOptRHS_def]

/-- Normal-equation identity for `pertOptMean` when `pertOptPrecision` is positive definite. -/
theorem pertOptPrecision_mulVec_pertOptMean {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    {L : Matrix k n ℝ} {F : Matrix m n ℝ} (hPrec : (pertOptPrecision Sp Sl L F).PosDef)
    (μp : k → ℝ) (y : m → ℝ) :
    pertOptPrecision Sp Sl L F *ᵥ pertOptMean Sp Sl L F μp y =
      (Lᵀ * Sp⁻¹) *ᵥ μp + (Fᵀ * Sl⁻¹) *ᵥ y := by
  rw [← pertOptSample_eq_pertOptMean]
  exact pertOptPrecision_mulVec_pertOptSample hPrec μp y

/-- Existence and uniqueness of the normal-equation solution: under positive definiteness of
`pertOptPrecision`, a vector `x` solves the linear system if and only if `x = pertOptSample`. -/
theorem pertOptPrecision_mulVec_eq_iff {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    {L : Matrix k n ℝ} {F : Matrix m n ℝ} (hPrec : (pertOptPrecision Sp Sl L F).PosDef)
    (μTilde : k → ℝ) (yTilde : m → ℝ) (x : n → ℝ) :
    pertOptPrecision Sp Sl L F *ᵥ x = (Lᵀ * Sp⁻¹) *ᵥ μTilde + (Fᵀ * Sl⁻¹) *ᵥ yTilde ↔
      x = pertOptSample Sp Sl L F μTilde yTilde := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ pertOptPrecision_mulVec_pertOptSample hPrec μTilde yTilde⟩
  have hmul := congrArg ((pertOptPrecision Sp Sl L F)⁻¹ *ᵥ ·) hx
  rwa [mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPrec.isUnit),
    one_mulVec, ← pertOptRHS_def, ← pertOptSample_def] at hmul

private lemma quad_sub_expand {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {S : Matrix κ κ ℝ} (hS : S.IsSymm) (M : Matrix κ ι ℝ) (x : ι → ℝ) (v : κ → ℝ) :
    (M *ᵥ x - v) ⬝ᵥ (S⁻¹ *ᵥ (M *ᵥ x - v)) =
      x ⬝ᵥ ((Mᵀ * S⁻¹ * M) *ᵥ x) - 2 * (x ⬝ᵥ ((Mᵀ * S⁻¹) *ᵥ v)) + v ⬝ᵥ (S⁻¹ *ᵥ v) := by
  have hSinv : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS.eq]
  have hquad : (M *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (M *ᵥ x)) = x ⬝ᵥ ((Mᵀ * S⁻¹ * M) *ᵥ x) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm]
  have hcross₁ : (M *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ v) = x ⬝ᵥ ((Mᵀ * S⁻¹) *ᵥ v) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec, dotProduct_comm]
  have hcross₂ : v ⬝ᵥ (S⁻¹ *ᵥ (M *ᵥ x)) = x ⬝ᵥ ((Mᵀ * S⁻¹) *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSinv, dotProduct_comm, hcross₁]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hquad, hcross₁, hcross₂]
  ring

/-- Completion of the square for `pertOptObjective` around `pertOptMean`. -/
theorem pertOptObjective_completion_of_square {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    (hSp : Sp.IsSymm) (hSl : Sl.IsSymm) {L : Matrix k n ℝ} {F : Matrix m n ℝ}
    (hPrec : (pertOptPrecision Sp Sl L F).PosDef) (μp : k → ℝ) (y : m → ℝ) (x : n → ℝ) :
    pertOptObjective Sp Sl L F μp y x =
      2⁻¹ * ((x - pertOptMean Sp Sl L F μp y) ⬝ᵥ
          (pertOptPrecision Sp Sl L F *ᵥ (x - pertOptMean Sp Sl L F μp y))) +
        2⁻¹ * (μp ⬝ᵥ (Sp⁻¹ *ᵥ μp) + y ⬝ᵥ (Sl⁻¹ *ᵥ y) -
          pertOptMean Sp Sl L F μp y ⬝ᵥ
            (pertOptPrecision Sp Sl L F *ᵥ pertOptMean Sp Sl L F μp y)) := by
  set G := pertOptPrecision Sp Sl L F
  set xbar := pertOptMean Sp Sl L F μp y
  have hGsymm : Gᵀ = G := (isSymm_pertOptPrecision hSp hSl L F).eq
  have hGxbar : G *ᵥ xbar = (Lᵀ * Sp⁻¹) *ᵥ μp + (Fᵀ * Sl⁻¹) *ᵥ y :=
    pertOptPrecision_mulVec_pertOptMean hPrec μp y
  have hsymm_dot : xbar ⬝ᵥ (G *ᵥ x) = x ⬝ᵥ (G *ᵥ xbar) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hGsymm, dotProduct_comm]
  have hGquad : x ⬝ᵥ (G *ᵥ x) =
      x ⬝ᵥ ((Lᵀ * Sp⁻¹ * L) *ᵥ x) + x ⬝ᵥ ((Fᵀ * Sl⁻¹ * F) *ᵥ x) := by
    rw [show G = Lᵀ * Sp⁻¹ * L + Fᵀ * Sl⁻¹ * F from pertOptPrecision_def Sp Sl L F,
      add_mulVec, dotProduct_add]
  have hdiff : (x - xbar) ⬝ᵥ (G *ᵥ (x - xbar)) =
      x ⬝ᵥ (G *ᵥ x) - 2 * (x ⬝ᵥ ((Lᵀ * Sp⁻¹) *ᵥ μp)) - 2 * (x ⬝ᵥ ((Fᵀ * Sl⁻¹) *ᵥ y)) +
        xbar ⬝ᵥ (G *ᵥ xbar) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm_dot, hGxbar,
      dotProduct_add]
    ring
  rw [pertOptObjective_def, quad_sub_expand hSp L x μp, quad_sub_expand hSl F x y, hdiff, hGquad]
  ring

private lemma pertOptObjective_sub_sample {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    (hSp : Sp.PosDef) (hSl : Sl.PosDef) {L : Matrix k n ℝ} {F : Matrix m n ℝ}
    (hPrec : (pertOptPrecision Sp Sl L F).PosDef) (μTilde : k → ℝ) (yTilde : m → ℝ) (x : n → ℝ) :
    pertOptObjective Sp Sl L F μTilde yTilde x -
        pertOptObjective Sp Sl L F μTilde yTilde (pertOptSample Sp Sl L F μTilde yTilde) =
      2⁻¹ * ((x - pertOptMean Sp Sl L F μTilde yTilde) ⬝ᵥ
        (pertOptPrecision Sp Sl L F *ᵥ (x - pertOptMean Sp Sl L F μTilde yTilde))) := by
  have hxs := pertOptObjective_completion_of_square
    (Matrix.isHermitian_iff_isSymm.mp hSp.isHermitian)
    (Matrix.isHermitian_iff_isSymm.mp hSl.isHermitian) hPrec μTilde yTilde
    (pertOptSample Sp Sl L F μTilde yTilde)
  have hx := pertOptObjective_completion_of_square
    (Matrix.isHermitian_iff_isSymm.mp hSp.isHermitian)
    (Matrix.isHermitian_iff_isSymm.mp hSl.isHermitian) hPrec μTilde yTilde x
  rw [pertOptSample_eq_pertOptMean, sub_self, mulVec_zero, dotProduct_zero, mul_zero,
    zero_add] at hxs
  rw [pertOptSample_eq_pertOptMean]; linarith

/-- Variational optimality: `pertOptSample` globally minimizes the perturbed quadratic objective
`pertOptObjective Sp Sl L F μTilde yTilde`. -/
theorem pertOptObjective_le_of_posDef {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    (hSp : Sp.PosDef) (hSl : Sl.PosDef) {L : Matrix k n ℝ} {F : Matrix m n ℝ}
    (hPrec : (pertOptPrecision Sp Sl L F).PosDef) (μTilde : k → ℝ) (yTilde : m → ℝ) (x : n → ℝ) :
    pertOptObjective Sp Sl L F μTilde yTilde (pertOptSample Sp Sl L F μTilde yTilde) ≤
      pertOptObjective Sp Sl L F μTilde yTilde x := by
  have hsub := pertOptObjective_sub_sample hSp hSl hPrec μTilde yTilde x
  have hnonneg : 0 ≤ (x - pertOptMean Sp Sl L F μTilde yTilde) ⬝ᵥ
      (pertOptPrecision Sp Sl L F *ᵥ (x - pertOptMean Sp Sl L F μTilde yTilde)) := by
    simpa using hPrec.posSemidef.dotProduct_mulVec_nonneg (x - pertOptMean Sp Sl L F μTilde yTilde)
  linarith

/-- Strict uniqueness of the variational minimizer: `pertOptObjective` attains its minimum at `x`
if and only if `x = pertOptSample`. -/
theorem pertOptObjective_eq_min_iff {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    (hSp : Sp.PosDef) (hSl : Sl.PosDef) {L : Matrix k n ℝ} {F : Matrix m n ℝ}
    (hPrec : (pertOptPrecision Sp Sl L F).PosDef) (μTilde : k → ℝ) (yTilde : m → ℝ) (x : n → ℝ) :
    pertOptObjective Sp Sl L F μTilde yTilde x =
        pertOptObjective Sp Sl L F μTilde yTilde (pertOptSample Sp Sl L F μTilde yTilde) ↔
      x = pertOptSample Sp Sl L F μTilde yTilde := by
  refine ⟨fun heq ↦ ?_, fun hx ↦ hx ▸ rfl⟩
  have hsub := pertOptObjective_sub_sample hSp hSl hPrec μTilde yTilde x
  by_contra hne
  rw [pertOptSample_eq_pertOptMean] at hne
  have hpos : 0 < (x - pertOptMean Sp Sl L F μTilde yTilde) ⬝ᵥ
      (pertOptPrecision Sp Sl L F *ᵥ (x - pertOptMean Sp Sl L F μTilde yTilde)) := by
    simpa using hPrec.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-! ### Exact Gaussian law and Bayesian posterior density of `alg:pert_bef_opt` -/

private lemma hasLaw_linear_multivariateGaussian {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {m₀ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m₀ S) P) (hS : S.PosSemidef) (A : Matrix κ ι ℝ) :
    HasLaw (fun ω ↦ A.toEuclideanLin (X ω))
      (multivariateGaussian (A.toEuclideanLin m₀) (A * S * Aᵀ)) P := by
  have hmap : (multivariateGaussian m₀ S).map (fun x ↦ A.toEuclideanLin x) =
      multivariateGaussian (A.toEuclideanLin m₀) (A * S * Aᵀ) := by
    simpa only [add_zero] using TauCeti.Probability.map_affine_multivariateGaussian m₀ hS A 0
  exact (HasLaw.mk A.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable hmap).comp hX

private lemma mul_transpose_inv_cov {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosDef) (M : Matrix κ ι ℝ) :
    (Mᵀ * S⁻¹) * S * (Mᵀ * S⁻¹)ᵀ = Mᵀ * S⁻¹ * M := by
  rw [transpose_mul, transpose_transpose, transpose_nonsing_inv,
    (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq, Matrix.mul_assoc Mᵀ S⁻¹ S,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hS.isUnit),
    Matrix.mul_one, ← Matrix.mul_assoc]

/-- Exact Gaussian law of the perturbed normal-equation right-hand side `pertOptRHS`: for
independent `μTilde ~ N(μp, Sp)` and `yTilde ~ N(y, Sl)`, `pertOptRHS Sp Sl L F μTilde yTilde` has
law `N(pertOptRHS Sp Sl L F μp y, pertOptPrecision Sp Sl L F)`. -/
theorem hasLaw_pertOptRHS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ} (hSp : Sp.PosDef) (hSl : Sl.PosDef)
    (L : Matrix k n ℝ) (F : Matrix m n ℝ) (μp : k → ℝ) (y : m → ℝ)
    {μTilde : Ω → EuclideanSpace ℝ k}
    (hμ : HasLaw μTilde (multivariateGaussian (WithLp.toLp 2 μp) Sp) P)
    {yTilde : Ω → EuclideanSpace ℝ m}
    (hy : HasLaw yTilde (multivariateGaussian (WithLp.toLp 2 y) Sl) P)
    (hindep : IndepFun μTilde yTilde P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (pertOptRHS Sp Sl L F (μTilde ω).ofLp (yTilde ω).ofLp))
      (multivariateGaussian (WithLp.toLp 2 (pertOptRHS Sp Sl L F μp y))
        (pertOptPrecision Sp Sl L F)) P := by
  have h1 := hasLaw_linear_multivariateGaussian hμ hSp.posSemidef (Lᵀ * Sp⁻¹)
  have h2 := hasLaw_linear_multivariateGaussian hy hSl.posSemidef (Fᵀ * Sl⁻¹)
  have hind12 : IndepFun (fun ω ↦ (Lᵀ * Sp⁻¹).toEuclideanLin (μTilde ω))
      (fun ω ↦ (Fᵀ * Sl⁻¹).toEuclideanLin (yTilde ω)) P :=
    hindep.comp (Lᵀ * Sp⁻¹).toEuclideanLin.toContinuousLinearMap.measurable
      (Fᵀ * Sl⁻¹).toEuclideanLin.toContinuousLinearMap.measurable
  have hS1_psd : ((Lᵀ * Sp⁻¹) * Sp * (Lᵀ * Sp⁻¹)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hSp.posSemidef.mul_mul_conjTranspose_same (Lᵀ * Sp⁻¹)
  have hS2_psd : ((Fᵀ * Sl⁻¹) * Sl * (Fᵀ * Sl⁻¹)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hSl.posSemidef.mul_mul_conjTranspose_same (Fᵀ * Sl⁻¹)
  have hsum := hind12.hasLaw_add_multivariateGaussian h1 h2 hS1_psd hS2_psd
  have hfn : ((fun ω ↦ (Lᵀ * Sp⁻¹).toEuclideanLin (μTilde ω)) +
      fun ω ↦ (Fᵀ * Sl⁻¹).toEuclideanLin (yTilde ω)) =
      fun ω ↦ WithLp.toLp 2 (pertOptRHS Sp Sl L F (μTilde ω).ofLp (yTilde ω).ofLp) := by
    funext ω; ext j; simp [pertOptRHS_def, Matrix.toLpLin_apply]
  have hmean : (Lᵀ * Sp⁻¹).toEuclideanLin (WithLp.toLp 2 μp) +
      (Fᵀ * Sl⁻¹).toEuclideanLin (WithLp.toLp 2 y) =
      WithLp.toLp 2 (pertOptRHS Sp Sl L F μp y) := by
    ext j; simp [pertOptRHS_def, Matrix.toLpLin_apply]
  have hcov : (Lᵀ * Sp⁻¹) * Sp * (Lᵀ * Sp⁻¹)ᵀ + (Fᵀ * Sl⁻¹) * Sl * (Fᵀ * Sl⁻¹)ᵀ =
      pertOptPrecision Sp Sl L F := by
    rw [mul_transpose_inv_cov hSp L, mul_transpose_inv_cov hSl F, pertOptPrecision_def]
  rwa [hfn, hmean, hcov] at hsum

/-- Distributional correctness of perturbation-optimization: for independent perturbations
`μTilde ~ N(μp, Sp)` and `yTilde ~ N(y, Sl)` with `Sp`, `Sl`, and `pertOptPrecision Sp Sl L F`
positive definite, `pertOptSample Sp Sl L F μTilde yTilde` has law
`N(pertOptMean Sp Sl L F μp y, (pertOptPrecision Sp Sl L F)⁻¹)`. -/
theorem hasLaw_pertOptSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ} (hSp : Sp.PosDef) (hSl : Sl.PosDef)
    {L : Matrix k n ℝ} {F : Matrix m n ℝ} (hPrec : (pertOptPrecision Sp Sl L F).PosDef)
    (μp : k → ℝ) (y : m → ℝ) {μTilde : Ω → EuclideanSpace ℝ k}
    (hμ : HasLaw μTilde (multivariateGaussian (WithLp.toLp 2 μp) Sp) P)
    {yTilde : Ω → EuclideanSpace ℝ m}
    (hy : HasLaw yTilde (multivariateGaussian (WithLp.toLp 2 y) Sl) P)
    (hindep : IndepFun μTilde yTilde P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (pertOptSample Sp Sl L F (μTilde ω).ofLp (yTilde ω).ofLp))
      (multivariateGaussian (WithLp.toLp 2 (pertOptMean Sp Sl L F μp y))
        (pertOptPrecision Sp Sl L F)⁻¹) P := by
  set G := pertOptPrecision Sp Sl L F
  have hGsymm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPrec.isHermitian
  have hlin := hasLaw_linear_multivariateGaussian
    (hasLaw_pertOptRHS hSp hSl L F μp y hμ hy hindep) hPrec.posSemidef G⁻¹
  have hfn : (fun ω ↦ G⁻¹.toEuclideanLin
      (WithLp.toLp 2 (pertOptRHS Sp Sl L F (μTilde ω).ofLp (yTilde ω).ofLp))) =
      fun ω ↦ WithLp.toLp 2 (pertOptSample Sp Sl L F (μTilde ω).ofLp (yTilde ω).ofLp) := by
    funext ω; ext j; simp [G, pertOptSample_def, Matrix.toLpLin_apply]
  have hmean : G⁻¹.toEuclideanLin (WithLp.toLp 2 (pertOptRHS Sp Sl L F μp y)) =
      WithLp.toLp 2 (pertOptMean Sp Sl L F μp y) := by
    ext j; simp [G, pertOptMean_def, Matrix.toLpLin_apply]
  have hcov : G⁻¹ * G * (G⁻¹)ᵀ = G⁻¹ := by
    rw [transpose_nonsing_inv, hGsymm.eq,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPrec.isUnit), Matrix.one_mul]
  rwa [hfn, hmean, hcov] at hlin

/-- Canonical product-measure formulation of perturbation-optimization: pushing the product
Gaussian measure `N(μp, Sp) × N(y, Sl)` forward along `pertOptSample` yields
`N(pertOptMean Sp Sl L F μp y, (pertOptPrecision Sp Sl L F)⁻¹)`. -/
theorem map_prod_pertOptSample {Sp : Matrix k k ℝ} {Sl : Matrix m m ℝ}
    (hSp : Sp.PosDef) (hSl : Sl.PosDef) {L : Matrix k n ℝ} {F : Matrix m n ℝ}
    (hPrec : (pertOptPrecision Sp Sl L F).PosDef) (μp : k → ℝ) (y : m → ℝ) :
    ((multivariateGaussian (WithLp.toLp 2 μp) Sp).prod
        (multivariateGaussian (WithLp.toLp 2 y) Sl)).map
      (fun p ↦ WithLp.toLp 2 (pertOptSample Sp Sl L F p.1.ofLp p.2.ofLp)) =
      multivariateGaussian (WithLp.toLp 2 (pertOptMean Sp Sl L F μp y))
        (pertOptPrecision Sp Sl L F)⁻¹ :=
  (hasLaw_pertOptSample hSp hSl hPrec μp y measurePreserving_fst.hasLaw
    measurePreserving_snd.hasLaw (indepFun_prod measurable_id measurable_id)).map_eq

/-- Bayesian posterior density identification: the product of the transform-domain Gaussian prior
kernel `exp (-2⁻¹ (L x - μp)ᵀ Sp⁻¹ (L x - μp))` and the Gaussian likelihood density
`multivariateGaussianPDFReal (WithLp.toLp 2 (F *ᵥ x)) Sl (WithLp.toLp 2 y)` equals a positive
`x`-independent constant times the Gaussian posterior density
`multivariateGaussianPDFReal (WithLp.toLp 2 (pertOptMean ...)) (pertOptPrecision ...)⁻¹`. -/
theorem pertOptPosterior_eq_const_mul_multivariateGaussianPDFReal {Sp : Matrix k k ℝ}
    {Sl : Matrix m m ℝ} (hSp : Sp.PosDef) (hSl : Sl.PosDef) {L : Matrix k n ℝ} {F : Matrix m n ℝ}
    (hPrec : (pertOptPrecision Sp Sl L F).PosDef) (μp : k → ℝ) (y : m → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : n → ℝ,
      Real.exp (-2⁻¹ * ((L *ᵥ x - μp) ⬝ᵥ (Sp⁻¹ *ᵥ (L *ᵥ x - μp)))) *
          TauCeti.Probability.multivariateGaussianPDFReal
            (WithLp.toLp 2 (F *ᵥ x)) Sl (WithLp.toLp 2 y) =
        C * TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (pertOptMean Sp Sl L F μp y))
          (pertOptPrecision Sp Sl L F)⁻¹ (WithLp.toLp 2 x) := by
  set G := pertOptPrecision Sp Sl L F
  set xbar := pertOptMean Sp Sl L F μp y
  have hSl_det : 0 < Sl.det := hSl.det_pos
  have hGinv_det : 0 < G⁻¹.det := hPrec.inv.det_pos
  let cLik : ℝ := (2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) * Sl.det ^ (-(1 : ℝ) / 2)
  let cPost : ℝ := (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) * G⁻¹.det ^ (-(1 : ℝ) / 2)
  let cExp : ℝ := Real.exp (-2⁻¹ * (μp ⬝ᵥ (Sp⁻¹ *ᵥ μp) + y ⬝ᵥ (Sl⁻¹ *ᵥ y) -
      xbar ⬝ᵥ (G *ᵥ xbar)))
  have hcPost_pos : 0 < cPost := by positivity
  refine ⟨cLik * cExp * cPost⁻¹, by positivity, fun x ↦ ?_⟩
  have hcomp := pertOptObjective_completion_of_square
    (Matrix.isHermitian_iff_isSymm.mp hSp.isHermitian)
    (Matrix.isHermitian_iff_isSymm.mp hSl.isHermitian) hPrec μp y x
  have hinv : G⁻¹⁻¹ = G := by
    let _ := hPrec.isUnit.invertible; exact Matrix.inv_inv_of_invertible G
  have hinner_l : ⟪WithLp.toLp 2 y - WithLp.toLp 2 (F *ᵥ x),
      Sl⁻¹.toEuclideanLin (WithLp.toLp 2 y - WithLp.toLp 2 (F *ᵥ x))⟫ =
      (F *ᵥ x - y) ⬝ᵥ (Sl⁻¹ *ᵥ (F *ᵥ x - y)) := by
    have hneg : y - F *ᵥ x = -(F *ᵥ x - y) := by abel
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, star_trivial, WithLp.ofLp_sub, WithLp.ofLp_toLp]
    rw [hneg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, dotProduct_comm]
  have hinner_G : ⟪WithLp.toLp 2 x - WithLp.toLp 2 xbar,
      G.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 xbar)⟫ =
      (x - xbar) ⬝ᵥ (G *ᵥ (x - xbar)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, star_trivial, WithLp.ofLp_sub, WithLp.ofLp_toLp]
    rw [dotProduct_comm]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; rw [hinv, hinner_l, hinner_G]
  have hexp_prod : Real.exp (-2⁻¹ * ((L *ᵥ x - μp) ⬝ᵥ (Sp⁻¹ *ᵥ (L *ᵥ x - μp)))) *
      Real.exp (-((F *ᵥ x - y) ⬝ᵥ (Sl⁻¹ *ᵥ (F *ᵥ x - y))) / 2) =
      cExp * Real.exp (-((x - xbar) ⬝ᵥ (G *ᵥ (x - xbar))) / 2) := by
    rw [← Real.exp_add]
    have hneg_obj : -2⁻¹ * ((L *ᵥ x - μp) ⬝ᵥ (Sp⁻¹ *ᵥ (L *ᵥ x - μp))) +
        -((F *ᵥ x - y) ⬝ᵥ (Sl⁻¹ *ᵥ (F *ᵥ x - y))) / 2 =
        -pertOptObjective Sp Sl L F μp y x := by rw [pertOptObjective_def]; ring
    rw [hneg_obj, hcomp, neg_add, Real.exp_add, mul_comm (Real.exp _)]
    dsimp only [cExp]; congr 2 <;> ring
  calc
    Real.exp (-2⁻¹ * ((L *ᵥ x - μp) ⬝ᵥ (Sp⁻¹ *ᵥ (L *ᵥ x - μp)))) *
        ((2 * Real.pi) ^ (-(Fintype.card m : ℝ) / 2) * Sl.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-((F *ᵥ x - y) ⬝ᵥ (Sl⁻¹ *ᵥ (F *ᵥ x - y))) / 2))
      = cLik * (Real.exp (-2⁻¹ * ((L *ᵥ x - μp) ⬝ᵥ (Sp⁻¹ *ᵥ (L *ᵥ x - μp)))) *
          Real.exp (-((F *ᵥ x - y) ⬝ᵥ (Sl⁻¹ *ᵥ (F *ᵥ x - y))) / 2)) := by dsimp only [cLik]; ring
    _ = cLik * cExp * Real.exp (-((x - xbar) ⬝ᵥ (G *ᵥ (x - xbar))) / 2) := by rw [hexp_prod]; ring
    _ = cLik * cExp * cPost⁻¹ *
          (cPost * Real.exp (-((x - xbar) ⬝ᵥ (G *ᵥ (x - xbar))) / 2)) := by
        dsimp only [cPost] at hcPost_pos ⊢; field_simp [hcPost_pos.ne']

/-- Normalizing the Lebesgue measure weighted by the prior-likelihood posterior kernel yields the
exact multivariate Gaussian law sampled by `pertOptSample`. -/
theorem withDensity_pertOptPosterior_eq_multivariateGaussian {Sp : Matrix k k ℝ}
    {Sl : Matrix m m ℝ} (hSp : Sp.PosDef) (hSl : Sl.PosDef) {L : Matrix k n ℝ} {F : Matrix m n ℝ}
    (hPrec : (pertOptPrecision Sp Sl L F).PosDef) (μp : k → ℝ) (y : m → ℝ) :
    let μ : Measure (EuclideanSpace ℝ n) := volume.withDensity fun x ↦ ENNReal.ofReal
      (Real.exp (-2⁻¹ * ((L *ᵥ x.ofLp - μp) ⬝ᵥ (Sp⁻¹ *ᵥ (L *ᵥ x.ofLp - μp)))) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (F *ᵥ x.ofLp)) Sl (WithLp.toLp 2 y))
    (μ Set.univ)⁻¹ • μ =
      multivariateGaussian (WithLp.toLp 2 (pertOptMean Sp Sl L F μp y))
        (pertOptPrecision Sp Sl L F)⁻¹ := by
  intro μ
  rcases pertOptPosterior_eq_const_mul_multivariateGaussianPDFReal hSp hSl hPrec μp y with
    ⟨C, hCpos, hCeq⟩
  set ν := multivariateGaussian (WithLp.toLp 2 (pertOptMean Sp Sl L F μp y))
    (pertOptPrecision Sp Sl L F)⁻¹
  have hν := TauCeti.Probability.multivariateGaussian_eq_withDensity hPrec.inv
    (WithLp.toLp 2 (pertOptMean Sp Sl L F μp y))
  have hμ : μ = ENNReal.ofReal C • ν := by
    have hfun : (fun x : EuclideanSpace ℝ n ↦ ENNReal.ofReal
        (Real.exp (-2⁻¹ * ((L *ᵥ x.ofLp - μp) ⬝ᵥ (Sp⁻¹ *ᵥ (L *ᵥ x.ofLp - μp)))) *
          TauCeti.Probability.multivariateGaussianPDFReal
            (WithLp.toLp 2 (F *ᵥ x.ofLp)) Sl (WithLp.toLp 2 y))) =
        ENNReal.ofReal C • TauCeti.Probability.multivariateGaussianPDF
          (WithLp.toLp 2 (pertOptMean Sp Sl L F μp y)) (pertOptPrecision Sp Sl L F)⁻¹ := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul, hCeq x.ofLp, ENNReal.ofReal_mul hCpos.le,
        TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only [μ]
    rw [hfun, withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← hν]
  rw [hμ, smul_apply, smul_eq_mul, measure_univ, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hCpos).ne' ENNReal.ofReal_ne_top, one_smul]

end MeanSampleAndLaw

/-! ### Concrete specializations to RVBL and CVBL Gaussian sampling steps -/

private lemma inv_diagonal_of_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {d : κ → ℝ} (hd : ∀ j, d j ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j; exact mul_inv_cancel₀ (hd j)

private lemma inv_smul_one_of_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix κ κ ℝ))⁻¹ = c⁻¹ • (1 : Matrix κ κ ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]

private lemma hasLaw_pertOptSample_diag_smul {m n k : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τSq : k → ℝ} (hτ : ∀ j, 0 < τSq j) {c : ℝ} (hc : 0 < c) {L : Matrix k n ℝ} {F : Matrix m n ℝ}
    (hPrec : (pertOptPrecision (Matrix.diagonal τSq) (c • (1 : Matrix m m ℝ)) L F).PosDef)
    (y : m → ℝ) {μTilde : Ω → EuclideanSpace ℝ k}
    (hμ : HasLaw μTilde (multivariateGaussian 0 (Matrix.diagonal τSq)) P)
    {yTilde : Ω → EuclideanSpace ℝ m}
    (hy : HasLaw yTilde (multivariateGaussian (WithLp.toLp 2 y) (c • (1 : Matrix m m ℝ))) P)
    (hindep : IndepFun μTilde yTilde P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (pertOptSample (Matrix.diagonal τSq)
        (c • (1 : Matrix m m ℝ)) L F (μTilde ω).ofLp (yTilde ω).ofLp))
      (multivariateGaussian
        (WithLp.toLp 2 (pertOptMean (Matrix.diagonal τSq) (c • (1 : Matrix m m ℝ)) L F 0 y))
        (pertOptPrecision (Matrix.diagonal τSq) (c • (1 : Matrix m m ℝ)) L F)⁻¹) P := by
  have hμ0 : HasLaw μTilde
      (multivariateGaussian (WithLp.toLp 2 (0 : k → ℝ)) (Matrix.diagonal τSq)) P := by
    simpa only [WithLp.toLp_zero] using hμ
  exact hasLaw_pertOptSample (Matrix.PosDef.diagonal hτ) (Matrix.PosDef.one.smul hc)
    hPrec 0 y hμ0 hy hindep

/-- Specialization of `pertOptPrecision` to the RVBL signal update (`Sp = diag(τSq)`, `Sl = σ² I`).
-/
theorem pertOptPrecision_rvbl {m n k : ℕ} {σ : ℝ} (hσ : 0 < σ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j) :
    pertOptPrecision (Matrix.diagonal τSq) ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) L F =
      rvblPrecision σ F L τSq := by
  rw [pertOptPrecision_def, rvblPrecision_def, inv_diagonal_of_ne_zero (fun j ↦ (hτ j).ne'),
    inv_smul_one_of_ne_zero (sq_pos_of_pos hσ).ne', Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, add_comm]

/-- Specialization of `pertOptMean` to the RVBL signal update (`μp = 0`, `Sp = diag(τSq)`,
`Sl = σ² I`). -/
theorem pertOptMean_rvbl {m n k : ℕ} {σ : ℝ} (hσ : 0 < σ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j) (y : Fin m → ℝ) :
    pertOptMean (Matrix.diagonal τSq) ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) L F 0 y =
      rvblMean σ F L τSq y := by
  rw [pertOptMean_def, pertOptPrecision_rvbl hσ F L hτ, pertOptRHS_zero_left,
    inv_smul_one_of_ne_zero (sq_pos_of_pos hσ).ne', Matrix.mul_smul, Matrix.mul_one,
    smul_mulVec, mulVec_smul, rvblMean_def]

/-- Exact Gaussian law of perturbation-optimization for the RVBL conditional `x | y, τ²`. -/
theorem hasLaw_pertOptSample_rvbl {m n k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) (F : Matrix (Fin m) (Fin n) ℝ) {L : Matrix (Fin k) (Fin n) ℝ}
    {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j) (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥)
    (y : Fin m → ℝ) {μTilde : Ω → EuclideanSpace ℝ (Fin k)}
    (hμ : HasLaw μTilde (multivariateGaussian 0 (Matrix.diagonal τSq)) P)
    {yTilde : Ω → EuclideanSpace ℝ (Fin m)}
    (hy : HasLaw yTilde (multivariateGaussian (WithLp.toLp 2 y)
      ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))) P) (hindep : IndepFun μTilde yTilde P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (pertOptSample (Matrix.diagonal τSq)
        ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) L F (μTilde ω).ofLp (yTilde ω).ofLp))
      (multivariateGaussian (WithLp.toLp 2 (rvblMean σ F L τSq y))
        (rvblPrecision σ F L τSq)⁻¹) P := by
  have hPrec := (pertOptPrecision_rvbl hσ F L hτ).symm ▸ posDef_rvblPrecision hσ F hτ hL
  simpa only [pertOptMean_rvbl hσ F L hτ y, pertOptPrecision_rvbl hσ F L hτ] using
    hasLaw_pertOptSample_diag_smul hτ (sq_pos_of_pos hσ) hPrec y hμ hy hindep

section SparseMagSpecializations

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Specialization of `pertOptPrecision` to the CVBL sparse-magnitude real-part update
`a | y, b, τ²`. -/
theorem pertOptPrecision_cvblSparseMagA (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ)
    {τSq : n → ℝ} (hτ : ∀ j, 0 < τSq j) :
    pertOptPrecision (Matrix.diagonal τSq) ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))
        (1 : Matrix n n ℝ) (splitMatrixReIm F) = cvblSparseMagPrecision F σ τSq := by
  rw [pertOptPrecision_def, cvblSparseMagPrecision_def, transpose_one, Matrix.one_mul,
    Matrix.mul_one, inv_diagonal_of_ne_zero (fun j ↦ (hτ j).ne'),
    inv_smul_one_of_ne_zero (div_ne_zero (sq_pos_of_pos hσ).ne' two_ne_zero), inv_div,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, add_comm]

/-- Specialization of `pertOptMean` to the CVBL sparse-magnitude real-part update `a | y, b, τ²`.
-/
theorem pertOptMean_cvblSparseMagA (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ)
    {τSq : n → ℝ} (hτ : ∀ j, 0 < τSq j) (y : m → ℂ) (b : n → ℝ) :
    pertOptMean (Matrix.diagonal τSq) ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))
        (1 : Matrix n n ℝ) (splitMatrixReIm F) 0 (splitVecReIm y - splitMatrixNegImRe F *ᵥ b) =
      cvblSparseMagMeanA F σ τSq y b := by
  rw [pertOptMean_def, pertOptPrecision_cvblSparseMagA F hσ hτ, pertOptRHS_zero_left,
    inv_smul_one_of_ne_zero (div_ne_zero (sq_pos_of_pos hσ).ne' two_ne_zero), inv_div,
    Matrix.mul_smul, Matrix.mul_one, smul_mulVec, cvblSparseMagMeanA_def]

/-- Exact Gaussian law of perturbation-optimization for the CVBL sparse-magnitude real-part update
`a | y, b, τ²`. -/
theorem hasLaw_pertOptSample_cvblSparseMagA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ) {τSq : n → ℝ} (hτ : ∀ j, 0 < τSq j)
    (y : m → ℂ) (b : n → ℝ) {μTilde : Ω → EuclideanSpace ℝ n}
    (hμ : HasLaw μTilde (multivariateGaussian 0 (Matrix.diagonal τSq)) P)
    {yTilde : Ω → EuclideanSpace ℝ (m ⊕ m)}
    (hy : HasLaw yTilde (multivariateGaussian
      (WithLp.toLp 2 (splitVecReIm y - splitMatrixNegImRe F *ᵥ b))
      ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))) P) (hindep : IndepFun μTilde yTilde P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (pertOptSample (Matrix.diagonal τSq)
        ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))
        (1 : Matrix n n ℝ) (splitMatrixReIm F) (μTilde ω).ofLp (yTilde ω).ofLp))
      (multivariateGaussian (WithLp.toLp 2 (cvblSparseMagMeanA F σ τSq y b))
        (cvblSparseMagPrecision F σ τSq)⁻¹) P := by
  have hPrec :=
    (pertOptPrecision_cvblSparseMagA F hσ hτ).symm ▸ posDef_cvblSparseMagPrecision F hσ hτ
  simpa only [pertOptMean_cvblSparseMagA F hσ hτ y b,
    pertOptPrecision_cvblSparseMagA F hσ hτ] using
    hasLaw_pertOptSample_diag_smul hτ (div_pos (sq_pos_of_pos hσ) two_pos) hPrec
      (splitVecReIm y - splitMatrixNegImRe F *ᵥ b) hμ hy hindep

/-- Specialization of `pertOptPrecision` to the CVBL sparse-magnitude imaginary-part update
`b | y, a, τ²`. -/
theorem pertOptPrecision_cvblSparseMagB (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ)
    {τSq : n → ℝ} (hτ : ∀ j, 0 < τSq j) :
    pertOptPrecision (Matrix.diagonal τSq) ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))
        (1 : Matrix n n ℝ) (splitMatrixNegImRe F) = cvblSparseMagPrecision F σ τSq := by
  rw [pertOptPrecision_def, cvblSparseMagPrecision_def, transpose_one, Matrix.one_mul,
    Matrix.mul_one, inv_diagonal_of_ne_zero (fun j ↦ (hτ j).ne'),
    inv_smul_one_of_ne_zero (div_ne_zero (sq_pos_of_pos hσ).ne' two_ne_zero), inv_div,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, splitMatrixNegImRe_transpose_mul_self,
    add_comm]

/-- Specialization of `pertOptMean` to the CVBL sparse-magnitude imaginary-part update
`b | y, a, τ²`. -/
theorem pertOptMean_cvblSparseMagB (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ)
    {τSq : n → ℝ} (hτ : ∀ j, 0 < τSq j) (y : m → ℂ) (a : n → ℝ) :
    pertOptMean (Matrix.diagonal τSq) ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))
        (1 : Matrix n n ℝ) (splitMatrixNegImRe F) 0 (splitVecReIm y - splitMatrixReIm F *ᵥ a) =
      cvblSparseMagMeanB F σ τSq y a := by
  rw [pertOptMean_def, pertOptPrecision_cvblSparseMagB F hσ hτ, pertOptRHS_zero_left,
    inv_smul_one_of_ne_zero (div_ne_zero (sq_pos_of_pos hσ).ne' two_ne_zero), inv_div,
    Matrix.mul_smul, Matrix.mul_one, smul_mulVec, cvblSparseMagMeanB_def]

/-- Exact Gaussian law of perturbation-optimization for the CVBL sparse-magnitude imaginary-part
update `b | y, a, τ²`. -/
theorem hasLaw_pertOptSample_cvblSparseMagB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ) {τSq : n → ℝ} (hτ : ∀ j, 0 < τSq j)
    (y : m → ℂ) (a : n → ℝ) {μTilde : Ω → EuclideanSpace ℝ n}
    (hμ : HasLaw μTilde (multivariateGaussian 0 (Matrix.diagonal τSq)) P)
    {yTilde : Ω → EuclideanSpace ℝ (m ⊕ m)}
    (hy : HasLaw yTilde (multivariateGaussian
      (WithLp.toLp 2 (splitVecReIm y - splitMatrixReIm F *ᵥ a))
      ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))) P) (hindep : IndepFun μTilde yTilde P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (pertOptSample (Matrix.diagonal τSq)
        ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))
        (1 : Matrix n n ℝ) (splitMatrixNegImRe F) (μTilde ω).ofLp (yTilde ω).ofLp))
      (multivariateGaussian (WithLp.toLp 2 (cvblSparseMagMeanB F σ τSq y a))
        (cvblSparseMagPrecision F σ τSq)⁻¹) P := by
  have hPrec :=
    (pertOptPrecision_cvblSparseMagB F hσ hτ).symm ▸ posDef_cvblSparseMagPrecision F hσ hτ
  simpa only [pertOptMean_cvblSparseMagB F hσ hτ y a,
    pertOptPrecision_cvblSparseMagB F hσ hτ] using
    hasLaw_pertOptSample_diag_smul hτ (div_pos (sq_pos_of_pos hσ) two_pos) hPrec
      (splitVecReIm y - splitMatrixReIm F *ᵥ a) hμ hy hindep

end SparseMagSpecializations

section MagSpecializations

variable {k m n : Type*} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- Specialization of `pertOptPrecision` to the CVBL transformed-magnitude proposal
`g* | y, ϕ, τ²`. -/
theorem pertOptPrecision_cvblMag (L : Matrix k n ℝ) (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ)
    {τSq : k → ℝ} (hτ : ∀ j, 0 < τSq j) (ϕ : n → ℝ) :
    pertOptPrecision (Matrix.diagonal τSq) ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))
        L (splitMatrixReIm (F * phaseDiag ϕ)) = cvblMagPrecision L F σ τSq ϕ := by
  rw [pertOptPrecision_def, cvblMagPrecision_def,
    inv_diagonal_of_ne_zero (fun j ↦ (hτ j).ne'),
    inv_smul_one_of_ne_zero (div_ne_zero (sq_pos_of_pos hσ).ne' two_ne_zero), inv_div,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Specialization of `pertOptMean` to the CVBL transformed-magnitude proposal `g* | y, ϕ, τ²`. -/
theorem pertOptMean_cvblMag (L : Matrix k n ℝ) (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ)
    {τSq : k → ℝ} (hτ : ∀ j, 0 < τSq j) (ϕ : n → ℝ) (y : m → ℂ) :
    pertOptMean (Matrix.diagonal τSq) ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))
        L (splitMatrixReIm (F * phaseDiag ϕ)) 0 (splitVecReIm y) =
      cvblMagMean L F σ τSq ϕ y := by
  rw [pertOptMean_def, pertOptPrecision_cvblMag L F hσ hτ ϕ, pertOptRHS_zero_left,
    inv_smul_one_of_ne_zero (div_ne_zero (sq_pos_of_pos hσ).ne' two_ne_zero), inv_div,
    Matrix.mul_smul, Matrix.mul_one, smul_mulVec, cvblMagMean_def]

/-- Exact Gaussian law of perturbation-optimization for the CVBL untruncated transformed-magnitude
proposal `g* | y, ϕ, τ²`. -/
theorem hasLaw_pertOptSample_cvblMag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (L : Matrix k n ℝ) (F : Matrix m n ℂ) {σ : ℝ} (hσ : 0 < σ)
    {τSq : k → ℝ} (hτ : ∀ j, 0 < τSq j) (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥)
    (ϕ : n → ℝ) (y : m → ℂ) {μTilde : Ω → EuclideanSpace ℝ k}
    (hμ : HasLaw μTilde (multivariateGaussian 0 (Matrix.diagonal τSq)) P)
    {yTilde : Ω → EuclideanSpace ℝ (m ⊕ m)}
    (hy : HasLaw yTilde (multivariateGaussian (WithLp.toLp 2 (splitVecReIm y))
      ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))) P) (hindep : IndepFun μTilde yTilde P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (pertOptSample (Matrix.diagonal τSq)
        ((σ ^ 2 / 2) • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ))
        L (splitMatrixReIm (F * phaseDiag ϕ)) (μTilde ω).ofLp (yTilde ω).ofLp))
      (multivariateGaussian (WithLp.toLp 2 (cvblMagMean L F σ τSq ϕ y))
        (cvblMagPrecision L F σ τSq ϕ)⁻¹) P := by
  have hPrec :=
    (pertOptPrecision_cvblMag L F hσ hτ ϕ).symm ▸ posDef_cvblMagPrecision L F hσ hτ hL ϕ
  simpa only [pertOptMean_cvblMag L F hσ hτ ϕ y, pertOptPrecision_cvblMag L F hσ hτ ϕ] using
    hasLaw_pertOptSample_diag_smul hτ (div_pos (sq_pos_of_pos hσ) two_pos) hPrec
      (splitVecReIm y) hμ hy hindep

end MagSpecializations

/-! ### Intended-domain non-vacuity witness on `Fin 4` -/

/-- Joint non-vacuity witness on `Fin 4`: for `τSq = ![1, 2, 3, 4]`, `F = (1 + I) • 1`, `L = 1`,
`ϕ = 0`, and `σ = 1`, all hypotheses of `hasLaw_pertOptSample_cvblMag` hold jointly. -/
theorem exists_hasLaw_pertOptSample_fin4 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (F : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix (Fin 4) (Fin 4) ℝ)
      (τSq ϕ : Fin 4 → ℝ) (y : Fin 4 → ℂ)
      (μTilde : Ω → EuclideanSpace ℝ (Fin 4))
      (yTilde : Ω → EuclideanSpace ℝ (Fin 4 ⊕ Fin 4)),
      IsProbabilityMeasure P ∧ (∀ j, 0 < τSq j) ∧ LinearMap.ker (Matrix.mulVecLin L) = ⊥ ∧
      IndepFun μTilde yTilde P ∧
      HasLaw μTilde (multivariateGaussian 0 (Matrix.diagonal τSq)) P ∧
      HasLaw yTilde (multivariateGaussian (WithLp.toLp 2 (splitVecReIm y))
        (((1 : ℝ) ^ 2 / 2) • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ))) P ∧
      HasLaw (fun ω ↦ WithLp.toLp 2 (pertOptSample (Matrix.diagonal τSq)
          (((1 : ℝ) ^ 2 / 2) • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ))
          L (splitMatrixReIm (F * phaseDiag ϕ)) (μTilde ω).ofLp (yTilde ω).ofLp))
        (multivariateGaussian (WithLp.toLp 2 (cvblMagMean L F 1 τSq ϕ y))
          (cvblMagPrecision L F 1 τSq ϕ)⁻¹) P := by
  let τSq : Fin 4 → ℝ := ![1, 2, 3, 4]
  let F : Matrix (Fin 4) (Fin 4) ℂ := (1 + Complex.I) • 1
  let y : Fin 4 → ℂ := fun j ↦ (j : ℂ) + Complex.I
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 4)) := multivariateGaussian 0 (Matrix.diagonal τSq)
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 4 ⊕ Fin 4)) :=
    multivariateGaussian (WithLp.toLp 2 (splitVecReIm y))
      (((1 : ℝ) ^ 2 / 2) • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ))
  have hτ : ∀ j : Fin 4, 0 < τSq j := fun j ↦ by fin_cases j <;> norm_num [τSq]
  have hL : LinearMap.ker (Matrix.mulVecLin (1 : Matrix (Fin 4) (Fin 4) ℝ)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun _ _ huv ↦ by simpa using huv
  exact ⟨_, inferInstance, μ₁.prod μ₂, F, 1, τSq, 0, y, Prod.fst, Prod.snd, inferInstance, hτ, hL,
    indepFun_prod measurable_id measurable_id, measurePreserving_fst.hasLaw,
    measurePreserving_snd.hasLaw, hasLaw_pertOptSample_cvblMag 1 F one_pos hτ hL 0 y
      measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
      (indepFun_prod measurable_id measurable_id)⟩

end

end Papers.arxiv_2403_16992
