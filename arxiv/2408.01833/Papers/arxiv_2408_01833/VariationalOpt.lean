module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Motta, Kevin J. Sung, James Shee,
   "Quantum algorithms for the variational optimization of correlated electronic states with
   stochastic reconfiguration and the linear method", arXiv:2408.01833,
   https://arxiv.org/abs/2408.01833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Reconfiguration, the Linear Method, and Symmetry-Constrained Updates

This module formalizes Section II (`main.tex`, lines 74–159,
Eqs. `SRlinear`, `eq:lin_eq_1`, `eq:overlap`, `eq:gradient`, `eq:hamiltonian`, `eq:lin_eq_2`,
`eq:rescaling_1`) and Section V.C (`main.tex`, lines 717–734, constrained parameter updates) of
Motta, Sung, and Shee (`arXiv:2408.01833`).

## Main definitions

* `Papers.arxiv_2408_01833.energyExpect`: variational energy `E(ψ) = Re ⟨ψ | H | ψ⟩`.
* `Papers.arxiv_2408_01833.orthDeriv`: semi-orthogonalized derivative
  `|Ψ̄^i⟩ = |Ψ^i⟩ - ⟨Ψ | Ψ^i⟩ |Ψ⟩` (`main.tex:110`).
* `Papers.arxiv_2408_01833.overlapMatrix`: Fubini–Study derivative overlap matrix `S`
  (Eq. `eq:overlap`, `main.tex:91`).
* `Papers.arxiv_2408_01833.energyGradient`: energy gradient vector `g`
  (Eq. `eq:gradient`, `main.tex:96`).
* `Papers.arxiv_2408_01833.projectedHamiltonian`: projected Hamiltonian matrix `ℋ`
  (Eq. `eq:hamiltonian`, `main.tex:138`).
* `Papers.arxiv_2408_01833.lmExpandedState`, `Papers.arxiv_2408_01833.lmRayleighQuotient`,
  `Papers.arxiv_2408_01833.lmBlockH`, `Papers.arxiv_2408_01833.lmBlockS`: linear-method
  expansion and generalized eigenvalue problem (Eq. `eq:hamiltonian`).
* `Papers.arxiv_2408_01833.lmRescale`: hyperparameter rescaling `x'` (Eq. `eq:rescaling_1`).

## Main results

* `Papers.arxiv_2408_01833.overlapMatrix_posSemidef`: `S` is real symmetric positive
  semidefinite.
* `Papers.arxiv_2408_01833.hasDerivAt_energyExpect_eq_gradient`: `∂E/∂θ_i = g_i` for Hermitian
  `H` and normalized differentiable states (Eq. `eq:gradient`).
* `Papers.arxiv_2408_01833.sr_elimination`: eliminating `x₀` from Eq. `SRlinear` yields
  `S x = -(τ/2) g` (Eq. `eq:lin_eq_1`).
* `Papers.arxiv_2408_01833.lm_stationary_iff_genEig`: first-order stationarity of the LM
  Rayleigh quotient is equivalent to the generalized eigenvalue equation (Eq. `eq:hamiltonian`).
* `Papers.arxiv_2408_01833.lm_genEig_iff_newton`: Newton recasting `(A + α S) x = -(1/2) g`
  with `A = ℋ - E S` and `α = E - E₀` (Eq. `eq:lin_eq_2`), plus `α > 0` at a minimizer when
  `g ≠ 0` and Tikhonov positive-definiteness restoration (`tikhonov_shift_posDef`).
* `Papers.arxiv_2408_01833.lmRescale_half`, `Papers.arxiv_2408_01833.norm_lmRescale_le`:
  exact bounds, endpoint values, and `ξ = 1/2` normalization identity for Eq. `eq:rescaling_1`.
* `Papers.arxiv_2408_01833.constrained_update_first_order_conserved`: first-order symmetry
  conservation for updates orthogonal to `∇B(θ)` (Section V.C, `main.tex:722–733`).
-/

public section

namespace Papers.arxiv_2408_01833

open Complex Matrix Finset Filter Topology Asymptotics
open scoped RealInnerProductSpace

section HermitianExpectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Variational energy expectation value `E(ψ) = Re ⟨ψ | H | ψ⟩`. -/
noncomputable def energyExpect (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  (inner ℂ ψ (H.toEuclideanLin ψ)).re

/-- Evaluation formula for `energyExpect`. -/
theorem energyExpect_eq (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    energyExpect H ψ = (inner ℂ ψ (H.toEuclideanLin ψ)).re := by
  rfl

/-- Multiplicativity of `Matrix.toEuclideanLin` on `EuclideanSpace ℂ ι`. -/
theorem toEuclideanLin_mul (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin ψ = A.toEuclideanLin (B.toEuclideanLin ψ) := by
  let b := (EuclideanSpace.basisFun ι ℂ).toBasis
  have h := Matrix.toLin_mul b b b A B
  have hψ := congrArg (fun f : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι ↦ f ψ) h
  simpa [b, Matrix.toEuclideanLin_eq_toLin_orthonormal] using hψ

/-- Identity law for `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one (ψ : EuclideanSpace ℂ ι) :
    (1 : Matrix ι ι ℂ).toEuclideanLin ψ = ψ := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rfl

/-- Entry formula for `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_ofLp (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (A.toEuclideanLin ψ).ofLp i = ∑ j : ι, A i j * ψ.ofLp j := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A Hermitian matrix `H` is symmetric with respect to the complex inner product on
`EuclideanSpace ℂ ι`. -/
theorem inner_toEuclideanLin_hermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (φ ψ : EuclideanSpace ℂ ι) :
    inner ℂ φ (H.toEuclideanLin ψ) = inner ℂ (H.toEuclideanLin φ) ψ := by
  have hadj : H.toEuclideanLin.adjoint = H.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
  rw [← LinearMap.adjoint_inner_left, hadj]

/-- For a Hermitian matrix `H`, `⟨ψ | H | ψ⟩` is real and equals `(energyExpect H ψ : ℂ)`. -/
theorem energyExpect_ofReal {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    (energyExpect H ψ : ℂ) = inner ℂ ψ (H.toEuclideanLin ψ) := by
  have hconj : starRingEnd ℂ (inner ℂ ψ (H.toEuclideanLin ψ)) =
      inner ℂ ψ (H.toEuclideanLin ψ) := by
    rw [inner_conj_symm, ← inner_toEuclideanLin_hermitian hH]
  have him : (inner ℂ ψ (H.toEuclideanLin ψ)).im = 0 := by
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  exact Complex.ext (by simp [energyExpect]) (by simp [him])

private lemma inner_toEuclideanLin_conj_symm {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (φ ψ : EuclideanSpace ℂ ι) :
    inner ℂ ψ (H.toEuclideanLin φ) = starRingEnd ℂ (inner ℂ φ (H.toEuclideanLin ψ)) := by
  rw [inner_conj_symm, inner_toEuclideanLin_hermitian hH]

private lemma re_inner_toEuclideanLin_symm {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (φ ψ : EuclideanSpace ℂ ι) :
    (inner ℂ ψ (H.toEuclideanLin φ)).re = (inner ℂ φ (H.toEuclideanLin ψ)).re := by
  rw [inner_toEuclideanLin_conj_symm hH, Complex.conj_re]

end HermitianExpectation

section VariationalDefinitions

variable {ι : Type*} [Fintype ι] {p : ℕ}

/-- Semi-orthogonalized derivative state `|Ψ̄^i⟩ = |Ψ^i⟩ - ⟨Ψ | Ψ^i⟩ |Ψ⟩` (`main.tex:110`). -/
noncomputable def orthDeriv (ψ : EuclideanSpace ℂ ι) (dψ : Fin p → EuclideanSpace ℂ ι)
    (i : Fin p) : EuclideanSpace ℂ ι :=
  dψ i - inner ℂ ψ (dψ i) • ψ

/-- Evaluation formula for `orthDeriv`. -/
theorem orthDeriv_eq (ψ : EuclideanSpace ℂ ι) (dψ : Fin p → EuclideanSpace ℂ ι) (i : Fin p) :
    orthDeriv ψ dψ i = dψ i - inner ℂ ψ (dψ i) • ψ := by
  rfl

/-- Derivative overlap matrix `S_{ij} = Re[⟨Ψ^i | Ψ^j⟩ - ⟨Ψ^i | Ψ⟩ ⟨Ψ | Ψ^j⟩]`
(Eq. `eq:overlap`, `main.tex:91`). -/
noncomputable def overlapMatrix (ψ : EuclideanSpace ℂ ι) (dψ : Fin p → EuclideanSpace ℂ ι) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (inner ℂ (dψ i) (dψ j) - inner ℂ (dψ i) ψ * inner ℂ ψ (dψ j)).re

/-- Entry formula for `overlapMatrix`. -/
theorem overlapMatrix_apply (ψ : EuclideanSpace ℂ ι) (dψ : Fin p → EuclideanSpace ℂ ι)
    (i j : Fin p) :
    overlapMatrix ψ dψ i j = (inner ℂ (dψ i) (dψ j) - inner ℂ (dψ i) ψ * inner ℂ ψ (dψ j)).re := by
  rfl

/-- Linear-method first-order expanded state `|Ψ'(x)⟩ = |Ψ⟩ + ∑_i x_i |Ψ̄^i⟩` (`main.tex:108`). -/
noncomputable def lmExpandedState (ψ : EuclideanSpace ℂ ι) (dψ : Fin p → EuclideanSpace ℂ ι)
    (x : Fin p → ℝ) : EuclideanSpace ℂ ι :=
  ψ + ∑ i : Fin p, (x i : ℂ) • orthDeriv ψ dψ i

/-- Block overlap matrix `[[1, 0], [0, S]]` in Eq. `eq:hamiltonian` (`main.tex:126–129`). -/
noncomputable def lmBlockS (ψ : EuclideanSpace ℂ ι) (dψ : Fin p → EuclideanSpace ℂ ι) :
    Matrix (Unit ⊕ Fin p) (Unit ⊕ Fin p) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (overlapMatrix ψ dψ)

variable [DecidableEq ι]

/-- Energy gradient vector `g_i = 2 Re[⟨Ψ^i | H | Ψ⟩ - E(ψ) ⟨Ψ^i | Ψ⟩]`
(Eq. `eq:gradient`, `main.tex:96`). -/
noncomputable def energyGradient (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (dψ : Fin p → EuclideanSpace ℂ ι) : Fin p → ℝ :=
  fun i ↦ 2 * (inner ℂ (dψ i) (H.toEuclideanLin ψ) -
    (energyExpect H ψ : ℂ) * inner ℂ (dψ i) ψ).re

/-- Entry formula for `energyGradient`. -/
theorem energyGradient_apply (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (dψ : Fin p → EuclideanSpace ℂ ι) (i : Fin p) :
    energyGradient H ψ dψ i = 2 * (inner ℂ (dψ i) (H.toEuclideanLin ψ) -
      (energyExpect H ψ : ℂ) * inner ℂ (dψ i) ψ).re := by
  rfl

/-- Projected Hamiltonian matrix `ℋ_{ij} = Re[⟨Ψ̄^i | H | Ψ̄^j⟩]`
(Eq. `eq:hamiltonian`, `main.tex:138`). -/
noncomputable def projectedHamiltonian (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (dψ : Fin p → EuclideanSpace ℂ ι) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (inner ℂ (orthDeriv ψ dψ i) (H.toEuclideanLin (orthDeriv ψ dψ j))).re

/-- Entry formula for `projectedHamiltonian`. -/
theorem projectedHamiltonian_apply (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (dψ : Fin p → EuclideanSpace ℂ ι) (i j : Fin p) :
    projectedHamiltonian H ψ dψ i j =
      (inner ℂ (orthDeriv ψ dψ i) (H.toEuclideanLin (orthDeriv ψ dψ j))).re := by
  rfl

/-- Variational Rayleigh quotient `E'(x) = ⟨Ψ'(x) | H | Ψ'(x)⟩ / ‖Ψ'(x)‖²` for the linear
method. -/
noncomputable def lmRayleighQuotient (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (dψ : Fin p → EuclideanSpace ℂ ι) (x : Fin p → ℝ) : ℝ :=
  energyExpect H (lmExpandedState ψ dψ x) / ‖lmExpandedState ψ dψ x‖ ^ 2

/-- Block Hamiltonian matrix `[[E, g^T/2], [g/2, ℋ]]` in Eq. `eq:hamiltonian`
(`main.tex:116–119`). -/
noncomputable def lmBlockH (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (dψ : Fin p → EuclideanSpace ℂ ι) : Matrix (Unit ⊕ Fin p) (Unit ⊕ Fin p) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ energyExpect H ψ)
    (Matrix.of fun _ j ↦ (1 / 2 : ℝ) * energyGradient H ψ dψ j)
    (Matrix.of fun i _ ↦ (1 / 2 : ℝ) * energyGradient H ψ dψ i)
    (projectedHamiltonian H ψ dψ)

end VariationalDefinitions

section RescalingDefs

variable {p : ℕ}

/-- Rescaling denominator `1 + (1 - ξ) Q / ((1 - ξ) + ξ √(1 + Q))` from Eq. `eq:rescaling_1`
(`main.tex:154`), where `Q = xᵀ S x`. -/
noncomputable def lmRescaleDenom (S : Matrix (Fin p) (Fin p) ℝ) (ξ : ℝ) (x : Fin p → ℝ) : ℝ :=
  let Q := x ⬝ᵥ (S *ᵥ x)
  1 + ((1 - ξ) * Q) / ((1 - ξ) + ξ * Real.sqrt (1 + Q))

/-- Rescaled LM parameter update `x'` from Eq. `eq:rescaling_1` (`main.tex:154`). -/
noncomputable def lmRescale (S : Matrix (Fin p) (Fin p) ℝ) (ξ : ℝ) (x : Fin p → ℝ) : Fin p → ℝ :=
  (lmRescaleDenom S ξ x)⁻¹ • x

end RescalingDefs

section OverlapProperties

variable {ι : Type*} [Fintype ι] {p : ℕ}

/-- Every semi-orthogonalized derivative `|Ψ̄^i⟩` is orthogonal to a normalized state `|Ψ⟩`. -/
theorem inner_psi_orthDeriv_eq_zero {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (dψ : Fin p → EuclideanSpace ℂ ι) (i : Fin p) :
    inner ℂ ψ (orthDeriv ψ dψ i) = 0 := by
  rw [orthDeriv, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

/-- Symmetry: `⟨Ψ̄^i | Ψ⟩ = 0` when `‖ψ‖ = 1`. -/
theorem inner_orthDeriv_psi_eq_zero {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (dψ : Fin p → EuclideanSpace ℂ ι) (i : Fin p) :
    inner ℂ (orthDeriv ψ dψ i) ψ = 0 := by
  rw [← inner_conj_symm, inner_psi_orthDeriv_eq_zero hψ, map_zero]

/-- For a normalized state `ψ`, `S_{ij} = Re ⟨Ψ̄^i | Ψ̄^j⟩`. -/
theorem overlapMatrix_eq_gram {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (dψ : Fin p → EuclideanSpace ℂ ι) (i j : Fin p) :
    overlapMatrix ψ dψ i j = (inner ℂ (orthDeriv ψ dψ i) (orthDeriv ψ dψ j)).re := by
  have hnorm : inner ℂ ψ ψ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  simp only [overlapMatrix, Matrix.of_apply, orthDeriv]
  congr 1
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, hnorm, mul_one, ← inner_conj_symm ψ (dψ i)]
  ring

/-- The overlap matrix `S` is real symmetric. -/
theorem overlapMatrix_isSymm (ψ : EuclideanSpace ℂ ι) (dψ : Fin p → EuclideanSpace ℂ ι) :
    (overlapMatrix ψ dψ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, overlapMatrix, Matrix.of_apply]
  have h1 : inner ℂ (dψ j) (dψ i) = starRingEnd ℂ (inner ℂ (dψ i) (dψ j)) :=
    (inner_conj_symm _ _).symm
  have h2 : inner ℂ (dψ j) ψ * inner ℂ ψ (dψ i) =
      starRingEnd ℂ (inner ℂ (dψ i) ψ * inner ℂ ψ (dψ j)) := by
    rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm]
  rw [h1, h2, ← map_sub, Complex.conj_re]

/-- Quadratic form identity `xᵀ S x = ‖∑_i x_i |Ψ̄^i⟩‖²` for normalized `ψ`. -/
theorem quadratic_overlapMatrix_eq_norm_sq {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (dψ : Fin p → EuclideanSpace ℂ ι) (x : Fin p → ℝ) :
    x ⬝ᵥ (overlapMatrix ψ dψ *ᵥ x) = ‖∑ i : Fin p, (x i : ℂ) • orthDeriv ψ dψ i‖ ^ 2 := by
  have hsq : ‖∑ i : Fin p, (x i : ℂ) • orthDeriv ψ dψ i‖ ^ 2 =
      (inner ℂ (∑ i : Fin p, (x i : ℂ) • orthDeriv ψ dψ i)
        (∑ j : Fin p, (x j : ℂ) • orthDeriv ψ dψ j)).re := by
    rw [inner_self_eq_norm_sq_to_K]
    exact_mod_cast (Complex.ofReal_re _).symm
  rw [hsq, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [overlapMatrix_eq_gram hψ]
  have hre : ((x j : ℂ) * ((x i : ℂ) * inner ℂ (orthDeriv ψ dψ i) (orthDeriv ψ dψ j))).re =
      x j * (x i * (inner ℂ (orthDeriv ψ dψ i) (orthDeriv ψ dψ j)).re) := by
    simp [Complex.mul_re]
  rw [hre]
  ring

/-- The derivative overlap matrix `S` is positive semidefinite for any normalized `ψ`. -/
theorem overlapMatrix_posSemidef {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (dψ : Fin p → EuclideanSpace ℂ ι) :
    (overlapMatrix ψ dψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨overlapMatrix_isSymm ψ dψ, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [quadratic_overlapMatrix_eq_norm_sq hψ]
  positivity

private lemma piLp_real_inner_eq_re_inner (x y : EuclideanSpace ℂ ι) :
    inner ℝ x y = (inner ℂ x y).re := by
  simp only [PiLp.inner_apply, Complex.re_sum, Complex.inner, RCLike.inner_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]

/-- Squared norm of the linear-method expanded state: `‖Ψ'(x)‖² = 1 + xᵀ S x`. -/
theorem lmExpandedState_norm_sq {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (dψ : Fin p → EuclideanSpace ℂ ι) (x : Fin p → ℝ) :
    ‖lmExpandedState ψ dψ x‖ ^ 2 = 1 + x ⬝ᵥ (overlapMatrix ψ dψ *ᵥ x) := by
  let w : EuclideanSpace ℂ ι := ∑ i : Fin p, (x i : ℂ) • orthDeriv ψ dψ i
  have horth : inner ℂ ψ w = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_right, inner_psi_orthDeriv_eq_zero hψ, mul_zero]
  have hreal : inner ℝ ψ w = 0 := by
    rw [piLp_real_inner_eq_re_inner, horth, Complex.zero_re]
  rw [lmExpandedState, norm_add_sq_real, hψ, one_pow, hreal, mul_zero, add_zero,
    quadratic_overlapMatrix_eq_norm_sq hψ]

/-- The expanded state `Ψ'(x)` has norm squared at least `1` (hence is never zero). -/
theorem lmExpandedState_norm_sq_ge_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (dψ : Fin p → EuclideanSpace ℂ ι) (x : Fin p → ℝ) :
    1 ≤ ‖lmExpandedState ψ dψ x‖ ^ 2 := by
  rw [lmExpandedState_norm_sq hψ, quadratic_overlapMatrix_eq_norm_sq hψ]
  linarith [sq_nonneg ‖∑ i : Fin p, (x i : ℂ) • orthDeriv ψ dψ i‖]

end OverlapProperties

section HamiltonianProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- The projected Hamiltonian matrix `ℋ` is real symmetric for Hermitian `H`. -/
theorem projectedHamiltonian_isSymm {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) (dψ : Fin p → EuclideanSpace ℂ ι) :
    (projectedHamiltonian H ψ dψ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, projectedHamiltonian, Matrix.of_apply]
  exact re_inner_toEuclideanLin_symm hH _ _

/-- Equivalent gradient formula using semi-orthogonalized derivatives:
`g_i = 2 Re ⟨Ψ̄^i | H | Ψ⟩`. -/
theorem energyGradient_eq_orthDeriv {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) (dψ : Fin p → EuclideanSpace ℂ ι) (i : Fin p) :
    energyGradient H ψ dψ i = 2 * (inner ℂ (orthDeriv ψ dψ i) (H.toEuclideanLin ψ)).re := by
  simp only [energyGradient, orthDeriv, inner_sub_left, inner_smul_left, ← energyExpect_ofReal hH,
    inner_conj_symm]
  congr 2
  ring

end HamiltonianProperties

section EnergyGradientDeriv

variable {ι : Type*} [Fintype ι]

/-- Along any differentiable path of unit vectors `‖φ s‖ = 1`, `Re ⟨φ'(t) | φ(t)⟩ = 0`. -/
theorem re_inner_deriv_self_eq_zero {φ : ℝ → EuclideanSpace ℂ ι} {v : EuclideanSpace ℂ ι} {t : ℝ}
    (hnorm : ∀ s, ‖φ s‖ = 1) (hderiv : HasDerivAt φ v t) :
    (inner ℂ v (φ t)).re = 0 := by
  have hconst : (fun s ↦ ‖φ s‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext s; simp [hnorm s]
  have hd1 : HasDerivAt (fun s ↦ ‖φ s‖ ^ 2) (2 * inner ℝ (φ t) v) t := by
    simpa [real_inner_comm] using hderiv.norm_sq
  have hd2 : HasDerivAt (fun s ↦ ‖φ s‖ ^ 2) 0 t := by
    rw [hconst]; exact hasDerivAt_const t (1 : ℝ)
  have hzero : 2 * inner ℝ (φ t) v = 0 := hd1.unique hd2
  have hre : (inner ℂ v (φ t)).re = inner ℝ (φ t) v := by
    rw [real_inner_comm, piLp_real_inner_eq_re_inner]
  linarith

variable [DecidableEq ι]

/-- Energy gradient identity (Eq. `eq:gradient`, `main.tex:96–98`): for Hermitian `H` and any
differentiable normalized state path `φ(s)` with `φ'(t) = v`,
`d/ds E(φ(s))|_{s=t} = 2 Re[⟨v | H | φ(t)⟩ - E(φ(t)) ⟨v | φ(t)⟩]`. -/
theorem hasDerivAt_energyExpect_eq_gradient {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {φ : ℝ → EuclideanSpace ℂ ι} {v : EuclideanSpace ℂ ι} {t : ℝ}
    (hnorm : ∀ s, ‖φ s‖ = 1) (hderiv : HasDerivAt φ v t) :
    HasDerivAt (fun s ↦ energyExpect H (φ s))
      (2 * (inner ℂ v (H.toEuclideanLin (φ t)) -
        (energyExpect H (φ t) : ℂ) * inner ℂ v (φ t)).re) t := by
  let L : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
    (H.toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ
  have hLderiv : HasDerivAt (fun s ↦ H.toEuclideanLin (φ s)) (H.toEuclideanLin v) t :=
    L.hasFDerivAt.comp_hasDerivAt t hderiv
  have hinner : HasDerivAt (fun s ↦ inner ℝ (φ s) (H.toEuclideanLin (φ s)))
      (inner ℝ (φ t) (H.toEuclideanLin v) + inner ℝ v (H.toEuclideanLin (φ t))) t :=
    hderiv.inner ℝ hLderiv
  have hfun : (fun s ↦ energyExpect H (φ s)) = fun s ↦ inner ℝ (φ s) (H.toEuclideanLin (φ s)) := by
    ext s
    exact (piLp_real_inner_eq_re_inner (φ s) (H.toEuclideanLin (φ s))).symm
  rw [hfun]
  have hval : inner ℝ (φ t) (H.toEuclideanLin v) + inner ℝ v (H.toEuclideanLin (φ t)) =
      2 * (inner ℂ v (H.toEuclideanLin (φ t)) -
        (energyExpect H (φ t) : ℂ) * inner ℂ v (φ t)).re := by
    have h1 : inner ℝ (φ t) (H.toEuclideanLin v) = (inner ℂ (φ t) (H.toEuclideanLin v)).re :=
      piLp_real_inner_eq_re_inner _ _
    have h2 : inner ℝ v (H.toEuclideanLin (φ t)) = (inner ℂ v (H.toEuclideanLin (φ t))).re :=
      piLp_real_inner_eq_re_inner _ _
    have hsym : (inner ℂ (φ t) (H.toEuclideanLin v)).re =
        (inner ℂ v (H.toEuclideanLin (φ t))).re := re_inner_toEuclideanLin_symm hH _ _
    have hvan : ((energyExpect H (φ t) : ℂ) * inner ℂ v (φ t)).re = 0 := by
      rw [Complex.re_ofReal_mul, re_inner_deriv_self_eq_zero hnorm hderiv, mul_zero]
    rw [h1, h2, hsym, Complex.sub_re, hvan, sub_zero]
    ring
  rwa [hval] at hinner

/-- Partial-derivative form of Eq. `eq:gradient` (`main.tex:96–98`) for a parameterized family
`ψ : (Fin p → ℝ) → EuclideanSpace ℂ ι`. -/
theorem hasDerivAt_energyExpect_coord {p : ℕ} {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : (Fin p → ℝ) → EuclideanSpace ℂ ι} {θ : Fin p → ℝ} {dψ : Fin p → EuclideanSpace ℂ ι}
    (hnorm : ∀ θ', ‖ψ θ'‖ = 1) (i : Fin p)
    (hderiv : HasDerivAt (fun s ↦ ψ (Function.update θ i s)) (dψ i) (θ i)) :
    HasDerivAt (fun s ↦ energyExpect H (ψ (Function.update θ i s)))
      (energyGradient H (ψ θ) dψ i) (θ i) := by
  have h := hasDerivAt_energyExpect_eq_gradient hH
    (fun s ↦ hnorm (Function.update θ i s)) hderiv
  simpa [energyGradient, Function.update_eq_self] using h

end EnergyGradientDeriv

section StochasticReconfiguration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- Elimination of `x₀` in Stochastic Reconfiguration (`SRlinear` → `eq:lin_eq_1`,
`main.tex:79–88`): for normalized `ψ` and Hermitian `H`, eliminating `x₀ : ℂ` via the `j = 0`
equation from the projected imaginary-time evolution system yields `S x = -(τ / 2) g` (and
conversely). -/
theorem sr_elimination {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (dψ : Fin p → EuclideanSpace ℂ ι) (τ : ℝ) (x : Fin p → ℝ) :
    (∃ x₀ : ℂ,
      inner ℂ ψ (ψ - (τ : ℂ) • H.toEuclideanLin ψ) =
        x₀ * inner ℂ ψ ψ + ∑ i : Fin p, inner ℂ ψ (dψ i) * (x i : ℂ) ∧
      ∀ j : Fin p,
        (inner ℂ (dψ j) (ψ - (τ : ℂ) • H.toEuclideanLin ψ)).re =
          (x₀ * inner ℂ (dψ j) ψ + ∑ i : Fin p, inner ℂ (dψ j) (dψ i) * (x i : ℂ)).re) ↔
    overlapMatrix ψ dψ *ᵥ x = (-(τ / 2)) • energyGradient H ψ dψ := by
  have hnorm : inner ℂ ψ ψ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have h0_lhs : inner ℂ ψ (ψ - (τ : ℂ) • H.toEuclideanLin ψ) =
      (1 : ℂ) - (τ : ℂ) * (energyExpect H ψ : ℂ) := by
    rw [inner_sub_right, inner_smul_right, hnorm, energyExpect_ofReal hH]
  have hre_ident : ∀ j : Fin p,
      ((inner ℂ (dψ j) ψ - (τ : ℂ) * inner ℂ (dψ j) (H.toEuclideanLin ψ)) -
        ((1 - (τ : ℂ) * (energyExpect H ψ : ℂ) -
          ∑ i : Fin p, inner ℂ ψ (dψ i) * (x i : ℂ)) * inner ℂ (dψ j) ψ +
        ∑ i : Fin p, inner ℂ (dψ j) (dψ i) * (x i : ℂ))).re =
      -(τ / 2) * energyGradient H ψ dψ j - (overlapMatrix ψ dψ *ᵥ x) j := fun j ↦ by
    have hsub :
        (inner ℂ (dψ j) ψ - (τ : ℂ) * inner ℂ (dψ j) (H.toEuclideanLin ψ)) -
          ((1 - (τ : ℂ) * (energyExpect H ψ : ℂ) -
            ∑ i : Fin p, inner ℂ ψ (dψ i) * (x i : ℂ)) * inner ℂ (dψ j) ψ +
          ∑ i : Fin p, inner ℂ (dψ j) (dψ i) * (x i : ℂ)) =
        -(τ : ℂ) * (inner ℂ (dψ j) (H.toEuclideanLin ψ) -
            (energyExpect H ψ : ℂ) * inner ℂ (dψ j) ψ) -
          ∑ i : Fin p, (inner ℂ (dψ j) (dψ i) -
            inner ℂ (dψ j) ψ * inner ℂ ψ (dψ i)) * (x i : ℂ) := by
      rw [sub_mul, sub_mul, one_mul, Finset.sum_mul, sub_eq_add_neg, sub_eq_add_neg]
      simp only [Finset.sum_sub_distrib, sub_mul]
      have hcomm :
          ∑ i : Fin p, inner ℂ ψ (dψ i) * (x i : ℂ) * inner ℂ (dψ j) ψ =
            ∑ i : Fin p, inner ℂ (dψ j) ψ * inner ℂ ψ (dψ i) * (x i : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hcomm]
      ring
    rw [hsub, Complex.sub_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.re_sum]
    have hsum : ∑ i : Fin p, ((inner ℂ (dψ j) (dψ i) -
          inner ℂ (dψ j) ψ * inner ℂ ψ (dψ i)) * (x i : ℂ)).re =
        (overlapMatrix ψ dψ *ᵥ x) j := by
      simp only [Matrix.mulVec, dotProduct, overlapMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
    rw [hsum, energyGradient]
    ring
  constructor
  · rintro ⟨x₀, hx₀, hj⟩
    rw [h0_lhs, hnorm, mul_one] at hx₀
    have hx₀_eq : x₀ = 1 - (τ : ℂ) * (energyExpect H ψ : ℂ) -
        ∑ i : Fin p, inner ℂ ψ (dψ i) * (x i : ℂ) := by
      linear_combination -hx₀
    ext j
    have hjj := hj j
    rw [hx₀_eq, inner_sub_right, inner_smul_right] at hjj
    have hzero : -(τ / 2) * energyGradient H ψ dψ j - (overlapMatrix ψ dψ *ᵥ x) j = 0 := by
      rw [← hre_ident j, Complex.sub_re]
      linarith
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · intro hS
    refine ⟨1 - (τ : ℂ) * (energyExpect H ψ : ℂ) -
      ∑ i : Fin p, inner ℂ ψ (dψ i) * (x i : ℂ), ?_, fun j ↦ ?_⟩
    · rw [h0_lhs, hnorm, mul_one]; ring
    · have hSj := congrFun hS j
      simp only [Pi.smul_apply, smul_eq_mul] at hSj
      rw [inner_sub_right, inner_smul_right]
      have hzero := hre_ident j
      rw [Complex.sub_re] at hzero
      linarith

end StochasticReconfiguration

section LinearMethod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- Numerator of the linear-method Rayleigh quotient:
`⟨Ψ'(x) | H | Ψ'(x)⟩ = E(ψ) + g · x + xᵀ ℋ x`. -/
theorem lmExpandedState_energy {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} (dψ : Fin p → EuclideanSpace ℂ ι) (x : Fin p → ℝ) :
    energyExpect H (lmExpandedState ψ dψ x) =
      energyExpect H ψ + energyGradient H ψ dψ ⬝ᵥ x +
        x ⬝ᵥ (projectedHamiltonian H ψ dψ *ᵥ x) := by
  let w : EuclideanSpace ℂ ι := ∑ i : Fin p, (x i : ℂ) • orthDeriv ψ dψ i
  have hlin : H.toEuclideanLin (ψ + w) = H.toEuclideanLin ψ + H.toEuclideanLin w := map_add _ _ _
  have hcross :
      (inner ℂ w (H.toEuclideanLin ψ)).re = (1 / 2 : ℝ) * (energyGradient H ψ dψ ⬝ᵥ x) := by
    rw [sum_inner, Complex.re_sum, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      energyGradient_eq_orthDeriv hH]
    ring
  have hquad : (inner ℂ w (H.toEuclideanLin w)).re =
      x ⬝ᵥ (projectedHamiltonian H ψ dψ *ᵥ x) := by
    rw [map_sum, sum_inner]
    simp only [inner_sum, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.re_sum, dotProduct, Matrix.mulVec, Finset.mul_sum, projectedHamiltonian,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hre : ((x j : ℂ) * ((x i : ℂ) *
        inner ℂ (orthDeriv ψ dψ i) (H.toEuclideanLin (orthDeriv ψ dψ j)))).re =
        x j * (x i * (inner ℂ (orthDeriv ψ dψ i) (H.toEuclideanLin (orthDeriv ψ dψ j))).re) := by
      simp [Complex.mul_re]
    rw [hre]
    ring
  simp only [energyExpect, lmExpandedState]
  change (inner ℂ (ψ + w) (H.toEuclideanLin (ψ + w))).re = _
  rw [hlin, inner_add_left, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
    Complex.add_re, re_inner_toEuclideanLin_symm hH w ψ, hcross, hquad]
  ring

private lemma hasDerivAt_dotProduct_update {n : ℕ} (v x : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t ↦ v ⬝ᵥ Function.update x j t) (v j) (x j) := by
  have hfun : (fun t ↦ v ⬝ᵥ Function.update x j t) =
      fun t ↦ (∑ i ∈ Finset.univ.erase j, v i * x i) + v j * t := by
    ext t
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hfun]
  have hd : HasDerivAt (fun t ↦ v j * t) (v j) (x j) := by
    simpa using (hasDerivAt_id (x j)).const_mul (v j)
  exact hd.const_add _

private lemma hasDerivAt_quad_update {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t ↦ Function.update x j t ⬝ᵥ (M *ᵥ Function.update x j t))
      (2 * (M *ᵥ x) j) (x j) := by
  let c₁ : ℝ := 2 * ∑ i ∈ Finset.univ.erase j, M j i * x i
  let c₀ : ℝ := ∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase j, x i * M i k * x k
  have hfun : (fun t ↦ Function.update x j t ⬝ᵥ (M *ᵥ Function.update x j t)) =
      fun t ↦ (M j j * t ^ 2 + c₁ * t) + c₀ := by
    ext t
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag : ∑ k : Fin n, Function.update x j t j * (M j k * Function.update x j t k) =
        M j j * t ^ 2 + (∑ k ∈ Finset.univ.erase j, M j k * x k) * t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      have h1 : t * (M j j * t) = M j j * t ^ 2 := by ring
      rw [h1, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      ring
    have hoff : ∑ i ∈ Finset.univ.erase j,
        ∑ k : Fin n, Function.update x j t i * (M i k * Function.update x j t k) =
        (∑ i ∈ Finset.univ.erase j, M j i * x i) * t + c₀ := by
      have hsplit : ∀ i ∈ Finset.univ.erase j,
          ∑ k : Fin n, Function.update x j t i * (M i k * Function.update x j t k) =
            M j i * x i * t + ∑ k ∈ Finset.univ.erase j, x i * M i k * x k := fun i hi ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
          Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hsym : M i j = M j i := by
          have := congrFun (congrFun hM j) i
          simpa [Matrix.transpose_apply] using this
        rw [hsym]
        have hhead : x i * (M j i * t) = M j i * x i * t := by ring
        rw [hhead]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_mul]
    rw [hdiag, hoff]
    simp only [c₁]
    ring
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ M j j * t ^ 2) (M j j * (2 * x j)) (x j) := by
    simpa using (hasDerivAt_pow 2 (x j)).const_mul (M j j)
  have hd2 : HasDerivAt (fun t : ℝ ↦ c₁ * t) c₁ (x j) := by
    simpa using (hasDerivAt_id (x j)).const_mul c₁
  have hd : HasDerivAt (fun t ↦ (M j j * t ^ 2 + c₁ * t) + c₀) (M j j * (2 * x j) + c₁) (x j) :=
    (hd1.add hd2).add_const c₀
  have hval : M j j * (2 * x j) + c₁ = 2 * (M *ᵥ x) j := by
    simp only [c₁, Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    ring
  rwa [hval] at hd

/-- Partial derivative of the linear-method Rayleigh quotient:
`∂_{x_j} E'(x) = (2 / (1 + xᵀ S x)) * ((1/2) g_j + (ℋ x)_j - E'(x) (S x)_j)`. -/
theorem hasDerivAt_lmRayleighQuotient {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (dψ : Fin p → EuclideanSpace ℂ ι)
    (x : Fin p → ℝ) (j : Fin p) :
    HasDerivAt (fun t ↦ lmRayleighQuotient H ψ dψ (Function.update x j t))
      ((2 / (1 + x ⬝ᵥ (overlapMatrix ψ dψ *ᵥ x))) *
        ((1 / 2 : ℝ) * energyGradient H ψ dψ j +
          (projectedHamiltonian H ψ dψ *ᵥ x) j -
          lmRayleighQuotient H ψ dψ x * (overlapMatrix ψ dψ *ᵥ x) j)) (x j) := by
  have hnum_fun : (fun t ↦ energyExpect H (lmExpandedState ψ dψ (Function.update x j t))) =
      fun t ↦ (energyExpect H ψ + energyGradient H ψ dψ ⬝ᵥ Function.update x j t) +
        Function.update x j t ⬝ᵥ (projectedHamiltonian H ψ dψ *ᵥ Function.update x j t) := by
    ext t; exact lmExpandedState_energy hH dψ _
  have hden_fun : (fun t ↦ ‖lmExpandedState ψ dψ (Function.update x j t)‖ ^ 2) =
      fun t ↦ 1 + Function.update x j t ⬝ᵥ (overlapMatrix ψ dψ *ᵥ Function.update x j t) := by
    ext t; exact lmExpandedState_norm_sq hψ dψ _
  have hnum_d : HasDerivAt (fun t ↦ energyExpect H (lmExpandedState ψ dψ (Function.update x j t)))
      (energyGradient H ψ dψ j + 2 * (projectedHamiltonian H ψ dψ *ᵥ x) j) (x j) := by
    rw [hnum_fun]
    exact ((hasDerivAt_dotProduct_update (energyGradient H ψ dψ) x j).const_add
      (energyExpect H ψ)).add (hasDerivAt_quad_update (projectedHamiltonian_isSymm hH ψ dψ) x j)
  have hden_d : HasDerivAt (fun t ↦ ‖lmExpandedState ψ dψ (Function.update x j t)‖ ^ 2)
      (2 * (overlapMatrix ψ dψ *ᵥ x) j) (x j) := by
    rw [hden_fun]
    exact (hasDerivAt_quad_update (overlapMatrix_isSymm ψ dψ) x j).const_add (1 : ℝ)
  have hden_pos : 0 < ‖lmExpandedState ψ dψ (Function.update x j (x j))‖ ^ 2 :=
    lt_of_lt_of_le zero_lt_one (lmExpandedState_norm_sq_ge_one hψ dψ _)
  have hq := hnum_d.div hden_d hden_pos.ne'
  simp only [Function.update_eq_self] at hq
  have hden_eq : ‖lmExpandedState ψ dψ x‖ ^ 2 = 1 + x ⬝ᵥ (overlapMatrix ψ dψ *ᵥ x) :=
    lmExpandedState_norm_sq hψ dψ x
  have hden_ne : 1 + x ⬝ᵥ (overlapMatrix ψ dψ *ᵥ x) ≠ 0 := by
    rw [← hden_eq]; exact (lt_of_lt_of_le zero_lt_one (lmExpandedState_norm_sq_ge_one hψ dψ x)).ne'
  have hsimp :
      ((energyGradient H ψ dψ j + 2 * (projectedHamiltonian H ψ dψ *ᵥ x) j) *
          ‖lmExpandedState ψ dψ x‖ ^ 2 -
        energyExpect H (lmExpandedState ψ dψ x) * (2 * (overlapMatrix ψ dψ *ᵥ x) j)) /
          (‖lmExpandedState ψ dψ x‖ ^ 2) ^ 2 =
      (2 / (1 + x ⬝ᵥ (overlapMatrix ψ dψ *ᵥ x))) *
        ((1 / 2 : ℝ) * energyGradient H ψ dψ j +
          (projectedHamiltonian H ψ dψ *ᵥ x) j -
          lmRayleighQuotient H ψ dψ x * (overlapMatrix ψ dψ *ᵥ x) j) := by
    rw [lmRayleighQuotient, hden_eq]
    field_simp [hden_ne]
  rwa [hsimp] at hq

/-- Linear Method generalized eigenvalue theorem (Eq. `eq:hamiltonian`, `main.tex:112–139`):
for Hermitian `H` and normalized `ψ`, first-order stationarity of the Rayleigh quotient
`E'(x) = ⟨Ψ'(x) | H | Ψ'(x)⟩ / ‖Ψ'(x)‖²` holds if and only if `(1, x)` satisfies the block
generalized eigenvalue equation with eigenvalue `E₀ = E'(x)`. -/
theorem lm_stationary_iff_genEig {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (dψ : Fin p → EuclideanSpace ℂ ι) (x : Fin p → ℝ) :
    (∀ j : Fin p, deriv (fun t ↦ lmRayleighQuotient H ψ dψ (Function.update x j t)) (x j) = 0) ↔
    lmBlockH H ψ dψ *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) x =
      lmRayleighQuotient H ψ dψ x • (lmBlockS ψ dψ *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) x) := by
  have hden_pos : 0 < 1 + x ⬝ᵥ (overlapMatrix ψ dψ *ᵥ x) := by
    rw [← lmExpandedState_norm_sq hψ dψ x]
    exact lt_of_lt_of_le zero_lt_one (lmExpandedState_norm_sq_ge_one hψ dψ x)
  have hfactor_ne : 2 / (1 + x ⬝ᵥ (overlapMatrix ψ dψ *ᵥ x)) ≠ 0 :=
    div_ne_zero two_ne_zero hden_pos.ne'
  have hderiv_zero :
      (∀ j : Fin p,
        deriv (fun t ↦ lmRayleighQuotient H ψ dψ (Function.update x j t)) (x j) = 0) ↔
      ∀ j : Fin p,
        (1 / 2 : ℝ) * energyGradient H ψ dψ j + (projectedHamiltonian H ψ dψ *ᵥ x) j =
          lmRayleighQuotient H ψ dψ x * (overlapMatrix ψ dψ *ᵥ x) j := by
    refine forall_congr' fun j ↦ ?_
    rw [(hasDerivAt_lmRayleighQuotient hH hψ dψ x j).deriv, mul_eq_zero]
    simp only [hfactor_ne, false_or, sub_eq_zero]
  rw [hderiv_zero]
  have hrow0 : ∀ u : Unit,
      (lmBlockH H ψ dψ *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) x) (Sum.inl u) =
        energyExpect H ψ + (1 / 2 : ℝ) * (energyGradient H ψ dψ ⬝ᵥ x) := fun u ↦ by
    simp [lmBlockH, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hrow1 : ∀ j : Fin p,
      (lmBlockH H ψ dψ *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) x) (Sum.inr j) =
        (1 / 2 : ℝ) * energyGradient H ψ dψ j + (projectedHamiltonian H ψ dψ *ᵥ x) j := fun j ↦ by
    simp [lmBlockH, Matrix.mulVec, dotProduct]
  have hsrow0 : ∀ u : Unit,
      (lmBlockS ψ dψ *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) x) (Sum.inl u) = 1 := fun u ↦ by
    simp [lmBlockS, Matrix.fromBlocks_mulVec]
  have hsrow1 : ∀ j : Fin p,
      (lmBlockS ψ dψ *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) x) (Sum.inr j) =
        (overlapMatrix ψ dψ *ᵥ x) j := fun j ↦ by
    simp [lmBlockS, Matrix.fromBlocks_mulVec]
  constructor
  · intro hstat
    ext k
    cases k with
    | inl u =>
        rw [hrow0 u, Pi.smul_apply, smul_eq_mul, hsrow0 u, mul_one]
        have hdot : (1 / 2 : ℝ) * (energyGradient H ψ dψ ⬝ᵥ x) +
            x ⬝ᵥ (projectedHamiltonian H ψ dψ *ᵥ x) =
            lmRayleighQuotient H ψ dψ x * (x ⬝ᵥ (overlapMatrix ψ dψ *ᵥ x)) := by
          simp only [dotProduct, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := hstat j
          linear_combination x j * hj
        have hray : energyExpect H ψ + energyGradient H ψ dψ ⬝ᵥ x +
            x ⬝ᵥ (projectedHamiltonian H ψ dψ *ᵥ x) =
            lmRayleighQuotient H ψ dψ x * (1 + x ⬝ᵥ (overlapMatrix ψ dψ *ᵥ x)) := by
          rw [← lmExpandedState_energy hH dψ x, ← lmExpandedState_norm_sq hψ dψ x,
            lmRayleighQuotient]
          exact (div_mul_cancel₀ _
            (by rw [lmExpandedState_norm_sq hψ dψ x]; exact hden_pos.ne')).symm
        linarith
    | inr j =>
        rw [hrow1 j, Pi.smul_apply, smul_eq_mul, hsrow1 j]
        exact hstat j
  · intro heig j
    have := congrFun heig (Sum.inr j)
    rwa [hrow1 j, Pi.smul_apply, smul_eq_mul, hsrow1 j] at this

/-- Newton recasting of the LM equations (Eq. `eq:lin_eq_2`, `main.tex:143–149`):
the second block row of Eq. `eq:hamiltonian` is equivalent to
`(A + α S) x = -(1/2) g`, where `A = ℋ - E(ψ) S` and `α = E(ψ) - E₀`. -/
theorem lm_genEig_iff_newton (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (dψ : Fin p → EuclideanSpace ℂ ι) (x : Fin p → ℝ) (E₀ : ℝ) :
    (∀ j : Fin p,
      (1 / 2 : ℝ) * energyGradient H ψ dψ j + (projectedHamiltonian H ψ dψ *ᵥ x) j =
        E₀ * (overlapMatrix ψ dψ *ᵥ x) j) ↔
    ((projectedHamiltonian H ψ dψ - energyExpect H ψ • overlapMatrix ψ dψ) +
        (energyExpect H ψ - E₀) • overlapMatrix ψ dψ) *ᵥ x =
      (-(1 / 2 : ℝ)) • energyGradient H ψ dψ := by
  have hmat :
      (projectedHamiltonian H ψ dψ - energyExpect H ψ • overlapMatrix ψ dψ) +
        (energyExpect H ψ - E₀) • overlapMatrix ψ dψ =
      projectedHamiltonian H ψ dψ - E₀ • overlapMatrix ψ dψ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmat, Matrix.sub_mulVec, Matrix.smul_mulVec]
  constructor
  · intro h
    ext j
    have hj := h j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · intro h j
    have hj := congrFun h j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj
    linarith

/-- Positivity of the LM shift `α = E(ψ) - E₀ > 0` (`main.tex:149`) when `x` minimizes the LM
Rayleigh quotient and the gradient `g ≠ 0`. -/
theorem lm_shift_pos_of_min {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (dψ : Fin p → EuclideanSpace ℂ ι) {x : Fin p → ℝ}
    (hmin : ∀ y : Fin p → ℝ, lmRayleighQuotient H ψ dψ x ≤ lmRayleighQuotient H ψ dψ y)
    (hg : energyGradient H ψ dψ ≠ 0) :
    0 < energyExpect H ψ - lmRayleighQuotient H ψ dψ x := by
  have ⟨j, hj⟩ : ∃ j : Fin p, energyGradient H ψ dψ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (funext h)
  let f : ℝ → ℝ := fun t ↦ lmRayleighQuotient H ψ dψ (Function.update 0 j t)
  have hf0 : f 0 = energyExpect H ψ := by
    have h0 : Function.update (0 : Fin p → ℝ) j 0 = 0 := Function.update_eq_self j 0
    simp only [f, h0, lmRayleighQuotient, lmExpandedState_energy hH dψ 0,
      lmExpandedState_norm_sq hψ dψ 0, dotProduct_zero, Matrix.mulVec_zero, add_zero, div_one]
  have hderiv : HasDerivAt f (energyGradient H ψ dψ j) 0 := by
    have h := hasDerivAt_lmRayleighQuotient hH hψ dψ 0 j
    simp only [Pi.zero_apply, Matrix.mulVec_zero, dotProduct_zero, add_zero, div_one,
      mul_zero, sub_zero] at h
    have hcoeff : (2 : ℝ) * ((1 / 2 : ℝ) * energyGradient H ψ dψ j) = energyGradient H ψ dψ j := by
      ring
    rwa [hcoeff] at h
  have hmin0 : ∀ t : ℝ, lmRayleighQuotient H ψ dψ x ≤ f t := fun t ↦ hmin _
  by_contra hle
  push Not at hle
  have hlocal : IsLocalMin f 0 := Filter.Eventually.of_forall fun t ↦ by
    have := hmin0 t
    linarith
  exact hj (IsLocalMin.hasDerivAt_eq_zero hlocal hderiv)

private lemma isHermitian_dotProduct_mulVec_ge_min_eigenvalue {p : ℕ} [Nonempty (Fin p)]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) (x : Fin p → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues
  let U : Matrix (Fin p) (Fin p) ℝ := (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  let y : Fin p → ℝ := Uᵀ *ᵥ x
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have h := hM.spectral_theorem
    simpa [U, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have hU : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
    simpa [U, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hvec : x ᵥ* U = y := by
    ext i
    simp [y, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have hquad : x ⬝ᵥ (M *ᵥ x) = ∑ i : Fin p, hM.eigenvalues i * (y i) ^ 2 := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hnorm : y ⬝ᵥ y = x ⬝ᵥ x := by
    calc y ⬝ᵥ y = (x ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ x) := congrArg (· ⬝ᵥ y) hvec.symm
      _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x U (Uᵀ *ᵥ x)).symm
      _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hU, Matrix.one_mulVec]
  rw [hquad, ← hnorm, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : μ ≤ hM.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
  have hsq : 0 ≤ (y i) ^ 2 := sq_nonneg (y i)
  nlinarith [sq (y i)]

/-- Tikhonov regularization (`main.tex:142`): for any symmetric real matrix `A` and positive
definite `S`, there exists `α₀` such that `A + α S` is positive definite for all `α > α₀`. -/
theorem tikhonov_shift_posDef {A S : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm) (hS : S.PosDef) :
    ∃ α₀ : ℝ, ∀ α : ℝ, α₀ < α → (A + α • S).PosDef := by
  have hAh : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  by_cases hp : p = 0
  · subst hp
    refine ⟨0, fun α _ ↦ ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hAh.add (hS.isHermitian.smul (IsSelfAdjoint.all α)), fun x hx ↦ ?_⟩
    exact absurd (Subsingleton.elim x 0) hx
  · have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
    let μA : ℝ := Finset.univ.inf' Finset.univ_nonempty hAh.eigenvalues
    let μS : ℝ := Finset.univ.inf' Finset.univ_nonempty hS.isHermitian.eigenvalues
    have hμS_pos : 0 < μS := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hS.eigenvalues_pos i
    refine ⟨max 0 ((-μA) / μS), fun α hα ↦ ?_⟩
    have hα0 : 0 < α := lt_of_le_of_lt (le_max_left _ _) hα
    have hα1 : (-μA) / μS < α := lt_of_le_of_lt (le_max_right _ _) hα
    have hlin : 0 < μA + α * μS := by
      have := (div_lt_iff₀ hμS_pos).mp hα1
      linarith
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hAh.add (hS.isHermitian.smul (IsSelfAdjoint.all α)), fun x hx ↦ ?_⟩
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hAx : μA * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) :=
      isHermitian_dotProduct_mulVec_ge_min_eigenvalue hAh x
    have hSx : μS * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) :=
      isHermitian_dotProduct_mulVec_ge_min_eigenvalue hS.isHermitian x
    have hx_pos : 0 < x ⬝ᵥ x := by
      obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      have hterm : 0 < x j * x j := mul_self_pos.mpr hj
      have hsum : x j * x j ≤ ∑ i : Fin p, x i * x i :=
        Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ j)
      exact lt_of_lt_of_le hterm hsum
    nlinarith

end LinearMethod

section Rescaling

variable {p : ℕ}

/-- For positive semidefinite `S` and `ξ ∈ [0, 1]`, the rescaling denominator in
Eq. `eq:rescaling_1` (`main.tex:154`) is at least `1`. -/
theorem lmRescaleDenom_ge_one {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (x : Fin p → ℝ) :
    1 ≤ lmRescaleDenom S ξ x := by
  have hQ : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 x
  have hsqrt : 1 ≤ Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := Real.sqrt_le_sqrt (by linarith)
  have hinner : 1 ≤ (1 - ξ) + ξ * Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := by nlinarith
  have hfrac : 0 ≤ ((1 - ξ) * (x ⬝ᵥ (S *ᵥ x))) /
      ((1 - ξ) + ξ * Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x))) := by
    apply div_nonneg <;> nlinarith
  simp only [lmRescaleDenom]
  linarith

/-- At `ξ = 1`, Eq. `eq:rescaling_1` performs no rescaling: `x' = x`. -/
theorem lmRescale_one (S : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    lmRescale S 1 x = x := by
  simp [lmRescale, lmRescaleDenom]

/-- At `ξ = 0`, Eq. `eq:rescaling_1` scales by `(1 + Q)⁻¹`. -/
theorem lmRescale_zero (S : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    lmRescale S 0 x = (1 + x ⬝ᵥ (S *ᵥ x))⁻¹ • x := by
  simp [lmRescale, lmRescaleDenom]

/-- At `ξ = 1/2` (the paper's initial setting, `main.tex:266`), Eq. `eq:rescaling_1` simplifies
identically to `x' = x / √(1 + Q) = x / ‖Ψ'(x)‖`. -/
theorem lmRescale_half {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (x : Fin p → ℝ) :
    lmRescale S (1 / 2) x = (Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)))⁻¹ • x := by
  have hQ : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 x
  have hsqrt_pos : 0 < Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := Real.sqrt_pos.mpr (by linarith)
  have hsq : (Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x))) ^ 2 = 1 + x ⬝ᵥ (S *ᵥ x) :=
    Real.sq_sqrt (by linarith)
  have hden : lmRescaleDenom S (1 / 2) x = Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := by
    simp only [lmRescaleDenom]
    have hne : (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) ≠ 0 := by
      linarith
    field_simp [hne]
    nlinarith [hsq]
  rw [lmRescale, hden]

/-- The rescaling denominator is monotonically decreasing in `ξ ≥ 0`. -/
theorem lmRescaleDenom_antitone {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {ξ₁ ξ₂ : ℝ} (h₁ : 0 ≤ ξ₁) (h₁₂ : ξ₁ ≤ ξ₂) (x : Fin p → ℝ) :
    lmRescaleDenom S ξ₂ x ≤ lmRescaleDenom S ξ₁ x := by
  have hQ : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 x
  have hsqrt : 1 ≤ Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := Real.sqrt_le_sqrt (by linarith)
  have hd1 : 0 < (1 - ξ₁) + ξ₁ * Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := by nlinarith
  have hd2 : 0 < (1 - ξ₂) + ξ₂ * Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := by nlinarith
  simp only [lmRescaleDenom]
  rw [add_le_add_iff_left, div_le_div_iff₀ hd2 hd1]
  have hdiff :
      (1 - ξ₁) * (x ⬝ᵥ (S *ᵥ x)) * ((1 - ξ₂) + ξ₂ * Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x))) -
      (1 - ξ₂) * (x ⬝ᵥ (S *ᵥ x)) * ((1 - ξ₁) + ξ₁ * Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x))) =
      (ξ₂ - ξ₁) * (x ⬝ᵥ (S *ᵥ x)) * Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := by
    ring
  have hnonneg : 0 ≤ (ξ₂ - ξ₁) * (x ⬝ᵥ (S *ᵥ x)) * Real.sqrt (1 + x ⬝ᵥ (S *ᵥ x)) := by
    apply mul_nonneg (mul_nonneg (by linarith) hQ) (by linarith)
  linarith

/-- Rescaling with `ξ ∈ [0, 1]` damps the Euclidean norm: `‖x'‖ ≤ ‖x‖`. -/
theorem norm_lmRescale_le {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (x : Fin p → ℝ) :
    ‖WithLp.toLp 2 (lmRescale S ξ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  have hge : 1 ≤ lmRescaleDenom S ξ x := lmRescaleDenom_ge_one hS hξ0 hξ1 x
  have hpos : 0 < lmRescaleDenom S ξ x := lt_of_lt_of_le zero_lt_one hge
  have hinv : (lmRescaleDenom S ξ x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
  have hsmul : WithLp.toLp 2 (lmRescale S ξ x) =
      (lmRescaleDenom S ξ x)⁻¹ • WithLp.toLp 2 x := rfl
  rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) hinv

end Rescaling

section ConstrainedOptimization

variable {p : ℕ}

/-- First-order Taylor expansion of an observable `B(θ)` (Section V.C, `main.tex:722–728`):
`B(θ + Δ) - B(θ) - ⟨∇B(θ), Δ⟩ = o(‖Δ‖)` as `Δ → 0`. -/
theorem observable_first_order_expansion {B : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ gB : EuclideanSpace ℝ (Fin p)}
    (hB : HasFDerivAt B (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) gB) θ) :
    (fun Δ : EuclideanSpace ℝ (Fin p) ↦ B (θ + Δ) - B θ - inner ℝ gB Δ) =o[𝓝 0] id := by
  have htend : Tendsto (fun Δ : EuclideanSpace ℝ (Fin p) ↦ θ + Δ) (𝓝 0) (𝓝 θ) := by
    have hcont : ContinuousAt (fun Δ : EuclideanSpace ℝ (Fin p) ↦ θ + Δ) 0 :=
      continuousAt_const.add continuousAt_id
    simpa only [ContinuousAt, add_zero] using hcont
  have ho := hB.isLittleO.comp_tendsto htend
  convert ho using 1
  · ext Δ; simp [InnerProductSpace.toDual_apply_apply]
  · ext Δ; simp

/-- First-order symmetry conservation (Section V.C, `main.tex:729–733`): along any update
direction `v` orthogonal to `∇B(θ)`, the directional derivative of `B` vanishes and
`B(θ + t v) - B(θ) = o(t)` as `t → 0`. -/
theorem constrained_update_first_order_conserved {B : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ gB v : EuclideanSpace ℝ (Fin p)}
    (hB : HasFDerivAt B (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) gB) θ)
    (horth : inner ℝ gB v = 0) :
    HasDerivAt (fun t : ℝ ↦ B (θ + t • v)) 0 0 ∧
      (fun t : ℝ ↦ B (θ + t • v) - B θ) =o[𝓝 0] id := by
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have hB0 : HasFDerivAt B (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) gB)
      (θ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hB
  have hcomp : HasDerivAt (fun t : ℝ ↦ B (θ + t • v)) (inner ℝ gB v) 0 := by
    have h := hB0.comp_hasDerivAt (0 : ℝ) hline
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h
  rw [horth] at hcomp
  refine ⟨hcomp, ?_⟩
  have ho := hcomp.isLittleO
  convert ho using 1
  · ext t; simp
  · ext t; simp

/-- Quantitative `O(‖Δ‖²)` bound for symmetry-constrained updates (Section V.C, `main.tex:726–732`):
if `B` has `L`-Lipschitz gradient everywhere and `⟨∇B(θ), Δ⟩ = 0`, then
`|B(θ + Δ) - B(θ)| ≤ (L / 2) ‖Δ‖²`. -/
theorem constrained_update_quadratic_bound {B : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradB : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {L : ℝ}
    (hdiff : ∀ x, HasFDerivAt B (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (gradB x)) x)
    (hlip : ∀ x y, ‖gradB x - gradB y‖ ≤ L * ‖x - y‖)
    {θ Δ : EuclideanSpace ℝ (Fin p)} (horth : inner ℝ (gradB θ) Δ = 0) :
    |B (θ + Δ) - B θ| ≤ (L / 2) * ‖Δ‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ B (θ + t • Δ)
  have hg : ∀ t : ℝ, HasDerivAt g (inner ℝ (gradB (θ + t • Δ)) Δ) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ θ + s • Δ) Δ t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const Δ).const_add θ
    have h := (hdiff (θ + t • Δ)).comp_hasDerivAt t hline
    simpa only [g, Function.comp_def, InnerProductSpace.toDual_apply_apply] using h
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖inner ℝ (gradB (θ + t • Δ)) Δ‖ ≤ (L * ‖Δ‖ ^ 2) * t := fun t ht ↦ by
    have heq : inner ℝ (gradB (θ + t • Δ)) Δ = inner ℝ (gradB (θ + t • Δ) - gradB θ) Δ := by
      rw [inner_sub_left, horth, sub_zero]
    rw [heq]
    calc ‖inner ℝ (gradB (θ + t • Δ) - gradB θ) Δ‖
        ≤ ‖gradB (θ + t • Δ) - gradB θ‖ * ‖Δ‖ := norm_inner_le_norm _ _
      _ ≤ (L * ‖(θ + t • Δ) - θ‖) * ‖Δ‖ := by gcongr; exact hlip _ _
      _ = (L * ‖Δ‖ ^ 2) * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          ring
  let hplus : ℝ → ℝ := fun t ↦ g t - (L / 2) * ‖Δ‖ ^ 2 * t ^ 2
  let hminus : ℝ → ℝ := fun t ↦ g t + (L / 2) * ‖Δ‖ ^ 2 * t ^ 2
  have hplus_deriv : ∀ t : ℝ,
      HasDerivAt hplus (inner ℝ (gradB (θ + t • Δ)) Δ - L * ‖Δ‖ ^ 2 * t) t := fun t ↦ by
    have h := (hg t).sub ((hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖Δ‖ ^ 2))
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hminus_deriv : ∀ t : ℝ,
      HasDerivAt hminus (inner ℝ (gradB (θ + t • Δ)) Δ + L * ‖Δ‖ ^ 2 * t) t := fun t ↦ by
    have h := (hg t).add ((hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖Δ‖ ^ 2))
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hplus_anti : AntitoneOn hplus (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t _ ↦ (hplus_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hplus_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hplus_deriv t).deriv]
      have hle := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hbd t ht')
      linarith
  have hminus_mono : MonotoneOn hminus (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ ↦ (hminus_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hminus_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hminus_deriv t).deriv]
      have hle := le_trans (neg_le_abs _) (by simpa [Real.norm_eq_abs] using hbd t ht')
      linarith
  have h1 := hplus_anti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h2 := hminus_mono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [hplus, hminus, g, one_smul, zero_smul, add_zero, one_pow, zero_pow two_ne_zero,
    mul_one, mul_zero, sub_zero] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Orthonormal-basis characterization of the symmetry-preserving subspace (`main.tex:731`):
for any orthonormal basis `{e_i}` with `e_0 = ∇B(θ) / ‖∇B(θ)‖` (`∇B(θ) ≠ 0`), an update `Δ` is
orthogonal to `∇B(θ)` if and only if its first basis coordinate vanishes. -/
theorem orth_iff_first_coord_zero {hp : 0 < p}
    (e : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)))
    {gB : EuclideanSpace ℝ (Fin p)} (hgB : gB ≠ 0)
    (he0 : e ⟨0, hp⟩ = (‖gB‖⁻¹ : ℝ) • gB) (Δ : EuclideanSpace ℝ (Fin p)) :
    inner ℝ gB Δ = 0 ↔ e.repr Δ ⟨0, hp⟩ = 0 := by
  rw [e.repr_apply_apply, he0, inner_smul_left, RCLike.conj_to_real, mul_eq_zero]
  simp [inv_ne_zero (norm_ne_zero_iff.mpr hgB)]

end ConstrainedOptimization

end Papers.arxiv_2408_01833
