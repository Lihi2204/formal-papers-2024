module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Chen, Michael C. Dallaston,
   "Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion
   model", arXiv:2411.12232 (v2), https://arxiv.org/abs/2411.12232v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12232.Model
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

/-!
# Three-Dimensional Phase-Space Linearization and Unstable Manifold Structure

This module formalizes under standard Lean axioms the phase-space linearization, spectral
analysis, resonance Jordan structure, and smooth two-dimensional local unstable manifold structure
for `invasionODEField γ c` of Yuhui Chen and Michael C. Dallaston (`arXiv:2411.12232v2`).

## Main declarations

* `Papers.arxiv_2411_12232.invadedJacobian`, `Papers.arxiv_2411_12232.invadedLinearization`,
  `Papers.arxiv_2411_12232.hasFDerivAt_invasionODEField_invadedEquilibrium`: Fréchet derivative at
  `(1, 0, 0)`, characteristic polynomial factorization (`λ₁ = γ / c`, `λ₂`, `λ₃`), eigenvectors, and
  the `λ₁ = λ₂` resonance Jordan block.
* `Papers.arxiv_2411_12232.invadedStableProj`,
  `Papers.arxiv_2411_12232.finrank_unstableSubspace_invadedEquilibrium`,
  `Papers.arxiv_2411_12232.exists_invaded_localUnstableManifold`: spectral projection,
  exponential dichotomy for `γ, c > 0`, and smooth `C^n` 2D local unstable manifold at `(1, 0, 0)`.
* `Papers.arxiv_2411_12232.residentJacobian`, `Papers.arxiv_2411_12232.residentLinearization`,
  `Papers.arxiv_2411_12232.hasFDerivAt_invasionODEField_residentEquilibrium`: Fréchet
  derivative at `(0, V_∞, 0)` (`V_∞ ≠ 1`), real/complex factorizations, and linearly independent
  eigenvectors.

## Source correspondence

* Section 3 (`article.tex`, lines 216--238): `eqs:eigsAtNegativeInfinity`, `eq:eigsAtInfinity`, and
  the 2D unstable manifold of `(1, 0, 0)`.

## Formalization Notes

* In `arXiv:2411.12232v2` (`article.tex`, line 222), the `λ₁ = γ / c` eigenvector at `(1, 0, 0)` is
  written as `[0, 1, 0]^T`. Because `∂F₂/∂V (1, 0, 0) = 1`, `J * [0, 1, 0]^T = [0, γ / c, 1]^T`,
  never a scalar multiple of `[0, 1, 0]^T` (`paperInvadedVec1_not_eigenvector`). The exact scaled
  eigenvector is `[1, (γ / c)^2 + γ - 1, γ / c]^T` (`invadedJacobian_mulVec_eigvec1Scaled`),
  normalizing to `invadedEigvec1` when `λ₁ ≠ λ₂`; when `λ₁ = λ₂`, the geometric `λ₁`-eigenspace
  is 1-dimensional spanned by `[1, 0, λ₂]^T`, while the 2-dimensional unstable subspace and smooth
  local unstable manifold persist for all `γ, c > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_12232

open Filter Matrix Metric NormedSpace Polynomial Set Topology
open scoped Matrix NNReal

/-! ### 1. Exact Fréchet Linearization and Eigenstructure at `(1, 0, 0)` -/

private theorem hasFDerivAt_invasionODEField_eq_aux (γ c : ℝ) {p₀ : Fin 3 → ℝ}
    (hp1 : p₀ 1 ≠ 1) (hp2 : p₀ 2 = 0) (hp01 : p₀ 0 * p₀ 1 = 0)
    (hzero : p₀ 0 * (1 - p₀ 0 - p₀ 1) = 0) (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (hL : ∀ v : Fin 3 → ℝ, L v 0 = v 2 ∧
      L v 1 = (γ / c) * p₀ 1 * v 0 + (γ / c) * p₀ 0 * v 1 ∧
      L v 2 = (1 / (1 - p₀ 1)) * (((2 * p₀ 0 + p₀ 1 - 1) * v 0 + p₀ 0 * v 1) - c * v 2)) :
    HasFDerivAt (invasionODEField γ c) L p₀ := by
  let L₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let L₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let L₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hL₀ : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 0) L₀ p₀ := L₀.hasFDerivAt
  have hL₁ : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 1) L₁ p₀ := L₁.hasFDerivAt
  have hL₂ : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 2) L₂ p₀ := L₂.hasFDerivAt
  let D₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ((γ / c) * p₀ 1) • L₀ + ((γ / c) * p₀ 0) • L₁
  have h1 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ (γ / c) * p 0 * p 1) D₁ p₀ := by
    convert (hL₀.const_mul (γ / c)).mul hL₁ using 1; ext v; simp [D₁, L₀, L₁]; ring
  have hinv : HasFDerivAt (fun p : Fin 3 → ℝ ↦ 1 / (1 - p 1))
      ((1 / (1 - p₀ 1) ^ 2) • L₁) p₀ := by
    have hcomp := (hasDerivAt_inv (sub_ne_zero.mpr hp1.symm)).comp_hasFDerivAt p₀ (hL₁.const_sub 1)
    rw [show (fun p : Fin 3 → ℝ ↦ 1 / (1 - p 1)) = (fun y : ℝ ↦ y⁻¹) ∘ (fun p ↦ 1 - p 1) from
      funext fun _ ↦ one_div _]
    convert hcomp using 1; ext v; simp [L₁]
  let Dnum : (Fin 3 → ℝ) →L[ℝ] ℝ := (2 * p₀ 0 + p₀ 1 - 1) • L₀ + p₀ 0 • L₁ - c • L₂
  have hnum : HasFDerivAt
      (fun p : Fin 3 → ℝ ↦ (γ / c) * p 0 * p 1 * p 2 - c * p 2 - p 0 * (1 - p 0 - p 1))
      Dnum p₀ := by
    have hA : HasFDerivAt (fun p : Fin 3 → ℝ ↦ (γ / c) * p 0 * p 1 * p 2)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) p₀ := by
      convert ((hL₀.const_mul (γ / c)).mul hL₁).mul hL₂ using 1; ext v
      have hmul0 : (γ / c) * p₀ 0 * p₀ 1 * v 2 = (γ / c) * (p₀ 0 * p₀ 1) * v 2 := by ring
      simp [L₀, L₁, L₂, hp2, hmul0, hp01]
    have hC : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 0 * (1 - p 0 - p 1))
        ((1 - 2 * p₀ 0 - p₀ 1) • L₀ - p₀ 0 • L₁) p₀ := by
      convert hL₀.mul ((hL₀.const_sub 1).sub hL₁) using 1; ext v; simp [L₀, L₁]; ring
    convert (hA.sub (hL₂.const_mul c)).sub hC using 1; ext v; simp [Dnum, L₀, L₁, L₂]; ring
  let D₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := (1 / (1 - p₀ 1)) • Dnum
  have h2 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ (1 / (1 - p 1)) *
      ((γ / c) * p 0 * p 1 * p 2 - c * p 2 - p 0 * (1 - p 0 - p 1))) D₂ p₀ := by
    convert hinv.mul hnum using 1; ext v; simp [D₂, Dnum, L₀, L₁, L₂, hp2, hzero]
  have hpi : HasFDerivAt (fun p i ↦ invasionODEField γ c p i)
      (ContinuousLinearMap.pi ![L₂, D₁, D₂]) p₀ := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simpa [invasionODEField_apply_zero] using hL₂
    · simpa [invasionODEField_apply_one] using h1
    · simpa [invasionODEField_apply_two] using h2
  have hLeq : ContinuousLinearMap.pi ![L₂, D₁, D₂] = L := by
    ext v i; obtain ⟨h0, h1', h2'⟩ := hL v
    fin_cases i <;> simp [D₁, D₂, Dnum, L₀, L₁, L₂, h0, h1', h2']
  rwa [hLeq] at hpi

/-- The `3 × 3` Jacobian matrix of `invasionODEField γ c` at `invadedEquilibrium = (1, 0, 0)`. -/
def invadedJacobian (γ c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![0, γ / c, 0], ![1, 1, -c]]
theorem invadedJacobian_def (γ c : ℝ) :
    invadedJacobian γ c = Matrix.of ![![0, 0, 1], ![0, γ / c, 0], ![1, 1, -c]] := by rfl

@[simp, grind =] theorem invadedJacobian_mulVec (γ c : ℝ) (v : Fin 3 → ℝ) :
    invadedJacobian γ c *ᵥ v = ![v 2, (γ / c) * v 1, v 0 + v 1 - c * v 2] := by
  ext i; fin_cases i <;> simp [invadedJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Continuous linear map induced by `invadedJacobian γ c` on `Fin 3 → ℝ`. -/
def invadedLinearization (γ c : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (invadedJacobian γ c)).toContinuousLinearMap
theorem invadedLinearization_def (γ c : ℝ) :
    invadedLinearization γ c =
      (Matrix.toLin' (invadedJacobian γ c)).toContinuousLinearMap := by rfl

@[simp, grind =] theorem invadedLinearization_apply (γ c : ℝ) (v : Fin 3 → ℝ) :
    invadedLinearization γ c v = invadedJacobian γ c *ᵥ v := by simp [invadedLinearization]

/-- Exact Fréchet derivative of `invasionODEField γ c` at `invadedEquilibrium = ![1, 0, 0]`. -/
theorem hasFDerivAt_invasionODEField_invadedEquilibrium (γ c : ℝ) :
    HasFDerivAt (invasionODEField γ c) (invadedLinearization γ c) invadedEquilibrium :=
  hasFDerivAt_invasionODEField_eq_aux γ c (by simp) (by simp) (by simp) (by simp)
    (invadedLinearization γ c) fun v ↦ ⟨by simp, by simp, by simp; ring⟩

/-- First eigenvalue `λ₁ = γ / c` at `(1, 0, 0)`. -/
def invadedEig1 (γ c : ℝ) : ℝ := γ / c
theorem invadedEig1_def (γ c : ℝ) : invadedEig1 γ c = γ / c := by rfl

/-- Second (positive Fisher--KPP) eigenvalue `λ₂ = (-c + √(c² + 4)) / 2` at `(1, 0, 0)`. -/
def invadedEig2 (c : ℝ) : ℝ := (-c + Real.sqrt (c ^ 2 + 4)) / 2
theorem invadedEig2_def (c : ℝ) : invadedEig2 c = (-c + Real.sqrt (c ^ 2 + 4)) / 2 := by rfl

/-- Third (negative) eigenvalue `λ₃ = (-c - √(c² + 4)) / 2` at `(1, 0, 0)`. -/
def invadedEig3 (c : ℝ) : ℝ := (-c - Real.sqrt (c ^ 2 + 4)) / 2
theorem invadedEig3_def (c : ℝ) : invadedEig3 c = (-c - Real.sqrt (c ^ 2 + 4)) / 2 := by rfl

theorem invadedEig1_pos {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) : 0 < invadedEig1 γ c := div_pos hγ hc
theorem invadedEig2_pos (c : ℝ) : 0 < invadedEig2 c := by
  rw [invadedEig2_def]
  have hsqrt : |c| < Real.sqrt (c ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  linarith [le_abs_self c]
theorem invadedEig3_neg (c : ℝ) : invadedEig3 c < 0 := by
  rw [invadedEig3_def]
  have hsqrt : |c| < Real.sqrt (c ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  linarith [neg_le_abs c]
theorem invadedEig3_lt_invadedEig2 (c : ℝ) : invadedEig3 c < invadedEig2 c :=
  lt_trans (invadedEig3_neg c) (invadedEig2_pos c)
@[simp, grind =] theorem invadedEig2_add_invadedEig3 (c : ℝ) :
    invadedEig2 c + invadedEig3 c = -c := by rw [invadedEig2_def, invadedEig3_def]; ring
@[simp, grind =] theorem invadedEig2_mul_invadedEig3 (c : ℝ) :
    invadedEig2 c * invadedEig3 c = -1 := by
  rw [invadedEig2_def, invadedEig3_def]
  linear_combination -(1 / 4 : ℝ) * (Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + 4))
theorem invadedEig2_sq (c : ℝ) : invadedEig2 c ^ 2 = 1 - c * invadedEig2 c := by
  linear_combination invadedEig2 c * (invadedEig2_add_invadedEig3 c) - invadedEig2_mul_invadedEig3 c
theorem invadedEig3_sq (c : ℝ) : invadedEig3 c ^ 2 = 1 - c * invadedEig3 c := by
  linear_combination invadedEig3 c * (invadedEig2_add_invadedEig3 c) - invadedEig2_mul_invadedEig3 c

/-- Exact factorization of the characteristic polynomial of `invadedJacobian γ c`. -/
theorem charpoly_invadedJacobian (γ c : ℝ) :
    (invadedJacobian γ c).charpoly =
      (X - C (invadedEig1 γ c)) * (X - C (invadedEig2 c)) * (X - C (invadedEig3 c)) := by
  suffices H : (invadedJacobian γ c).charpoly = (X - C (γ / c)) * (X ^ 2 + C c * X - 1) by
    rw [H, invadedEig1_def]
    have hsum : C (invadedEig2 c) + C (invadedEig3 c) = -C c := by
      rw [← map_add, invadedEig2_add_invadedEig3, map_neg]
    have hmul : C (invadedEig2 c) * C (invadedEig3 c) = -1 := by
      rw [← map_mul, invadedEig2_mul_invadedEig3, map_neg, map_one]
    linear_combination (X ^ 2 - C (γ / c) * X) * hsum - (X - C (γ / c)) * hmul
  rw [Matrix.charpoly, Matrix.det_fin_three]; simp [invadedJacobian, Matrix.charmatrix]; ring

/-- Eigenvector `E₂ = [1, 0, λ₂]^T` at `(1, 0, 0)`. -/
def invadedEigvec2 (c : ℝ) : Fin 3 → ℝ := ![1, 0, invadedEig2 c]
theorem invadedEigvec2_def (c : ℝ) : invadedEigvec2 c = ![1, 0, invadedEig2 c] := by rfl

/-- Eigenvector `E₃ = [1, 0, λ₃]^T` at `(1, 0, 0)`. -/
def invadedEigvec3 (c : ℝ) : Fin 3 → ℝ := ![1, 0, invadedEig3 c]
theorem invadedEigvec3_def (c : ℝ) : invadedEigvec3 c = ![1, 0, invadedEig3 c] := by rfl

/-- Vector `[0, 1, 0]^T` printed as `E₁` in `arXiv:2411.12232v2` (`eqs:eigsAtNegativeInfinity`). -/
def paperInvadedVec1 : Fin 3 → ℝ := ![0, 1, 0]
theorem paperInvadedVec1_def : paperInvadedVec1 = ![0, 1, 0] := by rfl

/-- Polynomial-scaled exact eigenvector `[1, (γ / c)² + γ - 1, γ / c]^T` for `λ₁ = γ / c`. -/
def invadedEigvec1Scaled (γ c : ℝ) : Fin 3 → ℝ := ![1, (γ / c) ^ 2 + γ - 1, γ / c]
theorem invadedEigvec1Scaled_def (γ c : ℝ) :
    invadedEigvec1Scaled γ c = ![1, (γ / c) ^ 2 + γ - 1, γ / c] := by rfl

/-- Unit-`V`-coordinate normalized eigenvector for `λ₁ = γ / c` when `λ₁ ≠ λ₂`. -/
def invadedEigvec1 (γ c : ℝ) : Fin 3 → ℝ :=
  ![((γ / c) ^ 2 + γ - 1)⁻¹, 1, (γ / c) / ((γ / c) ^ 2 + γ - 1)]
theorem invadedEigvec1_def (γ c : ℝ) :
    invadedEigvec1 γ c = ![((γ / c) ^ 2 + γ - 1)⁻¹, 1, (γ / c) / ((γ / c) ^ 2 + γ - 1)] := by
  rfl

private theorem invadedJacobian_mulVec_of_sq (γ c : ℝ) {r : ℝ} (hr : r ^ 2 = 1 - c * r) :
    invadedJacobian γ c *ᵥ ![1, 0, r] = r • ![1, 0, r] := by
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, invadedJacobian_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero, mul_one]
  rw [← sq]; exact hr.symm

theorem invadedJacobian_mulVec_eigvec2 (γ c : ℝ) :
    invadedJacobian γ c *ᵥ invadedEigvec2 c = invadedEig2 c • invadedEigvec2 c :=
  invadedJacobian_mulVec_of_sq γ c (invadedEig2_sq c)

theorem invadedJacobian_mulVec_eigvec3 (γ c : ℝ) :
    invadedJacobian γ c *ᵥ invadedEigvec3 c = invadedEig3 c • invadedEigvec3 c :=
  invadedJacobian_mulVec_of_sq γ c (invadedEig3_sq c)

theorem invadedJacobian_mulVec_paperInvadedVec1 (γ c : ℝ) :
    invadedJacobian γ c *ᵥ paperInvadedVec1 = ![0, γ / c, 1] := by
  ext i; fin_cases i <;> simp [paperInvadedVec1]

/-- **Counterexample to the stated `E₁ = [0, 1, 0]^T` in `eqs:eigsAtNegativeInfinity`**: for every
`γ, c : ℝ`, `invadedJacobian γ c *ᵥ [0, 1, 0]^T = [0, γ / c, 1]^T`, whose third coordinate is
`1 ≠ 0`, so `[0, 1, 0]^T` is never an eigenvector at `(1, 0, 0)`. -/
theorem paperInvadedVec1_not_eigenvector (γ c : ℝ) :
    ¬ ∃ μ : ℝ, invadedJacobian γ c *ᵥ paperInvadedVec1 = μ • paperInvadedVec1 := by
  rintro ⟨μ, hμ⟩; have h2 := congrFun hμ 2; simp [paperInvadedVec1] at h2

/-- Direct Fréchet-derivative version of `paperInvadedVec1_not_eigenvector` for `invasionODEField`.
-/
theorem not_eigenvector_fderiv_invasionODEField_paperInvadedVec1 (γ c : ℝ) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (invasionODEField γ c) L invadedEquilibrium ∧
      L paperInvadedVec1 = ![0, γ / c, 1] ∧
      ¬ ∃ μ : ℝ, L paperInvadedVec1 = μ • paperInvadedVec1 :=
  ⟨invadedLinearization γ c, hasFDerivAt_invasionODEField_invadedEquilibrium γ c,
    invadedJacobian_mulVec_paperInvadedVec1 γ c, paperInvadedVec1_not_eigenvector γ c⟩

/-- Concrete parameter witness `(γ, c) = (1, 1)` falsifying `E₁ = [0, 1, 0]^T` under `0 < γ, c`.
-/
theorem paperInvadedVec1_counterexample_unit :
    invadedJacobian 1 1 *ᵥ paperInvadedVec1 = ![0, 1, 1] ∧
      ¬ ∃ μ : ℝ, invadedJacobian 1 1 *ᵥ paperInvadedVec1 = μ • paperInvadedVec1 :=
  ⟨by simpa using invadedJacobian_mulVec_paperInvadedVec1 1 1, paperInvadedVec1_not_eigenvector 1 1⟩

theorem invadedEig1_sub_invadedEig2_mul_sub_invadedEig3 {γ c : ℝ} (hc : c ≠ 0) :
    (invadedEig1 γ c - invadedEig2 c) * (invadedEig1 γ c - invadedEig3 c) =
      (γ / c) ^ 2 + γ - 1 := by
  have hq : (invadedEig1 γ c - invadedEig2 c) * (invadedEig1 γ c - invadedEig3 c) =
      invadedEig1 γ c ^ 2 + c * invadedEig1 γ c - 1 := by
    linear_combination -invadedEig1 γ c * (invadedEig2_add_invadedEig3 c) +
      invadedEig2_mul_invadedEig3 c
  rw [hq, invadedEig1_def]; field_simp [hc]

/-- Non-resonance characterization at `(1, 0, 0)`: for `γ, c > 0`, `λ₁ ≠ λ₂ ↔ (γ / c)² + γ - 1 ≠ 0`.
-/
theorem invadedEig1_ne_invadedEig2_iff {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    invadedEig1 γ c ≠ invadedEig2 c ↔ (γ / c) ^ 2 + γ - 1 ≠ 0 := by
  rw [← invadedEig1_sub_invadedEig2_mul_sub_invadedEig3 hc.ne']
  have h13 : invadedEig1 γ c - invadedEig3 c ≠ 0 := by
    linarith [invadedEig1_pos hγ hc, invadedEig3_neg c]
  rw [mul_ne_zero_iff, sub_ne_zero]; exact ⟨fun h ↦ ⟨h, h13⟩, fun h ↦ h.1⟩

/-- Exact eigenvector identity for `invadedEigvec1Scaled γ c` whenever `c ≠ 0`. -/
theorem invadedJacobian_mulVec_eigvec1Scaled (γ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    invadedJacobian γ c *ᵥ invadedEigvec1Scaled γ c =
      invadedEig1 γ c • invadedEigvec1Scaled γ c := by
  ext i; fin_cases i <;> simp [invadedEigvec1Scaled, invadedEig1]
  field_simp [hc]; ring

/-- Exact eigenvector identity for the normalized vector `invadedEigvec1 γ c` away from resonance.
-/
theorem invadedJacobian_mulVec_eigvec1 {γ c : ℝ} (hc : c ≠ 0) (hres : (γ / c) ^ 2 + γ - 1 ≠ 0) :
    invadedJacobian γ c *ᵥ invadedEigvec1 γ c = invadedEig1 γ c • invadedEigvec1 γ c := by
  have hsc : invadedEigvec1 γ c = ((γ / c) ^ 2 + γ - 1)⁻¹ • invadedEigvec1Scaled γ c := by
    ext i; fin_cases i
    · simp [invadedEigvec1, invadedEigvec1Scaled]
    · simp [invadedEigvec1, invadedEigvec1Scaled, inv_mul_cancel₀ hres]
    · simp [invadedEigvec1, invadedEigvec1Scaled, div_eq_inv_mul, mul_comm]
  rw [hsc, Matrix.mulVec_smul, invadedJacobian_mulVec_eigvec1Scaled γ hc, smul_comm]

/-- Away from `(γ / c)² + γ - 1 = 0`, `invadedEigvec1`, `invadedEigvec2`, `invadedEigvec3` are
linearly independent over `ℝ`. -/
theorem invadedEigvec_linearIndependent {γ c : ℝ} (_hres : (γ / c) ^ 2 + γ - 1 ≠ 0) :
    LinearIndependent ℝ ![invadedEigvec1 γ c, invadedEigvec2 c, invadedEigvec3 c] := by
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have h1 := congrFun ha 1
  simp only [Fin.sum_univ_three, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, invadedEigvec1, invadedEigvec2, invadedEigvec3, mul_one, mul_zero,
    add_zero, Pi.zero_apply] at h1
  have h0 := congrFun ha 0; have h2 := congrFun ha 2
  simp only [Fin.sum_univ_three, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, invadedEigvec1, invadedEigvec2, invadedEigvec3, h1, zero_mul, zero_add,
    mul_one, Pi.zero_apply] at h0 h2
  have ha1 : a 1 = 0 := (mul_eq_zero.mp (by
    linear_combination -h0 * invadedEig3 c + h2 :
      a 1 * (invadedEig2 c - invadedEig3 c) = 0)).resolve_right
    (sub_ne_zero.mpr (invadedEig3_lt_invadedEig2 c).ne')
  have ha2 : a 2 = 0 := by linarith
  fin_cases i <;> [simpa using h1; simpa using ha1; simpa using ha2]

/-- At resonance `λ₁ = λ₂` (`c ≠ 0`), the geometric `λ₁`-eigenspace is 1-dimensional spanned by
`invadedEigvec2 c`, while `[0, √(c² + 4), 1]^T` is a rank-2 generalized eigenvector. -/
theorem invadedJacobian_resonance_eigenspace {γ c : ℝ} (_hc : c ≠ 0)
    (hres : invadedEig1 γ c = invadedEig2 c) :
    (∀ v : Fin 3 → ℝ,
      invadedJacobian γ c *ᵥ v = invadedEig1 γ c • v → v = v 0 • invadedEigvec2 c) ∧
    invadedJacobian γ c *ᵥ ![0, Real.sqrt (c ^ 2 + 4), 1] -
      invadedEig2 c • ![0, Real.sqrt (c ^ 2 + 4), 1] = invadedEigvec2 c := by
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · have h0 := congrFun hv 0; have h2 := congrFun hv 2
    simp only [invadedJacobian_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hres] at h0 h2
    have hv1 : v 1 = 0 := by
      linear_combination h2 + (c + invadedEig2 c) * h0 + v 0 * invadedEig2_sq c
    ext i; fin_cases i <;> simp [invadedEigvec2, hv1, h0, mul_comm]
  · ext i; fin_cases i
    · simp [invadedEigvec2]
    · have h1 : γ / c = invadedEig2 c := hres; simp [invadedEigvec2, h1]
    · simp [invadedEigvec2, invadedEig2_def]; ring

/-! ### 2. 2D Unstable Subspace and Smooth Local Unstable Manifold at `(1, 0, 0)` -/

/-- Left eigenvector `w₃` of `invadedJacobian γ c` for `λ₃`, normalized without division. -/
def invadedStableLeftVec (γ c : ℝ) : Fin 3 → ℝ :=
  ![invadedEig1 γ c - invadedEig3 c, -invadedEig3 c,
    invadedEig3 c * (invadedEig1 γ c - invadedEig3 c)]
theorem invadedStableLeftVec_def (γ c : ℝ) :
    invadedStableLeftVec γ c = ![invadedEig1 γ c - invadedEig3 c, -invadedEig3 c,
      invadedEig3 c * (invadedEig1 γ c - invadedEig3 c)] := by rfl

/-- Pairing `w₃ ⬝ᵥ E₃ = (λ₁ - λ₃) (1 + λ₃²)`, strictly positive for `γ, c > 0`. -/
def invadedStableDenom (γ c : ℝ) : ℝ :=
  (invadedEig1 γ c - invadedEig3 c) * (1 + invadedEig3 c ^ 2)
theorem invadedStableDenom_def (γ c : ℝ) :
    invadedStableDenom γ c = (invadedEig1 γ c - invadedEig3 c) * (1 + invadedEig3 c ^ 2) := by
  rfl

theorem invadedStableDenom_pos {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    0 < invadedStableDenom γ c :=
  mul_pos (by linarith [invadedEig1_pos hγ hc, invadedEig3_neg c]) (by positivity)

private theorem invadedStableLeftVec_dot_eigvec3 (γ c : ℝ) :
    invadedStableLeftVec γ c ⬝ᵥ invadedEigvec3 c = invadedStableDenom γ c := by
  simp [invadedStableLeftVec, invadedEigvec3, invadedStableDenom, dotProduct, Fin.sum_univ_three]
  ring

private theorem invadedStableLeftVec_dot_mulVec (γ c : ℝ) (x : Fin 3 → ℝ) :
    invadedStableLeftVec γ c ⬝ᵥ (invadedJacobian γ c *ᵥ x) =
      invadedEig3 c * (invadedStableLeftVec γ c ⬝ᵥ x) := by
  simp [invadedStableLeftVec, dotProduct, Fin.sum_univ_three, invadedEig1_def]
  linear_combination -x 2 * (γ / c - invadedEig3 c) * (invadedEig3_sq c)

/-- Continuous linear functional `x ↦ (w₃ ⬝ᵥ x) / (w₃ ⬝ᵥ E₃)` on `Fin 3 → ℝ`. -/
def invadedStableFunctional (γ c : ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let d := invadedStableDenom γ c; let w := invadedStableLeftVec γ c
  (w 0 / d) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
    (w 1 / d) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
    (w 2 / d) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2

@[simp, grind =] theorem invadedStableFunctional_apply (γ c : ℝ) (x : Fin 3 → ℝ) :
    invadedStableFunctional γ c x = (invadedStableLeftVec γ c ⬝ᵥ x) / invadedStableDenom γ c := by
  simp [invadedStableFunctional, dotProduct, Fin.sum_univ_three]; ring

/-- Spectral projection `P` onto the 1D stable eigenspace `ℝ ∙ E₃` along the 2D unstable
subspace. -/
def invadedStableProj (γ c : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (invadedStableFunctional γ c).smulRight (invadedEigvec3 c)
theorem invadedStableProj_def (γ c : ℝ) :
    invadedStableProj γ c = (invadedStableFunctional γ c).smulRight (invadedEigvec3 c) := by rfl

@[simp, grind =] theorem invadedStableProj_apply (γ c : ℝ) (x : Fin 3 → ℝ) :
    invadedStableProj γ c x =
      ((invadedStableLeftVec γ c ⬝ᵥ x) / invadedStableDenom γ c) • invadedEigvec3 c := by
  simp [invadedStableProj]

theorem invadedStableProj_eigvec3 {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    invadedStableProj γ c (invadedEigvec3 c) = invadedEigvec3 c := by
  rw [invadedStableProj_apply, invadedStableLeftVec_dot_eigvec3,
    div_self (invadedStableDenom_pos hγ hc).ne', one_smul]

theorem isIdempotentElem_invadedStableProj {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    IsIdempotentElem (invadedStableProj γ c) := by
  ext x i
  have h1 : invadedStableProj γ c (invadedStableProj γ c x) = invadedStableProj γ c x := by
    rw [invadedStableProj_apply γ c x, map_smul, invadedStableProj_eigvec3 hγ hc,
      ← invadedStableProj_apply]
  exact congrFun h1 i

theorem commute_invadedLinearization_invadedStableProj {γ c : ℝ} (_hγ : 0 < γ) (_hc : 0 < c) :
    Commute (invadedLinearization γ c) (invadedStableProj γ c) := by
  ext x i
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    invadedLinearization_apply, invadedStableProj_apply, map_smul,
    invadedJacobian_mulVec_eigvec3, invadedStableLeftVec_dot_mulVec, Pi.smul_apply, smul_eq_mul]
  ring

theorem range_invadedStableProj {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    LinearMap.range (invadedStableProj γ c : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      Submodule.span ℝ {invadedEigvec3 c} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; rw [ContinuousLinearMap.coe_coe, invadedStableProj_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_range]
    exact ⟨invadedEigvec3 c, by simpa using invadedStableProj_eigvec3 hγ hc⟩

/-- The stable eigenspace `range P` at `(1, 0, 0)` has dimension `1`. -/
theorem finrank_stableSubspace_invadedEquilibrium {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    Module.finrank ℝ
      (LinearMap.range (invadedStableProj γ c : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) = 1 := by
  rw [range_invadedStableProj hγ hc]
  exact finrank_span_singleton fun h0 ↦ by simpa [invadedEigvec3] using congrFun h0 0

private theorem range_id_sub_invadedStableProj_eq_ker {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    LinearMap.range
        ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - invadedStableProj γ c :
          (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      LinearMap.ker (invadedStableProj γ c : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := by
  have hP := isIdempotentElem_invadedStableProj hγ hc
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hPx : invadedStableProj γ c (invadedStableProj γ c x) = invadedStableProj γ c x := by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hP.eq x
    change invadedStableProj γ c (x - invadedStableProj γ c x) = 0; rw [map_sub, hPx, sub_self]
  · intro x hx; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx; exact ⟨x, by simp [hx]⟩

/-- The invariant unstable subspace `range (I - P)` at `(1, 0, 0)` has dimension `2` for **all**
`γ > 0` and `c > 0` (including the resonant case `λ₁ = λ₂`). -/
theorem finrank_unstableSubspace_invadedEquilibrium {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    Module.finrank ℝ (LinearMap.range
      ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - invadedStableProj γ c :
        (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) = 2 := by
  rw [range_id_sub_invadedStableProj_eq_ker hγ hc]
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (invadedStableProj γ c : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hr1 := finrank_stableSubspace_invadedEquilibrium hγ hc; omega

private theorem invaded_ker_eig3_eq_span {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    {u : Fin 3 → ℝ} (hu : invadedJacobian γ c *ᵥ u = invadedEig3 c • u) :
    u = u 0 • invadedEigvec3 c := by
  have h0 := congrFun hu 0; have h1 := congrFun hu 1; simp at h0 h1
  have h1pos : 0 < γ / c := div_pos hγ hc
  have hu1 : u 1 = 0 := h1.resolve_left (by linarith [invadedEig3_neg c])
  ext i; fin_cases i <;> simp [invadedEigvec3, hu1, h0, mul_comm]

private theorem invaded_cayley_hamilton_aux (l1 l2 l3 c : ℝ) (hsum : l2 + l3 = -c)
    (hmul : l2 * l3 = -1) (x : Fin 3 → ℝ) :
    let J := Matrix.of ![![0, 0, 1], ![0, l1, 0], ![1, 1, -c]]
    J *ᵥ ((J *ᵥ (J *ᵥ x - l2 • x)) - l1 • (J *ᵥ x - l2 • x)) -
      l3 • ((J *ᵥ (J *ᵥ x - l2 • x)) - l1 • (J *ᵥ x - l2 • x)) = 0 := by
  intro J
  have hJ : ∀ v : Fin 3 → ℝ, J *ᵥ v = ![v 2, l1 * v 1, v 0 + v 1 - c * v 2] := fun v ↦ by
    ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hc_eq : c = -(l2 + l3) := by linarith
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, hJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  · rw [hc_eq]; linear_combination (x 2 - l1 * x 0) * hmul
  · ring
  · rw [hc_eq]; linear_combination (x 0 + x 1 + (l2 + l3 - l1) * x 2) * hmul

private theorem invaded_poly_annihilates_range_sub {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (y : Fin 3 → ℝ) (hy : invadedStableProj γ c y = 0) :
    (invadedLinearization γ c - invadedEig1 γ c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
      ((invadedLinearization γ c - invadedEig2 c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) y) =
      0 := by
  set A := invadedLinearization γ c
  set u := (A - invadedEig1 γ c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
    ((A - invadedEig2 c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) y)
  have h_ann : invadedJacobian γ c *ᵥ u = invadedEig3 c • u := by
    have hcal := invaded_cayley_hamilton_aux (invadedEig1 γ c) (invadedEig2 c) (invadedEig3 c) c
      (invadedEig2_add_invadedEig3 c) (invadedEig2_mul_invadedEig3 c) y
    have hJ : Matrix.of ![![0, 0, 1], ![0, invadedEig1 γ c, 0], ![1, 1, -c]] =
        invadedJacobian γ c := by rw [invadedJacobian_def, invadedEig1_def]
    rw [hJ] at hcal; exact sub_eq_zero.mp (by simpa [u, A, invadedLinearization_apply] using hcal)
  have hu_span : u = u 0 • invadedEigvec3 c := invaded_ker_eig3_eq_span hγ hc h_ann
  have hdot_y : invadedStableLeftVec γ c ⬝ᵥ y = 0 := by
    have hP0 := congrFun hy 0
    rw [invadedStableProj_apply, Pi.smul_apply, smul_eq_mul, invadedEigvec3_def,
      Matrix.cons_val_zero, mul_one, Pi.zero_apply] at hP0
    exact (div_eq_zero_iff.mp hP0).resolve_right (invadedStableDenom_pos hγ hc).ne'
  have hdot_u : invadedStableLeftVec γ c ⬝ᵥ u = 0 := by
    have h1 : invadedStableLeftVec γ c ⬝ᵥ (A y - invadedEig2 c • y) =
        (invadedEig3 c - invadedEig2 c) * (invadedStableLeftVec γ c ⬝ᵥ y) := by
      rw [dotProduct_sub, dotProduct_smul, invadedLinearization_apply,
        invadedStableLeftVec_dot_mulVec, smul_eq_mul]; ring
    have h2 : invadedStableLeftVec γ c ⬝ᵥ u = (invadedEig3 c - invadedEig1 γ c) *
        (invadedStableLeftVec γ c ⬝ᵥ (A y - invadedEig2 c • y)) := by
      change invadedStableLeftVec γ c ⬝ᵥ
          (A (A y - invadedEig2 c • y) - invadedEig1 γ c • (A y - invadedEig2 c • y)) = _
      rw [dotProduct_sub, dotProduct_smul, invadedLinearization_apply,
        invadedStableLeftVec_dot_mulVec, smul_eq_mul]; ring
    rw [h2, h1, hdot_y, mul_zero, mul_zero]
  have hu0 : u 0 = 0 := by
    have hd := hdot_u
    conv_lhs at hd => rw [hu_span, dotProduct_smul, invadedStableLeftVec_dot_eigvec3, smul_eq_mul]
    exact (mul_eq_zero.mp hd).resolve_right (invadedStableDenom_pos hγ hc).ne'
  rw [hu_span, hu0, zero_smul]

private theorem neg_mul_exp_le_inv {t β : ℝ} (hβ : 0 < β) :
    (-t) * Real.exp (t * β) ≤ 1 / β := by
  have hle := Real.add_one_le_exp (β * (-t))
  have hexp_neg : Real.exp (t * β) = (Real.exp (β * (-t)))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [hexp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hβ]; nlinarith

/-- Explicit exponential dichotomy of `invadedLinearization γ c` with commuting projection
`invadedStableProj γ c` for **all** `γ > 0` and `c > 0`. -/
theorem exists_invaded_exponentialDichotomy {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∃ K α : ℝ≥0, 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z : Fin 3 → ℝ,
        ‖exp (t • invadedLinearization γ c) (invadedStableProj γ c z)‖ ≤
          K * Real.exp (-α * t) * ‖z‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ z : Fin 3 → ℝ,
        ‖exp (t • invadedLinearization γ c) (z - invadedStableProj γ c z)‖ ≤
          K * Real.exp (α * t) * ‖z‖) := by
  let A := invadedLinearization γ c; let P := invadedStableProj γ c
  let lam1 := invadedEig1 γ c; let lam2 := invadedEig2 c; let lam3 := invadedEig3 c
  have hlam1 := invadedEig1_pos hγ hc; have hlam2 := invadedEig2_pos c
  have hlam3 := invadedEig3_neg c
  let α₀ : ℝ := min (min (lam1 / 2) (lam2 / 2)) ((-lam3) / 2)
  have hα₀ : 0 < α₀ :=
    lt_min (lt_min (half_pos hlam1) (half_pos hlam2)) (half_pos (neg_pos.mpr hlam3))
  let α : ℝ≥0 := ⟨α₀, hα₀.le⟩
  have hα_le1 : α₀ ≤ lam1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hα_le2 : α₀ ≤ lam2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hα_le3 : α₀ ≤ (-lam3) / 2 := min_le_right _ _
  have hs_bound : ∀ t : ℝ, 0 ≤ t → ∀ z : Fin 3 → ℝ,
      ‖exp (t • A) (P z)‖ ≤ ‖P‖ * Real.exp (-α₀ * t) * ‖z‖ := fun t _ht z ↦ by
    have heig : (t • A) (P z) = (t * lam3) • (P z) := by
      dsimp only [A, P]; rw [smul_apply, invadedLinearization_apply, invadedStableProj_apply,
        Matrix.mulVec_smul, invadedJacobian_mulVec_eigvec3]; simp only [smul_smul]; congr 1; ring
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • A) heig, norm_smul,
      ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (t * lam3) * ‖P z‖ ≤ Real.exp (-α₀ * t) * (‖P‖ * ‖z‖) :=
        mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (P.le_opNorm z) (norm_nonneg _)
          (Real.exp_pos _).le
      _ = ‖P‖ * Real.exp (-α₀ * t) * ‖z‖ := by ring
  have hyP_all : ∀ z, P (z - P z) = 0 := fun z ↦ by
    have hPz : P (P z) = P z := by
      simpa [P, ContinuousLinearMap.mul_def] using
        DFunLike.congr_fun (isIdempotentElem_invadedStableProj hγ hc).eq z
    simp [map_sub, hPz]
  have hy_norm_all : ∀ z, ‖z - P z‖ ≤ ‖ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - P‖ * ‖z‖ :=
    fun z ↦ by simpa using (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - P).le_opNorm z
  let B := A - lam2 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  suffices h_unst : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t : ℝ, t ≤ 0 → ∀ z : Fin 3 → ℝ,
      ‖exp (t • A) (z - P z)‖ ≤ C₁ * Real.exp (α₀ * t) * ‖z‖ by
    rcases h_unst with ⟨C₁, hC₁, hu_bound⟩
    let K : ℝ≥0 := ⟨max ‖P‖ C₁, le_trans (norm_nonneg P) (le_max_left _ _)⟩
    refine ⟨K, α, hα₀, fun t ht z ↦ (hs_bound t ht z).trans ?_,
      fun t ht z ↦ (hu_bound t ht z).trans ?_⟩
    · change ‖P‖ * Real.exp (-α₀ * t) * ‖z‖ ≤ (K : ℝ) * Real.exp (-α₀ * t) * ‖z‖
      gcongr; exact le_max_left _ _
    · change C₁ * Real.exp (α₀ * t) * ‖z‖ ≤ (K : ℝ) * Real.exp (α₀ * t) * ‖z‖
      gcongr; exact le_max_right _ _
  by_cases hres : lam1 = lam2
  · have hlam2α : 0 < lam2 - α₀ := by linarith
    refine ⟨‖ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - P‖ * (1 + ‖B‖ / (lam2 - α₀)),
      by positivity, fun t ht z ↦ ?_⟩
    let y := z - P z; let v := B y
    have hAv : A v = lam2 • v := by
      have hann := invaded_poly_annihilates_range_sub hγ hc y (hyP_all z)
      change (A - lam1 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) v = 0 at hann
      rw [hres] at hann; exact sub_eq_zero.mp hann
    have hAy : A y = lam2 • y + v := by simp [v, B]
    let g : ℝ → (Fin 3 → ℝ) := fun s ↦ Real.exp (-s * lam2) • (y - s • v)
    have hg_cont : ContinuousOn g (Set.Ici 0) :=
      ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).smul
        (continuous_const.sub (continuous_id.smul continuous_const))).continuousOn
    have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g ((-A) (g s)) (Set.Ici s) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r * lam2))
          ((-lam2) * Real.exp (-s * lam2)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).neg.mul_const lam2).exp
      have hprod := h1.smul (by simpa using ((hasDerivAt_id' s).smul_const v).const_sub y :
        HasDerivAt (fun r : ℝ ↦ y - r • v) (-v) s)
      rw [show Real.exp (-s * lam2) • (-v) + (-lam2 * Real.exp (-s * lam2)) • (y - s • v) =
          (-A) (g s) by
        simp only [g, neg_apply, map_smul, map_sub, hAy, hAv, smul_sub, smul_smul, neg_mul]; module]
        at hprod
      exact hprod.hasDerivWithinAt
    have hexp_eq : exp (t • A) y = Real.exp (t * lam2) • (y + t • v) := by
      simpa [g, smul_neg, neg_smul, neg_neg] using
        (ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
          (A := -A) hg_cont hg_deriv (neg_nonneg.mpr ht)).symm
    change ‖exp (t • A) y‖ ≤ _
    rw [hexp_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnorm_yv : ‖y + t • v‖ ≤ ‖y‖ + (-t) * ‖v‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos ht])
    have hsub1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht hlam2α.le)
    have hsub2 := neg_mul_exp_le_inv hlam2α (t := t)
    have hv_norm := B.le_opNorm y; have hy_norm := hy_norm_all z
    calc Real.exp (t * lam2) * ‖y + t • v‖
        ≤ Real.exp (t * lam2) * (‖y‖ + (-t) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hnorm_yv (Real.exp_pos _).le
      _ = Real.exp (α₀ * t) *
            (Real.exp (t * (lam2 - α₀)) * ‖y‖ + ((-t) * Real.exp (t * (lam2 - α₀))) * ‖v‖) := by
          rw [show t * lam2 = α₀ * t + t * (lam2 - α₀) by ring, Real.exp_add]; ring
      _ ≤ Real.exp (α₀ * t) * (1 * ‖y‖ + (1 / (lam2 - α₀)) * (‖B‖ * ‖y‖)) := by gcongr
      _ ≤ ‖ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - P‖ * (1 + ‖B‖ / (lam2 - α₀)) *
            Real.exp (α₀ * t) * ‖z‖ := by
          rw [show ‖ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - P‖ * (1 + ‖B‖ / (lam2 - α₀)) *
              Real.exp (α₀ * t) * ‖z‖ = Real.exp (α₀ * t) * ((1 + ‖B‖ / (lam2 - α₀)) *
                (‖ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - P‖ * ‖z‖)) by ring,
            show 1 * ‖y‖ + 1 / (lam2 - α₀) * (‖B‖ * ‖y‖) = (1 + ‖B‖ / (lam2 - α₀)) * ‖y‖ by ring]
          gcongr
  · let c₀ : ℝ := (lam1 - lam2)⁻¹
    have hdiff : lam1 - lam2 ≠ 0 := sub_ne_zero.mpr hres
    refine ⟨‖ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - P‖ * (1 + 2 * |c₀| * ‖B‖),
      by positivity, fun t ht z ↦ ?_⟩
    let y := z - P z; let v := B y; let w₂ := y - c₀ • v; let w₁ := c₀ • v
    have hv_eig : A v = lam1 • v :=
      sub_eq_zero.mp (invaded_poly_annihilates_range_sub hγ hc y (hyP_all z))
    have hw₁_eig : (t • A) w₁ = (t * lam1) • w₁ := by
      simp only [smul_apply, w₁, map_smul, hv_eig, smul_smul]; ring_nf
    have hw₂_eig : (t • A) w₂ = (t * lam2) • w₂ := by
      have hAy : A y = lam2 • y + v := by simp [v, B]
      have hAw₂ : A w₂ = lam2 • w₂ := by
        simp only [w₂, map_sub, map_smul, hAy, hv_eig, smul_sub]
        have hc₀ : c₀ * (lam1 - lam2) = 1 := inv_mul_cancel₀ hdiff
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -v i * hc₀
      simp only [smul_apply, hAw₂, smul_smul]
    change ‖exp (t • A) y‖ ≤ _
    rw [show y = w₂ + w₁ by simp [w₂, w₁], map_add,
      ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • A) hw₂_eig,
      ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • A) hw₁_eig, ← Real.exp_eq_exp_ℝ]
    have hexp1 : Real.exp (t * lam1) ≤ Real.exp (α₀ * t) := Real.exp_le_exp.mpr (by nlinarith)
    have hexp2 : Real.exp (t * lam2) ≤ Real.exp (α₀ * t) := Real.exp_le_exp.mpr (by nlinarith)
    have hw₁_norm : ‖w₁‖ ≤ |c₀| * ‖B‖ * ‖y‖ := by
      simpa [w₁, norm_smul, Real.norm_eq_abs, mul_assoc] using
        mul_le_mul_of_nonneg_left (B.le_opNorm y) (abs_nonneg c₀)
    have hw₂_norm : ‖w₂‖ ≤ (1 + |c₀| * ‖B‖) * ‖y‖ :=
      (norm_sub_le _ _).trans (by linarith [hw₁_norm])
    have hy_norm := hy_norm_all z
    calc ‖Real.exp (t * lam2) • w₂ + Real.exp (t * lam1) • w₁‖
        ≤ Real.exp (t * lam2) * ‖w₂‖ + Real.exp (t * lam1) * ‖w₁‖ :=
          (norm_add_le _ _).trans_eq (by
            simp [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
      _ ≤ Real.exp (α₀ * t) * ((1 + |c₀| * ‖B‖) * ‖y‖) +
            Real.exp (α₀ * t) * (|c₀| * ‖B‖ * ‖y‖) := by gcongr
      _ ≤ ‖ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - P‖ * (1 + 2 * |c₀| * ‖B‖) *
            Real.exp (α₀ * t) * ‖z‖ := by
          rw [show Real.exp (α₀ * t) * ((1 + |c₀| * ‖B‖) * ‖y‖) +
              Real.exp (α₀ * t) * (|c₀| * ‖B‖ * ‖y‖) =
              Real.exp (α₀ * t) * ((1 + 2 * |c₀| * ‖B‖) * ‖y‖) by ring,
            show ‖ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - P‖ * (1 + 2 * |c₀| * ‖B‖) *
              Real.exp (α₀ * t) * ‖z‖ = Real.exp (α₀ * t) * ((1 + 2 * |c₀| * ‖B‖) *
                (‖ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - P‖ * ‖z‖)) by ring]
          gcongr

/-- **Existence of the Smooth 2D Local Unstable Manifold at `(1, 0, 0)`** (`article.tex:226`):
for every `γ > 0`, `c > 0`, and `n ≥ 1`, backward-confined solutions of `invasionODEField γ c`
near `invadedEquilibrium` form a `C^n` graph `z ↦ z + g z` over the 2-dimensional unstable
subspace `range (id - invadedStableProj γ c)`. -/
theorem exists_invaded_localUnstableManifold {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ r > 0, ∃ ρ > 0, ∃ g : (Fin 3 → ℝ) → (Fin 3 → ℝ), ∃ C : ℝ≥0,
      LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) 0 ∧
      (∀ z ∈ closedBall (0 : Fin 3 → ℝ) ρ, ContDiffAt ℝ n g z) ∧
      (∀ z, (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - invadedStableProj γ c) (g z) = 0) ∧
      (∀ z, g ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - invadedStableProj γ c) z) = g z) ∧
      {z : Fin 3 → ℝ | (∃ y : ℝ → (Fin 3 → ℝ),
          IsIntegralCurveOn y (fun _ w ↦ invasionODEField γ c (invadedEquilibrium + w)) (Iic 0) ∧
          y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧
          ‖z - invadedStableProj γ c z‖ ≤ ρ} =
        (fun z ↦ z + g z) ''
          (Set.range (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - invadedStableProj γ c) ∩
            closedBall 0 ρ) ∧
      (∀ y : ℝ → (Fin 3 → ℝ),
        IsIntegralCurveOn y (fun _ w ↦ invasionODEField γ c (invadedEquilibrium + w)) (Iic 0) →
        MapsTo y (Iic 0) (closedBall 0 r) → Tendsto y atBot (𝓝 0)) := by
  obtain ⟨K, α, hα, hs, hu⟩ := exists_invaded_exponentialDichotomy hγ hc
  have hV : ContDiffAt ℝ n (invasionODEField γ c) invadedEquilibrium :=
    contDiffAt_invasionODEField γ c n (p := invadedEquilibrium) (by simp)
  have hx : invasionODEField γ c invadedEquilibrium = 0 := by
    rw [invasionODEField_def]; ext i; fin_cases i <;> simp
  exact ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt
    (invadedLinearization γ c) (invadedStableProj γ c) hs hu hα
    (isIdempotentElem_invadedStableProj hγ hc)
    (commute_invadedLinearization_invadedStableProj hγ hc) hn hV hx
    (hasFDerivAt_invasionODEField_invadedEquilibrium γ c)

/-! ### 3. Exact Fréchet Linearization and Eigenstructure at `(0, V_∞, 0)` -/

/-- Nondimensional speed ratio `𝒞 = c / (2 (1 - V_∞))` appearing in `eq:eigsAtInfinity`. -/
def residentSpeedRatio (c V_inf : ℝ) : ℝ := c / (2 * (1 - V_inf))
theorem residentSpeedRatio_def (c V_inf : ℝ) :
    residentSpeedRatio c V_inf = c / (2 * (1 - V_inf)) := by rfl

/-- The `3 × 3` Jacobian matrix of `invasionODEField γ c` at `residentEquilibrium V_inf`. -/
def residentJacobian (γ c V_inf : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![(γ / c) * V_inf, 0, 0], ![-1, 0, -c / (1 - V_inf)]]
theorem residentJacobian_def (γ c V_inf : ℝ) :
    residentJacobian γ c V_inf =
      Matrix.of ![![0, 0, 1], ![(γ / c) * V_inf, 0, 0], ![-1, 0, -c / (1 - V_inf)]] := by rfl

@[simp, grind =] theorem residentJacobian_mulVec (γ c V_inf : ℝ) (v : Fin 3 → ℝ) :
    residentJacobian γ c V_inf *ᵥ v =
      ![v 2, (γ / c) * V_inf * v 0, -v 0 - (c / (1 - V_inf)) * v 2] := by
  ext i; fin_cases i <;>
    simp [residentJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Continuous linear map induced by `residentJacobian γ c V_inf` on `Fin 3 → ℝ`. -/
def residentLinearization (γ c V_inf : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (residentJacobian γ c V_inf)).toContinuousLinearMap
theorem residentLinearization_def (γ c V_inf : ℝ) :
    residentLinearization γ c V_inf =
      (Matrix.toLin' (residentJacobian γ c V_inf)).toContinuousLinearMap := by rfl

@[simp, grind =] theorem residentLinearization_apply (γ c V_inf : ℝ) (v : Fin 3 → ℝ) :
    residentLinearization γ c V_inf v = residentJacobian γ c V_inf *ᵥ v := by
  simp [residentLinearization]

/-- Exact Fréchet derivative of `invasionODEField γ c` at `residentEquilibrium V_inf` (`V_inf ≠ 1`).
-/
theorem hasFDerivAt_invasionODEField_residentEquilibrium (γ c : ℝ) {V_inf : ℝ} (hV : V_inf ≠ 1) :
    HasFDerivAt (invasionODEField γ c) (residentLinearization γ c V_inf)
      (residentEquilibrium V_inf) := by
  have hden : 1 - V_inf ≠ 0 := sub_ne_zero.mpr hV.symm
  exact hasFDerivAt_invasionODEField_eq_aux γ c (by simpa using hV) (by simp) (by simp)
    (by simp) (residentLinearization γ c V_inf) fun v ↦
      ⟨by simp, by simp, by simp; field_simp [hden]; ring⟩

/-- Zero eigenvalue `λ₁' = 0` along the `V`-axis of equilibria. -/
def residentEig1 : ℝ := 0
theorem residentEig1_def : residentEig1 = 0 := by rfl

/-- Less negative real eigenvalue `λ₂' = -𝒞 + √(𝒞² - 1)` for `1 ≤ 𝒞`. -/
def residentEig2 (c V_inf : ℝ) : ℝ :=
  -residentSpeedRatio c V_inf + Real.sqrt (residentSpeedRatio c V_inf ^ 2 - 1)
theorem residentEig2_def (c V_inf : ℝ) :
    residentEig2 c V_inf =
      -residentSpeedRatio c V_inf + Real.sqrt (residentSpeedRatio c V_inf ^ 2 - 1) := by rfl

/-- More negative real eigenvalue `λ₃' = -𝒞 - √(𝒞² - 1)` for `1 ≤ 𝒞`. -/
def residentEig3 (c V_inf : ℝ) : ℝ :=
  -residentSpeedRatio c V_inf - Real.sqrt (residentSpeedRatio c V_inf ^ 2 - 1)
theorem residentEig3_def (c V_inf : ℝ) :
    residentEig3 c V_inf =
      -residentSpeedRatio c V_inf - Real.sqrt (residentSpeedRatio c V_inf ^ 2 - 1) := by rfl

/-- Upper complex eigenvalue `-𝒞 + i √(1 - 𝒞²)` in the oscillatory regime `|𝒞| ≤ 1`. -/
def residentComplexEigPlus (c V_inf : ℝ) : ℂ :=
  -(residentSpeedRatio c V_inf : ℂ) + Complex.I * Real.sqrt (1 - residentSpeedRatio c V_inf ^ 2)

theorem residentComplexEigPlus_def (c V_inf : ℝ) :
    residentComplexEigPlus c V_inf =
      -(residentSpeedRatio c V_inf : ℂ) +
        Complex.I * Real.sqrt (1 - residentSpeedRatio c V_inf ^ 2) := by rfl

/-- Lower complex eigenvalue `-𝒞 - i √(1 - 𝒞²)` in the oscillatory regime `|𝒞| ≤ 1`. -/
def residentComplexEigMinus (c V_inf : ℝ) : ℂ :=
  -(residentSpeedRatio c V_inf : ℂ) - Complex.I * Real.sqrt (1 - residentSpeedRatio c V_inf ^ 2)

theorem residentComplexEigMinus_def (c V_inf : ℝ) :
    residentComplexEigMinus c V_inf =
      -(residentSpeedRatio c V_inf : ℂ) -
        Complex.I * Real.sqrt (1 - residentSpeedRatio c V_inf ^ 2) := by rfl

theorem residentEig2_add_residentEig3 (c V_inf : ℝ) :
    residentEig2 c V_inf + residentEig3 c V_inf = -2 * residentSpeedRatio c V_inf := by
  rw [residentEig2_def, residentEig3_def]; ring

theorem residentEig2_mul_residentEig3 {c V_inf : ℝ} (hC : 1 ≤ residentSpeedRatio c V_inf) :
    residentEig2 c V_inf * residentEig3 c V_inf = 1 := by
  rw [residentEig2_def, residentEig3_def]
  linear_combination -(Real.sq_sqrt (by nlinarith : 0 ≤ residentSpeedRatio c V_inf ^ 2 - 1))

theorem residentEig2_sq {c V_inf : ℝ} (hC : 1 ≤ residentSpeedRatio c V_inf) :
    residentEig2 c V_inf ^ 2 + 2 * residentSpeedRatio c V_inf * residentEig2 c V_inf + 1 = 0 := by
  linear_combination residentEig2 c V_inf * (residentEig2_add_residentEig3 c V_inf) -
    residentEig2_mul_residentEig3 hC

theorem residentEig3_sq {c V_inf : ℝ} (hC : 1 ≤ residentSpeedRatio c V_inf) :
    residentEig3 c V_inf ^ 2 + 2 * residentSpeedRatio c V_inf * residentEig3 c V_inf + 1 = 0 := by
  linear_combination residentEig3 c V_inf * (residentEig2_add_residentEig3 c V_inf) -
    residentEig2_mul_residentEig3 hC

theorem residentEig3_lt_residentEig2 {c V_inf : ℝ} (hC : 1 < residentSpeedRatio c V_inf) :
    residentEig3 c V_inf < residentEig2 c V_inf := by
  rw [residentEig3_def, residentEig2_def]
  linarith [Real.sqrt_pos.mpr (by nlinarith : 0 < residentSpeedRatio c V_inf ^ 2 - 1)]

theorem residentEig2_neg {c V_inf : ℝ} (hC : 1 ≤ residentSpeedRatio c V_inf) :
    residentEig2 c V_inf < 0 := by
  rw [residentEig2_def]
  have hlt : Real.sqrt (residentSpeedRatio c V_inf ^ 2 - 1) < residentSpeedRatio c V_inf :=
    (Real.sqrt_lt' (by linarith : 0 < residentSpeedRatio c V_inf)).mpr (by linarith)
  linarith

theorem residentEig3_neg {c V_inf : ℝ} (hC : 1 ≤ residentSpeedRatio c V_inf) :
    residentEig3 c V_inf < 0 := by
  rw [residentEig3_def]; linarith [Real.sqrt_nonneg (residentSpeedRatio c V_inf ^ 2 - 1)]

theorem neg_one_lt_residentEig2 {c V_inf : ℝ} (hC : 1 < residentSpeedRatio c V_inf) :
    -1 < residentEig2 c V_inf := by
  rw [residentEig2_def]
  have h1 : residentSpeedRatio c V_inf - 1 < Real.sqrt (residentSpeedRatio c V_inf ^ 2 - 1) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ residentSpeedRatio c V_inf - 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  linarith

theorem residentEig3_lt_neg_one {c V_inf : ℝ} (hC : 1 < residentSpeedRatio c V_inf) :
    residentEig3 c V_inf < -1 := by
  have h2 := neg_one_lt_residentEig2 hC; have hmul := residentEig2_mul_residentEig3 hC.le
  have h2neg := residentEig2_neg hC.le; nlinarith

theorem residentEig2_eq_neg_one_of_ratio_eq_one {c V_inf : ℝ}
    (hC : residentSpeedRatio c V_inf = 1) : residentEig2 c V_inf = -1 := by simp [residentEig2, hC]

theorem residentEig3_eq_neg_one_of_ratio_eq_one {c V_inf : ℝ}
    (hC : residentSpeedRatio c V_inf = 1) : residentEig3 c V_inf = -1 := by simp [residentEig3, hC]

/-- Exact characteristic polynomial of `residentJacobian γ c V_inf` (`V_inf ≠ 1`). -/
theorem charpoly_residentJacobian (γ c : ℝ) {V_inf : ℝ} (hV : V_inf ≠ 1) :
    (residentJacobian γ c V_inf).charpoly =
      X * (X ^ 2 + C (2 * residentSpeedRatio c V_inf) * X + 1) := by
  have h0 : (residentJacobian γ c V_inf).charpoly = X * X * (X - C (-c / (1 - V_inf))) + X := by
    rw [Matrix.charpoly, Matrix.det_fin_three]; simp [residentJacobian, Matrix.charmatrix]
  have hratio : c / (1 - V_inf) = 2 * residentSpeedRatio c V_inf := by
    rw [residentSpeedRatio_def]; field_simp [sub_ne_zero.mpr hV.symm]
  rw [h0, neg_div, Polynomial.C_neg, hratio]; ring

/-- Real factorization of `(residentJacobian γ c V_inf).charpoly` for `1 ≤ 𝒞` and `V_inf ≠ 1`. -/
theorem charpoly_residentJacobian_real (γ c : ℝ) {V_inf : ℝ} (hV : V_inf ≠ 1)
    (hC : 1 ≤ residentSpeedRatio c V_inf) :
    (residentJacobian γ c V_inf).charpoly =
      X * (X - C (residentEig2 c V_inf)) * (X - C (residentEig3 c V_inf)) := by
  rw [charpoly_residentJacobian γ c hV]
  have hsum : C (residentEig2 c V_inf) + C (residentEig3 c V_inf) =
      -C (2 * residentSpeedRatio c V_inf) := by
    rw [← map_add, residentEig2_add_residentEig3, show -2 * residentSpeedRatio c V_inf =
      -(2 * residentSpeedRatio c V_inf) by ring, map_neg]
  have hmul : C (residentEig2 c V_inf) * C (residentEig3 c V_inf) = 1 := by
    rw [← map_mul, residentEig2_mul_residentEig3 hC, map_one]
  linear_combination X ^ 2 * hsum - X * hmul

/-- Complex factorization of `(residentJacobian γ c V_inf).charpoly` in the oscillatory regime
`|𝒞| ≤ 1` (`V_inf ≠ 1`). -/
theorem charpoly_residentJacobian_complex (γ c : ℝ) {V_inf : ℝ} (hV : V_inf ≠ 1)
    (hC : |residentSpeedRatio c V_inf| ≤ 1) :
    (residentJacobian γ c V_inf).charpoly.map (algebraMap ℝ ℂ) =
      X * (X - C (residentComplexEigPlus c V_inf)) *
        (X - C (residentComplexEigMinus c V_inf)) := by
  rw [charpoly_residentJacobian γ c hV]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one]
  have hsq : (Real.sqrt (1 - residentSpeedRatio c V_inf ^ 2) : ℂ) ^ 2 =
      (1 - residentSpeedRatio c V_inf ^ 2 : ℝ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr (by
      nlinarith [sq_abs (residentSpeedRatio c V_inf), abs_le.mp hC]))
  have hsum : residentComplexEigPlus c V_inf + residentComplexEigMinus c V_inf =
      -((2 * residentSpeedRatio c V_inf : ℝ) : ℂ) := by
    simp only [residentComplexEigPlus, residentComplexEigMinus]; push_cast; ring
  have hmul : residentComplexEigPlus c V_inf * residentComplexEigMinus c V_inf = 1 := by
    simp only [residentComplexEigPlus, residentComplexEigMinus]
    calc (-(residentSpeedRatio c V_inf : ℂ) +
          Complex.I * Real.sqrt (1 - residentSpeedRatio c V_inf ^ 2)) *
        (-(residentSpeedRatio c V_inf : ℂ) -
          Complex.I * Real.sqrt (1 - residentSpeedRatio c V_inf ^ 2))
        = (residentSpeedRatio c V_inf : ℂ) ^ 2 -
            Complex.I ^ 2 * (Real.sqrt (1 - residentSpeedRatio c V_inf ^ 2) : ℂ) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq, hsq]; push_cast; ring
  have hsumC : C (residentComplexEigPlus c V_inf) + C (residentComplexEigMinus c V_inf) =
      -C ((2 * residentSpeedRatio c V_inf : ℝ) : ℂ) := by rw [← map_add, hsum, map_neg]
  have hmulC : C (residentComplexEigPlus c V_inf) * C (residentComplexEigMinus c V_inf) = 1 := by
    rw [← map_mul, hmul, map_one]
  change X * (X ^ 2 + C (algebraMap ℝ ℂ (2 * residentSpeedRatio c V_inf)) * X + 1) = _
  rw [show algebraMap ℝ ℂ (2 * residentSpeedRatio c V_inf) =
    ((2 * residentSpeedRatio c V_inf : ℝ) : ℂ) from rfl]
  linear_combination X ^ 2 * hsumC - X * hmulC

/-- Eigenvector `E₁' = [0, 1, 0]^T` for `λ₁' = 0` along the `V`-axis. -/
def residentEigvec1 : Fin 3 → ℝ := ![0, 1, 0]
theorem residentEigvec1_def : residentEigvec1 = ![0, 1, 0] := by rfl

/-- Eigenvector `E₂' = [λ₂', γ V_∞ / c, (λ₂')²]^T` for `λ₂'` at `(0, V_∞, 0)`. -/
def residentEigvec2 (γ c V_inf : ℝ) : Fin 3 → ℝ :=
  ![residentEig2 c V_inf, γ * V_inf / c, residentEig2 c V_inf ^ 2]
theorem residentEigvec2_def (γ c V_inf : ℝ) :
    residentEigvec2 γ c V_inf =
      ![residentEig2 c V_inf, γ * V_inf / c, residentEig2 c V_inf ^ 2] := by rfl

/-- Eigenvector `E₃' = [λ₃', γ V_∞ / c, (λ₃')²]^T` for `λ₃'` at `(0, V_∞, 0)`. -/
def residentEigvec3 (γ c V_inf : ℝ) : Fin 3 → ℝ :=
  ![residentEig3 c V_inf, γ * V_inf / c, residentEig3 c V_inf ^ 2]
theorem residentEigvec3_def (γ c V_inf : ℝ) :
    residentEigvec3 γ c V_inf =
      ![residentEig3 c V_inf, γ * V_inf / c, residentEig3 c V_inf ^ 2] := by rfl

theorem residentJacobian_mulVec_eigvec1 (γ c V_inf : ℝ) :
    residentJacobian γ c V_inf *ᵥ residentEigvec1 = residentEig1 • residentEigvec1 := by
  ext i; fin_cases i <;> simp [residentEigvec1, residentEig1]

private theorem residentJacobian_mulVec_of_sq (γ c : ℝ) {V_inf : ℝ} (hV : V_inf ≠ 1) {r : ℝ}
    (hr : r ^ 2 + 2 * residentSpeedRatio c V_inf * r + 1 = 0) :
    residentJacobian γ c V_inf *ᵥ ![r, γ * V_inf / c, r ^ 2] =
      r • ![r, γ * V_inf / c, r ^ 2] := by
  have hratio : c / (1 - V_inf) = 2 * residentSpeedRatio c V_inf := by
    rw [residentSpeedRatio_def]; field_simp [sub_ne_zero.mpr hV.symm]
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, residentJacobian_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · ring
  · ring
  · rw [hratio]; linear_combination -r * hr

theorem residentJacobian_mulVec_eigvec2 (γ c : ℝ) {V_inf : ℝ} (hV : V_inf ≠ 1)
    (hC : 1 ≤ residentSpeedRatio c V_inf) :
    residentJacobian γ c V_inf *ᵥ residentEigvec2 γ c V_inf =
      residentEig2 c V_inf • residentEigvec2 γ c V_inf :=
  residentJacobian_mulVec_of_sq γ c hV (residentEig2_sq hC)

theorem residentJacobian_mulVec_eigvec3 (γ c : ℝ) {V_inf : ℝ} (hV : V_inf ≠ 1)
    (hC : 1 ≤ residentSpeedRatio c V_inf) :
    residentJacobian γ c V_inf *ᵥ residentEigvec3 γ c V_inf =
      residentEig3 c V_inf • residentEigvec3 γ c V_inf :=
  residentJacobian_mulVec_of_sq γ c hV (residentEig3_sq hC)

/-- For `1 < 𝒞`, `residentEigvec1`, `residentEigvec2`, and `residentEigvec3` are linearly
independent over `ℝ`. -/
theorem residentEigvec_linearIndependent (γ c V_inf : ℝ) (hC : 1 < residentSpeedRatio c V_inf) :
    LinearIndependent ℝ ![residentEigvec1, residentEigvec2 γ c V_inf,
      residentEigvec3 γ c V_inf] := by
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have h0 := congrFun ha 0; have h2 := congrFun ha 2
  simp only [Fin.sum_univ_three, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, residentEigvec1, residentEigvec2, residentEigvec3, mul_zero, zero_add,
    Pi.zero_apply] at h0 h2
  have hdiff : residentEig2 c V_inf - residentEig3 c V_inf ≠ 0 :=
    sub_ne_zero.mpr (residentEig3_lt_residentEig2 hC).ne'
  have ha1 : a 1 = 0 := (mul_eq_zero.mp (by
    linear_combination -residentEig3 c V_inf * h0 + h2 :
      a 1 * (residentEig2 c V_inf * (residentEig2 c V_inf - residentEig3 c V_inf)) =
        0)).resolve_right (mul_ne_zero (residentEig2_neg hC.le).ne hdiff)
  have ha2 : a 2 = 0 := by
    rw [ha1, zero_mul, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right (residentEig3_neg hC.le).ne
  have h1 := congrFun ha 1
  simp only [Fin.sum_univ_three, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, residentEigvec1, residentEigvec2, residentEigvec3, mul_one, ha1, ha2,
    zero_mul, add_zero, Pi.zero_apply] at h1
  fin_cases i <;> [simpa using h1; simpa using ha1; simpa using ha2]


end Papers.arxiv_2411_12232
