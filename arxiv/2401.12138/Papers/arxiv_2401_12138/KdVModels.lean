/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12138.DiscreteErrorMeasures
public import Papers.arxiv_2401_12138.GPOpInfFramework

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 5.2.2: Semi-Discrete Parameterized KdV Equation

Formalization of the operators, soliton initial profile, consistent discrete Hamiltonian,
exact gradient, conservation laws, and literal L1312 discrete functional from Section 5.2.2
(`\label{sec: kdv}`, lines 1299–1425) of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and
Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations
with Gradient Structure* (`arXiv:2401.12138`, `manuscript_R1.tex`).

## Main declarations

- **Semi-discrete KdV operators and soliton initial profile (L1314, L1324, L1331)**:
  `Papers.«arxiv-2401.12138».kdvA`, `Papers.«arxiv-2401.12138».kdvA_skewSymm`,
  `Papers.«arxiv-2401.12138».kdvB`, `Papers.«arxiv-2401.12138».kdvB_isSymm`,
  `Papers.«arxiv-2401.12138».kdvB_isNegSemidef`, `Papers.«arxiv-2401.12138».kdvB_mulVec`,
  `Papers.«arxiv-2401.12138».kdvInitialU`, `Papers.«arxiv-2401.12138».kdvInitialU_pos`,
  `Papers.«arxiv-2401.12138».kdvInitialU_le_one`, `Papers.«arxiv-2401.12138».kdvInitialU_zero`,
  `Papers.«arxiv-2401.12138».kdvInitialU_neg`.
- **Consistent discrete Hamiltonian, gradient, and conservation (L1312–1318)**:
  `Papers.«arxiv-2401.12138».kdvH`, `Papers.«arxiv-2401.12138».kdvScaledH`,
  `Papers.«arxiv-2401.12138».kdvGradH`,
  `Papers.«arxiv-2401.12138».kdvH_eq_sum_sub_quadraticForm`,
  `Papers.«arxiv-2401.12138».hasFDerivAt_kdvH`, `Papers.«arxiv-2401.12138».kdv_fomRhs_eq`,
  `Papers.«arxiv-2401.12138».kdv_fom_conserves_H`,
  `Papers.«arxiv-2401.12138».kdv_fom_conserves_scaledH`,
  `Papers.«arxiv-2401.12138».kdv_spg_conserves_H`,
  `Papers.«arxiv-2401.12138».kdv_gpOpInf_conserves_H`.
- **Literal L1312 discrete Hamiltonian and exact gradient**:
  `Papers.«arxiv-2401.12138».kdvHLiteral`, `Papers.«arxiv-2401.12138».kdvGradHLiteral`,
  `Papers.«arxiv-2401.12138».kdvHLiteral_eq_kdvH_one`,
  `Papers.«arxiv-2401.12138».hasFDerivAt_kdvHLiteral`.

## Source correspondence

- `manuscript_R1.tex`, Section 5.2.2 (`\label{sec: kdv}`,
  L1299–1425), strictly before `\end{document}`:
  - L1312–1318 (`\eqref{eq: kdv_fom1}`): `kdvH`, `kdvScaledH`, `kdvGradH`, `hasFDerivAt_kdvH`,
    `kdv_fomRhs_eq`, `kdv_fom_conserves_H`, `kdv_fom_conserves_scaledH`,
    `kdv_spg_conserves_H`, `kdv_gpOpInf_conserves_H`, `kdvHLiteral`, `kdvGradHLiteral`,
    and `hasFDerivAt_kdvHLiteral`.
  - L1324: `kdvInitialU`.
  - L1331: `kdvA`, `kdvB`.

## Formalization notes

- **Missing `1 / \Delta x^2` factor in discrete KdV Hamiltonian (`manuscript_R1.tex`, L1312)**:
  Line 1312 writes $H(\mathbf{u}) = \sum_j [\frac{\alpha}{6} u_j^3 - \frac{\nu}{2}
  (u_{j+1} - u_j)^2]$ (`Papers.«arxiv-2401.12138».kdvHLiteral`), omitting the factor
  $1 / \Delta x^2$ on the difference-squared term. With
  $\mathbf{B} = \frac{1}{\Delta x^2}\mathbf{L}_n$ (`L1331`), the gradient of `kdvHLiteral` is
  $\frac{\alpha}{2}\mathbf{u}^2 + \nu \mathbf{L}_n \mathbf{u}$
  (`Papers.«arxiv-2401.12138».hasFDerivAt_kdvHLiteral`), which differs from
  `\eqref{eq: kdv_fom1}`'s factor $\frac{\alpha}{2}\mathbf{u}^2 + \nu \mathbf{B}\mathbf{u}$
  whenever $\Delta x^2 \ne 1$ and $\nu \ne 0$. Including `1 / \Delta x^2` in
  `Papers.«arxiv-2401.12138».kdvH` restores the exact gradient
  `Papers.«arxiv-2401.12138».kdvGradH` (`Papers.«arxiv-2401.12138».hasFDerivAt_kdvH`) and exact
  energy conservation (`Papers.«arxiv-2401.12138».kdv_fom_conserves_H`), consistent with the wave
  (`L1026`) and Allen–Cahn (`L1568`) discrete energies. The concrete `ZMod 3` counterexample is
  proved in `Papers.«arxiv-2401.12138».KdVWitnesses`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### Semi-Discrete KdV Operators, Initial Profile, and Hamiltonian -/

section SemiDiscreteKdV

/-- Skew-symmetric discrete advection operator `\mathbf{A} = (1 / (2 \Delta x)) \mathbf{S}_n`
for the semi-discrete KdV equation. -/
def kdvA (dx : ℝ) (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ :=
  (1 / (2 * dx)) • periodicSkewDiff n

/-- Definitional expansion of `Papers.«arxiv-2401.12138».kdvA`. -/
theorem kdvA_def (dx : ℝ) (n : ℕ) :
    kdvA dx n = (1 / (2 * dx)) • periodicSkewDiff n := by
  rfl

/-- `kdvA dx n` is skew-symmetric: `(kdvA dx n)ᵀ = -kdvA dx n`. -/
theorem kdvA_skewSymm (dx : ℝ) (n : ℕ) : (kdvA dx n)ᵀ = -kdvA dx n := by
  rw [kdvA_def, transpose_smul, periodicSkewDiff_transpose, smul_neg]

/-- Symmetric negative-semidefinite discrete second-derivative operator
`\mathbf{B} = (1 / \Delta x^2) \mathbf{L}_n` for the semi-discrete KdV equation. -/
def kdvB (dx : ℝ) (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  (1 / dx ^ 2) • periodicLaplacianNeg n

/-- Definitional expansion of `Papers.«arxiv-2401.12138».kdvB`. -/
theorem kdvB_def (dx : ℝ) (n : ℕ) [NeZero n] :
    kdvB dx n = (1 / dx ^ 2) • periodicLaplacianNeg n := by
  rfl

/-- `kdvB dx n` is symmetric. -/
theorem kdvB_isSymm (dx : ℝ) (n : ℕ) [NeZero n] : (kdvB dx n).IsSymm := by
  rw [Matrix.IsSymm, kdvB_def, transpose_smul, (isSymm_periodicLaplacianNeg n).eq]

/-- `kdvB dx n` is negative semi-definite. -/
theorem kdvB_isNegSemidef (dx : ℝ) (n : ℕ) [NeZero n] : IsNegSemidef (kdvB dx n) := by
  rw [kdvB_def]
  exact neg_posSemidef_imp_isNegSemidef (by
    rw [← smul_neg]
    exact (posSemidef_neg_periodicLaplacianNeg n).smul (div_nonneg zero_le_one (sq_nonneg dx)))

/-- Stencil action `(kdvB dx n *ᵥ u) i = (1 / dx^2) * (u (i + 1) - 2 * u i + u (i - 1))`. -/
theorem kdvB_mulVec (dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) (i : ZMod n) :
    (kdvB dx n *ᵥ u) i = (1 / dx ^ 2) * (u (i + 1) - 2 * u i + u (i - 1)) := by
  rw [kdvB_def, smul_mulVec, Pi.smul_apply, smul_eq_mul, periodicLaplacianNeg_mulVec]

/-- Initial soliton profile `u₀(x; μ) = \mathrm{sech}^2(x / μ)`. -/
def kdvInitialU (x mu : ℝ) : ℝ := (Real.cosh (x / mu))⁻¹ ^ 2

/-- Definitional expansion of `Papers.«arxiv-2401.12138».kdvInitialU`. -/
theorem kdvInitialU_def (x mu : ℝ) : kdvInitialU x mu = (Real.cosh (x / mu))⁻¹ ^ 2 := by
  rfl

/-- Strict positivity `0 < kdvInitialU x mu`. -/
theorem kdvInitialU_pos (x mu : ℝ) : 0 < kdvInitialU x mu := by
  rw [kdvInitialU_def]
  exact sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _))

/-- Upper bound `kdvInitialU x mu ≤ 1`. -/
theorem kdvInitialU_le_one (x mu : ℝ) : kdvInitialU x mu ≤ 1 := by
  rw [kdvInitialU_def]
  have h1 : 1 ≤ Real.cosh (x / mu) := Real.one_le_cosh _
  exact pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos _).le) (inv_le_one_of_one_le₀ h1)

/-- Peak value `kdvInitialU 0 mu = 1`. -/
@[simp, grind =] theorem kdvInitialU_zero (mu : ℝ) : kdvInitialU 0 mu = 1 := by
  rw [kdvInitialU_def, zero_div, Real.cosh_zero, inv_one, one_pow]

/-- Even symmetry `kdvInitialU (-x) mu = kdvInitialU x mu`. -/
theorem kdvInitialU_neg (x mu : ℝ) : kdvInitialU (-x) mu = kdvInitialU x mu := by
  rw [kdvInitialU_def, kdvInitialU_def, neg_div, Real.cosh_neg]

/-- Consistent discrete KdV Hamiltonian
`H(u) = ∑ j, ((α / 6) u_j^3 - (ν / (2 Δx^2)) (u_{j+1} - u_j)^2)`, including the mesh scaling
`1 / Δx^2` matching `kdvB` and `kdvGradH`. -/
def kdvH (alpha nu dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) : ℝ :=
  ∑ j : ZMod n, ((alpha / 6 : ℝ) * u j ^ 3 - (nu / (2 * dx ^ 2)) * (u (j + 1) - u j) ^ 2)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».kdvH`. -/
theorem kdvH_def (alpha nu dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    kdvH alpha nu dx n u =
      ∑ j : ZMod n, ((alpha / 6 : ℝ) * u j ^ 3 - (nu / (2 * dx ^ 2)) * (u (j + 1) - u j) ^ 2) := by
  rfl

/-- Mesh-scaled discrete KdV Hamiltonian `\overline{H}(u) = Δx * H(u)`. -/
def kdvScaledH (alpha nu dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) : ℝ :=
  dx * kdvH alpha nu dx n u

/-- Definitional expansion of `Papers.«arxiv-2401.12138».kdvScaledH`. -/
theorem kdvScaledH_def (alpha nu dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    kdvScaledH alpha nu dx n u = dx * kdvH alpha nu dx n u := by
  rfl

/-- Gradient factor `(α / 2) u^2 + ν B u` of `kdvH` for the semi-discrete KdV FOM. -/
def kdvGradH (alpha nu dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  (alpha / 2 : ℝ) * u i ^ 2 + nu * (kdvB dx n *ᵥ u) i

/-- Definitional expansion of `Papers.«arxiv-2401.12138».kdvGradH`. -/
theorem kdvGradH_def (alpha nu dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    kdvGradH alpha nu dx n u = fun i ↦ (alpha / 2 : ℝ) * u i ^ 2 + nu * (kdvB dx n *ᵥ u) i := by
  rfl

/-- Componentwise evaluation of `Papers.«arxiv-2401.12138».kdvGradH`. -/
@[simp, grind =] theorem kdvGradH_apply (alpha nu dx : ℝ) (n : ℕ) [NeZero n]
    (u : ZMod n → ℝ) (i : ZMod n) :
    kdvGradH alpha nu dx n u i = (alpha / 2 : ℝ) * u i ^ 2 + nu * (kdvB dx n *ᵥ u) i := by
  rfl

/-- Exact representation of `kdvH` splitting the cubic potential from the symmetric quadratic
form of `-kdvB dx n`. -/
theorem kdvH_eq_sum_sub_quadraticForm (alpha nu dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    kdvH alpha nu dx n u =
      (∑ j : ZMod n, (alpha / 6 : ℝ) * u j ^ 3) -
        nu * ((1 / 2 : ℝ) * (u ⬝ᵥ (-kdvB dx n) *ᵥ u)) := by
  have hquad : u ⬝ᵥ (-kdvB dx n) *ᵥ u =
      (1 / dx ^ 2) * ∑ j : ZMod n, (u (j + 1) - u j) ^ 2 := by
    rw [kdvB_def, ← smul_neg, periodicLaplacianNeg_def, neg_neg, smul_mulVec, dotProduct_smul,
      smul_eq_mul, Matrix.dotProduct_periodicLaplacian_mulVec]
  rw [kdvH_def, Finset.sum_sub_distrib, hquad]
  simp only [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact Fréchet derivative of `kdvH` at `u` is `dotProductCLM (kdvGradH alpha nu dx n u)`. -/
theorem hasFDerivAt_kdvH (alpha nu dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    HasFDerivAt (kdvH alpha nu dx n) (Dynamics.dotProductCLM (kdvGradH alpha nu dx n u)) u := by
  have hcubic : HasFDerivAt (fun x : ZMod n → ℝ ↦ ∑ j : ZMod n, (alpha / 6 : ℝ) * x j ^ 3)
      (Dynamics.dotProductCLM (fun j : ZMod n ↦ (alpha / 2 : ℝ) * u j ^ 2)) u := by
    let p : ZMod n → (ZMod n → ℝ) →L[ℝ] ℝ :=
      fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod n ↦ ℝ) j
    have hterm : ∀ j : ZMod n,
        HasFDerivAt (fun x : ZMod n → ℝ ↦ (alpha / 6 : ℝ) * x j ^ 3)
          (((alpha / 2 : ℝ) * u j ^ 2) • p j) u := fun j ↦ by
      have hp : HasFDerivAt (fun x : ZMod n → ℝ ↦ x j) (p j) u := (p j).hasFDerivAt
      have hpow := (hp.pow 3).const_mul (alpha / 6 : ℝ)
      refine hpow.congr_fderiv ?_
      ext h
      simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, p]
      ring
    have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (ZMod n))) ↦ hterm j
    refine hsum.congr_fderiv ?_
    ext h
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Dynamics.dotProductCLM_apply, dotProduct, smul_eq_mul, p]
  have hnegBsym : (-kdvB dx n)ᵀ = -kdvB dx n := by
    rw [transpose_neg, (kdvB_isSymm dx n).eq]
  have hquad : HasFDerivAt (fun x : ZMod n → ℝ ↦ nu * ((1 / 2 : ℝ) * (x ⬝ᵥ (-kdvB dx n) *ᵥ x)))
      (nu • Dynamics.dotProductCLM ((-kdvB dx n) *ᵥ u)) u :=
    (Dynamics.hasFDerivAt_quadraticForm hnegBsym u).const_mul nu
  have hfun : kdvH alpha nu dx n =
      fun x : ZMod n → ℝ ↦ (∑ j : ZMod n, (alpha / 6 : ℝ) * x j ^ 3) -
        nu * ((1 / 2 : ℝ) * (x ⬝ᵥ (-kdvB dx n) *ᵥ x)) :=
    funext (kdvH_eq_sum_sub_quadraticForm alpha nu dx n)
  rw [hfun]
  refine (hcubic.sub hquad).congr_fderiv ?_
  ext h
  simp only [sub_apply, smul_apply, Dynamics.dotProductCLM_apply, smul_eq_mul, neg_mulVec,
    Pi.neg_apply, dotProduct, kdvGradH_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right-hand side of the gradient-structured KdV FOM:
`fomRhs (kdvA dx n) (kdvGradH alpha nu dx n) u = kdvA dx n *ᵥ ((α/2) u^2 + ν B u)`. -/
theorem kdv_fomRhs_eq (alpha nu dx : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    fomRhs (kdvA dx n) (kdvGradH alpha nu dx n) u =
      kdvA dx n *ᵥ (fun i ↦ (alpha / 2 : ℝ) * u i ^ 2 + nu * (kdvB dx n *ᵥ u) i) := by
  rw [fomRhs_def, kdvGradH_def]

/-- KdV FOM energy conservation: `kdvH` is constant along any KdV FOM trajectory. -/
theorem kdv_fom_conserves_H (alpha nu dx : ℝ) (n : ℕ) [NeZero n] {u : ℝ → ZMod n → ℝ}
    {t₁ t₂ : ℝ}
    (htraj : IsGradientFOMTrajectoryOn (kdvA dx n) (kdvGradH alpha nu dx n) u (Set.uIcc t₁ t₂)) :
    kdvH alpha nu dx n (u t₂) = kdvH alpha nu dx n (u t₁) :=
  H_eq_H_of_skewSymm (kdvA_skewSymm dx n) (hasFDerivAt_kdvH alpha nu dx n) htraj

/-- KdV FOM scaled energy conservation: `kdvScaledH` is constant along any KdV FOM trajectory. -/
theorem kdv_fom_conserves_scaledH (alpha nu dx : ℝ) (n : ℕ) [NeZero n] {u : ℝ → ZMod n → ℝ}
    {t₁ t₂ : ℝ}
    (htraj : IsGradientFOMTrajectoryOn (kdvA dx n) (kdvGradH alpha nu dx n) u (Set.uIcc t₁ t₂)) :
    kdvScaledH alpha nu dx n (u t₂) = kdvScaledH alpha nu dx n (u t₁) := by
  rw [kdvScaledH_def, kdvScaledH_def, kdv_fom_conserves_H alpha nu dx n htraj]

/-- Intrusive *SP-G* ROM energy conservation for the semi-discrete KdV equation. -/
theorem kdv_spg_conserves_H {r : Type*} [Fintype r] (alpha nu dx : ℝ) (n : ℕ) [NeZero n]
    (Phi : Matrix (ZMod n) r ℝ) {ur : ℝ → r → ℝ} {t₁ t₂ : ℝ}
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi (kdvA dx n))
      (reducedGradH (kdvGradH alpha nu dx n) Phi) ur (Set.uIcc t₁ t₂)) :
    reducedH (kdvH alpha nu dx n) Phi (ur t₂) = reducedH (kdvH alpha nu dx n) Phi (ur t₁) :=
  spg_H_eq_H_of_skewSymm (kdvA_skewSymm dx n) Phi (hasFDerivAt_kdvH alpha nu dx n) htraj

/-- Non-intrusive conservative *GP-OpInf* ROM energy conservation for the semi-discrete KdV
equation whenever `Drᵀ = -Dr`. -/
theorem kdv_gpOpInf_conserves_H {r : Type*} [Fintype r] (alpha nu dx : ℝ) (n : ℕ) [NeZero n]
    {Dr : Matrix r r ℝ} (hDr : Drᵀ = -Dr) (Phi : Matrix (ZMod n) r ℝ) {ur : ℝ → r → ℝ}
    {t₁ t₂ : ℝ}
    (htraj : IsGPOpInfTrajectoryOn Dr (kdvGradH alpha nu dx n) Phi ur (Set.uIcc t₁ t₂)) :
    reducedH (kdvH alpha nu dx n) Phi (ur t₂) = reducedH (kdvH alpha nu dx n) Phi (ur t₁) :=
  gpOpInf_H_eq_H_of_skewSymm hDr Phi (hasFDerivAt_kdvH alpha nu dx n) htraj

/-- Unscaled discrete KdV Hamiltonian without the `1 / Δx^2` factor on the difference-squared
term: `H_lit(u) = ∑ j, ((α / 6) u_j^3 - (ν / 2) (u_{j+1} - u_j)^2)`. -/
def kdvHLiteral (alpha nu : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) : ℝ :=
  ∑ j : ZMod n, ((alpha / 6 : ℝ) * u j ^ 3 - (nu / 2 : ℝ) * (u (j + 1) - u j) ^ 2)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».kdvHLiteral`. -/
theorem kdvHLiteral_def (alpha nu : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    kdvHLiteral alpha nu n u =
      ∑ j : ZMod n, ((alpha / 6 : ℝ) * u j ^ 3 - (nu / 2 : ℝ) * (u (j + 1) - u j) ^ 2) := by
  rfl

/-- Exact gradient of `kdvHLiteral`: `(α / 2) u^2 + ν L_n u`. -/
def kdvGradHLiteral (alpha nu : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  (alpha / 2 : ℝ) * u i ^ 2 + nu * (periodicLaplacianNeg n *ᵥ u) i

/-- Definitional expansion of `Papers.«arxiv-2401.12138».kdvGradHLiteral`. -/
theorem kdvGradHLiteral_def (alpha nu : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    kdvGradHLiteral alpha nu n u =
      fun i ↦ (alpha / 2 : ℝ) * u i ^ 2 + nu * (periodicLaplacianNeg n *ᵥ u) i := by
  rfl

/-- Componentwise evaluation of `Papers.«arxiv-2401.12138».kdvGradHLiteral`. -/
@[simp, grind =] theorem kdvGradHLiteral_apply (alpha nu : ℝ) (n : ℕ) [NeZero n]
    (u : ZMod n → ℝ) (i : ZMod n) :
    kdvGradHLiteral alpha nu n u i =
      (alpha / 2 : ℝ) * u i ^ 2 + nu * (periodicLaplacianNeg n *ᵥ u) i := by
  rfl

/-- Identification `kdvHLiteral alpha nu n = kdvH alpha nu 1 n`. -/
theorem kdvHLiteral_eq_kdvH_one (alpha nu : ℝ) (n : ℕ) [NeZero n] :
    kdvHLiteral alpha nu n = kdvH alpha nu 1 n := by
  ext u
  rw [kdvHLiteral_def, kdvH_def]
  simp only [one_pow, mul_one]

/-- Exact Fréchet derivative of `kdvHLiteral` at `u` is
`dotProductCLM (kdvGradHLiteral alpha nu n u)`. -/
theorem hasFDerivAt_kdvHLiteral (alpha nu : ℝ) (n : ℕ) [NeZero n] (u : ZMod n → ℝ) :
    HasFDerivAt (kdvHLiteral alpha nu n)
      (Dynamics.dotProductCLM (kdvGradHLiteral alpha nu n u)) u := by
  rw [kdvHLiteral_eq_kdvH_one]
  have hgrad : kdvGradHLiteral alpha nu n u = kdvGradH alpha nu 1 n u := by
    ext i
    rw [kdvGradHLiteral_apply, kdvGradH_apply, kdvB_def, one_pow, div_one, one_smul]
  rw [hgrad]
  exact hasFDerivAt_kdvH alpha nu 1 n u

end SemiDiscreteKdV

end Papers.arxiv_2401_12138
