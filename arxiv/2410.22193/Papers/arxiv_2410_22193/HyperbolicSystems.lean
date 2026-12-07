/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Mario di Bernardo,
   Lucia Russo, Constantinos Siettos, "GoRINNs: Godunov-Riemann Informed Neural Networks for
   Learning Hyperbolic Conservation Laws", arXiv:2410.22193v3, https://arxiv.org/abs/2410.22193v3,
   DOI: https://doi.org/10.1016/j.jcp.2025.114002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Hyperbolic Conservation Law Systems, Roe Matrices, and the HLLE Riemann Solver

This module formalizes the mathematical foundations of one-dimensional systems of $D$
non-homogeneous conservation laws, Jacobian hyperbolicity, Roe linearized Riemann solvers, and
the Harten–Lax–van Leer–Einfeldt (HLLE) approximate Riemann solver from Section 2
(`\label{sec:set}`), Section 3.1 (`\label{sb:FP_god}`), and Appendix B (`\label{app:linRiem}`,
`\label{app:HLLELin}`) of Patsatzis, di Bernardo, Russo, and Siettos
(*GoRINNs*, `arXiv:2410.22193`).

## Main declarations

- **Systems of conservation laws**: `Papers.«arxiv-2410.22193».IsClassicalSystemSolution`,
  `Papers.«arxiv-2410.22193».isClassicalSystemSolution_iff_coord`,
  `Papers.«arxiv-2410.22193».isClassicalSystemSolution_finOne_iff`,
  `Papers.«arxiv-2410.22193».partiallyKnownFlux`,
  `Papers.«arxiv-2410.22193».differentiableAt_partiallyKnownFlux`,
  `Papers.«arxiv-2410.22193».jacobianMatrix_partiallyKnownFlux`.
- **Jacobian matrix & hyperbolicity**: `Papers.«arxiv-2410.22193».jacobianMatrix`,
  `Papers.«arxiv-2410.22193».jacobianMatrix_mulVec`,
  `Papers.«arxiv-2410.22193».jacobianMatrix_add`,
  `Papers.«arxiv-2410.22193».continuousAt_jacobianMatrix_of_contDiffAt`,
  `Papers.«arxiv-2410.22193».IsRealDiagonalizable`,
  `Papers.«arxiv-2410.22193».isRealDiagonalizable_iff_exists_basis`,
  `Papers.«arxiv-2410.22193».isRealDiagonalizable_iff_exists_matrix_similar`,
  `Papers.«arxiv-2410.22193».isRealDiagonalizable_finOne`,
  `Papers.«arxiv-2410.22193».exists_eigenBasis_of_trace_sq_sub_four_det_pos`,
  `Papers.«arxiv-2410.22193».isRealDiagonalizable_of_trace_sq_sub_four_det_pos`,
  `Papers.«arxiv-2410.22193».not_isRealDiagonalizable_jordanBlockTwo`,
  `Papers.«arxiv-2410.22193».isRealDiagonalizable_diagZeroOneFinTwo`,
  `Papers.«arxiv-2410.22193».IsHyperbolicOn`,
  `Papers.«arxiv-2410.22193».not_isHyperbolicOn_rotationTwo`.
- **Roe matrix conditions**: `Papers.«arxiv-2410.22193».IsRoeConsistentOn`,
  `Papers.«arxiv-2410.22193».IsRoeHyperbolicOn`,
  `Papers.«arxiv-2410.22193».SatisfiesRankineHugoniotOn`,
  `Papers.«arxiv-2410.22193».IsRoeMatrixOn`,
  `Papers.«arxiv-2410.22193».eq_jacobianMatrix_of_isRoeConsistentOn`,
  `Papers.«arxiv-2410.22193».isRoeMatrixOn_linear`,
  `Papers.«arxiv-2410.22193».not_isRoeMatrixOn_zero_id`.
- **HLLE approximate Riemann solver**: `Papers.«arxiv-2410.22193».hlleLeftSpeed`,
  `Papers.«arxiv-2410.22193».hlleRightSpeed`,
  `Papers.«arxiv-2410.22193».hlleLeftSpeed_le_hlleRightSpeed`,
  `Papers.«arxiv-2410.22193».hlleMiddleState`,
  `Papers.«arxiv-2410.22193».hlleMiddleState_eq_paper`,
  `Papers.«arxiv-2410.22193».hlleWaveLeft`, `Papers.«arxiv-2410.22193».hlleWaveRight`,
  `Papers.«arxiv-2410.22193».hlleWaveLeft_add_hlleWaveRight`,
  `Papers.«arxiv-2410.22193».hlle_fluctuation_sum`,
  `Papers.«arxiv-2410.22193».hlleMiddleState_self`,
  `Papers.«arxiv-2410.22193».hlle_waves_eq_zero_of_lt`.

## Source correspondence

- `template2.tex`:
  - Section 2 (`\label{sec:set}`, `\eqref{eq:genPDE}`, `\eqref{eq:unPDE}`):
    `IsClassicalSystemSolution`, `isClassicalSystemSolution_finOne_iff`, `partiallyKnownFlux`,
    `jacobianMatrix`, `IsRealDiagonalizable`, `IsHyperbolicOn`.
  - Section 3.1 (`\label{sb:FP_god}`) and Appendix B (`\label{app:linRiem}`):
    `IsRoeConsistentOn`, `IsRoeHyperbolicOn`, `SatisfiesRankineHugoniotOn`, `IsRoeMatrixOn`.
  - Appendix B.2 (`\label{app:HLLELin}`, `\eqref{eq:HLLEs}`, `\eqref{eq:HLLEms}`,
    `\eqref{eq:HLLEwaves}`): `hlleLeftSpeed`, `hlleRightSpeed`, `hlleLeftSpeed_le_hlleRightSpeed`,
    `hlleMiddleState`, `hlleMiddleState_eq_paper`, `hlleWaveLeft`, `hlleWaveRight`,
    `hlleWaveLeft_add_hlleWaveRight`, `hlle_fluctuation_sum`, `hlleMiddleState_self`,
    `hlle_waves_eq_zero_of_lt`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2410_22193

/-! ### 1. Systems of Non-Homogeneous Conservation Laws -/

section ConservationSystems

/-- A function `u : ℝ × ℝ → Fin D → ℝ` is a classical solution of the system of `D`
non-homogeneous conservation laws `∂ₜ u + ∂ₓ (f(u)) = s(u)` on `I × Ω ⊆ ℝ × ℝ` if at every
`(t, x) ∈ I × Ω` the temporal slice `τ ↦ u (τ, x)` is differentiable at `t`, the spatial flux
composition `y ↦ f (u (t, y))` is differentiable at `x`, and the sum of their derivatives equals
`s (u (t, x))`. -/
def IsClassicalSystemSolution {D : ℕ} (f s : (Fin D → ℝ) → (Fin D → ℝ)) (I Ω : Set ℝ)
    (u : ℝ × ℝ → Fin D → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ f (u (t, y))) x ∧
      deriv (fun τ ↦ u (τ, x)) t + deriv (fun y ↦ f (u (t, y))) x = s (u (t, x))

/-- Equational unfolding of `IsClassicalSystemSolution`. -/
theorem isClassicalSystemSolution_def {D : ℕ} (f s : (Fin D → ℝ) → (Fin D → ℝ)) (I Ω : Set ℝ)
    (u : ℝ × ℝ → Fin D → ℝ) :
    IsClassicalSystemSolution f s I Ω u =
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
          DifferentiableAt ℝ (fun y ↦ f (u (t, y))) x ∧
          deriv (fun τ ↦ u (τ, x)) t + deriv (fun y ↦ f (u (t, y))) x = s (u (t, x))) :=
  rfl

/-- Definitional characterization of `IsClassicalSystemSolution`. -/
@[simp, grind =]
theorem isClassicalSystemSolution_iff {D : ℕ} {f s : (Fin D → ℝ) → (Fin D → ℝ)}
    {I Ω : Set ℝ} {u : ℝ × ℝ → Fin D → ℝ} :
    IsClassicalSystemSolution f s I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
          DifferentiableAt ℝ (fun y ↦ f (u (t, y))) x ∧
          deriv (fun τ ↦ u (τ, x)) t + deriv (fun y ↦ f (u (t, y))) x = s (u (t, x)) :=
  Iff.rfl

/-- Domain monotonicity for classical solutions of conservation-law systems. -/
theorem IsClassicalSystemSolution.mono {D : ℕ} {f s : (Fin D → ℝ) → (Fin D → ℝ)}
    {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {u : ℝ × ℝ → Fin D → ℝ}
    (h : IsClassicalSystemSolution f s I₂ Ω₂ u) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsClassicalSystemSolution f s I₁ Ω₁ u :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Derivative of a differentiable curve `g : ℝ → (Fin D → ℝ)` agrees coordinatewise with the
scalar derivatives of its components. -/
private lemma deriv_pi_apply {D : ℕ} {g : ℝ → Fin D → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t)
    (d : Fin D) :
    deriv g t d = deriv (fun τ ↦ g τ d) t := by
  have hcomp : HasDerivAt (fun τ ↦ g τ d) (deriv g t d) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) d).hasFDerivAt.comp_hasDerivAt t
      hg.hasDerivAt
  exact hcomp.deriv.symm

/-- Coordinatewise characterization of `IsClassicalSystemSolution`. -/
theorem isClassicalSystemSolution_iff_coord {D : ℕ} {f s : (Fin D → ℝ) → (Fin D → ℝ)}
    {I Ω : Set ℝ} {u : ℝ × ℝ → Fin D → ℝ} :
    IsClassicalSystemSolution f s I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω, ∀ d : Fin D,
        DifferentiableAt ℝ (fun τ ↦ u (τ, x) d) t ∧
          DifferentiableAt ℝ (fun y ↦ f (u (t, y)) d) x ∧
          deriv (fun τ ↦ u (τ, x) d) t + deriv (fun y ↦ f (u (t, y)) d) x =
            s (u (t, x)) d := by
  constructor
  · intro h t ht x hx d
    obtain ⟨hut, hfx, heq⟩ := h t ht x hx
    refine ⟨differentiableAt_pi.mp hut d, differentiableAt_pi.mp hfx d, ?_⟩
    rw [← deriv_pi_apply hut d, ← deriv_pi_apply hfx d]
    exact congr_fun heq d
  · intro h t ht x hx
    have hut : DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t :=
      differentiableAt_pi.mpr fun d ↦ (h t ht x hx d).1
    have hfx : DifferentiableAt ℝ (fun y ↦ f (u (t, y))) x :=
      differentiableAt_pi.mpr fun d ↦ (h t ht x hx d).2.1
    refine ⟨hut, hfx, ?_⟩
    ext d
    rw [Pi.add_apply, deriv_pi_apply hut d, deriv_pi_apply hfx d]
    exact (h t ht x hx d).2.2

/-- Bridge to scalar conservation laws: for `D = 1` and zero source `s = 0`,
`IsClassicalSystemSolution` for the lifted flux `fun v _ ↦ f (v 0)` and lifted state
`fun p _ ↦ u p` is equivalent to `TauCeti.PDE.IsClassicalConservationSolution f I Ω u`. -/
theorem isClassicalSystemSolution_finOne_iff {f : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} :
    IsClassicalSystemSolution (fun v : Fin 1 → ℝ ↦ fun _ ↦ f (v 0)) 0 I Ω (fun p _ ↦ u p) ↔
      TauCeti.PDE.IsClassicalConservationSolution f I Ω u := by
  rw [isClassicalSystemSolution_iff_coord, TauCeti.PDE.isClassicalConservationSolution_iff]
  simp

/-- Every constant profile `u(t, x) = c` at an equilibrium `s c = 0` is a classical solution on
any `I × Ω`. -/
theorem isClassicalSystemSolution_const {D : ℕ} {f s : (Fin D → ℝ) → (Fin D → ℝ)}
    {c : Fin D → ℝ} (hc : s c = 0) (I Ω : Set ℝ) :
    IsClassicalSystemSolution f s I Ω (fun _ ↦ c) := by
  rw [isClassicalSystemSolution_iff_coord]
  intro t _ x _ d
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_⟩
  simp [hc]

/-- Positive witness for `IsClassicalSystemSolution`: for any wave speed `c : ℝ` and dimension
`D`, the traveling wave `(t, x) ↦ (fun _ ↦ x - c * t)` is a global classical solution of the
homogeneous linear advection system `∂ₜ u + ∂ₓ (c • u) = 0`. -/
theorem isClassicalSystemSolution_linear_travelingWave (D : ℕ) (c : ℝ) :
    IsClassicalSystemSolution (fun v : Fin D → ℝ ↦ c • v) 0 univ univ
      (fun p _ ↦ p.2 - c * p.1) := by
  rw [isClassicalSystemSolution_iff_coord]
  intro t _ x _ d
  have ht : HasDerivAt (fun τ : ℝ ↦ x - c * τ) (0 - c * 1) t :=
    (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul c)
  have hx : HasDerivAt (fun y : ℝ ↦ c * (y - c * t)) (c * (1 - 0)) x :=
    ((hasDerivAt_id x).fun_sub (hasDerivAt_const x (c * t))).const_mul c
  refine ⟨ht.differentiableAt, hx.differentiableAt, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [ht.deriv, hx.deriv]
  ring

/-- Non-tautology witness for `IsClassicalSystemSolution`: for `D ≥ 1`, the purely temporal
growth `(t, x) ↦ (fun _ ↦ t)` is not a classical solution of `∂ₜ u + ∂ₓ (c • u) = 0` on
`ℝ × ℝ`. -/
theorem not_isClassicalSystemSolution_fst (D : ℕ) [NeZero D] (c : ℝ) :
    ¬ IsClassicalSystemSolution (fun v : Fin D → ℝ ↦ c • v) 0 univ univ (fun p _ ↦ p.1) := by
  intro h
  rw [isClassicalSystemSolution_iff_coord] at h
  obtain ⟨_, _, heq⟩ := h 0 (mem_univ 0) 0 (mem_univ 0) 0
  have ht : deriv (fun τ : ℝ ↦ τ) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  have hx : deriv (fun _ : ℝ ↦ c * (0 : ℝ)) 0 = 0 := (hasDerivAt_const (0 : ℝ) (c * 0)).deriv
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heq
  rw [ht, hx] at heq
  norm_num at heq

/-- Partially known flux decomposition `f(u) = f_K(u) + f_U(u, N(u))` separating the known flux
component `f_K` from the unknown closure `f_U(u, N(u))` evaluated on the state `u` and an
unknown functional `N : (Fin D → ℝ) → (Fin M → ℝ)`. -/
def partiallyKnownFlux {D M : ℕ} (fK : (Fin D → ℝ) → (Fin D → ℝ))
    (fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ)) (N : (Fin D → ℝ) → (Fin M → ℝ))
    (u : Fin D → ℝ) : Fin D → ℝ :=
  fK u + fU u (N u)

/-- Equational unfolding of `partiallyKnownFlux`. -/
theorem partiallyKnownFlux_def {D M : ℕ} (fK : (Fin D → ℝ) → (Fin D → ℝ))
    (fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ)) (N : (Fin D → ℝ) → (Fin M → ℝ))
    (u : Fin D → ℝ) :
    partiallyKnownFlux fK fU N u = fK u + fU u (N u) :=
  rfl

/-- Evaluation formula for `partiallyKnownFlux`. -/
@[simp, grind =]
theorem partiallyKnownFlux_apply {D M : ℕ} (fK : (Fin D → ℝ) → (Fin D → ℝ))
    (fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ)) (N : (Fin D → ℝ) → (Fin M → ℝ))
    (u : Fin D → ℝ) :
    partiallyKnownFlux fK fU N u = fK u + fU u (N u) :=
  rfl

end ConservationSystems

/-! ### 2. Jacobian Matrix and Hyperbolicity -/

section JacobianAndHyperbolicity

/-- Jacobian matrix `J(u) = ∂_u f(u)` of `f : (Fin D → ℝ) → (Fin D → ℝ)` at `u`, expressed in the
standard basis `Pi.basisFun ℝ (Fin D)` via the Fréchet derivative `fderiv ℝ f u`. -/
noncomputable def jacobianMatrix {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (u : Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin D))
    (fderiv ℝ f u).toLinearMap

/-- Equational unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (u : Fin D → ℝ) :
    jacobianMatrix f u =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin D))
        (fderiv ℝ f u).toLinearMap :=
  rfl

/-- Entrywise evaluation of the Jacobian matrix `jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_apply {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (u : Fin D → ℝ)
    (i j : Fin D) :
    jacobianMatrix f u i j = fderiv ℝ f u (Pi.single j 1) i := by
  simp [jacobianMatrix_def]

/-- Action of `jacobianMatrix f u` on a vector `v : Fin D → ℝ` agrees with the Fréchet derivative
`fderiv ℝ f u v`. -/
theorem jacobianMatrix_mulVec {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (u v : Fin D → ℝ) :
    jacobianMatrix f u *ᵥ v = fderiv ℝ f u v := by
  have hv : v = ∑ j : Fin D, v j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Each entry `(i, j)` of the Jacobian matrix of a differentiable map equals the directional
derivative along the `j`-th standard basis vector. -/
theorem jacobianMatrix_apply_eq_deriv {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)} {u : Fin D → ℝ}
    (hf : DifferentiableAt ℝ f u) (i j : Fin D) :
    jacobianMatrix f u i j = deriv (fun τ : ℝ ↦ f (u + τ • Pi.single j 1) i) 0 := by
  have hline : HasDerivAt (fun τ : ℝ ↦ u + τ • Pi.single j (1 : ℝ))
      ((0 : Fin D → ℝ) + (1 : ℝ) • Pi.single j (1 : ℝ)) (0 : ℝ) := by
    simpa only [id_eq] using (hasDerivAt_const (0 : ℝ) u).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ)))
  rw [zero_add, one_smul] at hline
  have hfu : HasFDerivAt f (fderiv ℝ f u) (u + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun τ : ℝ ↦ f (u + τ • Pi.single j (1 : ℝ)))
      (fderiv ℝ f u (Pi.single j 1)) (0 : ℝ) :=
    hfu.comp_hasDerivAt (0 : ℝ) hline
  rw [jacobianMatrix_apply, ← hcomp.deriv, deriv_pi_apply hcomp.differentiableAt i]

/-- Additivity of `jacobianMatrix` for maps differentiable at `u`. -/
theorem jacobianMatrix_add {D : ℕ} {f g : (Fin D → ℝ) → (Fin D → ℝ)} {u : Fin D → ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    jacobianMatrix (fun x ↦ f x + g x) u = jacobianMatrix f u + jacobianMatrix g u := by
  ext i j
  simp [fderiv_fun_add hf hg]

/-- Differentiability of the partially known flux decomposition `partiallyKnownFlux fK fU N`. -/
theorem differentiableAt_partiallyKnownFlux {D M : ℕ} {fK : (Fin D → ℝ) → (Fin D → ℝ)}
    {fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ)} {N : (Fin D → ℝ) → (Fin M → ℝ)}
    {u : Fin D → ℝ} (hfK : DifferentiableAt ℝ fK u)
    (hfU : DifferentiableAt ℝ (Function.uncurry fU) (u, N u)) (hN : DifferentiableAt ℝ N u) :
    DifferentiableAt ℝ (partiallyKnownFlux fK fU N) u := by
  have hpair : DifferentiableAt ℝ (fun x ↦ (x, N x)) u := differentiableAt_id.prodMk hN
  have hcomp : DifferentiableAt ℝ (Function.uncurry fU ∘ fun x ↦ (x, N x)) u :=
    hfU.comp u hpair
  exact hfK.fun_add hcomp

/-- Chain-rule Jacobian decomposition of `partiallyKnownFlux fK fU N`:
`J(u) = J(fK, u) + ∂ᵤ fU(u, N(u)) + ∂_N fU(u, N(u)) * ∂ᵤ N(u)`. -/
theorem jacobianMatrix_partiallyKnownFlux {D M : ℕ} {fK : (Fin D → ℝ) → (Fin D → ℝ)}
    {fU : (Fin D → ℝ) → (Fin M → ℝ) → (Fin D → ℝ)} {N : (Fin D → ℝ) → (Fin M → ℝ)}
    {u : Fin D → ℝ} (hfK : DifferentiableAt ℝ fK u)
    (hfU : DifferentiableAt ℝ (Function.uncurry fU) (u, N u)) (hN : DifferentiableAt ℝ N u) :
    jacobianMatrix (partiallyKnownFlux fK fU N) u =
      jacobianMatrix fK u + jacobianMatrix (fun x ↦ fU x (N u)) u +
        (LinearMap.toMatrix (Pi.basisFun ℝ (Fin M)) (Pi.basisFun ℝ (Fin D))
          (fderiv ℝ (fU u) (N u)).toLinearMap) *
        (LinearMap.toMatrix (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
          (fderiv ℝ N u).toLinearMap) := by
  have hpair : HasFDerivAt (fun x ↦ (x, N x))
      ((ContinuousLinearMap.id ℝ (Fin D → ℝ)).prod (fderiv ℝ N u)) u :=
    (hasFDerivAt_id u).prodMk hN.hasFDerivAt
  have hcomp : HasFDerivAt (Function.uncurry fU ∘ fun x ↦ (x, N x))
      ((fderiv ℝ (Function.uncurry fU) (u, N u)).comp
        ((ContinuousLinearMap.id ℝ (Fin D → ℝ)).prod (fderiv ℝ N u))) u :=
    hfU.hasFDerivAt.comp u hpair
  have hinl_arg : HasFDerivAt (fun x ↦ (x, N u))
      ((ContinuousLinearMap.id ℝ (Fin D → ℝ)).prod (0 : (Fin D → ℝ) →L[ℝ] (Fin M → ℝ))) u := by
    simpa only [id_eq] using (hasFDerivAt_id u).prodMk (hasFDerivAt_const (N u) u)
  have hinl : HasFDerivAt (Function.uncurry fU ∘ fun x ↦ (x, N u))
      ((fderiv ℝ (Function.uncurry fU) (u, N u)).comp
        ((ContinuousLinearMap.id ℝ (Fin D → ℝ)).prod (0 : (Fin D → ℝ) →L[ℝ] (Fin M → ℝ)))) u :=
    hfU.hasFDerivAt.comp u hinl_arg
  have hinr_arg : HasFDerivAt (fun y ↦ (u, y))
      ((0 : (Fin M → ℝ) →L[ℝ] (Fin D → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin M → ℝ))) (N u) := by
    simpa only [id_eq] using (hasFDerivAt_const u (N u)).prodMk (hasFDerivAt_id (N u))
  have hinr : HasFDerivAt (Function.uncurry fU ∘ fun y ↦ (u, y))
      ((fderiv ℝ (Function.uncurry fU) (u, N u)).comp
        ((0 : (Fin M → ℝ) →L[ℝ] (Fin D → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin M → ℝ))))
      (N u) :=
    hfU.hasFDerivAt.comp (N u) hinr_arg
  have hcomp_diff : DifferentiableAt ℝ (fun x ↦ fU x (N x)) u := hcomp.differentiableAt
  have hf_eq : (fderiv ℝ (fun x ↦ fU x (N x)) u).toLinearMap =
      (fderiv ℝ (fun x ↦ fU x (N u)) u).toLinearMap +
        ((fderiv ℝ (fU u) (N u)).toLinearMap.comp (fderiv ℝ N u).toLinearMap) := by
    apply LinearMap.ext
    intro v
    have h1 : (fderiv ℝ (fun x ↦ fU x (N x)) u) v =
        (fderiv ℝ (Function.uncurry fU) (u, N u))
          (((ContinuousLinearMap.id ℝ (Fin D → ℝ)).prod (fderiv ℝ N u)) v) :=
      congr_arg (fun L : (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) ↦ L v) hcomp.fderiv
    have h2 : (fderiv ℝ (fun x ↦ fU x (N u)) u) v =
        (fderiv ℝ (Function.uncurry fU) (u, N u))
          (((ContinuousLinearMap.id ℝ (Fin D → ℝ)).prod
            (0 : (Fin D → ℝ) →L[ℝ] (Fin M → ℝ))) v) :=
      congr_arg (fun L : (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) ↦ L v) hinl.fderiv
    have h3 : (fderiv ℝ (fU u) (N u)) ((fderiv ℝ N u) v) =
        (fderiv ℝ (Function.uncurry fU) (u, N u))
          (((0 : (Fin M → ℝ) →L[ℝ] (Fin D → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin M → ℝ))) ((fderiv ℝ N u) v)) :=
      congr_arg (fun L : (Fin M → ℝ) →L[ℝ] (Fin D → ℝ) ↦ L ((fderiv ℝ N u) v)) hinr.fderiv
    have hv : ((ContinuousLinearMap.id ℝ (Fin D → ℝ)).prod (fderiv ℝ N u)) v =
        ((ContinuousLinearMap.id ℝ (Fin D → ℝ)).prod
            (0 : (Fin D → ℝ) →L[ℝ] (Fin M → ℝ))) v +
          ((0 : (Fin M → ℝ) →L[ℝ] (Fin D → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin M → ℝ))) ((fderiv ℝ N u) v) := by
      ext <;> simp
    have hvec : (fderiv ℝ (fun x ↦ fU x (N x)) u) v =
        (fderiv ℝ (fun x ↦ fU x (N u)) u) v + (fderiv ℝ (fU u) (N u)) ((fderiv ℝ N u) v) := by
      rw [h1, hv, map_add, ← h2, ← h3]
    exact hvec
  rw [show partiallyKnownFlux fK fU N = fun x ↦ fK x + fU x (N x) from rfl,
    jacobianMatrix_add hfK hcomp_diff, add_assoc]
  congr 1
  rw [jacobianMatrix_def, jacobianMatrix_def, hf_eq, map_add,
    ← LinearMap.toMatrix_comp (Pi.basisFun ℝ (Fin D)) (Pi.basisFun ℝ (Fin M))
      (Pi.basisFun ℝ (Fin D))]

/-- The Jacobian matrix of a linear flux `u ↦ A *ᵥ u` is identically `A`. -/
@[simp]
theorem jacobianMatrix_linear {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (u : Fin D → ℝ) :
    jacobianMatrix (fun v ↦ A *ᵥ v) u = A := by
  ext i j
  have hlin : (fun v : Fin D → ℝ ↦ A *ᵥ v) = A.mulVecLin.toContinuousLinearMap := rfl
  rw [jacobianMatrix_apply, hlin, ContinuousLinearMap.fderiv]
  simp [Matrix.mulVec_single]

/-- Continuity of `jacobianMatrix f` at any point `u` where `f` is `C¹` (`ContDiffAt ℝ 1 f u`). -/
theorem continuousAt_jacobianMatrix_of_contDiffAt {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)}
    {u : Fin D → ℝ} (hf : ContDiffAt ℝ 1 f u) :
    ContinuousAt (jacobianMatrix f) u := by
  change ContinuousAt (fun x i j ↦ jacobianMatrix f x i j) u
  rw [continuousAt_pi]
  intro i
  rw [continuousAt_pi]
  intro j
  have hfd : ContinuousAt (fderiv ℝ f) u := hf.continuousAt_fderiv one_ne_zero
  have hev : Continuous (fun L : (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) ↦ L (Pi.single j (1 : ℝ)) i) :=
    (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (Fin D → ℝ) (Pi.single j 1)).continuous
  simp_rw [jacobianMatrix_apply]
  exact hev.continuousAt.comp hfd

/-- A real square matrix `A : Matrix (Fin D) (Fin D) ℝ` is real diagonalizable if `Fin D → ℝ`
admits a `Fin D`-indexed basis of real eigenvectors of `A`. -/
def IsRealDiagonalizable {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∃ (b : Module.Basis (Fin D) ℝ (Fin D → ℝ)) (lam : Fin D → ℝ),
    ∀ p : Fin D, A *ᵥ b p = lam p • b p

/-- Equational unfolding of `IsRealDiagonalizable`. -/
theorem isRealDiagonalizable_def {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    IsRealDiagonalizable A =
      (∃ (b : Module.Basis (Fin D) ℝ (Fin D → ℝ)) (lam : Fin D → ℝ),
        ∀ p : Fin D, A *ᵥ b p = lam p • b p) :=
  rfl

/-- Definitional characterization of `IsRealDiagonalizable`. -/
@[simp, grind =]
theorem isRealDiagonalizable_iff {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    IsRealDiagonalizable A ↔
      ∃ (b : Module.Basis (Fin D) ℝ (Fin D → ℝ)) (lam : Fin D → ℝ),
        ∀ p : Fin D, A *ᵥ b p = lam p • b p :=
  Iff.rfl

/-- `A : Matrix (Fin D) (Fin D) ℝ` is real diagonalizable if and only if `Fin D → ℝ` admits a
`Fin D`-indexed basis of real eigenvectors of `A`. -/
theorem isRealDiagonalizable_iff_exists_basis {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    IsRealDiagonalizable A ↔
      ∃ (b : Module.Basis (Fin D) ℝ (Fin D → ℝ)) (lam : Fin D → ℝ),
        ∀ p : Fin D, A *ᵥ b p = lam p • b p :=
  Iff.rfl

/-- Constructs an eigenvector basis from a similarity `A * R = R * Matrix.diagonal lam` with
`IsUnit R.det`. -/
private lemma eigenBasis_of_matrix_similar {D : ℕ} {A R : Matrix (Fin D) (Fin D) ℝ}
    {lam : Fin D → ℝ} (hdet : IsUnit R.det) (hsim : A * R = R * Matrix.diagonal lam) :
    ∃ b : Module.Basis (Fin D) ℝ (Fin D → ℝ), ∀ p : Fin D, A *ᵥ b p = lam p • b p := by
  have hRunit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr hdet
  obtain ⟨u, hu⟩ := hRunit
  let e : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ) :=
    { toFun := fun v ↦ R *ᵥ v
      map_add' := fun x y ↦ Matrix.mulVec_add R x y
      map_smul' := fun c x ↦ Matrix.mulVec_smul R c x
      invFun := fun v ↦ (u⁻¹ : Matrix (Fin D) (Fin D) ℝ) *ᵥ v
      left_inv := fun x ↦ by
        dsimp only
        rw [← hu, Matrix.mulVec_mulVec]
        simp
      right_inv := fun x ↦ by
        dsimp only
        rw [← hu, Matrix.mulVec_mulVec]
        simp }
  refine ⟨(Pi.basisFun ℝ (Fin D)).map e, fun p ↦ ?_⟩
  ext i
  have hbp : ((Pi.basisFun ℝ (Fin D)).map e) p = fun k ↦ R k p := by
    ext k
    simp [e, Matrix.mulVec_single]
  have hij := congr_arg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M i p) hsim
  simpa [hbp, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using
    hij

/-- Similarity characterization: `A : Matrix (Fin D) (Fin D) ℝ` is real diagonalizable if and only
if there exist an invertible matrix `R` (`IsUnit R.det`) and eigenvalue vector `lam : Fin D → ℝ`
such that `A * R = R * Matrix.diagonal lam`. -/
theorem isRealDiagonalizable_iff_exists_matrix_similar {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    IsRealDiagonalizable A ↔
      ∃ (R : Matrix (Fin D) (Fin D) ℝ) (lam : Fin D → ℝ),
        IsUnit R.det ∧ A * R = R * Matrix.diagonal lam := by
  rw [isRealDiagonalizable_iff_exists_basis]
  constructor
  · rintro ⟨b, lam, hb⟩
    let R : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ b j i
    have hR_eq : R = (Pi.basisFun ℝ (Fin D)).toMatrix b := by
      ext i j
      simp [R, Module.Basis.toMatrix_apply]
    have hdet : IsUnit R.det := by
      rw [hR_eq]
      have hinv := Module.Basis.invertibleToMatrix (Pi.basisFun ℝ (Fin D)) b
      exact (Matrix.isUnit_iff_isUnit_det _).mp (@isUnit_of_invertible _ _ _ hinv)
    refine ⟨R, lam, hdet, ?_⟩
    ext i p
    have hrow := congr_fun (hb p) i
    simpa [R, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using
      hrow
  · rintro ⟨R, lam, hdet, hsim⟩
    obtain ⟨bas, hbas⟩ := eigenBasis_of_matrix_similar hdet hsim
    exact ⟨bas, lam, hbas⟩

/-- Every `1 × 1` real matrix is real diagonalizable. -/
theorem isRealDiagonalizable_finOne (A : Matrix (Fin 1) (Fin 1) ℝ) :
    IsRealDiagonalizable A := by
  rw [isRealDiagonalizable_iff_exists_basis]
  refine ⟨Pi.basisFun ℝ (Fin 1), fun _ ↦ A 0 0, fun p ↦ ?_⟩
  fin_cases p
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct]

private lemma det_finTwo_cols (a b c d : ℝ) :
    (Matrix.of fun i j : Fin 2 ↦
      if j = 0 then (if i = 0 then a else b) else (if i = 0 then c else d)).det =
      a * d - c * b := by
  rw [Matrix.det_fin_two]
  simp

/-- Any `2 × 2` real matrix `A` with strictly positive discriminant `0 < A.trace ^ 2 - 4 * A.det`
admits a `Fin 2`-indexed eigenvector basis with the two distinct real eigenvalues
`(A.trace ± √(A.trace ^ 2 - 4 * A.det)) / 2`. -/
theorem exists_eigenBasis_of_trace_sq_sub_four_det_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : 0 < A.trace ^ 2 - 4 * A.det) :
    ∃ b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ),
      ((A.trace - Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2) <
        ((A.trace + Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2) ∧
      A *ᵥ b 0 = ((A.trace - Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2) • b 0 ∧
      A *ᵥ b 1 = ((A.trace + Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2) • b 1 := by
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  set Δ := A.trace ^ 2 - 4 * A.det
  set δ := Real.sqrt Δ
  set lam1 := (A.trace - δ) / 2
  set lam2 := (A.trace + δ) / 2
  have htr : A.trace = a + d := by simp [Matrix.trace_fin_two, a, d]
  have hdt : A.det = a * d - b * c := by simp [Matrix.det_fin_two, a, b, c, d]
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdisc
  have hδ_sq : δ ^ 2 = Δ := Real.sq_sqrt hdisc.le
  have hchar1 : lam1 ^ 2 - (a + d) * lam1 + (a * d - b * c) = 0 := by
    have h1 : lam1 = ((a + d) - δ) / 2 := by dsimp only [lam1]; rw [htr]
    have hΔ : Δ = (a + d) ^ 2 - 4 * (a * d - b * c) := by dsimp only [Δ]; rw [htr, hdt]
    nlinarith [h1, hδ_sq, hΔ]
  have hchar2 : lam2 ^ 2 - (a + d) * lam2 + (a * d - b * c) = 0 := by
    have h2 : lam2 = ((a + d) + δ) / 2 := by dsimp only [lam2]; rw [htr]
    have hΔ : Δ = (a + d) ^ 2 - 4 * (a * d - b * c) := by dsimp only [Δ]; rw [htr, hdt]
    nlinarith [h2, hδ_sq, hΔ]
  have hmat : ∃ R : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit R.det ∧
        A * R = R * Matrix.diagonal (fun j : Fin 2 ↦ if j = 0 then lam1 else lam2) := by
    by_cases hb : b ≠ 0
    · let R : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j : Fin 2 ↦
          if j = 0 then (if i = 0 then b else lam1 - a) else (if i = 0 then b else lam2 - a)
      have hRdet : R.det = b * δ := by
        dsimp only [R]
        rw [det_finTwo_cols]
        have hdiff : lam2 - lam1 = δ := by dsimp only [lam1, lam2]; ring
        linear_combination b * hdiff
      refine ⟨R, by rw [hRdet]; exact (mul_ne_zero hb hδ_pos.ne').isUnit, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, a, b] <;>
        nlinarith [hchar1, hchar2]
    · have hb0 : b = 0 := not_not.mp hb
      have hΔsq : Δ = (a - d) ^ 2 := by
        dsimp only [Δ]
        rw [htr, hdt, hb0]
        ring
      have had_ne : a ≠ d := fun h ↦ by
        rw [h, sub_self, zero_pow two_ne_zero] at hΔsq
        linarith [hΔsq ▸ hdisc]
      have hδ_abs : δ = |a - d| := by dsimp only [δ]; rw [hΔsq, Real.sqrt_sq_eq_abs]
      by_cases had : a ≤ d
      · have hδ_eq : δ = d - a := by rw [hδ_abs, abs_of_nonpos (sub_nonpos.mpr had)]; ring
        have hlam1 : lam1 = a := by dsimp only [lam1]; rw [htr, hδ_eq]; ring
        have hlam2 : lam2 = d := by dsimp only [lam2]; rw [htr, hδ_eq]; ring
        let R : Matrix (Fin 2) (Fin 2) ℝ :=
          Matrix.of fun i j : Fin 2 ↦
            if j = 0 then (if i = 0 then a - d else c) else (if i = 0 then 0 else 1)
        have hRdet : R.det = a - d := by
          dsimp only [R]
          rw [det_finTwo_cols]
          ring
        refine ⟨R, by rw [hRdet]; exact (sub_ne_zero.mpr had_ne).isUnit, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, a, b, c, d,
            hb0, hlam1, hlam2] <;> ring
      · have hda : d < a := lt_of_not_ge had
        have hδ_eq : δ = a - d := by rw [hδ_abs, abs_of_pos (sub_pos.mpr hda)]
        have hlam1 : lam1 = d := by dsimp only [lam1]; rw [htr, hδ_eq]; ring
        have hlam2 : lam2 = a := by dsimp only [lam2]; rw [htr, hδ_eq]; ring
        let R : Matrix (Fin 2) (Fin 2) ℝ :=
          Matrix.of fun i j : Fin 2 ↦
            if j = 0 then (if i = 0 then 0 else 1) else (if i = 0 then a - d else c)
        have hRdet : R.det = -(a - d) := by
          dsimp only [R]
          rw [det_finTwo_cols]
          ring
        refine ⟨R, by rw [hRdet]; exact (neg_ne_zero.mpr (sub_ne_zero.mpr had_ne)).isUnit, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, a, b, c, d,
            hb0, hlam1, hlam2] <;> ring
  obtain ⟨R, hdet, hsim⟩ := hmat
  obtain ⟨bas, hbas⟩ := eigenBasis_of_matrix_similar hdet hsim
  exact ⟨bas, by dsimp only [lam1, lam2]; linarith [hδ_pos],
    by simpa [lam1] using hbas 0, by simpa [lam2] using hbas 1⟩

/-- Every `2 × 2` real matrix with strictly positive discriminant `0 < A.trace ^ 2 - 4 * A.det`
is real diagonalizable. -/
theorem isRealDiagonalizable_of_trace_sq_sub_four_det_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : 0 < A.trace ^ 2 - 4 * A.det) :
    IsRealDiagonalizable A := by
  obtain ⟨b, _, hb0, hb1⟩ := exists_eigenBasis_of_trace_sq_sub_four_det_pos hdisc
  rw [isRealDiagonalizable_iff_exists_basis]
  refine ⟨b, fun j : Fin 2 ↦
    if j = 0 then (A.trace - Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2
    else (A.trace + Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2, fun p ↦ ?_⟩
  fin_cases p
  · simpa using hb0
  · simpa using hb1

/-- Non-tautology witness for `IsRealDiagonalizable`: the defective `2 × 2` nilpotent Jordan
block `[[0, 1], [0, 0]]` is not real diagonalizable. -/
theorem not_isRealDiagonalizable_jordanBlockTwo :
    ¬ IsRealDiagonalizable (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0) := by
  intro hss
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  have hnil : ∀ v : Fin 2 → ℝ, J *ᵥ (J *ᵥ v) = 0 := by
    intro v
    ext i
    fin_cases i <;> simp [J, Matrix.mulVec, dotProduct]
  rw [isRealDiagonalizable_iff_exists_basis] at hss
  obtain ⟨b, lam, hb⟩ := hss
  have hlam : ∀ p : Fin 2, lam p = 0 := by
    intro p
    have h0 : (lam p * lam p) • b p = 0 := by
      have h1 := hnil (b p)
      rw [hb p, Matrix.mulVec_smul, hb p, smul_smul] at h1
      exact h1
    rcases smul_eq_zero.mp h0 with hsq | hbp
    · exact mul_self_eq_zero.mp hsq
    · exact absurd hbp (b.ne_zero p)
  have hzero : J *ᵥ Pi.single 1 (1 : ℝ) = 0 := by
    rw [← b.sum_repr (Pi.single 1 (1 : ℝ)), Fin.sum_univ_two, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hb 0, hb 1, hlam 0, hlam 1]
    simp
  have hval := congr_fun hzero 0
  simp [J, Matrix.mulVec, dotProduct] at hval

/-- Non-tautology witness for `IsRealDiagonalizable`: the non-scalar diagonal matrix
`diag(0, 1)` is real diagonalizable. -/
theorem isRealDiagonalizable_diagZeroOneFinTwo :
    IsRealDiagonalizable (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) := by
  refine isRealDiagonalizable_of_trace_sq_sub_four_det_pos ?_
  simp

/-- The matrix `diag(0, 1)` is genuinely non-scalar (not equal to `c • 1` for any `c : ℝ`). -/
theorem diagZeroOneFinTwo_ne_smul_one (c : ℝ) :
    (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) ≠
      c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h0 : (0 : ℝ) = c := by
    simpa using congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  have h1 : (1 : ℝ) = c := by
    simpa using congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
  exact one_ne_zero (h1.trans h0.symm)

/-- A flux `f : (Fin D → ℝ) → (Fin D → ℝ)` is hyperbolic on a state domain `U : Set (Fin D → ℝ)`
if its Jacobian matrix `jacobianMatrix f u` is real diagonalizable at every `u ∈ U`. -/
def IsHyperbolicOn {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (U : Set (Fin D → ℝ)) : Prop :=
  ∀ u ∈ U, IsRealDiagonalizable (jacobianMatrix f u)

/-- Equational unfolding of `IsHyperbolicOn`. -/
theorem isHyperbolicOn_def {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (U : Set (Fin D → ℝ)) :
    IsHyperbolicOn f U = ∀ u ∈ U, IsRealDiagonalizable (jacobianMatrix f u) :=
  rfl

/-- Definitional characterization of `IsHyperbolicOn`. -/
@[simp, grind =]
theorem isHyperbolicOn_iff {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (U : Set (Fin D → ℝ)) :
    IsHyperbolicOn f U ↔ ∀ u ∈ U, IsRealDiagonalizable (jacobianMatrix f u) :=
  Iff.rfl

/-- Domain monotonicity for `IsHyperbolicOn`. -/
theorem IsHyperbolicOn.mono {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)} {U₁ U₂ : Set (Fin D → ℝ)}
    (h : IsHyperbolicOn f U₂) (hsub : U₁ ⊆ U₂) :
    IsHyperbolicOn f U₁ :=
  fun u hu ↦ h u (hsub hu)

/-- Every scalar (`D = 1`) conservation-law flux is hyperbolic on any state domain `U`. -/
theorem isHyperbolicOn_finOne (f : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ)) :
    IsHyperbolicOn f U :=
  fun u _ ↦ isRealDiagonalizable_finOne (jacobianMatrix f u)

/-- A linear flux `u ↦ A *ᵥ u` is hyperbolic on `U` whenever `A` is real diagonalizable. -/
theorem isHyperbolicOn_linear {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : IsRealDiagonalizable A)
    (U : Set (Fin D → ℝ)) :
    IsHyperbolicOn (fun u ↦ A *ᵥ u) U :=
  fun u _ ↦ by simpa [jacobianMatrix_linear] using hA

/-- Non-tautology witness for `IsHyperbolicOn`: the `2 × 2` skew-symmetric rotation flux
`(u₀, u₁) ↦ (-u₁, u₀)` is not hyperbolic on `Set.univ` (its Jacobian has no real eigenvalues). -/
theorem not_isHyperbolicOn_rotationTwo :
    ¬ IsHyperbolicOn (fun u : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ if i = 0 then -u 1 else u 0) univ := by
  intro h
  have h0 := h 0 (mem_univ 0)
  rw [isRealDiagonalizable_iff_exists_basis] at h0
  obtain ⟨b, lam, hb⟩ := h0
  have hlin : (fun u : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ if i = 0 then -u 1 else u 0) =
      fun u ↦ (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0) *ᵥ u := by
    ext u i
    fin_cases i <;> simp [Matrix.mulVec]
  rw [hlin, jacobianMatrix_linear] at hb
  have hsq : ∀ v : Fin 2 → ℝ,
      ((Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0) *ᵥ
        ((Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0) *ᵥ v)) = -v := by
    intro v
    ext i
    fin_cases i <;> simp [Matrix.mulVec]
  have hev := hsq (b 0)
  rw [hb 0, Matrix.mulVec_smul, hb 0, smul_smul] at hev
  have hne : b 0 ≠ 0 := b.ne_zero 0
  have hcoord : ∃ k : Fin 2, b 0 k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  obtain ⟨k, hk⟩ := hcoord
  have hkeq := congr_fun hev k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hkeq
  have hlam : lam 0 * lam 0 = -1 :=
    mul_right_cancel₀ hk (hkeq.trans (neg_one_mul (b 0 k)).symm)
  nlinarith [sq_nonneg (lam 0)]

end JacobianAndHyperbolicity

/-! ### 3. Roe Matrix Three Properties -/

section RoeMatrix

/-- Consistency property (i) of a linearized Riemann-solver matrix `Ahat` on `U`:
`Ahat ql qr → jacobianMatrix f qHat` as `(ql, qr) → (qHat, qHat)` within `U ×ˢ U`. -/
def IsRoeConsistentOn {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ qHat ∈ U,
    Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ Ahat p.1 p.2)
      (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds (jacobianMatrix f qHat))

/-- Equational unfolding of `IsRoeConsistentOn`. -/
theorem isRoeConsistentOn_def {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) :
    IsRoeConsistentOn f U Ahat =
      (∀ qHat ∈ U,
        Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ Ahat p.1 p.2)
          (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds (jacobianMatrix f qHat))) :=
  rfl

/-- Definitional characterization of `IsRoeConsistentOn`. -/
@[simp, grind =]
theorem isRoeConsistentOn_iff {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) :
    IsRoeConsistentOn f U Ahat ↔
      ∀ qHat ∈ U,
        Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ Ahat p.1 p.2)
          (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds (jacobianMatrix f qHat)) :=
  Iff.rfl

/-- Domain monotonicity for `IsRoeConsistentOn`. -/
theorem IsRoeConsistentOn.mono {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)} {U₁ U₂ : Set (Fin D → ℝ)}
    {Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ}
    (h : IsRoeConsistentOn f U₂ Ahat) (hsub : U₁ ⊆ U₂) :
    IsRoeConsistentOn f U₁ Ahat :=
  fun qHat hq ↦ (h qHat (hsub hq)).mono_left (nhdsWithin_mono _ (Set.prod_mono hsub hsub))

/-- Hyperbolicity property (ii) of a linearized Riemann-solver matrix `Ahat` on `U`:
`Ahat ql qr` is real diagonalizable for every pair `ql, qr ∈ U`. -/
def IsRoeHyperbolicOn {D : ℕ} (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ ql ∈ U, ∀ qr ∈ U, IsRealDiagonalizable (Ahat ql qr)

/-- Equational unfolding of `IsRoeHyperbolicOn`. -/
theorem isRoeHyperbolicOn_def {D : ℕ} (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) :
    IsRoeHyperbolicOn U Ahat = ∀ ql ∈ U, ∀ qr ∈ U, IsRealDiagonalizable (Ahat ql qr) :=
  rfl

/-- Definitional characterization of `IsRoeHyperbolicOn`. -/
@[simp, grind =]
theorem isRoeHyperbolicOn_iff {D : ℕ} (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) :
    IsRoeHyperbolicOn U Ahat ↔ ∀ ql ∈ U, ∀ qr ∈ U, IsRealDiagonalizable (Ahat ql qr) :=
  Iff.rfl

/-- Domain monotonicity for `IsRoeHyperbolicOn`. -/
theorem IsRoeHyperbolicOn.mono {D : ℕ} {U₁ U₂ : Set (Fin D → ℝ)}
    {Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ}
    (h : IsRoeHyperbolicOn U₂ Ahat) (hsub : U₁ ⊆ U₂) :
    IsRoeHyperbolicOn U₁ Ahat :=
  fun ql hql qr hqr ↦ h ql (hsub hql) qr (hsub hqr)

/-- Conservation / Rankine–Hugoniot property (iii) of a Roe matrix `Ahat` for flux `f` on `U`:
`Ahat ql qr *ᵥ (qr - ql) = f qr - f ql` for every `ql, qr ∈ U`. -/
def SatisfiesRankineHugoniotOn {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ ql ∈ U, ∀ qr ∈ U, Ahat ql qr *ᵥ (qr - ql) = f qr - f ql

/-- Equational unfolding of `SatisfiesRankineHugoniotOn`. -/
theorem satisfiesRankineHugoniotOn_def {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ))
    (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) :
    SatisfiesRankineHugoniotOn f U Ahat =
      (∀ ql ∈ U, ∀ qr ∈ U, Ahat ql qr *ᵥ (qr - ql) = f qr - f ql) :=
  rfl

/-- Definitional characterization of `SatisfiesRankineHugoniotOn`. -/
@[simp, grind =]
theorem satisfiesRankineHugoniotOn_iff {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ))
    (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) :
    SatisfiesRankineHugoniotOn f U Ahat ↔
      ∀ ql ∈ U, ∀ qr ∈ U, Ahat ql qr *ᵥ (qr - ql) = f qr - f ql :=
  Iff.rfl

/-- Domain monotonicity for `SatisfiesRankineHugoniotOn`. -/
theorem SatisfiesRankineHugoniotOn.mono {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)}
    {U₁ U₂ : Set (Fin D → ℝ)}
    {Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ}
    (h : SatisfiesRankineHugoniotOn f U₂ Ahat) (hsub : U₁ ⊆ U₂) :
    SatisfiesRankineHugoniotOn f U₁ Ahat :=
  fun ql hql qr hqr ↦ h ql (hsub hql) qr (hsub hqr)

/-- A matrix-valued map `Ahat` is a Roe matrix for flux `f` on `U` if it satisfies all three
Roe conditions: (i) consistency with `jacobianMatrix f`, (ii) real diagonalizability
(hyperbolicity), and (iii) the Rankine–Hugoniot jump condition. -/
def IsRoeMatrixOn {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) : Prop :=
  IsRoeConsistentOn f U Ahat ∧ IsRoeHyperbolicOn U Ahat ∧ SatisfiesRankineHugoniotOn f U Ahat

/-- Equational unfolding of `IsRoeMatrixOn`. -/
theorem isRoeMatrixOn_def {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) :
    IsRoeMatrixOn f U Ahat =
      (IsRoeConsistentOn f U Ahat ∧ IsRoeHyperbolicOn U Ahat ∧
        SatisfiesRankineHugoniotOn f U Ahat) :=
  rfl

/-- Definitional characterization of `IsRoeMatrixOn`. -/
@[simp, grind =]
theorem isRoeMatrixOn_iff {D : ℕ} (f : (Fin D → ℝ) → (Fin D → ℝ)) (U : Set (Fin D → ℝ))
    (Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) :
    IsRoeMatrixOn f U Ahat ↔
      IsRoeConsistentOn f U Ahat ∧ IsRoeHyperbolicOn U Ahat ∧
        SatisfiesRankineHugoniotOn f U Ahat :=
  Iff.rfl

/-- Projection to consistency (i) from `IsRoeMatrixOn`. -/
theorem IsRoeMatrixOn.consistent {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)} {U : Set (Fin D → ℝ)}
    {Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ}
    (h : IsRoeMatrixOn f U Ahat) : IsRoeConsistentOn f U Ahat :=
  h.1

/-- Projection to hyperbolicity (ii) from `IsRoeMatrixOn`. -/
theorem IsRoeMatrixOn.hyperbolic {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)} {U : Set (Fin D → ℝ)}
    {Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ}
    (h : IsRoeMatrixOn f U Ahat) : IsRoeHyperbolicOn U Ahat :=
  h.2.1

/-- Projection to the Rankine–Hugoniot property (iii) from `IsRoeMatrixOn`. -/
theorem IsRoeMatrixOn.rankineHugoniot {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)}
    {U : Set (Fin D → ℝ)} {Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ}
    (h : IsRoeMatrixOn f U Ahat) : SatisfiesRankineHugoniotOn f U Ahat :=
  h.2.2

/-- Domain monotonicity for `IsRoeMatrixOn`. -/
theorem IsRoeMatrixOn.mono {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)} {U₁ U₂ : Set (Fin D → ℝ)}
    {Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ}
    (h : IsRoeMatrixOn f U₂ Ahat) (hsub : U₁ ⊆ U₂) :
    IsRoeMatrixOn f U₁ Ahat :=
  ⟨h.1.mono hsub, h.2.1.mono hsub, h.2.2.mono hsub⟩

/-- Diagonal consistency: if `Ahat` satisfies `IsRoeConsistentOn f U Ahat` and is continuous
within `U ×ˢ U` at `(qHat, qHat)` for `qHat ∈ U`, then `Ahat qHat qHat = jacobianMatrix f qHat`. -/
theorem eq_jacobianMatrix_of_isRoeConsistentOn {D : ℕ}
    {f : (Fin D → ℝ) → (Fin D → ℝ)} {U : Set (Fin D → ℝ)}
    {Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ}
    (hcons : IsRoeConsistentOn f U Ahat)
    {qHat : Fin D → ℝ} (hq : qHat ∈ U)
    (hcont : ContinuousWithinAt (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ Ahat p.1 p.2)
      (U ×ˢ U) (qHat, qHat)) :
    Ahat qHat qHat = jacobianMatrix f qHat := by
  have hne : (nhdsWithin (qHat, qHat) (U ×ˢ U)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (subset_closure (Set.mk_mem_prod hq hq))
  exact tendsto_nhds_unique hcont (hcons qHat hq)

/-- Any Roe matrix continuous along the diagonal within `U ×ˢ U` implies hyperbolicity of `f`
on `U`. -/
theorem IsRoeMatrixOn.isHyperbolicOn {D : ℕ} {f : (Fin D → ℝ) → (Fin D → ℝ)}
    {U : Set (Fin D → ℝ)} {Ahat : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ}
    (hroe : IsRoeMatrixOn f U Ahat)
    (hcont : ∀ qHat ∈ U,
      ContinuousWithinAt (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ Ahat p.1 p.2)
        (U ×ˢ U) (qHat, qHat)) :
    IsHyperbolicOn f U := by
  intro qHat hq
  rw [← eq_jacobianMatrix_of_isRoeConsistentOn hroe.consistent hq (hcont qHat hq)]
  exact hroe.hyperbolic qHat hq qHat hq

/-- Linear-flux Roe matrix theorem: for a linear hyperbolic flux `f u = A *ᵥ u` with
`IsRealDiagonalizable A`, the constant matrix `fun _ _ ↦ A` is a Roe matrix on any domain `U`. -/
theorem isRoeMatrixOn_linear {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : IsRealDiagonalizable A)
    (U : Set (Fin D → ℝ)) :
    IsRoeMatrixOn (fun u ↦ A *ᵥ u) U (fun _ _ ↦ A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro qHat _
    rw [jacobianMatrix_linear]
    exact tendsto_const_nhds
  · intro _ _ _ _
    exact hA
  · intro ql _ qr _
    rw [Matrix.mulVec_sub]

/-- Average-state Roe consistency: if `f` is `C¹` on `U` and `qBar ql qr → qHat` as
`(ql, qr) → (qHat, qHat)` within `U ×ˢ U`, then evaluating `jacobianMatrix f (qBar ql qr)`
satisfies `IsRoeConsistentOn f U`. -/
theorem isRoeConsistentOn_jacobianMatrix_comp {D : ℕ}
    {f : (Fin D → ℝ) → (Fin D → ℝ)} {U : Set (Fin D → ℝ)}
    {qBar : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)}
    (hf : ∀ qHat ∈ U, ContDiffAt ℝ 1 f qHat)
    (hqBar : ∀ qHat ∈ U,
      Tendsto (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ qBar p.1 p.2)
        (nhdsWithin (qHat, qHat) (U ×ˢ U)) (nhds qHat)) :
    IsRoeConsistentOn f U (fun ql qr ↦ jacobianMatrix f (qBar ql qr)) :=
  fun qHat hq ↦
    (continuousAt_jacobianMatrix_of_contDiffAt (hf qHat hq)).tendsto.comp (hqBar qHat hq)

/-- Non-tautology witness for `IsRoeMatrixOn`: the constant zero matrix satisfies
`IsRoeHyperbolicOn` on `ℝ²` yet fails `IsRoeMatrixOn` for the identity flux `f u = u`. -/
theorem not_isRoeMatrixOn_zero_id :
    ¬ IsRoeMatrixOn (fun u : Fin 2 → ℝ ↦ u) univ (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h
  have hrh := h.rankineHugoniot 0 (mem_univ 0) (Pi.single 0 1) (mem_univ _)
  have h0 : (0 : ℝ) = 1 := by
    simpa using congr_fun hrh 0
  exact zero_ne_one h0

end RoeMatrix

/-! ### 4. HLLE Approximate Riemann Solver -/

section HLLE

/-- Left HLLE bounding wave speed `s¹ = min_p min(λ_L^p, λ_hat^p)`. -/
noncomputable def hlleLeftSpeed {P : ℕ} [NeZero P] (lamL lamHat : Fin P → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p ↦ min (lamL p) (lamHat p)

/-- Equational unfolding of `hlleLeftSpeed`. -/
theorem hlleLeftSpeed_def {P : ℕ} [NeZero P] (lamL lamHat : Fin P → ℝ) :
    hlleLeftSpeed lamL lamHat =
      Finset.univ.inf' Finset.univ_nonempty fun p ↦ min (lamL p) (lamHat p) :=
  rfl

/-- Evaluation formula for `hlleLeftSpeed`. -/
@[simp, grind =]
theorem hlleLeftSpeed_apply {P : ℕ} [NeZero P] (lamL lamHat : Fin P → ℝ) :
    hlleLeftSpeed lamL lamHat =
      Finset.univ.inf' Finset.univ_nonempty fun p ↦ min (lamL p) (lamHat p) :=
  rfl

/-- Right HLLE bounding wave speed `s² = max_p max(λ_R^p, λ_hat^p)`. -/
noncomputable def hlleRightSpeed {P : ℕ} [NeZero P] (lamR lamHat : Fin P → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p ↦ max (lamR p) (lamHat p)

/-- Equational unfolding of `hlleRightSpeed`. -/
theorem hlleRightSpeed_def {P : ℕ} [NeZero P] (lamR lamHat : Fin P → ℝ) :
    hlleRightSpeed lamR lamHat =
      Finset.univ.sup' Finset.univ_nonempty fun p ↦ max (lamR p) (lamHat p) :=
  rfl

/-- Evaluation formula for `hlleRightSpeed`. -/
@[simp, grind =]
theorem hlleRightSpeed_apply {P : ℕ} [NeZero P] (lamR lamHat : Fin P → ℝ) :
    hlleRightSpeed lamR lamHat =
      Finset.univ.sup' Finset.univ_nonempty fun p ↦ max (lamR p) (lamHat p) :=
  rfl

/-- `hlleLeftSpeed` bounds every left characteristic speed `lamL p` from below. -/
theorem hlleLeftSpeed_le_left {P : ℕ} [NeZero P] (lamL lamHat : Fin P → ℝ) (p : Fin P) :
    hlleLeftSpeed lamL lamHat ≤ lamL p :=
  (Finset.inf'_le (fun q ↦ min (lamL q) (lamHat q)) (Finset.mem_univ p)).trans (min_le_left _ _)

/-- `hlleLeftSpeed` bounds every Roe characteristic speed `lamHat p` from below. -/
theorem hlleLeftSpeed_le_hat {P : ℕ} [NeZero P] (lamL lamHat : Fin P → ℝ) (p : Fin P) :
    hlleLeftSpeed lamL lamHat ≤ lamHat p :=
  (Finset.inf'_le (fun q ↦ min (lamL q) (lamHat q)) (Finset.mem_univ p)).trans (min_le_right _ _)

/-- `hlleRightSpeed` bounds every right characteristic speed `lamR p` from above. -/
theorem right_le_hlleRightSpeed {P : ℕ} [NeZero P] (lamR lamHat : Fin P → ℝ) (p : Fin P) :
    lamR p ≤ hlleRightSpeed lamR lamHat :=
  (le_max_left _ _).trans (Finset.le_sup' (fun q ↦ max (lamR q) (lamHat q)) (Finset.mem_univ p))

/-- `hlleRightSpeed` bounds every Roe characteristic speed `lamHat p` from above. -/
theorem hat_le_hlleRightSpeed {P : ℕ} [NeZero P] (lamR lamHat : Fin P → ℝ) (p : Fin P) :
    lamHat p ≤ hlleRightSpeed lamR lamHat :=
  (le_max_right _ _).trans (Finset.le_sup' (fun q ↦ max (lamR q) (lamHat q)) (Finset.mem_univ p))

/-- Ordering of the HLLE bounding wave speeds:
`hlleLeftSpeed lamL lamHat ≤ hlleRightSpeed lamR lamHat`. -/
theorem hlleLeftSpeed_le_hlleRightSpeed {P : ℕ} [NeZero P] (lamL lamR lamHat : Fin P → ℝ) :
    hlleLeftSpeed lamL lamHat ≤ hlleRightSpeed lamR lamHat :=
  (hlleLeftSpeed_le_hat lamL lamHat 0).trans (hat_le_hlleRightSpeed lamR lamHat 0)

/-- Intermediate HLLE middle state `q_m`, defined via
`NumericalAnalysis.FiniteVolume.hllState`. -/
noncomputable def hlleMiddleState {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) : Fin D → ℝ :=
  NumericalAnalysis.FiniteVolume.hllState s1 s2 ql qr fl fr

/-- Equational unfolding of `hlleMiddleState`. -/
theorem hlleMiddleState_def {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) :
    hlleMiddleState s1 s2 ql qr fl fr =
      NumericalAnalysis.FiniteVolume.hllState s1 s2 ql qr fl fr :=
  rfl

/-- Evaluation formula for `hlleMiddleState`. -/
@[simp, grind =]
theorem hlleMiddleState_apply {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) :
    hlleMiddleState s1 s2 ql qr fl fr =
      NumericalAnalysis.FiniteVolume.hllState s1 s2 ql qr fl fr :=
  rfl

/-- Equivalent explicit form of the HLLE middle state:
`q_m = (s1 - s2)⁻¹ • (fr - fl - s2 • qr + s1 • ql)`. -/
theorem hlleMiddleState_eq_paper {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) :
    hlleMiddleState s1 s2 ql qr fl fr = (s1 - s2)⁻¹ • (fr - fl - s2 • qr + s1 • ql) := by
  rw [hlleMiddleState_def, NumericalAnalysis.FiniteVolume.hllState_def]
  rw [show s1 - s2 = -(s2 - s1) by ring, inv_neg, neg_smul, ← smul_neg]
  congr 1
  module

/-- Left HLLE propagating wave `W¹ = q_m - q_l`. -/
noncomputable def hlleWaveLeft {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) : Fin D → ℝ :=
  hlleMiddleState s1 s2 ql qr fl fr - ql

/-- Equational unfolding of `hlleWaveLeft`. -/
theorem hlleWaveLeft_def {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) :
    hlleWaveLeft s1 s2 ql qr fl fr = hlleMiddleState s1 s2 ql qr fl fr - ql :=
  rfl

/-- Evaluation formula for `hlleWaveLeft`. -/
@[simp, grind =]
theorem hlleWaveLeft_apply {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) :
    hlleWaveLeft s1 s2 ql qr fl fr =
      NumericalAnalysis.FiniteVolume.hllState s1 s2 ql qr fl fr - ql :=
  rfl

/-- Right HLLE propagating wave `W² = q_r - q_m`. -/
noncomputable def hlleWaveRight {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) : Fin D → ℝ :=
  qr - hlleMiddleState s1 s2 ql qr fl fr

/-- Equational unfolding of `hlleWaveRight`. -/
theorem hlleWaveRight_def {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) :
    hlleWaveRight s1 s2 ql qr fl fr = qr - hlleMiddleState s1 s2 ql qr fl fr :=
  rfl

/-- Evaluation formula for `hlleWaveRight`. -/
@[simp, grind =]
theorem hlleWaveRight_apply {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) :
    hlleWaveRight s1 s2 ql qr fl fr =
      qr - NumericalAnalysis.FiniteVolume.hllState s1 s2 ql qr fl fr :=
  rfl

/-- Wave decomposition identity: `W¹ + W² = q_r - q_l` unconditionally. -/
theorem hlleWaveLeft_add_hlleWaveRight {D : ℕ} (s1 s2 : ℝ) (ql qr fl fr : Fin D → ℝ) :
    hlleWaveLeft s1 s2 ql qr fl fr + hlleWaveRight s1 s2 ql qr fl fr = qr - ql := by
  rw [hlleWaveLeft_def, hlleWaveRight_def]
  abel

/-- Conservative HLLE flux-difference decomposition: whenever `s1 ≠ s2`,
`s1 • W¹ + s2 • W² = f_r - f_l`. -/
theorem hlle_fluctuation_sum {D : ℕ} {s1 s2 : ℝ} (hs : s1 ≠ s2) (ql qr fl fr : Fin D → ℝ) :
    s1 • hlleWaveLeft s1 s2 ql qr fl fr + s2 • hlleWaveRight s1 s2 ql qr fl fr = fr - fl := by
  have hL := NumericalAnalysis.FiniteVolume.hllStarFlux_sub_left hs ql qr fl fr
  have hR := NumericalAnalysis.FiniteVolume.hllStarFlux_sub_right hs ql qr fl fr
  rw [hlleWaveLeft_apply, hlleWaveRight_apply]
  have hsub :
      (NumericalAnalysis.FiniteVolume.hllStarFlux s1 s2 ql qr fl fr - fl) -
        (NumericalAnalysis.FiniteVolume.hllStarFlux s1 s2 ql qr fl fr - fr) = fr - fl := by
    abel
  rw [← hsub, hL, hR]
  module

/-- Diagonal consistency of `hlleMiddleState`: for `s1 ≠ s2`,
`hlleMiddleState s1 s2 q q f f = q`. -/
theorem hlleMiddleState_self {D : ℕ} {s1 s2 : ℝ} (hs : s1 ≠ s2) (q f : Fin D → ℝ) :
    hlleMiddleState s1 s2 q q f f = q :=
  NumericalAnalysis.FiniteVolume.hllState_self hs q f

/-- Vanishing of the left HLLE wave on equal left and right states and fluxes when `s1 ≠ s2`. -/
theorem hlleWaveLeft_self {D : ℕ} {s1 s2 : ℝ} (hs : s1 ≠ s2) (q f : Fin D → ℝ) :
    hlleWaveLeft s1 s2 q q f f = 0 := by
  rw [hlleWaveLeft_def, hlleMiddleState_self hs q f, sub_self]

/-- Vanishing of the right HLLE wave on equal left and right states and fluxes when `s1 ≠ s2`. -/
theorem hlleWaveRight_self {D : ℕ} {s1 s2 : ℝ} (hs : s1 ≠ s2) (q f : Fin D → ℝ) :
    hlleWaveRight s1 s2 q q f f = 0 := by
  rw [hlleWaveRight_def, hlleMiddleState_self hs q f, sub_self]

/-- Wave vanishing under strictly ordered bounding speeds `s1 < s2` on identical states and
fluxes. -/
theorem hlle_waves_eq_zero_of_lt {D : ℕ} {s1 s2 : ℝ} (hs : s1 < s2) (q f : Fin D → ℝ) :
    hlleWaveLeft s1 s2 q q f f = 0 ∧ hlleWaveRight s1 s2 q q f f = 0 :=
  ⟨hlleWaveLeft_self hs.ne q f, hlleWaveRight_self hs.ne q f⟩

end HLLE

end Papers.arxiv_2410_22193
