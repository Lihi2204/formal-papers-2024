module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Rincón-Zapatero, "What does a
   dynamic oligopoly maximize? The continuous time Markov case", arXiv:2407.20810 (v1),
   https://arxiv.org/abs/2407.20810. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2407_20810.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A: PDE Characterization, Verification Theorem, Implicit Function, and Eigenvectors

This module formalizes Appendix A of Juan Pablo Rincón-Zapatero, *What does a dynamic oligopoly
maximize? The continuous time Markov case* (arXiv:2407.20810v1) under standard Lean axioms,
building on `Papers.arxiv_2407_20810.Defs` (with the constructive Theorem 2 value-function
reconstruction proved in `Papers.arxiv_2407_20810.DifferentialGameVerification`).

## Main declarations

* `Papers.arxiv_2407_20810.scalarCostateGamma`,
  `Papers.arxiv_2407_20810.vectorCostateGamma`,
  `Papers.arxiv_2407_20810.scalarReducedHamiltonian`,
  `Papers.arxiv_2407_20810.conservative_pde_eq_zero_iff_mpne_pde`: costate maps $\Gamma^i$,
  reduced Hamiltonians $\mathcal{H}^i$, and equivalence between the quasilinear MPNE PDE and its
  conservative divergence form $\partial_t(e^{-r_i t}\Gamma^i) + \partial_x(e^{-r_i t}\mathcal{H}^i)
  = 0$.
* `Papers.arxiv_2407_20810.mpne_of_hjb_verification`: HJB verification sufficiency theorem
  proving $V^i = J^i(\cdot; u^*)$ and `IsMPNE`.
* `Papers.arxiv_2407_20810.controlBlockCostate_eq_of_common_costate`,
  `Papers.arxiv_2407_20810.exists_local_implicit_theta`,
  `Papers.arxiv_2407_20810.exists_local_implicit_theta_of_det_ne_zero`: equal-costate condition
  and Implicit Function Theorem construction of $u^j = \Theta^j(t, x, u^1)$ (Lemma 1), including
  the non-vanishing Jacobian determinant corollary.
* `Papers.arxiv_2407_20810.interactionMatrix`,
  `Papers.arxiv_2407_20810.curve_solution_right_eigenvector`,
  `Papers.arxiv_2407_20810.lemma2_curve_solution_right_eigenvector`,
  `Papers.arxiv_2407_20810.left_eigenvector_iff_control_pde_on_solutions`,
  `Papers.arxiv_2407_20810.left_right_eigenvector_eigenvalue_eq`: homogeneous system
  $u_t + A u_x = 0$, right-eigenvector curve solutions (Lemma 2), and left-eigenvector control
  costate characterization (Lemma 3).

## Source correspondence

* Appendix A.1: `scalarCostateGamma`, `vectorCostateGamma`, `scalarReducedHamiltonian`,
  `scalarMPNEPDEExpr`, `conservative_pde_deriv_identity`, `conservative_pde_eq_zero_iff_mpne_pde`,
  `SatisfiesTerminalCondition`, `satisfiesTerminalCondition_iff_costate_eq`,
  `verification_playerPayoff_eq_value`, `verification_playerPayoff_le_value`,
  `mpne_of_hjb_verification`, `controlHamiltonian`, `controlBlockCostate`, `scalarControlPDEExpr`,
  `scalarMPNEPDEExpr_one_player_eq_scalarControlPDEExpr`.
* Appendix A.2 (`\label{Sect_necc}`, `\label{lemma:Theta}` Lemma 1):
  `costate_eq_of_control_foc`, `controlBlockCostate_eq_of_common_costate`, `costateDifferenceMap`,
  `exists_local_implicit_theta`, `exists_local_implicit_theta_of_det_ne_zero`,
  `implicit_theta_deriv_eq`.
* Appendix A.3 (`\label{PDE_A}`, `\label{lemma:curvesolution}` Lemma 2,
  `\label{lemma:lefteigenvector}` Lemma 3): `interactionMatrix`, `homogeneous_mpne_pde_iff`,
  `curve_solution_partials`, `curve_solution_right_eigenvector`,
  `lemma2_curve_solution_right_eigenvector`, `curve_solution_quasilinear_pde_of_eigenvector`,
  `control_pde_of_mpne_pde_eq`, `left_eigenvector_iff_control_pde_on_solutions`,
  `left_right_eigenvector_eigenvalue_eq`.

## Formalization notes

* In Equation `\eqref{Gamma}` (Appendix A.1, line 568), $\Gamma^i(t, x, u)$ is printed without the
  leading minus sign as $(F_{u^i}^{-\top} L^i_{u^i})(t, x, u)$, whereas solving the first-order
  condition $L^i_{u^i} + F_{u^i}^\top V^i_x = 0$ (line 564) and matching `\eqref{OCcoestate}`
  ($\gamma = -f_u^{-\top} \ell_u$, line 644) requires $\Gamma^i = -F_{u^i}^{-\top} L^i_{u^i}$. We
  formalize $\Gamma^i = -F_{u^i}^{-\top} L^i_{u^i}$ so that $H^i_{u^i}(t, x, u, \Gamma^i) = 0$.
-/

public section

namespace Papers.arxiv_2407_20810

open scoped Topology Matrix Interval
open MeasureTheory Filter Set

/-! ### Appendix A.1: PDE System for MPNE, Conservative Form, and Verification Theorem -/

/-- Player $i$'s current-value Hamiltonian $H^i(t, x, u, p) = L^i(t, x, u) + F(t, x, u) p$ for a
scalar state ($n = 1$). -/
def scalarPlayerHamiltonian {N : ℕ} (L_i F : ℝ → ℝ → (Fin N → ℝ) → ℝ) (t x : ℝ)
    (u : Fin N → ℝ) (p : ℝ) : ℝ :=
  L_i t x u + F t x u * p

@[simp, grind =]
theorem scalarPlayerHamiltonian_apply {N : ℕ} (L_i F : ℝ → ℝ → (Fin N → ℝ) → ℝ) (t x : ℝ)
    (u : Fin N → ℝ) (p : ℝ) :
    scalarPlayerHamiltonian L_i F t x u p = L_i t x u + F t x u * p := by rfl

/-- Scalar player costate function $\Gamma^i(t, x, u) = - L^i_{u^i}(t, x, u) / F_{u^i}(t, x, u)$
solving $H^i_{u^i}(t, x, u, p) = 0$. -/
noncomputable def scalarCostateGamma {N : ℕ} (L_i F : ℝ → ℝ → (Fin N → ℝ) → ℝ) (i : Fin N)
    (t x : ℝ) (u : Fin N → ℝ) : ℝ :=
  -deriv (fun ui ↦ L_i t x (updateStrategy u i ui)) (u i) /
    deriv (fun ui ↦ F t x (updateStrategy u i ui)) (u i)

theorem scalarCostateGamma_def {N : ℕ} (L_i F : ℝ → ℝ → (Fin N → ℝ) → ℝ) (i : Fin N)
    (t x : ℝ) (u : Fin N → ℝ) :
    scalarCostateGamma L_i F i t x u =
      -deriv (fun ui ↦ L_i t x (updateStrategy u i ui)) (u i) /
        deriv (fun ui ↦ F t x (updateStrategy u i ui)) (u i) := by rfl

/-- When $F_{u^i}(t, x, u) \ne 0$, $H^i_{u^i}(t, x, u, p) = 0 \iff p = \Gamma^i(t, x, u)$. -/
theorem scalarPlayerHamiltonian_deriv_eq_zero_iff {N : ℕ} (L_i F : ℝ → ℝ → (Fin N → ℝ) → ℝ)
    (i : Fin N) (t x : ℝ) (u : Fin N → ℝ) (p dL dF : ℝ)
    (hL : HasDerivAt (fun ui ↦ L_i t x (updateStrategy u i ui)) dL (u i))
    (hF : HasDerivAt (fun ui ↦ F t x (updateStrategy u i ui)) dF (u i))
    (hdF : dF ≠ 0) :
    deriv (fun ui ↦ scalarPlayerHamiltonian L_i F t x (updateStrategy u i ui) p) (u i) = 0 ↔
      p = scalarCostateGamma L_i F i t x u := by
  have hH : HasDerivAt (fun ui ↦ scalarPlayerHamiltonian L_i F t x (updateStrategy u i ui) p)
      (dL + dF * p) (u i) := hL.add (hF.mul_const p)
  rw [hH.deriv, scalarCostateGamma, hL.deriv, hF.deriv]
  constructor
  · intro h; rw [eq_div_iff hdF]; linarith
  · intro hp; rw [hp, mul_div_cancel₀ _ hdF]; ring

/-- Vector player costate map $\Gamma^i = -F_{u^i}^{-\top} L^i_{u^i}$ in dimension $n$. -/
def vectorCostateGamma {n : ℕ} (F_ui_inv_T : Matrix (Fin n) (Fin n) ℝ)
    (L_i_ui : Fin n → ℝ) : Fin n → ℝ :=
  -(F_ui_inv_T *ᵥ L_i_ui)

theorem vectorCostateGamma_def {n : ℕ} (F_ui_inv_T : Matrix (Fin n) (Fin n) ℝ)
    (L_i_ui : Fin n → ℝ) :
    vectorCostateGamma F_ui_inv_T L_i_ui = -(F_ui_inv_T *ᵥ L_i_ui) := by rfl

/-- For invertible $F_{u^i}$,
$L^i_{u^i} + F_{u^i}^\top p = 0 \iff p = -F_{u^i}^{-\top} L^i_{u^i}$. -/
theorem vectorCostateGamma_foc_iff {n : ℕ}
    (F_ui_T F_ui_inv_T : Matrix (Fin n) (Fin n) ℝ)
    (h_left : F_ui_inv_T * F_ui_T = 1) (h_right : F_ui_T * F_ui_inv_T = 1)
    (L_i_ui p : Fin n → ℝ) :
    L_i_ui + F_ui_T *ᵥ p = 0 ↔ p = vectorCostateGamma F_ui_inv_T L_i_ui := by
  unfold vectorCostateGamma
  constructor
  · intro h
    have h2 := congrArg (F_ui_inv_T *ᵥ ·) (eq_neg_of_add_eq_zero_right h)
    rw [Matrix.mulVec_mulVec, h_left, Matrix.one_mulVec, Matrix.mulVec_neg] at h2
    exact h2
  · rintro rfl
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, h_right, Matrix.one_mulVec, add_neg_cancel]

/-- Reduced Hamiltonian $\mathcal{H}^i(t, x, u) = H^i(t, x, u, \Gamma^i(t, x, u))$. -/
noncomputable def scalarReducedHamiltonian {N : ℕ} (L_i F : ℝ → ℝ → (Fin N → ℝ) → ℝ)
    (i : Fin N) (t x : ℝ) (u : Fin N → ℝ) : ℝ :=
  scalarPlayerHamiltonian L_i F t x u (scalarCostateGamma L_i F i t x u)

@[simp, grind =]
theorem scalarReducedHamiltonian_apply {N : ℕ} (L_i F : ℝ → ℝ → (Fin N → ℝ) → ℝ)
    (i : Fin N) (t x : ℝ) (u : Fin N → ℝ) :
    scalarReducedHamiltonian L_i F i t x u =
      L_i t x u + F t x u * scalarCostateGamma L_i F i t x u := by rfl

/-- Quasilinear MPNE PDE expression
$-r_i \Gamma^i + \sum_{j=1}^N \Gamma^i_{u^j}(u^j_t + u^j_x F) + \sum_{j \ne i} u^j_x H^i_{u^j} +
H^i_x + \Gamma^i_x F$ for player $i$. -/
def scalarMPNEPDEExpr {N : ℕ} (i : Fin N) (r_i Γ_i F_val H_i_x Γ_i_x : ℝ)
    (Γ_i_u H_i_u u_t u_x : Fin N → ℝ) : ℝ :=
  -r_i * Γ_i + (∑ j : Fin N, Γ_i_u j * (u_t j + u_x j * F_val)) +
    (∑ j ∈ Finset.univ.erase i, u_x j * H_i_u j) + H_i_x + Γ_i_x * F_val

/-- When $H^i_{u^i} = 0$, adding $u^i_x H^i_{u^i}$ leaves the MPNE PDE unchanged and writes it as
$-r_i \Gamma^i + \partial_t \Gamma^i + \partial_x \mathcal{H}^i$. -/
theorem scalarMPNEPDEExpr_eq_total_deriv_form {N : ℕ} (i : Fin N)
    (r_i Γ_i F_val H_i_x Γ_i_x : ℝ) (Γ_i_u H_i_u u_t u_x : Fin N → ℝ)
    (hFOC : H_i_u i = 0) :
    scalarMPNEPDEExpr i r_i Γ_i F_val H_i_x Γ_i_x Γ_i_u H_i_u u_t u_x =
      -r_i * Γ_i + (∑ j : Fin N, Γ_i_u j * u_t j) +
        (H_i_x + (∑ j : Fin N, u_x j * H_i_u j) +
          (Γ_i_x + ∑ j : Fin N, Γ_i_u j * u_x j) * F_val) := by
  classical
  unfold scalarMPNEPDEExpr
  have hsum_H :
      (∑ j ∈ Finset.univ.erase i, u_x j * H_i_u j) = ∑ j : Fin N, u_x j * H_i_u j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ u_x j * H_i_u j) (Finset.mem_univ i),
      hFOC, mul_zero, zero_add]
  have hsum_Γ :
      (∑ j : Fin N, Γ_i_u j * (u_t j + u_x j * F_val)) =
        (∑ j : Fin N, Γ_i_u j * u_t j) + (∑ j : Fin N, Γ_i_u j * u_x j) * F_val := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_H, hsum_Γ]; ring

/-- Conservative divergence identity:
$\partial_t(e^{-r_i t}\Gamma) + \partial_x(e^{-r_i t}\mathcal{H}) =
e^{-r_i t}(-r_i \Gamma + \partial_t \Gamma + \partial_x \mathcal{H})$. -/
theorem conservative_pde_deriv_identity (r_i t x : ℝ) (Γ_of_t ℋ_of_x : ℝ → ℝ)
    (dΓ_dt dℋ_dx : ℝ) (hΓ : HasDerivAt Γ_of_t dΓ_dt t) (hℋ : HasDerivAt ℋ_of_x dℋ_dx x) :
    HasDerivAt (fun τ ↦ Real.exp (-r_i * τ) * Γ_of_t τ)
        (Real.exp (-r_i * t) * (-r_i * Γ_of_t t + dΓ_dt)) t ∧
      HasDerivAt (fun ξ ↦ Real.exp (-r_i * t) * ℋ_of_x ξ)
        (Real.exp (-r_i * t) * dℋ_dx) x ∧
      deriv (fun τ ↦ Real.exp (-r_i * τ) * Γ_of_t τ) t +
          deriv (fun ξ ↦ Real.exp (-r_i * t) * ℋ_of_x ξ) x =
        Real.exp (-r_i * t) * (-r_i * Γ_of_t t + dΓ_dt + dℋ_dx) := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-r_i * τ)) (Real.exp (-r_i * t) * (-r_i)) t := by
    simpa using HasDerivAt.exp ((hasDerivAt_id t).const_mul (-r_i))
  have h1 : HasDerivAt (fun τ ↦ Real.exp (-r_i * τ) * Γ_of_t τ)
      (Real.exp (-r_i * t) * (-r_i * Γ_of_t t + dΓ_dt)) t := by
    convert hexp.mul hΓ using 1; ring
  have h2 : HasDerivAt (fun ξ ↦ Real.exp (-r_i * t) * ℋ_of_x ξ)
      (Real.exp (-r_i * t) * dℋ_dx) x := hℋ.const_mul (Real.exp (-r_i * t))
  refine ⟨h1, h2, ?_⟩
  rw [h1.deriv, h2.deriv]; ring

/-- Equivalence between the conservative PDE
$\partial_t(e^{-r_i t}\Gamma^i) + \partial_x(e^{-r_i t}\mathcal{H}^i) = 0$ and the quasilinear
MPNE PDE when $H^i_{u^i} = 0$. -/
theorem conservative_pde_eq_zero_iff_mpne_pde {N : ℕ} (i : Fin N)
    (r_i t x F_val H_i_x Γ_i_x : ℝ) (Γ_of_t ℋ_of_x : ℝ → ℝ)
    (Γ_i_u H_i_u u_t u_x : Fin N → ℝ) (hFOC : H_i_u i = 0)
    (hΓ : HasDerivAt Γ_of_t (∑ j : Fin N, Γ_i_u j * u_t j) t)
    (hℋ : HasDerivAt ℋ_of_x (H_i_x + (∑ j : Fin N, u_x j * H_i_u j) +
        (Γ_i_x + ∑ j : Fin N, Γ_i_u j * u_x j) * F_val) x) :
    deriv (fun τ ↦ Real.exp (-r_i * τ) * Γ_of_t τ) t +
        deriv (fun ξ ↦ Real.exp (-r_i * t) * ℋ_of_x ξ) x = 0 ↔
      scalarMPNEPDEExpr i r_i (Γ_of_t t) F_val H_i_x Γ_i_x Γ_i_u H_i_u u_t u_x = 0 := by
  have hcons := (conservative_pde_deriv_identity r_i t x Γ_of_t ℋ_of_x
    (∑ j : Fin N, Γ_i_u j * u_t j)
    (H_i_x + (∑ j : Fin N, u_x j * H_i_u j) +
      (Γ_i_x + ∑ j : Fin N, Γ_i_u j * u_x j) * F_val) hΓ hℋ).2.2
  rw [hcons, scalarMPNEPDEExpr_eq_total_deriv_form i r_i (Γ_of_t t) F_val H_i_x Γ_i_x
    Γ_i_u H_i_u u_t u_x hFOC]
  exact mul_eq_zero_iff_left (Real.exp_ne_zero (-r_i * t))

/-- Terminal boundary condition $L^i_{u^i}(T, x, u) + F_{u^i}^\top(T, x, u) B^i_x(x) = 0$. -/
def SatisfiesTerminalCondition {n : ℕ} (L_i_ui : Fin n → ℝ)
    (F_ui_T : Matrix (Fin n) (Fin n) ℝ) (B_i_x : Fin n → ℝ) : Prop :=
  L_i_ui + F_ui_T *ᵥ B_i_x = 0

theorem satisfiesTerminalCondition_def {n : ℕ} (L_i_ui : Fin n → ℝ)
    (F_ui_T : Matrix (Fin n) (Fin n) ℝ) (B_i_x : Fin n → ℝ) :
    SatisfiesTerminalCondition L_i_ui F_ui_T B_i_x = (L_i_ui + F_ui_T *ᵥ B_i_x = 0) := by rfl

/-- When $F_{u^i}(T, x, u)$ is invertible, $L^i_{u^i} + F_{u^i}^\top B^i_x = 0 \iff
\Gamma^i(T, x, u) = B^i_x(x)$. -/
theorem satisfiesTerminalCondition_iff_costate_eq {n : ℕ}
    (F_ui_T F_ui_inv_T : Matrix (Fin n) (Fin n) ℝ)
    (h_left : F_ui_inv_T * F_ui_T = 1) (h_right : F_ui_T * F_ui_inv_T = 1)
    (L_i_ui B_i_x : Fin n → ℝ) :
    SatisfiesTerminalCondition L_i_ui F_ui_T B_i_x ↔
      vectorCostateGamma F_ui_inv_T L_i_ui = B_i_x := by
  rw [SatisfiesTerminalCondition,
    vectorCostateGamma_foc_iff F_ui_T F_ui_inv_T h_left h_right L_i_ui B_i_x, eq_comm]

/-- Derivative of $s \mapsto e^{-r_i(s-t)} V^i(s, y(s))$ along a trajectory $y$. -/
private theorem hasDerivAt_discounted_value_along_trajectory {N n : ℕ}
    (G : DifferentialGame N n) (i : Fin N) (t s : ℝ)
    (V V_t : ℝ → (Fin n → ℝ) → ℝ) (Γ_i : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (y : ℝ → Fin n → ℝ) (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (hV : HasDerivAt (fun τ ↦ V τ (y τ))
      (V_t s (y s) + G.F s (y s) (fun j ↦ ϕ j s (y s)) ⬝ᵥ Γ_i s (y s)) s) :
    HasDerivAt (fun τ ↦ Real.exp (-G.r i * (τ - t)) * V τ (y τ))
      (Real.exp (-G.r i * (s - t)) * (-G.r i * V s (y s) + V_t s (y s) +
          G.F s (y s) (fun j ↦ ϕ j s (y s)) ⬝ᵥ Γ_i s (y s))) s := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-G.r i * (τ - t)))
      (Real.exp (-G.r i * (s - t)) * (-G.r i)) s := by
    have hlin : HasDerivAt (fun τ ↦ -G.r i * (τ - t)) (-G.r i) s := by
      simpa using ((hasDerivAt_id s).sub_const t).const_mul (-G.r i)
    exact hlin.exp
  convert hexp.mul hV using 1; ring

/-- Verification identity along $u^*$: if $V^i(T, x) = B^i(T, x)$, $\frac{d}{ds} V^i(s, y^*(s)) =
V^i_t + F \cdot \Gamma^i$, and $-r_i V^i + V^i_t + H^i(t, x, u^*, \Gamma^i) = 0$, then
$J^i(t, x; u^*) = V^i(t, x)$. -/
theorem verification_playerPayoff_eq_value {N n : ℕ} (G : DifferentialGame N n) (i : Fin N)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ G.T) {x : Fin n → ℝ}
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (V V_t : ℝ → (Fin n → ℝ) → ℝ) (Γ_i : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (yStar : ℝ → Fin n → ℝ) (hy_init : yStar t = x)
    (hy_mem : ∀ s ∈ Set.Icc t G.T, yStar s ∈ G.X) (hV_T : ∀ z ∈ G.X, V G.T z = G.B i G.T z)
    (hV_deriv : ∀ s ∈ Set.Icc t G.T,
      HasDerivAt (fun τ ↦ V τ (yStar τ))
        (V_t s (yStar s) + G.F s (yStar s) (fun j ↦ uStar j s (yStar s)) ⬝ᵥ Γ_i s (yStar s)) s)
    (hHJB : ∀ s ∈ Set.Icc 0 G.T, ∀ z ∈ G.X,
      -G.r i * V s z + V_t s z +
        playerHamiltonian G i s z (fun j ↦ uStar j s z) (Γ_i s z) = 0)
    (hL_int : IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
        G.L i s (yStar s) (fun j ↦ uStar j s (yStar s))) volume t G.T) :
    playerPayoffAlong G i t yStar uStar = V t x := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-G.r i * (s - t)) * V s (yStar s)
  have hg_deriv : ∀ s ∈ Set.uIcc t G.T,
      HasDerivAt g (-(Real.exp (-G.r i * (s - t)) *
          G.L i s (yStar s) (fun j ↦ uStar j s (yStar s)))) s := by
    intro s hs
    rw [Set.uIcc_of_le htT] at hs
    have hstep := hasDerivAt_discounted_value_along_trajectory G i t s V V_t Γ_i yStar uStar
      (hV_deriv s hs)
    have h_eq := hHJB s ⟨le_trans ht0 hs.1, hs.2⟩ (yStar s) (hy_mem s hs)
    rw [playerHamiltonian_apply] at h_eq
    have h_sub : -G.r i * V s (yStar s) + V_t s (yStar s) +
          G.F s (yStar s) (fun j ↦ uStar j s (yStar s)) ⬝ᵥ Γ_i s (yStar s) =
        -G.L i s (yStar s) (fun j ↦ uStar j s (yStar s)) := by linarith
    rw [h_sub, mul_neg] at hstep; exact hstep
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hL_int.neg
  rw [intervalIntegral.integral_neg] at hFTC
  have hg_t : g t = V t x := by simp [g, hy_init]
  have hg_T : g G.T = Real.exp (-G.r i * (G.T - t)) * G.B i G.T (yStar G.T) := by
    simp [g, hV_T (yStar G.T) (hy_mem G.T ⟨htT, le_rfl⟩)]
  rw [playerPayoffAlong_def]; linarith

/-- Verification inequality along any unilateral deviation $u^i$: under the HJB equation and
Hamiltonian maximization $H^i(t, x, (u^i \mid u^*_{-i}), \Gamma^i) \le H^i(t, x, u^*, \Gamma^i)$,
$J^i(t, x; (u^i \mid u^*_{-i})) \le V^i(t, x)$. -/
theorem verification_playerPayoff_le_value {N n : ℕ} (G : DifferentialGame N n) (i : Fin N)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ G.T) {x : Fin n → ℝ}
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (ui : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (V V_t : ℝ → (Fin n → ℝ) → ℝ) (Γ_i : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (y : ℝ → Fin n → ℝ)
    (hy : IsClosedLoopTrajectoryOn G.F G.X G.U (updateFeedbackProfile uStar i ui) t G.T x y)
    (hV_T : ∀ z ∈ G.X, V G.T z = G.B i G.T z)
    (hV_deriv : ∀ s ∈ Set.Icc t G.T,
      HasDerivAt (fun τ ↦ V τ (y τ)) (V_t s (y s) +
        G.F s (y s) (fun j ↦ updateFeedbackProfile uStar i ui j s (y s)) ⬝ᵥ Γ_i s (y s)) s)
    (hHJB : ∀ s ∈ Set.Icc 0 G.T, ∀ z ∈ G.X,
      -G.r i * V s z + V_t s z +
        playerHamiltonian G i s z (fun j ↦ uStar j s z) (Γ_i s z) = 0)
    (hMax : ∀ s ∈ Set.Icc 0 G.T, ∀ z ∈ G.X, ∀ w ∈ G.U i,
      playerHamiltonian G i s z (updateStrategy (fun j ↦ uStar j s z) i w) (Γ_i s z) ≤
        playerHamiltonian G i s z (fun j ↦ uStar j s z) (Γ_i s z))
    (hL_int : IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
        G.L i s (y s) (fun j ↦ updateFeedbackProfile uStar i ui j s (y s))) volume t G.T)
    (hD_int : IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
        (-G.r i * V s (y s) + V_t s (y s) +
          G.F s (y s) (fun j ↦ updateFeedbackProfile uStar i ui j s (y s)) ⬝ᵥ Γ_i s (y s)))
      volume t G.T) :
    playerPayoffAlong G i t y (updateFeedbackProfile uStar i ui) ≤ V t x := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-G.r i * (s - t)) * V s (y s)
  let dg : ℝ → ℝ := fun s ↦ Real.exp (-G.r i * (s - t)) * (-G.r i * V s (y s) + V_t s (y s) +
    G.F s (y s) (fun j ↦ updateFeedbackProfile uStar i ui j s (y s)) ⬝ᵥ Γ_i s (y s))
  have hg_deriv : ∀ s ∈ Set.uIcc t G.T, HasDerivAt g (dg s) s := by
    intro s hs; rw [Set.uIcc_of_le htT] at hs
    exact hasDerivAt_discounted_value_along_trajectory G i t s V V_t Γ_i y
      (updateFeedbackProfile uStar i ui) (hV_deriv s hs)
  have hFTC : (∫ s in t..G.T, dg s) = g G.T - g t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hD_int
  have h_bound : ∀ s ∈ Set.Icc t G.T,
      Real.exp (-G.r i * (s - t)) *
        G.L i s (y s) (fun j ↦ updateFeedbackProfile uStar i ui j s (y s)) ≤ -dg s := by
    intro s hs
    have hs0 : s ∈ Set.Icc 0 G.T := ⟨le_trans ht0 hs.1, hs.2⟩
    have hys : y s ∈ G.X := ((isClosedLoopTrajectoryOn_iff ..).mp hy).2.1 s hs
    have huis : ui s (y s) ∈ G.U i := by
      simpa using ((isClosedLoopTrajectoryOn_iff ..).mp hy).2.2.1 s hs i
    have h_max_s := hMax s hs0 (y s) hys (ui s (y s)) huis
    rw [← fun_updateFeedbackProfile_eval] at h_max_s
    have h_hjb_s := hHJB s hs0 (y s) hys
    simp only [playerHamiltonian_apply] at h_max_s h_hjb_s
    have h_nonpos : -G.r i * V s (y s) + V_t s (y s) +
          G.L i s (y s) (fun j ↦ updateFeedbackProfile uStar i ui j s (y s)) +
          G.F s (y s) (fun j ↦ updateFeedbackProfile uStar i ui j s (y s)) ⬝ᵥ Γ_i s (y s) ≤ 0 := by
      linarith
    have hmul := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (-G.r i * (s - t))) h_nonpos
    dsimp [dg]; linarith
  have hint_le : (∫ s in t..G.T, Real.exp (-G.r i * (s - t)) *
        G.L i s (y s) (fun j ↦ updateFeedbackProfile uStar i ui j s (y s))) ≤
      ∫ s in t..G.T, -dg s :=
    intervalIntegral.integral_mono_on htT hL_int hD_int.neg h_bound
  rw [intervalIntegral.integral_neg, hFTC] at hint_le
  have hg_t : g t = V t x := by simp [g, ((isClosedLoopTrajectoryOn_iff ..).mp hy).1]
  have hg_T : g G.T = Real.exp (-G.r i * (G.T - t)) * G.B i G.T (y G.T) := by
    simp [g, hV_T (y G.T) (((isClosedLoopTrajectoryOn_iff ..).mp hy).2.1 G.T ⟨htT, le_rfl⟩)]
  rw [playerPayoffAlong_def]; linarith

/-- Sufficiency / Verification Theorem for Markov Perfect Nash Equilibrium: if $u^*$ is an
admissible feedback profile with value functions $V^i$ and costate fields
$\Gamma^i(t, x, u^*(t, x))$ satisfying the HJB equation, $V^i(T, x) = B^i(T, x)$,
$V^i_x(t, x) = \Gamma^i(t, x, u^*(t, x))$ along trajectories, and Hamiltonian maximization
$H^i(t, x, (u^i \mid u^*_{-i}), \Gamma^i(t, x, u^*)) \le H^i(t, x, u^*, \Gamma^i(t, x, u^*))$, then
$u^*$ is an MPNE of `G` and $V^i(t, x) = J^i(t, x; u^*)$. -/
theorem mpne_of_hjb_verification {N n : ℕ} (G : DifferentialGame N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (V V_t : Fin N → ℝ → (Fin n → ℝ) → ℝ) (Γ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (huStar_adm : ∀ i : Fin N, uStar i ∈ U_adm i)
    (htraj : ∀ i : Fin N, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      IsClosedLoopTrajectoryOn G.F G.X G.U (updateFeedbackProfile uStar i ui) t G.T x
        (traj (updateFeedbackProfile uStar i ui) t x))
    (hV_T : ∀ i : Fin N, ∀ z ∈ G.X, V i G.T z = G.B i G.T z)
    (hHJB : SatisfiesCurrentValueHJB G uStar V V_t Γ)
    (hV_deriv : ∀ i : Fin N, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      ∀ s ∈ Set.Icc t G.T,
        HasDerivAt (fun τ ↦ V i τ (traj (updateFeedbackProfile uStar i ui) t x τ))
          (V_t i s (traj (updateFeedbackProfile uStar i ui) t x s) +
            G.F s (traj (updateFeedbackProfile uStar i ui) t x s)
              (fun j ↦ updateFeedbackProfile uStar i ui j s
                (traj (updateFeedbackProfile uStar i ui) t x s)) ⬝ᵥ
              Γ i s (traj (updateFeedbackProfile uStar i ui) t x s)) s)
    (hL_int : ∀ i : Fin N, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
          G.L i s (traj (updateFeedbackProfile uStar i ui) t x s)
            (fun j ↦ updateFeedbackProfile uStar i ui j s
              (traj (updateFeedbackProfile uStar i ui) t x s))) volume t G.T)
    (hD_int : ∀ i : Fin N, ∀ ui ∈ U_adm i, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      IntervalIntegrable (fun s ↦ Real.exp (-G.r i * (s - t)) *
          (-G.r i * V i s (traj (updateFeedbackProfile uStar i ui) t x s) +
            V_t i s (traj (updateFeedbackProfile uStar i ui) t x s) +
            G.F s (traj (updateFeedbackProfile uStar i ui) t x s)
              (fun j ↦ updateFeedbackProfile uStar i ui j s
                (traj (updateFeedbackProfile uStar i ui) t x s)) ⬝ᵥ
              Γ i s (traj (updateFeedbackProfile uStar i ui) t x s))) volume t G.T) :
    IsMPNE G U_adm uStar traj ∧
      ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
        playerPayoffAlong G i t (traj uStar t x) uStar = V i t x := by
  have hval : ∀ i : Fin N, ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      playerPayoffAlong G i t (traj uStar t x) uStar = V i t x := by
    intro i t ht x hx
    have htraj_star : IsClosedLoopTrajectoryOn G.F G.X G.U uStar t G.T x (traj uStar t x) := by
      simpa using htraj i (uStar i) (huStar_adm i) t ht x hx
    exact verification_playerPayoff_eq_value G i ht.1 ht.2 uStar (V i) (V_t i) (Γ i)
      (traj uStar t x) ((isClosedLoopTrajectoryOn_iff ..).mp htraj_star).1
      ((isClosedLoopTrajectoryOn_iff ..).mp htraj_star).2.1 (hV_T i)
      (fun s hs ↦ by simpa using hV_deriv i (uStar i) (huStar_adm i) t ht x hx s hs)
      (fun s hs z hz ↦ ((satisfiesCurrentValueHJB_iff ..).mp hHJB s hs z hz i).1)
      (by simpa using hL_int i (uStar i) (huStar_adm i) t ht x hx)
  refine ⟨(isMPNE_iff ..).mpr ⟨huStar_adm, ?_⟩, hval⟩
  intro t ht x hx i ui hui
  rw [hval i t ht x hx]
  exact verification_playerPayoff_le_value G i ht.1 ht.2 uStar ui (V i) (V_t i) (Γ i)
    (traj (updateFeedbackProfile uStar i ui) t x) (htraj i ui hui t ht x hx) (hV_T i)
    (hV_deriv i ui hui t ht x hx)
    (fun s hs z hz ↦ ((satisfiesCurrentValueHJB_iff ..).mp hHJB s hs z hz i).1)
    (fun s hs z hz w hw ↦ ((satisfiesCurrentValueHJB_iff ..).mp hHJB s hs z hz i).2 w hw)
    (hL_int i ui hui t ht x hx) (hD_int i ui hui t ht x hx)

/-! ### Single-Agent Optimal Control Hamiltonian and Costate Reduction -/

/-- Current-value Hamiltonian $h(t, x, u, p) = \ell(t, x, u) + f(t, x, u) \cdot p$ of `OC`. -/
def controlHamiltonian {N n : ℕ} (OC : OptimalControlProblem N n) (t : ℝ)
    (x : Fin n → ℝ) (u : Fin N → Fin n → ℝ) (p : Fin n → ℝ) : ℝ :=
  OC.ℓ t x u + OC.f t x u ⬝ᵥ p

theorem controlHamiltonian_def {N n : ℕ} (OC : OptimalControlProblem N n) (t : ℝ)
    (x : Fin n → ℝ) (u : Fin N → Fin n → ℝ) (p : Fin n → ℝ) :
    controlHamiltonian OC t x u p = OC.ℓ t x u + OC.f t x u ⬝ᵥ p := by rfl

/-- Control costate map $\gamma^i(t, x, u) = -f_{u^i}^{-\top} \ell_{u^i}(t, x, u)$ for block $i$. -/
def controlBlockCostate {n : ℕ} (f_ui_inv_T : Matrix (Fin n) (Fin n) ℝ)
    (ℓ_ui : Fin n → ℝ) : Fin n → ℝ :=
  -(f_ui_inv_T *ᵥ ℓ_ui)

theorem controlBlockCostate_def {n : ℕ} (f_ui_inv_T : Matrix (Fin n) (Fin n) ℝ)
    (ℓ_ui : Fin n → ℝ) :
    controlBlockCostate f_ui_inv_T ℓ_ui = -(f_ui_inv_T *ᵥ ℓ_ui) := by rfl

/-- Quasilinear PDE expression $-\rho \gamma + \gamma_u (u_t + u_x f) + h_x + \gamma_x f$ for an
interior optimal control of a single-agent problem. -/
def scalarControlPDEExpr (ρ γ γ_u u_t u_x f_val h_x γ_x : ℝ) : ℝ :=
  -ρ * γ + γ_u * (u_t + u_x * f_val) + h_x + γ_x * f_val

/-- For $N = 1$, the cross-player interaction sums vanish and the MPNE PDE reduces identically to
the single-agent optimal control PDE. -/
theorem scalarMPNEPDEExpr_one_player_eq_scalarControlPDEExpr
    (ρ γ f_val h_x γ_x : ℝ) (γ_u H_u u_t u_x : Fin 1 → ℝ) :
    scalarMPNEPDEExpr 0 ρ γ f_val h_x γ_x γ_u H_u u_t u_x =
      scalarControlPDEExpr ρ γ (γ_u 0) (u_t 0) (u_x 0) f_val h_x γ_x := by
  simp [scalarMPNEPDEExpr, scalarControlPDEExpr]

/-! ### Appendix A.2: Necessary Condition for Equivalence and Implicit Function Lemma -/

/-- First-order necessary condition $\ell_{u^i} + f_{u^i}^\top p = 0 \iff
p = \gamma^i = -f_{u^i}^{-\top} \ell_{u^i}$. -/
theorem costate_eq_of_control_foc {n : ℕ}
    (f_ui_T f_ui_inv_T : Matrix (Fin n) (Fin n) ℝ)
    (h_left : f_ui_inv_T * f_ui_T = 1) (h_right : f_ui_T * f_ui_inv_T = 1)
    (ℓ_ui p : Fin n → ℝ) :
    ℓ_ui + f_ui_T *ᵥ p = 0 ↔ p = controlBlockCostate f_ui_inv_T ℓ_ui :=
  vectorCostateGamma_foc_iff f_ui_T f_ui_inv_T h_left h_right ℓ_ui p

/-- Equal-costate necessary condition $\gamma^1(t, x, u) = \cdots = \gamma^N(t, x, u)$: if a
common costate $p \in \mathbb{R}^n$ satisfies $\ell_{u^i} + f_{u^i}^\top p = 0$ for every block
$i$, then all block costates $\gamma^i = -f_{u^i}^{-\top} \ell_{u^i}$ are equal. -/
theorem controlBlockCostate_eq_of_common_costate {N n : ℕ}
    (f_ui_T f_ui_inv_T : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (h_left : ∀ i : Fin N, f_ui_inv_T i * f_ui_T i = 1)
    (h_right : ∀ i : Fin N, f_ui_T i * f_ui_inv_T i = 1)
    (ℓ_ui : Fin N → Fin n → ℝ) (p : Fin n → ℝ)
    (hFOC : ∀ i : Fin N, ℓ_ui i + f_ui_T i *ᵥ p = 0) (i j : Fin N) :
    controlBlockCostate (f_ui_inv_T i) (ℓ_ui i) =
      controlBlockCostate (f_ui_inv_T j) (ℓ_ui j) := by
  have hi := (costate_eq_of_control_foc (f_ui_T i) (f_ui_inv_T i)
    (h_left i) (h_right i) (ℓ_ui i) p).mp (hFOC i)
  have hj := (costate_eq_of_control_foc (f_ui_T j) (f_ui_inv_T j)
    (h_left j) (h_right j) (ℓ_ui j) p).mp (hFOC j)
  rw [← hi, ← hj]

/-- The $n(N-1)$-dimensional costate difference map
$\Phi((t, x, u^1), (u^2, \ldots, u^N)) = (\gamma^1 - \gamma^2, \ldots, \gamma^1 - \gamma^N)$ for
$N = M + 1$ players. -/
def costateDifferenceMap {M n : ℕ} {P : Type*}
    (γ : Fin (M + 1) → P → ((Fin n → ℝ) × (Fin M → Fin n → ℝ)) → (Fin n → ℝ))
    (param_u1 : P × (Fin n → ℝ)) (u_rest : Fin M → Fin n → ℝ) : Fin M → Fin n → ℝ :=
  fun j ↦ γ 0 param_u1.1 (param_u1.2, u_rest) - γ j.succ param_u1.1 (param_u1.2, u_rest)

/-- The costate difference map vanishes if and only if $\gamma^1 = \gamma^j$ for all
$j = 1, \ldots, N$. -/
theorem costateDifferenceMap_eq_zero_iff {M n : ℕ} {P : Type*}
    (γ : Fin (M + 1) → P → ((Fin n → ℝ) × (Fin M → Fin n → ℝ)) → (Fin n → ℝ))
    (param_u1 : P × (Fin n → ℝ)) (u_rest : Fin M → Fin n → ℝ) :
    costateDifferenceMap γ param_u1 u_rest = 0 ↔
      ∀ j : Fin (M + 1),
        γ j param_u1.1 (param_u1.2, u_rest) = γ 0 param_u1.1 (param_u1.2, u_rest) := by
  unfold costateDifferenceMap
  constructor
  · intro h j
    refine Fin.cases rfl (fun k ↦ ?_) j
    have hk : γ 0 param_u1.1 (param_u1.2, u_rest) -
        γ k.succ param_u1.1 (param_u1.2, u_rest) = 0 := congrFun h k
    exact (sub_eq_zero.mp hk).symm
  · intro h; ext k; simp [h k.succ]

/-- Block triangular continuous linear equivalence
$(de, du) \mapsto (de, L_e(de) + L_{\mathrm{rest}}(du))$. -/
private noncomputable def shearContinuousLinearEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L_e : E →L[ℝ] F) (L_rest : F ≃L[ℝ] F) : (E × F) ≃L[ℝ] (E × F) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E F).prod (L_e.comp (ContinuousLinearMap.fst ℝ E F) +
      (L_rest : F →L[ℝ] F).comp (ContinuousLinearMap.snd ℝ E F)))
    ((ContinuousLinearMap.fst ℝ E F).prod ((L_rest.symm : F →L[ℝ] F).comp
      (ContinuousLinearMap.snd ℝ E F - L_e.comp (ContinuousLinearMap.fst ℝ E F))))
    (fun ⟨_, _⟩ ↦ by ext <;> simp) (fun ⟨_, _⟩ ↦ by ext <;> simp)

/-- By the Implicit Function Theorem, if the partial derivative of
$(\gamma^1 - \gamma^2, \ldots, \gamma^1 - \gamma^N)$ with respect to $(u^2, \ldots, u^N)$ at
$((t_0, x_0, u^1_0), u_{-1,0})$ is invertible, then there exists a local implicit map
$\Theta = (\Theta^1, \ldots, \Theta^N)$ with $\Theta^1(t, x, u^1) = u^1$, strictly differentiable
at $(t_0, x_0, u^1_0)$, such that $\gamma^j(t, x, \Theta(t, x, u^1)) =
\gamma^1(t, x, \Theta(t, x, u^1))$ for all $j = 1, \ldots, N$ locally around
$(t_0, x_0, u^1_0)$. -/
theorem exists_local_implicit_theta {M n : ℕ}
    (γ : Fin (M + 1) → (ℝ × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin M → Fin n → ℝ)) → (Fin n → ℝ))
    (e₀ : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) (u_rest₀ : Fin M → Fin n → ℝ)
    (h_zero : ∀ j : Fin (M + 1), γ j e₀.1 (e₀.2, u_rest₀) = γ 0 e₀.1 (e₀.2, u_rest₀))
    (L_e : ((ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) →L[ℝ] (Fin M → Fin n → ℝ))
    (L_rest : (Fin M → Fin n → ℝ) ≃L[ℝ] (Fin M → Fin n → ℝ))
    (hPhi : HasStrictFDerivAt
      (fun q : ((ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) × (Fin M → Fin n → ℝ) ↦
        costateDifferenceMap γ q.1 q.2)
      (L_e.comp (ContinuousLinearMap.fst ℝ _ _) +
        (L_rest : (Fin M → Fin n → ℝ) →L[ℝ] (Fin M → Fin n → ℝ)).comp
          (ContinuousLinearMap.snd ℝ _ _)) (e₀, u_rest₀)) :
    ∃ Θ : ((ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) → Fin (M + 1) → Fin n → ℝ,
      (∀ e, Θ e 0 = e.2) ∧ Θ e₀ 0 = e₀.2 ∧ (∀ j : Fin M, Θ e₀ j.succ = u_rest₀ j) ∧
      HasStrictFDerivAt (fun e ↦ fun j : Fin M ↦ Θ e j.succ)
        (-((L_rest.symm : (Fin M → Fin n → ℝ) →L[ℝ] (Fin M → Fin n → ℝ)).comp L_e)) e₀ ∧
      ∀ᶠ e in 𝓝 e₀, ∀ j : Fin (M + 1),
        γ j e.1 (Θ e 0, fun k ↦ Θ e k.succ) = γ 0 e.1 (Θ e 0, fun k ↦ Θ e k.succ) := by
  let E := (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)
  let F := Fin M → Fin n → ℝ
  let Ψ : E × F → E × F := fun q ↦ (q.1, costateDifferenceMap γ q.1 q.2)
  have hΨ : HasStrictFDerivAt Ψ
      ((shearContinuousLinearEquiv L_e L_rest : (E × F) ≃L[ℝ] (E × F)) : (E × F) →L[ℝ] (E × F))
      (e₀, u_rest₀) := hasStrictFDerivAt_fst.prodMk hPhi
  have hΨ₀ : Ψ (e₀, u_rest₀) = (e₀, 0) :=
    Prod.ext rfl ((costateDifferenceMap_eq_zero_iff γ e₀ u_rest₀).mpr h_zero)
  let invΨ := hΨ.localInverse Ψ (shearContinuousLinearEquiv L_e L_rest) (e₀, u_rest₀)
  let θ : E → F := fun e ↦ (invΨ (e, 0)).2
  let Θ : E → Fin (M + 1) → Fin n → ℝ := fun e ↦ Fin.cons e.2 (θ e)
  refine ⟨Θ, fun _ ↦ rfl, rfl, ?_, ?_, ?_⟩
  · intro j
    have h_img : invΨ (e₀, 0) = (e₀, u_rest₀) := hΨ₀ ▸ hΨ.localInverse_apply_image
    change (invΨ (e₀, 0)).2 j = u_rest₀ j; rw [h_img]
  · have h_inv_deriv : HasStrictFDerivAt invΨ
        (((shearContinuousLinearEquiv L_e L_rest).symm : (E × F) ≃L[ℝ] (E × F)) :
          (E × F) →L[ℝ] (E × F)) (e₀, 0) := hΨ₀ ▸ hΨ.to_localInverse
    have h_emb : HasStrictFDerivAt (fun e : E ↦ (e, (0 : F)))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F)) e₀ :=
      (hasStrictFDerivAt_id e₀).prodMk (hasStrictFDerivAt_const (0 : F) e₀)
    have h_comp := hasStrictFDerivAt_snd.comp e₀ (h_inv_deriv.comp e₀ h_emb)
    have h_deriv_eq : -((L_rest.symm : F →L[ℝ] F).comp L_e) =
        (ContinuousLinearMap.snd ℝ E F).comp
          ((((shearContinuousLinearEquiv L_e L_rest).symm : (E × F) ≃L[ℝ] (E × F)) :
            (E × F) →L[ℝ] (E × F)).comp
            ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F))) :=
      ContinuousLinearMap.ext fun e ↦ by simp [shearContinuousLinearEquiv]; rfl
    rw [h_deriv_eq]; exact h_comp
  · have h_right : ∀ᶠ y in 𝓝 (e₀, (0 : F)), Ψ (invΨ y) = y := hΨ₀ ▸ hΨ.eventually_right_inverse
    have h_pull := (continuous_id.prodMk continuous_const).continuousAt.eventually h_right
    filter_upwards [h_pull] with e he
    have he1 : (invΨ (e, 0)).1 = e := congrArg Prod.fst he
    have he2 : costateDifferenceMap γ (invΨ (e, 0)).1 (invΨ (e, 0)).2 = 0 := congrArg Prod.snd he
    rw [he1] at he2; exact (costateDifferenceMap_eq_zero_iff γ e (θ e)).mp he2

/-- Continuous linear action of a square matrix `J : Matrix (Fin M × Fin n) (Fin M × Fin n) ℝ` on
`Fin M → Fin n → ℝ` via the canonical equivalence
`(Fin M → Fin n → ℝ) ≃ₗ[ℝ] (Fin M × Fin n → ℝ)`. -/
noncomputable def matrixBlockAction {M n : ℕ}
    (J : Matrix (Fin M × Fin n) (Fin M × Fin n) ℝ) :
    (Fin M → Fin n → ℝ) →L[ℝ] (Fin M → Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v j k ↦ (J *ᵥ Function.uncurry v) (j, k)
      map_add' := fun v w ↦ by
        ext j k
        have hu : Function.uncurry (v + w) = Function.uncurry v + Function.uncurry w := by
          ext ⟨_, _⟩; rfl
        simp [hu, Matrix.mulVec_add]
      map_smul' := fun c v ↦ by
        ext j k
        have hu : Function.uncurry (c • v) = c • Function.uncurry v := by ext ⟨_, _⟩; rfl
        simp [hu, Matrix.mulVec_smul] }

@[simp, grind =]
theorem matrixBlockAction_apply {M n : ℕ}
    (J : Matrix (Fin M × Fin n) (Fin M × Fin n) ℝ) (v : Fin M → Fin n → ℝ)
    (j : Fin M) (k : Fin n) :
    matrixBlockAction J v j k = (J *ᵥ Function.uncurry v) (j, k) := by simp [matrixBlockAction]

/-- Determinant corollary of Lemma 1: if the partial derivative of
`costateDifferenceMap γ` with respect to $u_{-1} = (u^2, \ldots, u^N)$ is represented by a square
Jacobian matrix $J$ with $\det J \ne 0$, then the local implicit map $\Theta$ exists with
derivative $-J^{-1} L_e$. -/
theorem exists_local_implicit_theta_of_det_ne_zero {M n : ℕ}
    (γ : Fin (M + 1) → (ℝ × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin M → Fin n → ℝ)) → (Fin n → ℝ))
    (e₀ : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) (u_rest₀ : Fin M → Fin n → ℝ)
    (h_zero : ∀ j : Fin (M + 1), γ j e₀.1 (e₀.2, u_rest₀) = γ 0 e₀.1 (e₀.2, u_rest₀))
    (L_e : ((ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) →L[ℝ] (Fin M → Fin n → ℝ))
    (J : Matrix (Fin M × Fin n) (Fin M × Fin n) ℝ) (hdet : J.det ≠ 0)
    (hPhi : HasStrictFDerivAt
      (fun q : ((ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) × (Fin M → Fin n → ℝ) ↦
        costateDifferenceMap γ q.1 q.2)
      (L_e.comp (ContinuousLinearMap.fst ℝ _ _) +
        (matrixBlockAction J).comp (ContinuousLinearMap.snd ℝ _ _)) (e₀, u_rest₀)) :
    ∃ Θ : ((ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) → Fin (M + 1) → Fin n → ℝ,
      (∀ e, Θ e 0 = e.2) ∧ Θ e₀ 0 = e₀.2 ∧ (∀ j : Fin M, Θ e₀ j.succ = u_rest₀ j) ∧
      HasStrictFDerivAt (fun e ↦ fun j : Fin M ↦ Θ e j.succ)
        (-((matrixBlockAction J⁻¹).comp L_e)) e₀ ∧
      ∀ᶠ e in 𝓝 e₀, ∀ j : Fin (M + 1),
        γ j e.1 (Θ e 0, fun k ↦ Θ e k.succ) = γ 0 e.1 (Θ e 0, fun k ↦ Θ e k.succ) := by
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet
  have hleft : ∀ v : Fin M → Fin n → ℝ, matrixBlockAction J⁻¹ (matrixBlockAction J v) = v := by
    intro v; ext j k
    have hu : Function.uncurry (matrixBlockAction J v) = J *ᵥ Function.uncurry v := by
      ext ⟨a, b⟩; exact matrixBlockAction_apply J v a b
    rw [matrixBlockAction_apply, hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hunit,
      Matrix.one_mulVec]; rfl
  have hright : ∀ v : Fin M → Fin n → ℝ, matrixBlockAction J (matrixBlockAction J⁻¹ v) = v := by
    intro v; ext j k
    have hu : Function.uncurry (matrixBlockAction J⁻¹ v) = J⁻¹ *ᵥ Function.uncurry v := by
      ext ⟨a, b⟩; exact matrixBlockAction_apply J⁻¹ v a b
    rw [matrixBlockAction_apply, hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hunit,
      Matrix.one_mulVec]; rfl
  let L_rest := ContinuousLinearEquiv.equivOfInverse (matrixBlockAction J) (matrixBlockAction J⁻¹)
    hleft hright
  exact exists_local_implicit_theta γ e₀ u_rest₀ h_zero L_e L_rest hPhi

/-- Explicit implicit differentiation formula: if $\Delta\gamma_{u^1} +
\Delta\gamma_{u^2} \theta'(u^1) = 0$ with $\Delta\gamma_{u^2} \ne 0$, then
$\theta'(u^1) = -\Delta\gamma_{u^1} / \Delta\gamma_{u^2}$. -/
theorem implicit_theta_deriv_eq {dγ_du1 dγ_du2 θ_prime : ℝ}
    (h_chain : dγ_du1 + dγ_du2 * θ_prime = 0) (h_nondeg : dγ_du2 ≠ 0) :
    θ_prime = -dγ_du1 / dγ_du2 := by
  rw [eq_div_iff h_nondeg]; linarith

/-! ### Appendix A.3: Autonomous Scalar Game with Null Discount, Right and Left Eigenvectors -/

/-- The $N \times N$ game interaction matrix $A = F I_N + \Gamma_u^{-1} H_u$ for $n = 1$. -/
def interactionMatrix {N : ℕ} (F_val : ℝ) (Gamma_u_inv H_u : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  F_val • (1 : Matrix (Fin N) (Fin N) ℝ) + Gamma_u_inv * H_u

theorem interactionMatrix_def {N : ℕ} (F_val : ℝ) (Gamma_u_inv H_u : Matrix (Fin N) (Fin N) ℝ) :
    interactionMatrix F_val Gamma_u_inv H_u =
      F_val • (1 : Matrix (Fin N) (Fin N) ℝ) + Gamma_u_inv * H_u := by rfl

/-- With null discount ($r_i = 0$), state-independence ($H^i_x = \Gamma^i_x = 0$), and invertible
$\Gamma_u$, $\Gamma_u(u_t + F u_x) + H_u u_x = 0 \iff u_t + A u_x = 0$. -/
theorem homogeneous_mpne_pde_iff {N : ℕ} (F_val : ℝ)
    (Gamma_u Gamma_u_inv H_u : Matrix (Fin N) (Fin N) ℝ)
    (h_left : Gamma_u_inv * Gamma_u = 1) (h_right : Gamma_u * Gamma_u_inv = 1)
    (u_t u_x : Fin N → ℝ) :
    Gamma_u *ᵥ (u_t + F_val • u_x) + H_u *ᵥ u_x = 0 ↔
      u_t + interactionMatrix F_val Gamma_u_inv H_u *ᵥ u_x = 0 := by
  unfold interactionMatrix
  have h_expand :
      (F_val • (1 : Matrix (Fin N) (Fin N) ℝ) + Gamma_u_inv * H_u) *ᵥ u_x =
        F_val • u_x + Gamma_u_inv *ᵥ (H_u *ᵥ u_x) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  rw [h_expand]
  constructor
  · intro h
    have hmul := congrArg (Gamma_u_inv *ᵥ ·) h
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h_left, Matrix.one_mulVec,
      Matrix.mulVec_zero, add_assoc] at hmul; exact hmul
  · intro h
    have hmul := congrArg (Gamma_u *ᵥ ·) h
    rw [← add_assoc, Matrix.mulVec_add, Matrix.mulVec_mulVec, h_right, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul; exact hmul

/-- Chain-rule formula for a curve solution $u(t, x) = \Theta(u^1(t, x))$: $u_t = u^1_t \Theta'$
and $u_x = u^1_x \Theta'$. -/
theorem curve_solution_partials {N : ℕ} (Θ : ℝ → Fin N → ℝ) (Θ_prime : Fin N → ℝ)
    (u1_of_t u1_of_x : ℝ → ℝ) (t x u1_t u1_x : ℝ) (h_eq : u1_of_t t = u1_of_x x)
    (hu1_t : HasDerivAt u1_of_t u1_t t) (hu1_x : HasDerivAt u1_of_x u1_x x)
    (hΘ : ∀ i : Fin N, HasDerivAt (fun s ↦ Θ s i) (Θ_prime i) (u1_of_t t)) :
    (∀ i : Fin N, HasDerivAt (fun τ ↦ Θ (u1_of_t τ) i) (u1_t * Θ_prime i) t) ∧
      ∀ i : Fin N, HasDerivAt (fun ξ ↦ Θ (u1_of_x ξ) i) (u1_x * Θ_prime i) x := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [mul_comm]; exact HasDerivAt.comp t (hΘ i) hu1_t
  · have hΘx : HasDerivAt (fun s ↦ Θ s i) (Θ_prime i) (u1_of_x x) := h_eq ▸ hΘ i
    rw [mul_comm]; exact HasDerivAt.comp x hΘx hu1_x

/-- Curve Solution Right-Eigenvector Lemma: if $u = \Theta(u^1)$ satisfies $u_t + A u_x = 0$ with
$u_t = u^1_t \Theta'$, $u_x = u^1_x \Theta'$, $\Theta'_{i_0} = 1$, and $u^1_x \ne 0$, then
$\Theta'$ is a non-zero right eigenvector of $A$ with eigenvalue $\lambda = -u^1_t / u^1_x$, and
$u^1$ satisfies the quasilinear scalar PDE $u^1_t + \lambda u^1_x = 0$. -/
theorem curve_solution_right_eigenvector {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (Θ_prime u_t u_x : Fin N → ℝ) (u1_t u1_x : ℝ) (i₀ : Fin N)
    (hut : u_t = u1_t • Θ_prime) (hux : u_x = u1_x • Θ_prime) (hPDE : u_t + A *ᵥ u_x = 0)
    (hΘ0 : Θ_prime i₀ = 1) (hu1_x : u1_x ≠ 0) :
    let lam := -u1_t / u1_x
    A *ᵥ Θ_prime = lam • Θ_prime ∧ Θ_prime ≠ 0 ∧ u1_t + lam * u1_x = 0 := by
  intro lam
  have hΘ_ne : Θ_prime ≠ 0 := by intro h0; have : Θ_prime i₀ = 0 := congrFun h0 i₀; linarith
  have h_sub : u1_t • Θ_prime + u1_x • (A *ᵥ Θ_prime) = 0 := by
    simpa [hut, hux, Matrix.mulVec_smul] using hPDE
  have h_eig : A *ᵥ Θ_prime = lam • Θ_prime := by
    ext i; have hi : u1_t * Θ_prime i + u1_x * (A *ᵥ Θ_prime) i = 0 := congrFun h_sub i
    dsimp [lam]; rw [div_mul_eq_mul_div, eq_div_iff hu1_x]; linarith
  have h_scalar : u1_t + lam * u1_x = 0 := by dsimp [lam]; rw [div_mul_cancel₀ _ hu1_x]; ring
  exact ⟨h_eig, hΘ_ne, h_scalar⟩

/-- Analytic Lemma 2: if $u(t, x) = \Theta(u^1(t, x))$ with
$\Theta^1 = \mathrm{id}$ satisfies the actual derivative PDE $u_t + A u_x = 0$ at $(t, x)$ with
$u^1_x \ne 0$, then $\Theta'_0 = 1$, $\Theta'$ is a non-zero right eigenvector of $A$ with
eigenvalue $\lambda = -u^1_t / u^1_x$, and $u^1_t + \lambda u^1_x = 0$. -/
theorem lemma2_curve_solution_right_eigenvector {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℝ) (Θ : ℝ → Fin N → ℝ) (Θ_prime : Fin N → ℝ)
    (u1 : ℝ → ℝ → ℝ) (t x u1_t u1_x : ℝ)
    (hΘ_id : ∀ s, Θ s 0 = s) (hu1_t : HasDerivAt (fun τ ↦ u1 τ x) u1_t t)
    (hu1_x : HasDerivAt (fun ξ ↦ u1 t ξ) u1_x x) (hu1_x_ne : u1_x ≠ 0)
    (hΘ : ∀ i : Fin N, HasDerivAt (fun s ↦ Θ s i) (Θ_prime i) (u1 t x))
    (hPDE : (fun i ↦ deriv (fun τ ↦ Θ (u1 τ x) i) t) +
      A *ᵥ (fun i ↦ deriv (fun ξ ↦ Θ (u1 t ξ) i) x) = 0) :
    Θ_prime 0 = 1 ∧ A *ᵥ Θ_prime = (-u1_t / u1_x) • Θ_prime ∧
      Θ_prime ≠ 0 ∧ u1_t + (-u1_t / u1_x) * u1_x = 0 := by
  have hΘ0 : Θ_prime 0 = 1 :=
    (hΘ 0).unique (by simpa [hΘ_id] using hasDerivAt_id' (u1 t x))
  have hpart := curve_solution_partials Θ Θ_prime (fun τ ↦ u1 τ x) (fun ξ ↦ u1 t ξ)
    t x u1_t u1_x rfl hu1_t hu1_x hΘ
  have hut : (fun i ↦ deriv (fun τ ↦ Θ (u1 τ x) i) t) = u1_t • Θ_prime :=
    funext fun i ↦ (hpart.1 i).deriv
  have hux : (fun i ↦ deriv (fun ξ ↦ Θ (u1 t ξ) i) x) = u1_x • Θ_prime :=
    funext fun i ↦ (hpart.2 i).deriv
  have hres := curve_solution_right_eigenvector A Θ_prime
    (fun i ↦ deriv (fun τ ↦ Θ (u1 τ x) i) t) (fun i ↦ deriv (fun ξ ↦ Θ (u1 t ξ) i) x)
    u1_t u1_x 0 hut hux hPDE hΘ0 hu1_x_ne
  exact ⟨hΘ0, hres.1, hres.2.1, hres.2.2⟩

/-- Converse / Equivalence for Curve Solutions: if $A \Theta' = \lambda \Theta'$ and
$\Theta'_{i_0} = 1$, then along $u_t = u^1_t \Theta'$ and $u_x = u^1_x \Theta'$,
$u_t + A u_x = 0 \iff u^1_t + \lambda u^1_x = 0$. -/
theorem curve_solution_quasilinear_pde_of_eigenvector {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (Θ_prime u_t u_x : Fin N → ℝ) (u1_t u1_x lam : ℝ) (i₀ : Fin N)
    (hut : u_t = u1_t • Θ_prime) (hux : u_x = u1_x • Θ_prime)
    (h_eig : A *ᵥ Θ_prime = lam • Θ_prime) (hΘ0 : Θ_prime i₀ = 1) :
    u_t + A *ᵥ u_x = 0 ↔ u1_t + lam * u1_x = 0 := by
  rw [hut, hux, Matrix.mulVec_smul, h_eig, smul_smul, mul_comm u1_x lam, ← add_smul]
  constructor
  · intro h; simpa [hΘ0] using congrFun h i₀
  · intro h; rw [h, zero_smul]

/-- Whenever $u_t + A u_x = 0$, $\gamma^i_u \cdot u_t + f (\gamma^i_u \cdot u_x) =
(f \gamma^i_u - \gamma^i_u A) \cdot u_x$. -/
theorem control_pde_of_mpne_pde_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (γ_i_u u_t u_x : Fin N → ℝ) (f_val : ℝ) (hPDE : u_t + A *ᵥ u_x = 0) :
    γ_i_u ⬝ᵥ u_t + f_val * (γ_i_u ⬝ᵥ u_x) =
      (f_val • γ_i_u - Matrix.vecMul γ_i_u A) ⬝ᵥ u_x := by
  have hut : u_t = -(A *ᵥ u_x) := eq_neg_of_add_eq_zero_left hPDE
  rw [hut, dotProduct_neg, Matrix.dotProduct_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Left-Eigenvector Necessary and Sufficient Condition: every solution $(u_t, u_x)$ of
$u_t + A u_x = 0$ satisfies $\gamma^i_u \cdot u_t + f (\gamma^i_u \cdot u_x) = 0$ if and only if
$\gamma^i_u A = f \gamma^i_u$. -/
theorem left_eigenvector_iff_control_pde_on_solutions {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (γ_i_u : Fin N → ℝ) (f_val : ℝ) :
    (∀ u_t u_x : Fin N → ℝ,
      u_t + A *ᵥ u_x = 0 → γ_i_u ⬝ᵥ u_t + f_val * (γ_i_u ⬝ᵥ u_x) = 0) ↔
      Matrix.vecMul γ_i_u A = f_val • γ_i_u := by
  constructor
  · intro h; ext j; classical
    let e_j : Fin N → ℝ := Pi.single j 1
    have h_eval := h (-(A *ᵥ e_j)) e_j (neg_add_cancel (A *ᵥ e_j))
    rw [control_pde_of_mpne_pde_eq A γ_i_u (-(A *ᵥ e_j)) e_j f_val
      (neg_add_cancel (A *ᵥ e_j))] at h_eval
    simp only [e_j, dotProduct_single, mul_one, Pi.sub_apply] at h_eval
    exact (sub_eq_zero.mp h_eval).symm
  · intro h_left u_t u_x hPDE
    rw [control_pde_of_mpne_pde_eq A γ_i_u u_t u_x f_val hPDE, h_left, sub_self, zero_dotProduct]

/-- Compatibility of Left and Right Eigenvectors: if $A \Theta' = \lambda \Theta'$,
$\gamma^i_u A = f \gamma^i_u$, and $\gamma^i_u \cdot \Theta' \ne 0$, then $f = \lambda$. -/
theorem left_right_eigenvector_eigenvalue_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (γ_i_u Θ_prime : Fin N → ℝ) (f_val lam : ℝ)
    (h_right : A *ᵥ Θ_prime = lam • Θ_prime) (h_left : Matrix.vecMul γ_i_u A = f_val • γ_i_u)
    (h_dot : γ_i_u ⬝ᵥ Θ_prime ≠ 0) :
    f_val = lam := by
  have h1 : Matrix.vecMul γ_i_u A ⬝ᵥ Θ_prime = f_val * (γ_i_u ⬝ᵥ Θ_prime) := by
    rw [h_left, smul_dotProduct, smul_eq_mul]
  have h2 : Matrix.vecMul γ_i_u A ⬝ᵥ Θ_prime = lam * (γ_i_u ⬝ᵥ Θ_prime) := by
    rw [← Matrix.dotProduct_mulVec, h_right, dotProduct_smul, smul_eq_mul]
  exact mul_right_cancel₀ h_dot (h1.symm.trans h2)

end Papers.arxiv_2407_20810
