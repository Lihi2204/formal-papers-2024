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
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2407_20810.Applications
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Asymmetric Cobb-Douglas Duopoly and Monopolistic Rationalization

This module formalizes Appendix B (Asymmetric oligopoly) of Juan Pablo Rincón-Zapatero, *"What
does a dynamic oligopoly maximize? The continuous time Markov case"* (`arXiv:2407.20810v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_20810.asymmetricDuopolyUtility1`,
  `Papers.arxiv_2407_20810.asymmetricDuopolyUtility2`,
  `Papers.arxiv_2407_20810.asymmetricEpsilon`,
  `Papers.arxiv_2407_20810.asymmetricDuopolyMatrix`,
  `Papers.arxiv_2407_20810.asymmetricDuopolyRHS`,
  `Papers.arxiv_2407_20810.asymmetricDuopoly_mpne_pde_iff_assym`: asymmetric Cobb-Douglas
  duopoly preferences $L^1(u, v) = (1 - \alpha_1)^{-1} u^{1 - \alpha_1} v^{1 - \beta}$ and
  $L^2(u, v) = (1 - \alpha_2)^{-1} v^{1 - \alpha_2} u^{1 - \beta}$, inverse determinant parameter
  $\epsilon = (\alpha_1 \alpha_2 - (1 - \beta)^2)^{-1}$, and exact equivalence between the
  stationary 2-player MPNE PDE system and `\eqref{Assym}`.
* `Papers.arxiv_2407_20810.asymmetricThetaRatioNum`,
  `Papers.arxiv_2407_20810.asymmetricThetaRatioDen`,
  `Papers.arxiv_2407_20810.asymmetricDuopoly_theta_ratio_eq`,
  `Papers.arxiv_2407_20810.asymmetricMonopolyDriftCoeff`,
  `Papers.arxiv_2407_20810.asymmetricMonopolyDynamics`,
  `Papers.arxiv_2407_20810.asymmetricThetaRatio_linear_eq`,
  `Papers.arxiv_2407_20810.asymmetricDuopoly_first_row_linear_theta`: overdetermined ODE ratio
  for $v = \theta(u)$, linear ray specialization $\theta(u) = \delta u$, and fictitious monopoly
  dynamics $f(u) = \xi u$.
* `Papers.arxiv_2407_20810.asymmetricMonopolyCostate`,
  `Papers.arxiv_2407_20810.asymmetricMonopolyCostate_ode`,
  `Papers.arxiv_2407_20810.asymmetricMonopolyPayoff`,
  `Papers.arxiv_2407_20810.asymmetricMonopolyCostate_eq_neg_deriv_payoff_div_xi`,
  `Papers.arxiv_2407_20810.asymmetricMonopolyPayoff_increasing_concave`,
  `Papers.arxiv_2407_20810.asymmetricDuopoly_rationalization_witness`: repaired power costate
  $\gamma(u)$ and increasing strictly concave payoff $\ell(u)$ satisfying
  $-\ell'(u) / f'(u) = \gamma(u)$, together with a concrete asymmetric rationalization witness.

## Source correspondence

* Appendix B, `\label{Assym}` (lines 736–797): `asymmetricDuopolyUtility1`,
  `asymmetricDuopolyUtility2`, `asymmetricEpsilon`, `asymmetricDuopolyMatrix`,
  `asymmetricDuopolyRHS`, `partials_asymmetricDuopolyUtility1`,
  `partials_asymmetricDuopolyUtility2`, `asymmetricDuopoly_mpne_pde_iff_assym`,
  `asymmetricThetaRatioNum`, `asymmetricThetaRatioDen`, `asymmetricDuopoly_theta_ratio_eq`,
  `asymmetricMonopolyDriftCoeff`, `asymmetricMonopolyDynamics`, `asymmetricThetaRatio_linear_eq`,
  `asymmetricDuopoly_first_row_linear_theta`, `asymmetricMonopolyCostate`,
  `asymmetricMonopolyCostate_ode`, `asymmetricMonopolyPayoff`,
  `asymmetricMonopolyCostate_eq_neg_deriv_payoff_div_xi`,
  `asymmetricMonopolyPayoff_increasing_concave`, `asymmetricDuopoly_rationalization_witness`.

## Formalization Notes

* In Appendix B (lines 771 and 780 of `arXiv:2407.20810v1`), substituting $v = \delta u$ and
  $v_x = \delta u_x$ into the first row of `\eqref{Assym}` cancels $\delta$ in
  $\frac{u}{v} v_x = \frac{1}{\delta} \delta u_x = u_x$, giving
  $\xi = -(1+\delta) + \epsilon\frac{1-\beta}{1-\alpha_2}((1-\alpha_2)-(1-\beta)\delta) +
  \epsilon\frac{\alpha_2}{1-\alpha_1}((1-\alpha_1)\delta-(1-\beta))$; the printed formula retains a
  spurious factor $\delta$ in the third term (`asymmetricMonopolyDriftCoeff`,
  `asymmetric_xi_spurious_delta_counterexample`).
* In Appendix B (lines 792–794 of `arXiv:2407.20810v1`), the integrated costate
  $\gamma(u) = C u^{-\rho/(\alpha_2 r_1 + (1-\beta)r_2)}$ and payoff
  $\ell(u) = -\lambda C u^{1 - \rho/(\alpha_2 r_1 + (1-\beta)r_2)}$ omit the factor
  $\epsilon = (\alpha_1 \alpha_2 - (1 - \beta)^2)^{-1}$ in the denominator of the exponent required
  by the ODE $\rho\frac{\gamma(u)}{\gamma'(u)} = -\epsilon(\alpha_2 r_1 + (1-\beta)r_2)u$ on line
  784 (`asymmetricMonopolyCostate_ode`, `asymmetric_costate_omitted_epsilon_counterexample`).
-/
public section
namespace Papers.arxiv_2407_20810
open Finset Filter
open scoped Topology Matrix
private theorem rpow_one_sub_mul {Q : ℝ} (hQ : 0 < Q) (q : ℝ) : Q ^ (1 - q) = Q * Q ^ (-q) := by
  conv_lhs => rw [show (1 - q : ℝ) = 1 + (-q) by ring]
  rw [Real.rpow_add hQ, Real.rpow_one]
private theorem rpow_neg_sub_one_mul {Q : ℝ} (hQ : 0 < Q) (q : ℝ) : Q ^ (-q) =
    Q * Q ^ (-q - 1) := by
  conv_lhs => rw [show (-q : ℝ) = 1 + (-q - 1) by ring]
  rw [Real.rpow_add hQ, Real.rpow_one]
/-! ### Appendix B: Asymmetric Cobb-Douglas Duopoly -/
/-- Player 1's utility $L^1(u, v) = (1 - \alpha_1)^{-1} u^{1 - \alpha_1} v^{1 - \beta}$ in the
asymmetric Cobb-Douglas duopoly ($N = 2$, $u = u_0$, $v = u_1$). -/
noncomputable def asymmetricDuopolyUtility1 (α₁ β : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (1 - α₁)⁻¹ * (u 0) ^ (1 - α₁) * (u 1) ^ (1 - β)
theorem asymmetricDuopolyUtility1_def (α₁ β : ℝ) (u : Fin 2 → ℝ) :
    asymmetricDuopolyUtility1 α₁ β u = (1 - α₁)⁻¹ * (u 0) ^ (1 - α₁) * (u 1) ^ (1 - β) := by rfl
@[simp, grind =] theorem asymmetricDuopolyUtility1_apply (α₁ β : ℝ) (u : Fin 2 → ℝ) :
    asymmetricDuopolyUtility1 α₁ β u = (1 - α₁)⁻¹ * (u 0) ^ (1 - α₁) * (u 1) ^ (1 - β) := by rfl
/-- Player 2's utility $L^2(u, v) = (1 - \alpha_2)^{-1} v^{1 - \alpha_2} u^{1 - \beta}$ in the
asymmetric Cobb-Douglas duopoly ($N = 2$, $u = u_0$, $v = u_1$). -/
noncomputable def asymmetricDuopolyUtility2 (α₂ β : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (1 - α₂)⁻¹ * (u 1) ^ (1 - α₂) * (u 0) ^ (1 - β)
theorem asymmetricDuopolyUtility2_def (α₂ β : ℝ) (u : Fin 2 → ℝ) :
    asymmetricDuopolyUtility2 α₂ β u = (1 - α₂)⁻¹ * (u 1) ^ (1 - α₂) * (u 0) ^ (1 - β) := by rfl
@[simp, grind =] theorem asymmetricDuopolyUtility2_apply (α₂ β : ℝ) (u : Fin 2 → ℝ) :
    asymmetricDuopolyUtility2 α₂ β u = (1 - α₂)⁻¹ * (u 1) ^ (1 - α₂) * (u 0) ^ (1 - β) := by rfl
/-- `asymmetricDuopolyUtility1 α₁ β` is `cobbDouglasUtility α₁ β (0 : Fin 2)`. -/
theorem asymmetricDuopolyUtility1_eq_cobbDouglasUtility (α₁ β : ℝ) (u : Fin 2 → ℝ) :
    asymmetricDuopolyUtility1 α₁ β u = cobbDouglasUtility α₁ β (0 : Fin 2) u := by
  have herase : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [asymmetricDuopolyUtility1_apply, cobbDouglasUtility_apply, herase, one_div]
/-- `asymmetricDuopolyUtility2 α₂ β` is `cobbDouglasUtility α₂ β (1 : Fin 2)`. -/
theorem asymmetricDuopolyUtility2_eq_cobbDouglasUtility (α₂ β : ℝ) (u : Fin 2 → ℝ) :
    asymmetricDuopolyUtility2 α₂ β u = cobbDouglasUtility α₂ β (1 : Fin 2) u := by
  have herase : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [asymmetricDuopolyUtility2_apply, cobbDouglasUtility_apply, herase, one_div]
/-- Inverse determinant parameter $\epsilon = (\alpha_1 \alpha_2 - (1 - \beta)^2)^{-1}$. -/
noncomputable def asymmetricEpsilon (α₁ α₂ β : ℝ) : ℝ := (α₁ * α₂ - (1 - β) ^ 2)⁻¹
theorem asymmetricEpsilon_def (α₁ α₂ β : ℝ) :
    asymmetricEpsilon α₁ α₂ β = (α₁ * α₂ - (1 - β) ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem asymmetricEpsilon_apply (α₁ α₂ β : ℝ) :
    asymmetricEpsilon α₁ α₂ β = (α₁ * α₂ - (1 - β) ^ 2)⁻¹ := by rfl
/-- The $2 \times 2$ coefficient matrix $M_{\mathrm{asym}}(u, v)$ on the left-hand side of the
stationary asymmetric Cobb-Douglas duopoly MPNE system (`\eqref{Assym}`). -/
noncomputable def asymmetricDuopolyMatrix (α₁ α₂ β u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ε := asymmetricEpsilon α₁ α₂ β
  !![- u - v + ε * ((1 - β) / (1 - α₂)) * ((1 - α₂) * u - (1 - β) * v),
     ε * (α₂ / (1 - α₁)) * (u / v) * ((1 - α₁) * v - (1 - β) * u);
     ε * (α₁ / (1 - α₂)) * (v / u) * ((1 - α₂) * u - (1 - β) * v),
     - u - v + ε * ((1 - β) / (1 - α₁)) * ((1 - α₁) * v - (1 - β) * u)]
theorem asymmetricDuopolyMatrix_def (α₁ α₂ β u v : ℝ) : asymmetricDuopolyMatrix α₁ α₂ β u v =
      let ε := asymmetricEpsilon α₁ α₂ β
      !![- u - v + ε * ((1 - β) / (1 - α₂)) * ((1 - α₂) * u - (1 - β) * v),
         ε * (α₂ / (1 - α₁)) * (u / v) * ((1 - α₁) * v - (1 - β) * u);
         ε * (α₁ / (1 - α₂)) * (v / u) * ((1 - α₂) * u - (1 - β) * v),
         - u - v + ε * ((1 - β) / (1 - α₁)) * ((1 - α₁) * v - (1 - β) * u)] := by rfl
/-- Right-hand side vector $b_{\mathrm{asym}}(u, v) =
(-\epsilon(\alpha_2 r_1 + (1 - \beta)r_2) u, -\epsilon(\alpha_1 r_2 + (1 - \beta)r_1) v)^\top$ of
the stationary asymmetric Cobb-Douglas duopoly MPNE system. -/
noncomputable def asymmetricDuopolyRHS (α₁ α₂ β r₁ r₂ u v : ℝ) : Fin 2 → ℝ :=
  let ε := asymmetricEpsilon α₁ α₂ β
  ![- ε * (α₂ * r₁ + (1 - β) * r₂) * u, - ε * (α₁ * r₂ + (1 - β) * r₁) * v]
theorem asymmetricDuopolyRHS_def (α₁ α₂ β r₁ r₂ u v : ℝ) : asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ u v =
      let ε := asymmetricEpsilon α₁ α₂ β
      ![- ε * (α₂ * r₁ + (1 - β) * r₂) * u, - ε * (α₁ * r₂ + (1 - β) * r₁) * v] := by rfl
@[simp, grind =] theorem asymmetricDuopolyRHS_zero (α₁ α₂ β r₁ r₂ u v : ℝ) :
    asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ u v 0 =
      - asymmetricEpsilon α₁ α₂ β * (α₂ * r₁ + (1 - β) * r₂) * u := by rfl
@[simp, grind =] theorem asymmetricDuopolyRHS_one (α₁ α₂ β r₁ r₂ u v : ℝ) :
    asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ u v 1 =
      - asymmetricEpsilon α₁ α₂ β * (α₁ * r₂ + (1 - β) * r₁) * v := by rfl
/-- First and second partial derivatives of Player 1's asymmetric utility $L^1(u, v)$. -/
theorem partials_asymmetricDuopolyUtility1 {α₁ β u v : ℝ} (hα₁ : α₁ ≠ 1) (hu : 0 < u) (hv : 0 < v) :
    let L₁ := asymmetricDuopolyUtility1 α₁ β; let uv : Fin 2 → ℝ := ![u, v]
    partialU L₁ 0 uv = u ^ (- α₁) * v ^ (1 - β) ∧
      partialU L₁ 1 uv = ((1 - β) / (1 - α₁)) * u ^ (1 - α₁) * v ^ (- β) ∧
      partialUU L₁ 0 0 uv = - α₁ * u ^ (- α₁ - 1) * v ^ (1 - β) ∧
      partialUU L₁ 0 1 uv = (1 - β) * u ^ (- α₁) * v ^ (- β) := by
  dsimp only
  have hfun : asymmetricDuopolyUtility1 α₁ β =
      multiplicativeUtility (cobbDouglasOwn α₁) (cobbDouglasExt β) (0 : Fin 2) :=
    (funext (asymmetricDuopolyUtility1_eq_cobbDouglasUtility α₁ β)).trans
      (cobbDouglasUtility_def α₁ β 0)
  have herase0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase01 : ((univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  have hm : ∀ᶠ z in 𝓝 (![u, v] (0 : Fin 2)), HasDerivAt (cobbDouglasOwn α₁) (z ^ (- α₁)) z := by
    filter_upwards [lt_mem_nhds (by simpa using hu)] with z hz using
      hasDerivAt_cobbDouglasOwn hα₁ hz
  rw [hfun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialU_multiplicativeUtility_self (cobbDouglasExt β) 0 ![u, v] hm.self_of_nhds]
    simp [herase0, cobbDouglasExt_apply]
  · rw [partialU_multiplicativeUtility_ne (cobbDouglasOwn α₁) (by decide : (1 : Fin 2) ≠ 0) ![u, v]
      (hasDerivAt_cobbDouglasExt β hv)]
    simp [herase01, cobbDouglasOwn_apply]; ring
  · rw [partialUU_multiplicativeUtility_self (cobbDouglasExt β) 0 ![u, v] hm
      (hasDerivAt_cobbDouglasOwn_deriv α₁ hu)]
    simp [herase0, cobbDouglasExt_apply]
  · rw [partialUU_multiplicativeUtility_ne (by decide : (1 : Fin 2) ≠ 0) ![u, v] hm.self_of_nhds
      (hasDerivAt_cobbDouglasExt β hv)]
    simp [herase01]; ring
/-- First and second partial derivatives of Player 2's asymmetric utility $L^2(u, v)$. -/
theorem partials_asymmetricDuopolyUtility2 {α₂ β u v : ℝ} (hα₂ : α₂ ≠ 1) (hu : 0 < u) (hv : 0 < v) :
    let L₂ := asymmetricDuopolyUtility2 α₂ β; let uv : Fin 2 → ℝ := ![u, v]
    partialU L₂ 1 uv = v ^ (- α₂) * u ^ (1 - β) ∧
      partialU L₂ 0 uv = ((1 - β) / (1 - α₂)) * v ^ (1 - α₂) * u ^ (- β) ∧
      partialUU L₂ 1 1 uv = - α₂ * v ^ (- α₂ - 1) * u ^ (1 - β) ∧
      partialUU L₂ 1 0 uv = (1 - β) * v ^ (- α₂) * u ^ (- β) := by
  dsimp only
  have hfun : asymmetricDuopolyUtility2 α₂ β =
      multiplicativeUtility (cobbDouglasOwn α₂) (cobbDouglasExt β) (1 : Fin 2) :=
    (funext (asymmetricDuopolyUtility2_eq_cobbDouglasUtility α₂ β)).trans
      (cobbDouglasUtility_def α₂ β 1)
  have herase1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have herase10 : ((univ : Finset (Fin 2)).erase 1).erase 0 = ∅ := by decide
  have hm : ∀ᶠ z in 𝓝 (![u, v] (1 : Fin 2)), HasDerivAt (cobbDouglasOwn α₂) (z ^ (- α₂)) z := by
    filter_upwards [lt_mem_nhds (by simpa using hv)] with z hz using
      hasDerivAt_cobbDouglasOwn hα₂ hz
  rw [hfun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialU_multiplicativeUtility_self (cobbDouglasExt β) 1 ![u, v] hm.self_of_nhds]
    simp [herase1, cobbDouglasExt_apply]
  · rw [partialU_multiplicativeUtility_ne (cobbDouglasOwn α₂) (by decide : (0 : Fin 2) ≠ 1) ![u, v]
      (hasDerivAt_cobbDouglasExt β hu)]
    simp [herase10, cobbDouglasOwn_apply]; ring
  · rw [partialUU_multiplicativeUtility_self (cobbDouglasExt β) 1 ![u, v] hm
      (hasDerivAt_cobbDouglasOwn_deriv α₂ hv)]
    simp [herase1, cobbDouglasExt_apply]
  · rw [partialUU_multiplicativeUtility_ne (by decide : (0 : Fin 2) ≠ 1) ![u, v] hm.self_of_nhds
      (hasDerivAt_cobbDouglasExt β hu)]
    simp [herase10]; ring
/-- Equivalence between the stationary ($u_t = v_t = 0$) 2-player oligopoly MPNE PDE system for
the asymmetric Cobb-Douglas duopoly and the $2 \times 2$ matrix system
$M_{\mathrm{asym}}(u, v) (u_x, v_x)^\top = b_{\mathrm{asym}}(u, v)$ whenever $u > 0$, $v > 0$,
$\alpha_1 \ne 1$, $\alpha_2 \ne 1$, and $\alpha_1 \alpha_2 - (1 - \beta)^2 \ne 0$. -/
theorem asymmetricDuopoly_mpne_pde_iff_assym {α₁ α₂ β r₁ r₂ u v u_x v_x : ℝ}
    (hα₁ : α₁ ≠ 1) (hα₂ : α₂ ≠ 1) (hdet : α₁ * α₂ - (1 - β) ^ 2 ≠ 0) (hu : 0 < u) (hv : 0 < v) :
    let L₁ := asymmetricDuopolyUtility1 α₁ β
    let L₂ := asymmetricDuopolyUtility2 α₂ β
    let uv : Fin 2 → ℝ := ![u, v]
    (oligopolyMPNEPDELHS r₁ (partialU L₁ 0 uv) (fun j ↦ partialU L₁ j uv)
        (fun j ↦ partialUU L₁ 0 j uv) uv ![0, 0] ![u_x, v_x] 0 = 0 ∧
      oligopolyMPNEPDELHS r₂ (partialU L₂ 1 uv) (fun j ↦ partialU L₂ j uv)
        (fun j ↦ partialUU L₂ 1 j uv) uv ![0, 0] ![u_x, v_x] 1 = 0) ↔
      asymmetricDuopolyMatrix α₁ α₂ β u v *ᵥ ![u_x, v_x] =
        asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ u v := by
  dsimp only
  obtain ⟨hL1_0, hL1_1, hL1_00, hL1_01⟩ := partials_asymmetricDuopolyUtility1 (β := β) hα₁ hu hv
  obtain ⟨hL2_1, hL2_0, hL2_11, hL2_10⟩ := partials_asymmetricDuopolyUtility2 (β := β) hα₂ hu hv
  have herase0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [oligopolyMPNEPDELHS_apply, Fin.sum_univ_two, herase0, herase1, sum_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
    hL1_0, hL1_1, hL1_00, hL1_01, hL2_1, hL2_0, hL2_11, hL2_10]
  have hfac1_ne : u ^ (- α₁ - 1) * v ^ (- β) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hu _).ne' (Real.rpow_pos_of_pos hv _).ne'
  have hfac2_ne : v ^ (- α₂ - 1) * u ^ (- β) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hv _).ne' (Real.rpow_pos_of_pos hu _).ne'
  set E₁ := - r₁ * (u * v) + (u + v) * α₁ * v * u_x +
    (((1 - β) / (1 - α₁)) * u ^ 2 - u * v - (u + v) * (1 - β) * u) * v_x
  set E₂ := - r₂ * (u * v) + (u + v) * α₂ * u * v_x +
    (((1 - β) / (1 - α₂)) * v ^ 2 - u * v - (u + v) * (1 - β) * v) * u_x
  have hEq1 : - r₁ * (u ^ (- α₁) * v ^ (1 - β)) - (u + v) * (- α₁ * u ^ (- α₁ - 1) * v ^ (1 - β)) *
      u_x + ((1 - β) / (1 - α₁) * u ^ (1 - α₁) * v ^ (- β) - u ^ (- α₁) * v ^ (1 - β) -
        (u + v) * ((1 - β) * u ^ (- α₁) * v ^ (- β))) * v_x =
      (u ^ (- α₁ - 1) * v ^ (- β)) * E₁ := by
    dsimp [E₁]; rw [rpow_one_sub_mul hu α₁, rpow_neg_sub_one_mul hu α₁, rpow_one_sub_mul hv β]; ring
  have hEq2 : - r₂ * (v ^ (- α₂) * u ^ (1 - β)) - (u + v) * (- α₂ * v ^ (- α₂ - 1) * u ^ (1 - β)) *
      v_x + ((1 - β) / (1 - α₂) * v ^ (1 - α₂) * u ^ (- β) - v ^ (- α₂) * u ^ (1 - β) -
        (u + v) * ((1 - β) * v ^ (- α₂) * u ^ (- β))) * u_x =
      (v ^ (- α₂ - 1) * u ^ (- β)) * E₂ := by
    dsimp [E₂]; rw [rpow_one_sub_mul hv α₂, rpow_neg_sub_one_mul hv α₂, rpow_one_sub_mul hu β]; ring
  rw [hEq1, hEq2, mul_eq_zero_iff_left hfac1_ne, mul_eq_zero_iff_left hfac2_ne]
  have hmat_iff : asymmetricDuopolyMatrix α₁ α₂ β u v *ᵥ ![u_x, v_x] =
      asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ u v ↔
      (asymmetricDuopolyMatrix α₁ α₂ β u v *ᵥ ![u_x, v_x]) 0 -
        asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ u v 0 = 0 ∧
      (asymmetricDuopolyMatrix α₁ α₂ β u v *ᵥ ![u_x, v_x]) 1 -
        asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ u v 1 = 0 := by
    refine ⟨fun h ↦ by rw [h]; exact ⟨sub_self _, sub_self _⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
    ext i; fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  rw [hmat_iff]
  set R₁ := (asymmetricDuopolyMatrix α₁ α₂ β u v *ᵥ ![u_x, v_x]) 0 -
    asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ u v 0
  set R₂ := (asymmetricDuopolyMatrix α₁ α₂ β u v *ᵥ ![u_x, v_x]) 1 -
    asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ u v 1
  set ε := asymmetricEpsilon α₁ α₂ β
  have hε_mul : ε * (α₁ * α₂ - (1 - β) ^ 2) = 1 := inv_mul_cancel₀ hdet
  have h1α₁ : 1 - α₁ ≠ 0 := sub_ne_zero.mpr hα₁.symm
  have h1α₂ : 1 - α₂ ≠ 0 := sub_ne_zero.mpr hα₂.symm
  have hR1 : R₁ = - (ε / v) * (α₂ * E₁ + (1 - β) * E₂) := by
    calc R₁ = R₁ - (- u - v) * (1 - ε * (α₁ * α₂ - (1 - β) ^ 2)) * u_x := by
          rw [hε_mul, sub_self, mul_zero, zero_mul, sub_zero]
      _ = - (ε / v) * (α₂ * E₁ + (1 - β) * E₂) := by
          dsimp [R₁, E₁, E₂, ε, asymmetricDuopolyMatrix, asymmetricDuopolyRHS, Matrix.mulVec,
            dotProduct]
          rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hu.ne', hv.ne', h1α₁, h1α₂]; ring
  have hR2 : R₂ = - (ε / u) * ((1 - β) * E₁ + α₁ * E₂) := by
    calc R₂ = R₂ - (- u - v) * (1 - ε * (α₁ * α₂ - (1 - β) ^ 2)) * v_x := by
          rw [hε_mul, sub_self, mul_zero, zero_mul, sub_zero]
      _ = - (ε / u) * ((1 - β) * E₁ + α₁ * E₂) := by
          dsimp [R₁, R₂, E₁, E₂, ε, asymmetricDuopolyMatrix, asymmetricDuopolyRHS, Matrix.mulVec,
            dotProduct]
          rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hu.ne', hv.ne', h1α₁, h1α₂]; ring
  refine ⟨fun ⟨h1, h2⟩ ↦ by rw [hR1, hR2, h1, h2]; simp, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hE1 : E₁ = - (α₁ * v * R₁ - (1 - β) * u * R₂) := by
    rw [hR1, hR2]
    calc E₁ = (ε * (α₁ * α₂ - (1 - β) ^ 2)) * E₁ := by rw [hε_mul, one_mul]
      _ = - (α₁ * v * (- (ε / v) * (α₂ * E₁ + (1 - β) * E₂)) -
          (1 - β) * u * (- (ε / u) * ((1 - β) * E₁ + α₁ * E₂))) := by
        field_simp [hu.ne', hv.ne']; ring
  have hE2 : E₂ = - (- (1 - β) * v * R₁ + α₂ * u * R₂) := by
    rw [hR1, hR2]
    calc E₂ = (ε * (α₁ * α₂ - (1 - β) ^ 2)) * E₂ := by rw [hε_mul, one_mul]
      _ = - (- (1 - β) * v * (- (ε / v) * (α₂ * E₁ + (1 - β) * E₂)) +
          α₂ * u * (- (ε / u) * ((1 - β) * E₁ + α₁ * E₂))) := by
        field_simp [hu.ne', hv.ne']; ring
  rw [hE1, hE2, h1, h2]; simp
/-- Numerator of the overdetermined ODE ratio for $v = \theta(u)$ ($v_x = \theta' u_x$) in the
asymmetric Cobb-Douglas duopoly. -/
noncomputable def asymmetricThetaRatioNum (α₁ α₂ β u θ θ' : ℝ) : ℝ :=
  let ε := asymmetricEpsilon α₁ α₂ β;
  - (u + θ) + ε * ((1 - β) / (1 - α₂)) * ((1 - α₂) * u - (1 - β) * θ) +
    ε * θ' * (u / θ) * (α₂ / (1 - α₁)) * ((1 - α₁) * θ - (1 - β) * u)
theorem asymmetricThetaRatioNum_def (α₁ α₂ β u θ θ' : ℝ) : asymmetricThetaRatioNum α₁ α₂ β u θ θ' =
      (let ε := asymmetricEpsilon α₁ α₂ β;
       - (u + θ) + ε * ((1 - β) / (1 - α₂)) * ((1 - α₂) * u - (1 - β) * θ) +
         ε * θ' * (u / θ) * (α₂ / (1 - α₁)) * ((1 - α₁) * θ - (1 - β) * u)) := by rfl
/-- Denominator of the overdetermined ODE ratio for $v = \theta(u)$ ($v_x = \theta' u_x$) in the
asymmetric Cobb-Douglas duopoly. -/
noncomputable def asymmetricThetaRatioDen (α₁ α₂ β u θ θ' : ℝ) : ℝ :=
  let ε := asymmetricEpsilon α₁ α₂ β;
  ε * (θ / u) * (α₁ / (1 - α₂)) * ((1 - α₂) * u - (1 - β) * θ) +
    θ' * (- (u + θ) + ε * ((1 - β) / (1 - α₁)) * ((1 - α₁) * θ - (1 - β) * u))
theorem asymmetricThetaRatioDen_def (α₁ α₂ β u θ θ' : ℝ) : asymmetricThetaRatioDen α₁ α₂ β u θ θ' =
      (let ε := asymmetricEpsilon α₁ α₂ β;
       ε * (θ / u) * (α₁ / (1 - α₂)) * ((1 - α₂) * u - (1 - β) * θ) +
         θ' * (- (u + θ) + ε * ((1 - β) / (1 - α₁)) * ((1 - α₁) * θ - (1 - β) * u))) := by rfl
/-- Along a curve $v = \theta(u)$ with $v_x = \theta'(u) u_x$ ($u_x \ne 0$), taking the ratio of the
two rows of the asymmetric duopoly system eliminates $u_x$. -/
theorem asymmetricDuopoly_theta_ratio_eq {α₁ α₂ β r₁ r₂ u θ θ' u_x : ℝ}
    (hsys : asymmetricDuopolyMatrix α₁ α₂ β u θ *ᵥ ![u_x, θ' * u_x] =
      asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ u θ)
    (hux : u_x ≠ 0) (hε : asymmetricEpsilon α₁ α₂ β ≠ 0) (hθ : θ ≠ 0) :
    asymmetricThetaRatioNum α₁ α₂ β u θ θ' / asymmetricThetaRatioDen α₁ α₂ β u θ θ' =
      (u / θ) * ((α₂ * r₁ + (1 - β) * r₂) / (α₁ * r₂ + (1 - β) * r₁)) := by
  have hrow0 := congrFun hsys 0
  have hrow1 := congrFun hsys 1
  simp only [asymmetricDuopolyMatrix, asymmetricDuopolyRHS, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply] at hrow0 hrow1
  have hnum : asymmetricThetaRatioNum α₁ α₂ β u θ θ' * u_x =
      - asymmetricEpsilon α₁ α₂ β * (α₂ * r₁ + (1 - β) * r₂) * u := by
    rw [asymmetricThetaRatioNum_def]; dsimp only; linarith
  have hden : asymmetricThetaRatioDen α₁ α₂ β u θ θ' * u_x =
      - asymmetricEpsilon α₁ α₂ β * (α₁ * r₂ + (1 - β) * r₁) * θ := by
    rw [asymmetricThetaRatioDen_def]; dsimp only; linarith
  rw [← mul_div_mul_right (asymmetricThetaRatioNum α₁ α₂ β u θ θ')
    (asymmetricThetaRatioDen α₁ α₂ β u θ θ') hux, hnum, hden]
  field_simp [hε, hθ]
/-- Fictitious monopoly drift coefficient $\xi$ for the linear curve candidate
$\theta(u) = \delta u$. -/
noncomputable def asymmetricMonopolyDriftCoeff (α₁ α₂ β δ : ℝ) : ℝ :=
  let ε := asymmetricEpsilon α₁ α₂ β;
  - (1 + δ) + ε * ((1 - β) / (1 - α₂)) * ((1 - α₂) - (1 - β) * δ) +
    ε * (α₂ / (1 - α₁)) * ((1 - α₁) * δ - (1 - β))
theorem asymmetricMonopolyDriftCoeff_def (α₁ α₂ β δ : ℝ) : asymmetricMonopolyDriftCoeff α₁ α₂ β δ =
      (let ε := asymmetricEpsilon α₁ α₂ β;
       - (1 + δ) + ε * ((1 - β) / (1 - α₂)) * ((1 - α₂) - (1 - β) * δ) +
         ε * (α₂ / (1 - α₁)) * ((1 - α₁) * δ - (1 - β))) := by rfl
@[simp, grind =] theorem asymmetricMonopolyDriftCoeff_apply (α₁ α₂ β δ : ℝ) :
    asymmetricMonopolyDriftCoeff α₁ α₂ β δ = (let ε := asymmetricEpsilon α₁ α₂ β;
       - (1 + δ) + ε * ((1 - β) / (1 - α₂)) * ((1 - α₂) - (1 - β) * δ) +
         ε * (α₂ / (1 - α₁)) * ((1 - α₁) * δ - (1 - β))) := by rfl
/-- Printed drift coefficient $\xi_{\mathrm{printed}}$ (lines 771 and 780 of `main.tex`), which
retains a spurious factor of $\delta$ in the third term. -/
noncomputable def asymmetricMonopolyDriftCoeffPrinted (α₁ α₂ β δ : ℝ) : ℝ :=
  let ε := asymmetricEpsilon α₁ α₂ β;
  - (1 + δ) + ε * ((1 - β) / (1 - α₂)) * ((1 - α₂) - (1 - β) * δ) +
    ε * δ * (α₂ / (1 - α₁)) * ((1 - α₁) * δ - (1 - β))
theorem asymmetricMonopolyDriftCoeffPrinted_def (α₁ α₂ β δ : ℝ) :
    asymmetricMonopolyDriftCoeffPrinted α₁ α₂ β δ =
      (let ε := asymmetricEpsilon α₁ α₂ β;
       - (1 + δ) + ε * ((1 - β) / (1 - α₂)) * ((1 - α₂) - (1 - β) * δ) +
         ε * δ * (α₂ / (1 - α₁)) * ((1 - α₁) * δ - (1 - β))) := by rfl
/-- Fictitious monopoly dynamics $f(u) = \xi u$ for the asymmetric Cobb-Douglas duopoly under
$v = \delta u$. -/
noncomputable def asymmetricMonopolyDynamics (α₁ α₂ β δ u : ℝ) : ℝ :=
  asymmetricMonopolyDriftCoeff α₁ α₂ β δ * u
theorem asymmetricMonopolyDynamics_def (α₁ α₂ β δ u : ℝ) :
    asymmetricMonopolyDynamics α₁ α₂ β δ u = asymmetricMonopolyDriftCoeff α₁ α₂ β δ * u := by rfl
@[simp, grind =] theorem asymmetricMonopolyDynamics_apply (α₁ α₂ β δ u : ℝ) :
    asymmetricMonopolyDynamics α₁ α₂ β δ u = asymmetricMonopolyDriftCoeff α₁ α₂ β δ * u := by rfl
/-- Under $\theta(u) = \delta u$ ($\theta'(u) = \delta$, $u \ne 0$, $\delta \ne 0$), the homogeneous
ODE ratio numerator and denominator factor out $u$ and $\delta u$. -/
theorem asymmetricThetaRatio_linear_eq {α₁ α₂ β δ u : ℝ} (hu : u ≠ 0) (hδ : δ ≠ 0) :
    asymmetricThetaRatioNum α₁ α₂ β u (δ * u) δ = asymmetricMonopolyDriftCoeff α₁ α₂ β δ * u ∧
    asymmetricThetaRatioDen α₁ α₂ β u (δ * u) δ = (let ε := asymmetricEpsilon α₁ α₂ β;
       ε * (α₁ / (1 - α₂)) * ((1 - α₂) - (1 - β) * δ) - (1 + δ) +
         ε * ((1 - β) / (1 - α₁)) * ((1 - α₁) * δ - (1 - β))) * (δ * u) := by
  have hdiv1 : u / (δ * u) = 1 / δ := by field_simp [hu]
  have hdiv2 : (δ * u) / u = δ := by field_simp [hu]
  refine ⟨?_, ?_⟩
  · rw [asymmetricThetaRatioNum_def, asymmetricMonopolyDriftCoeff_apply, hdiv1]
    dsimp only; field_simp [hδ]
  · rw [asymmetricThetaRatioDen_def, hdiv2]; dsimp only; ring
/-- Substituting $v = \delta u$ ($v_x = \delta u_x$) into the first row of the asymmetric duopoly
matrix system reduces the left-hand side to $f(u) u_x = \xi u u_x$. -/
theorem asymmetricDuopoly_first_row_linear_theta {α₁ α₂ β δ u u_x : ℝ} (hu : u ≠ 0) (hδ : δ ≠ 0) :
    (asymmetricDuopolyMatrix α₁ α₂ β u (δ * u) *ᵥ ![u_x, δ * u_x]) 0 =
      asymmetricMonopolyDynamics α₁ α₂ β δ u * u_x := by
  simp only [asymmetricDuopolyMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    asymmetricMonopolyDynamics_apply, asymmetricMonopolyDriftCoeff_apply]
  have hdiv : u / (δ * u) = 1 / δ := by field_simp [hu]
  rw [hdiv]; field_simp [hδ]; ring
/-- Counterexample showing at $\alpha_1 = 1/2$, $\alpha_2 = 1/2$, $\beta = 1$, $\delta = 2$,
$u = 1$, $u_x = 1$ that the printed $\xi$ violates the first row of `\eqref{Assym}` while
`asymmetricMonopolyDriftCoeff` satisfies it. -/
theorem asymmetric_xi_spurious_delta_counterexample :
    let α₁ : ℝ := 1 / 2; let α₂ : ℝ := 1 / 2; let β : ℝ := 1
    let δ : ℝ := 2; let u : ℝ := 1; let u_x : ℝ := 1
    (asymmetricDuopolyMatrix α₁ α₂ β u (δ * u) *ᵥ ![u_x, δ * u_x]) 0 =
      asymmetricMonopolyDriftCoeff α₁ α₂ β δ * u * u_x ∧
    asymmetricMonopolyDriftCoeff α₁ α₂ β δ = 1 ∧
    asymmetricMonopolyDriftCoeffPrinted α₁ α₂ β δ = 5 ∧
    (asymmetricDuopolyMatrix α₁ α₂ β u (δ * u) *ᵥ ![u_x, δ * u_x]) 0 ≠
      asymmetricMonopolyDriftCoeffPrinted α₁ α₂ β δ * u * u_x := by
  dsimp only
  have hrow : (asymmetricDuopolyMatrix (1 / 2) (1 / 2) 1 1 (2 * 1) *ᵥ ![1, 2 * 1]) 0 =
      asymmetricMonopolyDriftCoeff (1 / 2) (1 / 2) 1 2 * 1 * 1 := by
    rw [asymmetricDuopoly_first_row_linear_theta one_ne_zero (by norm_num),
      asymmetricMonopolyDynamics_apply]
  have htrue : asymmetricMonopolyDriftCoeff (1 / 2) (1 / 2) 1 2 = 1 := by
    rw [asymmetricMonopolyDriftCoeff_apply, asymmetricEpsilon_apply]; norm_num
  have hprint : asymmetricMonopolyDriftCoeffPrinted (1 / 2) (1 / 2) 1 2 = 5 := by
    rw [asymmetricMonopolyDriftCoeffPrinted_def, asymmetricEpsilon_apply]; norm_num
  refine ⟨hrow, htrue, hprint, ?_⟩
  rw [hrow, htrue, hprint]; norm_num
/-- Repaired fictitious monopoly costate
$\gamma(u) = C u^{-\rho / (\epsilon(\alpha_2 r_1 + (1 - \beta)r_2))}$ for the asymmetric
Cobb-Douglas duopoly. -/
noncomputable def asymmetricMonopolyCostate (C ρ ε α₂ β r₁ r₂ u : ℝ) : ℝ :=
  C * u ^ (- ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)))
theorem asymmetricMonopolyCostate_def (C ρ ε α₂ β r₁ r₂ u : ℝ) :
    asymmetricMonopolyCostate C ρ ε α₂ β r₁ r₂ u =
      C * u ^ (- ρ / (ε * (α₂ * r₁ + (1 - β) * r₂))) := by rfl
@[simp, grind =] theorem asymmetricMonopolyCostate_apply (C ρ ε α₂ β r₁ r₂ u : ℝ) :
    asymmetricMonopolyCostate C ρ ε α₂ β r₁ r₂ u =
      C * u ^ (- ρ / (ε * (α₂ * r₁ + (1 - β) * r₂))) := by rfl
/-- Derivative of `asymmetricMonopolyCostate` for $u > 0$. -/
theorem hasDerivAt_asymmetricMonopolyCostate (C ρ ε α₂ β r₁ r₂ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (asymmetricMonopolyCostate C ρ ε α₂ β r₁ r₂)
      (C * (- ρ / (ε * (α₂ * r₁ + (1 - β) * r₂))) *
        u ^ (- ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)) - 1)) u := ((Real.hasDerivAt_rpow_const
    (p := - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂))) (Or.inl hu.ne')).const_mul C).congr_deriv (by ring)
/-- The repaired costate satisfies $\rho \frac{\gamma(u)}{\gamma'(u)} =
-\epsilon(\alpha_2 r_1 + (1 - \beta)r_2) u$. -/
theorem asymmetricMonopolyCostate_ode {C ρ ε α₂ β r₁ r₂ u : ℝ} (hu : 0 < u) (hC : C ≠ 0)
    (hρ : ρ ≠ 0) (hε : ε ≠ 0) (hr : α₂ * r₁ + (1 - β) * r₂ ≠ 0) :
    ρ * (asymmetricMonopolyCostate C ρ ε α₂ β r₁ r₂ u /
      deriv (asymmetricMonopolyCostate C ρ ε α₂ β r₁ r₂) u) =
      - ε * (α₂ * r₁ + (1 - β) * r₂) * u := by
  rw [(hasDerivAt_asymmetricMonopolyCostate C ρ ε α₂ β r₁ r₂ hu).deriv,
    asymmetricMonopolyCostate_apply]
  set p := ρ / (ε * (α₂ * r₁ + (1 - β) * r₂))
  have hrpow : u ^ (- ρ / (ε * (α₂ * r₁ + (1 - β) * r₂))) =
      u * u ^ (- ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)) - 1) := by
    simpa [neg_div] using rpow_neg_sub_one_mul hu p
  have hpow_ne : u ^ (- ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)) - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos hu _).ne'
  rw [hrpow]; field_simp [hC, hρ, hε, hr, hpow_ne]
/-- Repaired fictitious monopoly payoff
$\ell(u) = -\frac{\xi C}{1 - \rho / (\epsilon(\alpha_2 r_1 + (1 - \beta)r_2))}
u^{1 - \rho / (\epsilon(\alpha_2 r_1 + (1 - \beta)r_2))}$. -/
noncomputable def asymmetricMonopolyPayoff (C ξ ρ ε α₂ β r₁ r₂ u : ℝ) : ℝ :=
  - (ξ * C / (1 - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)))) *
    u ^ (1 - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)))
theorem asymmetricMonopolyPayoff_def (C ξ ρ ε α₂ β r₁ r₂ u : ℝ) :
    asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂ u =
      - (ξ * C / (1 - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)))) *
        u ^ (1 - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂))) := by rfl
@[simp, grind =] theorem asymmetricMonopolyPayoff_apply (C ξ ρ ε α₂ β r₁ r₂ u : ℝ) :
    asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂ u =
      - (ξ * C / (1 - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)))) *
        u ^ (1 - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂))) := by rfl
/-- Derivative of `asymmetricMonopolyPayoff` for $u > 0$: $\ell'(u) = -\xi \gamma(u)$. -/
theorem hasDerivAt_asymmetricMonopolyPayoff (C ξ ρ ε α₂ β r₁ r₂ : ℝ) {u : ℝ} (hu : 0 < u)
    (hm : 1 - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)) ≠ 0) :
    HasDerivAt (asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂)
      (- ξ * asymmetricMonopolyCostate C ρ ε α₂ β r₁ r₂ u) u := by
  unfold asymmetricMonopolyPayoff asymmetricMonopolyCostate
  set m := ρ / (ε * (α₂ * r₁ + (1 - β) * r₂))
  refine ((Real.hasDerivAt_rpow_const (p := 1 - m) (Or.inl hu.ne')).const_mul
    (- (ξ * C / (1 - m)))).congr_deriv ?_
  rw [show 1 - m - 1 = - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)) by dsimp [m]; ring]; field_simp [hm]
/-- The repaired asymmetric monopoly payoff satisfies $-\ell'(u) / \xi = \gamma(u)$ when
$\xi \ne 0$. -/
theorem asymmetricMonopolyCostate_eq_neg_deriv_payoff_div_xi (C : ℝ) {ξ ρ ε α₂ β r₁ r₂ u : ℝ}
    (hu : 0 < u) (hξ : ξ ≠ 0) (hm : 1 - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)) ≠ 0) :
    - deriv (asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂) u / ξ =
      asymmetricMonopolyCostate C ρ ε α₂ β r₁ r₂ u := by
  rw [(hasDerivAt_asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂ hu hm).deriv]; field_simp [hξ]
/-- Parameter criterion for `asymmetricMonopolyPayoff` to be strictly increasing and strictly
concave on $u > 0$: when $\rho > 0$, $\epsilon(\alpha_2 r_1 + (1 - \beta) r_2) > 0$,
$1 - \rho / (\epsilon(\alpha_2 r_1 + (1 - \beta) r_2)) \ne 0$, and $\xi C < 0$, we have
$\ell'(u) > 0$ and $\ell''(u) < 0$ for all $u > 0$. -/
theorem asymmetricMonopolyPayoff_increasing_concave_of_params {C ξ ρ ε α₂ β r₁ r₂ u : ℝ}
    (hu : 0 < u) (hρ : 0 < ρ) (hden : 0 < ε * (α₂ * r₁ + (1 - β) * r₂))
    (hm : 1 - ρ / (ε * (α₂ * r₁ + (1 - β) * r₂)) ≠ 0) (hξC : ξ * C < 0) :
    0 < deriv (asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂) u ∧
      deriv (deriv (asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂)) u < 0 := by
  set m := ρ / (ε * (α₂ * r₁ + (1 - β) * r₂))
  have hm_pos : 0 < m := div_pos hρ hden
  have h1 : deriv (asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂) u = (- ξ * C) * u ^ (- m) := by
    rw [(hasDerivAt_asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂ hu hm).deriv,
      asymmetricMonopolyCostate_apply]
    simp only [neg_div, m]; ring
  have hev1 : ∀ᶠ z in 𝓝 u,
      deriv (asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂) z = (- ξ * C) * z ^ (- m) := by
    filter_upwards [lt_mem_nhds hu] with z hz
    rw [(hasDerivAt_asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂ hz hm).deriv,
      asymmetricMonopolyCostate_apply]
    simp only [neg_div, m]; ring
  have h2 : deriv (deriv (asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂)) u =
      (- ξ * C) * (- m * u ^ (- m - 1)) :=
    (((hasDerivAt_cobbDouglasOwn_deriv m hu).const_mul (- ξ * C)).congr_of_eventuallyEq hev1).deriv
  refine ⟨?_, ?_⟩
  · rw [h1]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos hu _)
  · rw [h2, show (- ξ * C) * (- m * u ^ (- m - 1)) = (ξ * C) * m * u ^ (- m - 1) by ring]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hξC hm_pos) (Real.rpow_pos_of_pos hu _)
/-- Existence of constants $C$ and $\rho > 0$ (line 796 of `main.tex`) making
`asymmetricMonopolyPayoff` strictly increasing and strictly concave on $u > 0$ whenever $\xi \ne 0$
and $\epsilon(\alpha_2 r_1 + (1 - \beta) r_2) > 0$. -/
theorem asymmetricMonopolyPayoff_increasing_concave {ξ ε α₂ β r₁ r₂ : ℝ} (hξ : ξ ≠ 0)
    (hden : 0 < ε * (α₂ * r₁ + (1 - β) * r₂)) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ∀ {u : ℝ}, 0 < u →
      0 < deriv (asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂) u ∧
        deriv (deriv (asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂)) u < 0 := by
  refine ⟨- ξ, (ε * (α₂ * r₁ + (1 - β) * r₂)) / 2, half_pos hden, fun {u} hu ↦ ?_⟩
  have hm : 1 - ((ε * (α₂ * r₁ + (1 - β) * r₂)) / 2) / (ε * (α₂ * r₁ + (1 - β) * r₂)) ≠ 0 := by
    rw [div_div, mul_comm 2, ← div_div, div_self hden.ne']; norm_num
  have hξC : ξ * (- ξ) < 0 := by nlinarith [sq_pos_of_ne_zero hξ]
  exact asymmetricMonopolyPayoff_increasing_concave_of_params hu (half_pos hden) hden hm hξC
/-- Concrete asymmetric duopoly rationalization witness ($\alpha_1 = 2 \ne \alpha_2 = 1/2$,
$\beta = 1/2$, $r_1 = 2 > 0$, $r_2 = 1 > 0$, $\delta = 2 > 0$, $\rho = 1 > 0$, $C = 1$), verifying
both rows of `\eqref{Assym}` along $u(x) = x$, $v(x) = \delta x$ ($x > 0$), nonvanishing drift
$\xi = -2 \ne 0$, increasing strictly concave payoff $\ell'(u) > 0, \ell''(u) < 0$, and costate
identity $-\ell'(u)/f'(u) = \gamma(u)$. -/
theorem asymmetricDuopoly_rationalization_witness :
    let α₁ : ℝ := 2; let α₂ : ℝ := 1 / 2; let β : ℝ := 1 / 2
    let r₁ : ℝ := 2; let r₂ : ℝ := 1; let δ : ℝ := 2; let ρ : ℝ := 1; let C : ℝ := 1
    let ε := asymmetricEpsilon α₁ α₂ β
    let ξ := asymmetricMonopolyDriftCoeff α₁ α₂ β δ
    let u : ℝ → ℝ := fun x ↦ x
    let v : ℝ → ℝ := fun x ↦ δ * x
    let f := asymmetricMonopolyDynamics α₁ α₂ β δ
    let γ := asymmetricMonopolyCostate C ρ ε α₂ β r₁ r₂
    let ℓ := asymmetricMonopolyPayoff C ξ ρ ε α₂ β r₁ r₂
    α₁ ≠ α₂ ∧ 0 < r₁ ∧ 0 < r₂ ∧ 0 < δ ∧ 0 < ρ ∧ ξ ≠ 0 ∧
      ∀ {x : ℝ}, 0 < x →
        0 < u x ∧ 0 < v x ∧
        asymmetricDuopolyMatrix α₁ α₂ β (u x) (v x) *ᵥ ![deriv u x, deriv v x] =
          asymmetricDuopolyRHS α₁ α₂ β r₁ r₂ (u x) (v x) ∧
        0 < deriv ℓ (u x) ∧
        deriv (deriv ℓ) (u x) < 0 ∧
        - deriv ℓ (u x) / deriv f (u x) = γ (u x) := by
  dsimp only
  have hε : asymmetricEpsilon 2 (1 / 2) (1 / 2) = 4 / 3 := by
    rw [asymmetricEpsilon_apply]; norm_num
  have hξ : asymmetricMonopolyDriftCoeff 2 (1 / 2) (1 / 2) 2 = - 2 := by
    rw [asymmetricMonopolyDriftCoeff_apply, hε]; norm_num
  have hden : 0 < asymmetricEpsilon 2 (1 / 2) (1 / 2) * ((1 / 2 : ℝ) * 2 + (1 - 1 / 2) * 1) := by
    rw [hε]; norm_num
  have hm : 1 - (1 : ℝ) /
      (asymmetricEpsilon 2 (1 / 2) (1 / 2) * ((1 / 2 : ℝ) * 2 + (1 - 1 / 2) * 1)) ≠ 0 := by
    rw [hε]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hξ]; norm_num, fun {x} hx ↦ ?_⟩
  have hdu : deriv (fun z : ℝ ↦ z) x = 1 := (hasDerivAt_id x).deriv
  have hdv : deriv (fun z : ℝ ↦ (2 : ℝ) * z) x = 2 := by simp
  have hsys : asymmetricDuopolyMatrix 2 (1 / 2) (1 / 2) x (2 * x) *ᵥ
      ![deriv (fun z : ℝ ↦ z) x, deriv (fun z : ℝ ↦ (2 : ℝ) * z) x] =
      asymmetricDuopolyRHS 2 (1 / 2) (1 / 2) 2 1 x (2 * x) := by
    rw [hdu, hdv]
    ext i; fin_cases i
    · change (asymmetricDuopolyMatrix 2 (1 / 2) (1 / 2) x (2 * x) *ᵥ ![1, 2]) 0 =
        asymmetricDuopolyRHS 2 (1 / 2) (1 / 2) 2 1 x (2 * x) 0
      simp only [asymmetricDuopolyMatrix, asymmetricDuopolyRHS, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, hε]
      have hdiv : x / (2 * x) = 1 / 2 := by field_simp [hx.ne']
      rw [hdiv]; ring
    · change (asymmetricDuopolyMatrix 2 (1 / 2) (1 / 2) x (2 * x) *ᵥ ![1, 2]) 1 =
        asymmetricDuopolyRHS 2 (1 / 2) (1 / 2) 2 1 x (2 * x) 1
      simp only [asymmetricDuopolyMatrix, asymmetricDuopolyRHS, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, hε]
      have hdiv : 2 * x / x = 2 := by field_simp [hx.ne']
      rw [hdiv]; ring
  have hmono := asymmetricMonopolyPayoff_increasing_concave_of_params
    (C := 1) (ξ := asymmetricMonopolyDriftCoeff 2 (1 / 2) (1 / 2) 2) (ρ := 1)
    (ε := asymmetricEpsilon 2 (1 / 2) (1 / 2)) (α₂ := 1 / 2) (β := 1 / 2) (r₁ := 2) (r₂ := 1)
    hx zero_lt_one hden hm (by rw [hξ]; norm_num)
  have hdf : deriv (asymmetricMonopolyDynamics 2 (1 / 2) (1 / 2) 2) x =
      asymmetricMonopolyDriftCoeff 2 (1 / 2) (1 / 2) 2 := by
    have hfun : asymmetricMonopolyDynamics 2 (1 / 2) (1 / 2) 2 =
        fun z ↦ asymmetricMonopolyDriftCoeff 2 (1 / 2) (1 / 2) 2 * z :=
      funext (asymmetricMonopolyDynamics_apply 2 (1 / 2) (1 / 2) 2)
    rw [hfun]
    simpa only [mul_one] using
      ((hasDerivAt_id' x).const_mul (asymmetricMonopolyDriftCoeff 2 (1 / 2) (1 / 2) 2)).deriv
  have hcost : -
    deriv (asymmetricMonopolyPayoff 1 (asymmetricMonopolyDriftCoeff 2 (1 / 2) (1 / 2) 2)
      1 (asymmetricEpsilon 2 (1 / 2) (1 / 2)) (1 / 2) (1 / 2) 2 1) x /
      deriv (asymmetricMonopolyDynamics 2 (1 / 2) (1 / 2) 2) x =
      asymmetricMonopolyCostate 1 1 (asymmetricEpsilon 2 (1 / 2) (1 / 2)) (1 / 2)
        (1 / 2) 2 1 x := by
    rw [hdf]
    exact asymmetricMonopolyCostate_eq_neg_deriv_payoff_div_xi 1 hx (by rw [hξ]; norm_num) hm
  exact ⟨hx, by linarith, hsys, hmono.1, hmono.2, hcost⟩
/-- Printed costate $\gamma_{\mathrm{printed}}(u) = C u^{-\rho / (\alpha_2 r_1 + (1 - \beta)r_2)}$,
which omits $\epsilon$ in the denominator of the exponent. -/
noncomputable def asymmetricMonopolyCostatePrinted (C ρ α₂ β r₁ r₂ u : ℝ) : ℝ :=
  C * u ^ (- ρ / (α₂ * r₁ + (1 - β) * r₂))
theorem asymmetricMonopolyCostatePrinted_def (C ρ α₂ β r₁ r₂ u : ℝ) :
    asymmetricMonopolyCostatePrinted C ρ α₂ β r₁ r₂ u =
      C * u ^ (- ρ / (α₂ * r₁ + (1 - β) * r₂)) := by rfl
/-- Counterexample demonstrating the costate exponent discrepancy at $\alpha_1 = 1/2$,
$\alpha_2 = 1/2$, $\beta = 1$, $r_1 = r_2 = \rho = C = u = 1$ ($\epsilon = 4$). -/
theorem asymmetric_costate_omitted_epsilon_counterexample :
    let ε := asymmetricEpsilon (1 / 2) (1 / 2) 1; ε = 4 ∧
      1 * (asymmetricMonopolyCostate 1 1 ε (1 / 2) 1 1 1 1 /
        deriv (asymmetricMonopolyCostate 1 1 ε (1 / 2) 1 1 1) 1) = - 2 ∧
      1 * (asymmetricMonopolyCostatePrinted 1 1 (1 / 2) 1 1 1 1 /
        deriv (asymmetricMonopolyCostatePrinted 1 1 (1 / 2) 1 1 1) 1) = - 1 / 2 ∧
      1 * (asymmetricMonopolyCostatePrinted 1 1 (1 / 2) 1 1 1 1 /
        deriv (asymmetricMonopolyCostatePrinted 1 1 (1 / 2) 1 1 1) 1) ≠
        - ε * ((1 / 2 : ℝ) * 1 + (1 - 1) * 1) * 1 := by
  dsimp only
  have hε : asymmetricEpsilon (1 / 2) (1 / 2) 1 = 4 := by rw [asymmetricEpsilon_apply]; norm_num
  have hrep : 1 * (asymmetricMonopolyCostate 1 1 (asymmetricEpsilon (1 / 2) (1 / 2) 1)
      (1 / 2) 1 1 1 1 / deriv (asymmetricMonopolyCostate 1 1 (asymmetricEpsilon (1 / 2) (1 / 2) 1)
        (1 / 2) 1 1 1) 1) = - 2 := by
    rw [asymmetricMonopolyCostate_ode zero_lt_one one_ne_zero one_ne_zero (by rw [hε]; norm_num)
      (by norm_num), hε]; norm_num
  have hprint_eq : asymmetricMonopolyCostatePrinted 1 1 (1 / 2) 1 1 1 =
      asymmetricMonopolyCostate 1 1 1 (1 / 2) 1 1 1 := by
    ext z; simp [asymmetricMonopolyCostatePrinted, asymmetricMonopolyCostate]
  have hprint : 1 * (asymmetricMonopolyCostatePrinted 1 1 (1 / 2) 1 1 1 1 /
      deriv (asymmetricMonopolyCostatePrinted 1 1 (1 / 2) 1 1 1) 1) = - 1 / 2 := by
    rw [hprint_eq,
      asymmetricMonopolyCostate_ode zero_lt_one one_ne_zero one_ne_zero one_ne_zero (by norm_num)]
    norm_num
  refine ⟨hε, hrep, hprint, ?_⟩
  rw [hprint, hε]; norm_num
end Papers.arxiv_2407_20810
