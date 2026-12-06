/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliya Alsaleh, David J. Smith, Sara
   Jabbari, "Mathematical modelling of the vitamin C clock reaction: a study of two kinetic
   regimes", arXiv:2408.04108, https://arxiv.org/abs/2408.04108. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2408_04108.ModelFormulation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Vitamin C Clock Reaction: High Hydrogen Peroxide Regime (Regions I and II)

Formalizes Sections 4.1 and 4.2 (`Model H-HP: high hydrogen peroxide`) of Alsaleh, Smith, and
Jabbari, *"Mathematical modelling of the vitamin C clock reaction: a study of two kinetic
regimes"* (`arXiv:2408.04108`, `Author_tex.tex`), covering:
- The high hydrogen peroxide scaling $\rho = \epsilon^{-1}\hat{\rho}$ (`sec:H-HP`, `eq:H-HP`) and
  exact equivalence with the dimensionless ODE system (`dimensionless_iff_hhpRescaled`).
- Region I initial adjustment under $Q = \epsilon\tilde{Q}$ (`sec:H-HP-I`, `eq:H-HP-I`), the
  leading-order ODE system (`IsHHPIOrder0`), closed-form logarithmic solution $\tilde{Q}_0(t)$
  (`hhpIQtilde0`), and its linear growth asymptote $\tilde{Q}_0(t) - \hat{\rho} t \to
  \frac{2\hat{\rho}}{\sigma}\ln(1 - \sigma\phi)$ (`hhpI_Qtilde0_asymptotic`).
- Region II induction period under $I = \epsilon\tilde{I}$ and $t = \epsilon^{-1}\tau$
  (`sec:H-HP-II`, `eq:H-HP-II`), strict positivity of the quadratic discriminant
  $a^2 - 4\gamma\sigma\hat{\rho} > 0$ (`hhpII_discriminant_pos`), the Riccati $\tanh$ solution
  $Q_0(\tau)$ (`hhpIIQ0`), the closed-form logarithmic-hyperbolic solution $C_0(\tau)$
  (`hhpIIC0`), and verification of the leading-order DAE/ODE system (`hhpII_solves_leading_ode`).
- Switchover time approximations (`eq:H-HP-tausw`, `eq:H-HP-tausw-exp`, `eq:H-HP-tsw-simplfied1`,
  `eq:H-HP-tsw-dim-simplified2`, `eq:H-HP-tsw-simplified`), asymptotic expansions in
  $4\gamma\sigma\hat{\rho}/a^2$, the AM-GM bound $\gamma\hat{\rho}/(\hat{\rho}(1+\beta)/\sigma +
  \gamma)^2 \le \sigma/(4(1+\beta))$, and dimensional switchover time identities.

## Main declarations

- `HighHPParams`: dimensionless parameters paired with $\hat{\rho} > 0$ satisfying
  $\rho = \epsilon^{-1}\hat{\rho}$.
- `IsDimensionlessSystem`, `IsHHPRescaledSol`, `dimensionless_iff_hhpRescaled`: high-HP
  dimensionless system (`eq:H-HP`).
- `IsHHPIRescaledSol`, `hhpRescaled_iff_hhpIRescaled`, `IsHHPIOrder0`, `hhpIQtilde0`,
  `hhpI_solves_leading_ode`, `hhpI_Qtilde0_asymptotic`: Region I rescaling and leading-order
  solution.
- `IsHHPIIRescaledSol`, `hhpRescaled_iff_hhpIIRescaled`, `hhpA`, `hhpB`,
  `hhpII_discriminant_pos`, `hhpIIP0`, `hhpIIQ0`, `hhpIIC0`, `hhpIIItilde0`,
  `hhpII_solves_leading_ode`: Region II rescaling and leading-order solution.
- `hhpTauswApprox`, `hhpTauswSimplified`, `hhpDimensionalTswSimplified`,
  `hhpDimensionalTswHeuristic`, `hhpTausw_correction_bound`, `hhpTausw_num_identity`,
  `hhpTausw_num_asymptotic`, `hhpTausw_sqrt_not_isBigO_sq`,
  `hhpTauswSimplified_eq_approx_simplified`, `hhpDimensionalTswSimplified_eq`: switchover time
  analysis.

## Source correspondence

- `Author_tex.tex`, Sections 4.1–4.2.

## Formalization Notes

- Section 4.2 (`eq:H-HP-tausw-exp`, lines 620–621): the Taylor expansion of
  $2/(1 + \sqrt{1 - x})$ in $x = 4\gamma\sigma\hat{\rho}/a^2$ is $1 + x/4 + O(x^2) = 1 + O(x)$
  rather than $1 + O(x^2)$ (`hhpTausw_num_asymptotic`, `hhpTausw_sqrt_not_isBigO_sq`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_04108

open Filter Asymptotics

/-- Dimensionless parameter grouping in the high hydrogen peroxide regime
$\rho = \epsilon^{-1}\hat{\rho}$ (`sec:H-HP`). -/
@[ext]
structure HighHPParams where
  /-- Underlying dimensionless parameters $(\sigma, \rho, \epsilon, \beta, \gamma, \phi)$. -/
  q : DimensionlessParams
  /-- Rescaled peroxide ratio $\hat{\rho} = \epsilon \rho > 0$. -/
  ρhat : ℝ
  /-- Positivity of $\hat{\rho}$. -/
  hρhat : 0 < ρhat
  /-- High-peroxide scaling relation $\rho = \epsilon^{-1}\hat{\rho}$. -/
  hρ_eq : q.ρ = q.ε⁻¹ * ρhat

/-! ### High-HP Dimensionless System (`sec:H-HP`, `eq:H-HP`) -/

/-- Explicit predicate stating that `traj` solves the dimensionless ODE system on $[0, \infty)$
(`eq:5fullmodelnond`) with initial conditions $P(0) = 1$, $Q(0) = 0$, $C(0) = 1$, and
$I(0) = \phi$ (`eq:nondim_init`), matching `IsDimensionlessSol`. -/
def IsDimensionlessSystem (q : DimensionlessParams) (traj : ReducedTrajectory) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt traj.P
      (-q.ε ^ 2 * q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
        q.ε ^ 2 * q.β * q.σ * traj.Q t * traj.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.Q
      (q.ε ^ 2 * q.ρ * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
        q.ε * q.γ * q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
        q.ε ^ 2 * q.β * q.ρ * traj.Q t * traj.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.C (-q.σ * traj.I t * traj.C t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.I
      (q.ε * q.γ * q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
        traj.I t * traj.C t) t) ∧
  traj.P 0 = 1 ∧ traj.Q 0 = 0 ∧ traj.C 0 = 1 ∧ traj.I 0 = q.φ

/-- Predicate stating that `traj` solves the dimensionless ODE system on $[0, \infty)$ rewritten
in terms of $\hat{\rho} = \epsilon\rho$ (`eq:H-HP`) with initial conditions (`eq:nondim_init`). -/
def IsHHPRescaledSol (h : HighHPParams) (traj : ReducedTrajectory) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt traj.P
      (-h.q.ε ^ 2 * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
        h.q.ε ^ 2 * h.q.β * h.q.σ * traj.Q t * traj.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.Q
      (h.q.ε * h.ρhat * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
        h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
        h.q.ε * h.q.β * h.ρhat * traj.Q t * traj.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.C (-h.q.σ * traj.I t * traj.C t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.I
      (h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
        traj.I t * traj.C t) t) ∧
  traj.P 0 = 1 ∧ traj.Q 0 = 0 ∧ traj.C 0 = 1 ∧ traj.I 0 = h.q.φ

lemma isHHPRescaledSol_iff (h : HighHPParams) (traj : ReducedTrajectory) :
    IsHHPRescaledSol h traj ↔
      (∀ t, 0 ≤ t → HasDerivAt traj.P
          (-h.q.ε ^ 2 * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
            h.q.ε ^ 2 * h.q.β * h.q.σ * traj.Q t * traj.P t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt traj.Q
          (h.q.ε * h.ρhat * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
            h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
            h.q.ε * h.q.β * h.ρhat * traj.Q t * traj.P t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt traj.C (-h.q.σ * traj.I t * traj.C t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt traj.I
          (h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
            traj.I t * traj.C t) t) ∧
      traj.P 0 = 1 ∧ traj.Q 0 = 0 ∧ traj.C 0 = 1 ∧ traj.I 0 = h.q.φ :=
  Iff.rfl

/-- Exact equivalence between `IsDimensionlessSystem` and `IsHHPRescaledSol` under
$\rho = \epsilon^{-1}\hat{\rho}$ (`eq:H-HP`). -/
theorem dimensionless_iff_hhpRescaled (h : HighHPParams) (traj : ReducedTrajectory) :
    IsDimensionlessSystem h.q traj ↔ IsHHPRescaledSol h traj := by
  have hε : h.q.ε ≠ 0 := h.q.hε.ne'
  have hε2ρ : h.q.ε ^ 2 * h.q.ρ = h.q.ε * h.ρhat := by
    rw [h.hρ_eq]
    field_simp
  constructor
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨hP, ?_, hC, hI, hP0, hQ0, hC0, hI0⟩
    intro t ht
    refine (hQ t ht).congr_deriv ?_
    calc
      h.q.ε ^ 2 * h.q.ρ * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
          h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
          h.q.ε ^ 2 * h.q.β * h.q.ρ * traj.Q t * traj.P t
        = (h.q.ε ^ 2 * h.q.ρ) * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
          h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
          h.q.β * (h.q.ε ^ 2 * h.q.ρ) * traj.Q t * traj.P t := by ring
      _ = (h.q.ε * h.ρhat) * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
          h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
          h.q.β * (h.q.ε * h.ρhat) * traj.Q t * traj.P t := by rw [hε2ρ]
      _ = h.q.ε * h.ρhat * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
          h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
          h.q.ε * h.q.β * h.ρhat * traj.Q t * traj.P t := by ring
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨hP, ?_, hC, hI, hP0, hQ0, hC0, hI0⟩
    intro t ht
    refine (hQ t ht).congr_deriv ?_
    calc
      h.q.ε * h.ρhat * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
          h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
          h.q.ε * h.q.β * h.ρhat * traj.Q t * traj.P t
        = (h.q.ε * h.ρhat) * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
          h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
          h.q.β * (h.q.ε * h.ρhat) * traj.Q t * traj.P t := by ring
      _ = (h.q.ε ^ 2 * h.q.ρ) * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
          h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
          h.q.β * (h.q.ε ^ 2 * h.q.ρ) * traj.Q t * traj.P t := by rw [← hε2ρ]
      _ = h.q.ε ^ 2 * h.q.ρ * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
          h.q.ε * h.q.γ * h.q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
          h.q.ε ^ 2 * h.q.β * h.q.ρ * traj.Q t * traj.P t := by ring

/-! ### Region I: Initial Adjustment (`sec:H-HP-I`, `eq:H-HP-I`) -/

/-- Unscale a Region I trajectory $(P, \tilde{Q}, C, I)$ to $(P, \epsilon\tilde{Q}, C, I)$
(`sec:H-HP-I`). -/
@[expose] def hhpIUnscale (h : HighHPParams) (tilde : ReducedTrajectory) : ReducedTrajectory where
  P := tilde.P
  Q := fun t ↦ h.q.ε * tilde.Q t
  C := tilde.C
  I := tilde.I

/-- Predicate stating that `tilde` solves the Region I rescaled ODE system on $[0, \infty)$
(`eq:H-HP-I`) under $Q = \epsilon\tilde{Q}$. -/
def IsHHPIRescaledSol (h : HighHPParams) (tilde : ReducedTrajectory) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt tilde.P
      (-h.q.ε ^ 2 * h.q.σ * (1 - h.q.ε * tilde.Q t - 2 * tilde.I t) * tilde.P t -
        h.q.ε ^ 3 * h.q.β * h.q.σ * tilde.Q t * tilde.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt tilde.Q
      (h.ρhat * (1 - h.q.ε * tilde.Q t - 2 * tilde.I t) * tilde.P t -
        h.q.ε * h.q.γ * h.q.σ * (1 - h.q.ε * tilde.Q t - 2 * tilde.I t) * tilde.Q t -
        h.q.ε * h.q.β * h.ρhat * tilde.Q t * tilde.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt tilde.C (-h.q.σ * tilde.I t * tilde.C t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt tilde.I
      (h.q.ε ^ 2 * h.q.γ * h.q.σ * (1 - h.q.ε * tilde.Q t - 2 * tilde.I t) * tilde.Q t -
        tilde.I t * tilde.C t) t) ∧
  tilde.P 0 = 1 ∧ tilde.Q 0 = 0 ∧ tilde.C 0 = 1 ∧ tilde.I 0 = h.q.φ

/-- Exact equivalence between `IsHHPRescaledSol` and `IsHHPIRescaledSol` under
$Q = \epsilon\tilde{Q}$ (`eq:H-HP-I`). -/
theorem hhpRescaled_iff_hhpIRescaled (h : HighHPParams) (tilde : ReducedTrajectory) :
    IsHHPRescaledSol h (hhpIUnscale h tilde) ↔ IsHHPIRescaledSol h tilde := by
  have hε : h.q.ε ≠ 0 := h.q.hε.ne'
  constructor
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨?_, ?_, hC, ?_, hP0, ?_, hC0, hI0⟩
    · intro t ht
      refine (hP t ht).congr_deriv ?_
      simp only [hhpIUnscale]
      ring
    · intro t ht
      have h1 := (hQ t ht).const_mul h.q.ε⁻¹
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [hhpIUnscale]
        rw [inv_mul_cancel_left₀ hε]
      · simp only [hhpIUnscale]
        field_simp
    · intro t ht
      refine (hI t ht).congr_deriv ?_
      simp only [hhpIUnscale]
      ring
    · simp only [hhpIUnscale] at hQ0
      exact mul_left_cancel₀ hε (hQ0.trans (mul_zero _).symm)
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨?_, ?_, hC, ?_, hP0, ?_, hC0, hI0⟩
    · intro t ht
      refine (hP t ht).congr_deriv ?_
      simp only [hhpIUnscale]
      ring
    · intro t ht
      refine ((hQ t ht).const_mul h.q.ε).congr_deriv ?_
      simp only [hhpIUnscale]
      ring
    · intro t ht
      refine (hI t ht).congr_deriv ?_
      simp only [hhpIUnscale]
      ring
    · simp only [hhpIUnscale]
      rw [hQ0, mul_zero]

/-- Predicate stating that `traj0` satisfies the Region I leading-order ODE system on `[0, ∞)`
(`sec:H-HP-I`, lines 494–498) with matching initial conditions
$P_0(0)=1, \tilde{Q}_0(0)=0, C_0(0)=1, I_0(0)=\phi$. -/
def IsHHPIOrder0 (h : HighHPParams) (traj0 : ReducedTrajectory) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt traj0.P 0 t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj0.Q (h.ρhat * (1 - 2 * traj0.I t) * traj0.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj0.C (-h.q.σ * traj0.I t * traj0.C t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj0.I (-traj0.I t * traj0.C t) t) ∧
  traj0.P 0 = 1 ∧ traj0.Q 0 = 0 ∧ traj0.C 0 = 1 ∧ traj0.I 0 = h.q.φ

/-- Region I leading-order peroxide concentration $P_0(t) = 1$ (`sec:H-HP-I`). -/
def hhpIP0 (_ : HighHPParams) (_ : ℝ) : ℝ := 1

/-- Region I leading-order molecular iodine concentration $I_0(t)$ (`eq:M-HP-I0`, line 500). -/
noncomputable def hhpII0 (h : HighHPParams) (t : ℝ) : ℝ :=
  h.q.φ * (1 - h.q.σ * h.q.φ) * Real.exp (-(1 - h.q.σ * h.q.φ) * t) /
    (1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t))

/-- Region I leading-order vitamin C concentration $C_0(t)$ (`eq:M-HP-C0`, line 500). -/
noncomputable def hhpIC0 (h : HighHPParams) (t : ℝ) : ℝ :=
  h.q.σ * h.q.φ * (1 - h.q.σ * h.q.φ) * Real.exp (-(1 - h.q.σ * h.q.φ) * t) /
    (1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t)) + (1 - h.q.σ * h.q.φ)

/-- Region I leading-order rescaled hypoiodous acid concentration $\tilde{Q}_0(t)$
(`sec:H-HP-I`, line 506). -/
noncomputable def hhpIQtilde0 (h : HighHPParams) (t : ℝ) : ℝ :=
  h.ρhat * t -
    (2 * h.ρhat / h.q.σ) * Real.log (1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t)) +
    (2 * h.ρhat / h.q.σ) * Real.log (1 - h.q.σ * h.q.φ)

private lemma hhpI_denom_pos (h : HighHPParams) (hσφ : h.q.σ * h.q.φ < 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t) := by
  have h1 : 0 < 1 - h.q.σ * h.q.φ := sub_pos.mpr hσφ
  have hexp : Real.exp (-(1 - h.q.σ * h.q.φ) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hσφ_pos : 0 < h.q.σ * h.q.φ := mul_pos h.q.hσ h.q.hφ
  nlinarith

private lemma hhpI_C0_eq (h : HighHPParams) {t : ℝ}
    (hd : 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t) ≠ 0) :
    hhpIC0 h t = (1 - h.q.σ * h.q.φ) /
      (1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t)) := by
  simp only [hhpIC0]
  rw [div_add' _ _ _ hd, div_eq_div_iff hd hd]
  ring

private lemma hasDerivAt_hhpI_denom (h : HighHPParams) (t : ℝ) :
    HasDerivAt (fun s ↦ 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * s))
      (h.q.σ * h.q.φ * (1 - h.q.σ * h.q.φ) * Real.exp (-(1 - h.q.σ * h.q.φ) * t)) t := by
  have hlin : HasDerivAt (fun s ↦ -(1 - h.q.σ * h.q.φ) * s) (-(1 - h.q.σ * h.q.φ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(1 - h.q.σ * h.q.φ))
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(1 - h.q.σ * h.q.φ) * s))
      (Real.exp (-(1 - h.q.σ * h.q.φ) * t) * -(1 - h.q.σ * h.q.φ)) t :=
    (Real.hasDerivAt_exp (-(1 - h.q.σ * h.q.φ) * t)).comp t hlin
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub (hexp.const_mul (h.q.σ * h.q.φ))
  refine hsub.congr_deriv ?_
  ring

/-- The closed-form profiles `(hhpIP0 h, hhpIQtilde0 h, hhpIC0 h, hhpII0 h)` solve the
Region I leading-order system (`sec:H-HP-I`, lines 494–506) for all $t \ge 0$ when
$\sigma\phi < 1$. -/
theorem hhpI_solves_leading_ode (h : HighHPParams) (hσφ : h.q.σ * h.q.φ < 1) :
    IsHHPIOrder0 h
      { P := hhpIP0 h
        Q := hhpIQtilde0 h
        C := hhpIC0 h
        I := hhpII0 h } := by
  have hσ : h.q.σ ≠ 0 := h.q.hσ.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact hasDerivAt_const t (1 : ℝ)
  · intro t ht
    have hd_pos : 0 < 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t) :=
      hhpI_denom_pos h hσφ ht
    have hd : 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t) ≠ 0 := hd_pos.ne'
    have hlog := (Real.hasDerivAt_log hd).comp t (hasDerivAt_hhpI_denom h t)
    have hmain := (((hasDerivAt_id t).const_mul h.ρhat).sub
      (hlog.const_mul (2 * h.ρhat / h.q.σ))).add
      (hasDerivAt_const t ((2 * h.ρhat / h.q.σ) * Real.log (1 - h.q.σ * h.q.φ)))
    refine hmain.congr_deriv ?_
    dsimp only [hhpIP0, hhpII0]
    field_simp
    ring
  · intro t ht
    have hd_pos : 0 < 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t) :=
      hhpI_denom_pos h hσφ ht
    have hd : 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t) ≠ 0 := hd_pos.ne'
    have hinv := (hasDerivAt_hhpI_denom h t).inv hd
    have hquot := hinv.const_mul (1 - h.q.σ * h.q.φ)
    have h_eq : ∀ᶠ s in nhds t, hhpIC0 h s = (1 - h.q.σ * h.q.φ) *
        (1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * s))⁻¹ := by
      have hcont : Continuous (fun s ↦ 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * s)) :=
        by fun_prop
      filter_upwards [(hcont.isOpen_preimage _ isOpen_ne).mem_nhds hd] with s hs
      rw [hhpI_C0_eq h hs, div_eq_mul_inv]
    have hderiv := hquot.congr_of_eventuallyEq h_eq
    refine hderiv.congr_deriv ?_
    dsimp only [hhpII0]
    rw [hhpI_C0_eq h hd]
    field_simp
  · intro t ht
    have hd_pos : 0 < 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t) :=
      hhpI_denom_pos h hσφ ht
    have hd : 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t) ≠ 0 := hd_pos.ne'
    have hlin : HasDerivAt (fun s ↦ -(1 - h.q.σ * h.q.φ) * s) (-(1 - h.q.σ * h.q.φ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1 - h.q.σ * h.q.φ))
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(1 - h.q.σ * h.q.φ) * s))
        (Real.exp (-(1 - h.q.σ * h.q.φ) * t) * -(1 - h.q.σ * h.q.φ)) t :=
      (Real.hasDerivAt_exp (-(1 - h.q.σ * h.q.φ) * t)).comp t hlin
    have hnum := hexp.const_mul (h.q.φ * (1 - h.q.σ * h.q.φ))
    have hdiv := hnum.div (hasDerivAt_hhpI_denom h t) hd
    refine hdiv.congr_deriv ?_
    dsimp only [hhpII0]
    rw [hhpI_C0_eq h hd]
    field_simp
    ring
  · rfl
  · simp only [hhpIQtilde0, mul_zero, Real.exp_zero, mul_one]
    ring
  · simp only [hhpIC0, mul_zero, Real.exp_zero, mul_one]
    have h1 : 1 - h.q.σ * h.q.φ ≠ 0 := (sub_pos.mpr hσφ).ne'
    rw [div_add' _ _ _ h1, div_eq_iff h1]
    ring
  · simp only [hhpII0, mul_zero, Real.exp_zero, mul_one]
    have h1 : 1 - h.q.σ * h.q.φ ≠ 0 := (sub_pos.mpr hσφ).ne'
    rw [div_eq_iff h1]

/-- Linear growth asymptote of Region I hypoiodous acid (`sec:H-HP-I`, line 510):
$\tilde{Q}_0(t) - \hat{\rho} t \to \frac{2\hat{\rho}}{\sigma}\ln(1 - \sigma\phi)$ as
$t \to +\infty$. -/
theorem hhpI_Qtilde0_asymptotic (h : HighHPParams) (hσφ : h.q.σ * h.q.φ < 1) :
    Tendsto (fun t ↦ hhpIQtilde0 h t - h.ρhat * t) atTop
      (nhds ((2 * h.ρhat / h.q.σ) * Real.log (1 - h.q.σ * h.q.φ))) := by
  have h1 : 0 < 1 - h.q.σ * h.q.φ := sub_pos.mpr hσφ
  have hlin : Tendsto (fun t : ℝ ↦ -(1 - h.q.σ * h.q.φ) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr h1) tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 - h.q.σ * h.q.φ) * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have harg : Tendsto (fun t : ℝ ↦ 1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t))
      atTop (nhds 1) := by
    have hmul : Tendsto (fun t : ℝ ↦ h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t))
        atTop (nhds (h.q.σ * h.q.φ * 0)) := hexp.const_mul (h.q.σ * h.q.φ)
    simpa using tendsto_const_nhds.sub hmul
  have hlog : Tendsto
      (fun t : ℝ ↦ Real.log (1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t)))
      atTop (nhds 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp harg
  have hterm : Tendsto
      (fun t : ℝ ↦ (2 * h.ρhat / h.q.σ) *
        Real.log (1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t)))
      atTop (nhds 0) := by
    simpa using hlog.const_mul (2 * h.ρhat / h.q.σ)
  have hsub : Tendsto
      (fun t : ℝ ↦ -((2 * h.ρhat / h.q.σ) *
        Real.log (1 - h.q.σ * h.q.φ * Real.exp (-(1 - h.q.σ * h.q.φ) * t))) +
        (2 * h.ρhat / h.q.σ) * Real.log (1 - h.q.σ * h.q.φ))
      atTop (nhds ((2 * h.ρhat / h.q.σ) * Real.log (1 - h.q.σ * h.q.φ))) := by
    simpa using hterm.neg.add_const ((2 * h.ρhat / h.q.σ) * Real.log (1 - h.q.σ * h.q.φ))
  refine hsub.congr fun t ↦ ?_
  simp only [hhpIQtilde0]
  ring

/-! ### Region II: Induction Period (`sec:H-HP-II`, `eq:H-HP-II`–`eq:H-HP-C0`) -/

/-- Unscale a Region II induction trajectory $(P(\tau), Q(\tau), C(\tau), \tilde{I}(\tau))$ back
to the fast dimensionless variables via $t = \epsilon^{-1}\tau$ and $I(t) = \epsilon\tilde{I}(\tau)$
(`sec:H-HP-II`). -/
@[expose] def hhpIIUnscale (h : HighHPParams) (tilde : ReducedTrajectory) : ReducedTrajectory where
  P := fun t ↦ tilde.P (h.q.ε * t)
  Q := fun t ↦ tilde.Q (h.q.ε * t)
  C := fun t ↦ tilde.C (h.q.ε * t)
  I := fun t ↦ h.q.ε * tilde.I (h.q.ε * t)

/-- Predicate stating that `tilde` solves the Region II rescaled ODE system on $[0, \infty)$
(`eq:H-HP-II`) under $I = \epsilon\tilde{I}$ and $t = \epsilon^{-1}\tau$. -/
def IsHHPIIRescaledSol (h : HighHPParams) (tilde : ReducedTrajectory) : Prop :=
  (∀ τ, 0 ≤ τ → HasDerivAt tilde.P
      (-h.q.ε * h.q.σ * (1 - tilde.Q τ - 2 * h.q.ε * tilde.I τ) * tilde.P τ -
        h.q.ε * h.q.β * h.q.σ * tilde.Q τ * tilde.P τ) τ) ∧
  (∀ τ, 0 ≤ τ → HasDerivAt tilde.Q
      (h.ρhat * (1 - tilde.Q τ - 2 * h.q.ε * tilde.I τ) * tilde.P τ -
        h.q.γ * h.q.σ * (1 - tilde.Q τ - 2 * h.q.ε * tilde.I τ) * tilde.Q τ -
        h.q.β * h.ρhat * tilde.Q τ * tilde.P τ) τ) ∧
  (∀ τ, 0 ≤ τ → HasDerivAt tilde.C (-h.q.σ * tilde.I τ * tilde.C τ) τ) ∧
  (∀ τ, 0 ≤ τ → HasDerivAt tilde.I
      (h.q.ε⁻¹ * (h.q.γ * h.q.σ * (1 - tilde.Q τ - 2 * h.q.ε * tilde.I τ) * tilde.Q τ -
        tilde.I τ * tilde.C τ)) τ) ∧
  tilde.P 0 = 1 ∧ tilde.Q 0 = 0 ∧ tilde.C 0 = 1 ∧ tilde.I 0 = h.q.ε⁻¹ * h.q.φ

/-- Exact equivalence between `IsHHPRescaledSol` and `IsHHPIIRescaledSol` under
$I = \epsilon\tilde{I}$ and $t = \epsilon^{-1}\tau$ (`eq:H-HP-II`). -/
theorem hhpRescaled_iff_hhpIIRescaled (h : HighHPParams) (tilde : ReducedTrajectory) :
    IsHHPRescaledSol h (hhpIIUnscale h tilde) ↔ IsHHPIIRescaledSol h tilde := by
  have hε_pos : 0 < h.q.ε := h.q.hε
  have hε : h.q.ε ≠ 0 := hε_pos.ne'
  have htime : ∀ t, HasDerivAt (fun s ↦ h.q.ε * s) h.q.ε t := by
    intro t
    simpa using (hasDerivAt_id t).const_mul h.q.ε
  constructor
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have h1 := hP (τ / h.q.ε) (div_nonneg hτ hε_pos.le)
      simp only [hhpIIUnscale, mul_div_cancel₀ τ hε] at h1
      have h2 := h1.comp τ ((hasDerivAt_id τ).div_const h.q.ε)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only [Function.comp_apply, id_eq]
        rw [mul_div_cancel₀ s hε]
      · field_simp
    · intro τ hτ
      have h1 := hQ (τ / h.q.ε) (div_nonneg hτ hε_pos.le)
      simp only [hhpIIUnscale, mul_div_cancel₀ τ hε] at h1
      have h2 := h1.comp τ ((hasDerivAt_id τ).div_const h.q.ε)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only [Function.comp_apply, id_eq]
        rw [mul_div_cancel₀ s hε]
      · field_simp
    · intro τ hτ
      have h1 := hC (τ / h.q.ε) (div_nonneg hτ hε_pos.le)
      simp only [hhpIIUnscale, mul_div_cancel₀ τ hε] at h1
      have h2 := h1.comp τ ((hasDerivAt_id τ).div_const h.q.ε)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only [Function.comp_apply, id_eq]
        rw [mul_div_cancel₀ s hε]
      · field_simp
    · intro τ hτ
      have h1 := hI (τ / h.q.ε) (div_nonneg hτ hε_pos.le)
      simp only [hhpIIUnscale, mul_div_cancel₀ τ hε] at h1
      have h2 := (h1.const_mul h.q.ε⁻¹).comp τ ((hasDerivAt_id τ).div_const h.q.ε)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only [Function.comp_apply, id_eq]
        rw [mul_div_cancel₀ s hε, inv_mul_cancel_left₀ hε]
      · field_simp
    · simpa [hhpIIUnscale] using hP0
    · simpa [hhpIIUnscale] using hQ0
    · simpa [hhpIIUnscale] using hC0
    · simp only [hhpIIUnscale, mul_zero] at hI0
      rw [← inv_mul_cancel_left₀ hε (tilde.I 0), hI0]
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hcomp := (hP (h.q.ε * t) (mul_nonneg hε_pos.le ht)).comp t (htime t)
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [hhpIIUnscale]
      ring
    · intro t ht
      have hcomp := (hQ (h.q.ε * t) (mul_nonneg hε_pos.le ht)).comp t (htime t)
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [hhpIIUnscale]
      ring
    · intro t ht
      have hcomp := (hC (h.q.ε * t) (mul_nonneg hε_pos.le ht)).comp t (htime t)
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [hhpIIUnscale]
      ring
    · intro t ht
      have hcomp := ((hI (h.q.ε * t) (mul_nonneg hε_pos.le ht)).comp t (htime t)).const_mul h.q.ε
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [hhpIIUnscale]
      field_simp
    · simpa [hhpIIUnscale] using hP0
    · simpa [hhpIIUnscale] using hQ0
    · simpa [hhpIIUnscale] using hC0
    · simp only [hhpIIUnscale, mul_zero, hI0]
      field_simp

/-- Riccati parameter $a = \hat{\rho} + \gamma\sigma + \beta\hat{\rho}$
(`eq:H-HP-II-const-b`, line 542). -/
def hhpA (h : HighHPParams) : ℝ :=
  h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat

/-- Riccati characteristic rate $b = \frac{1}{2}\sqrt{a^2 - 4\gamma\sigma\hat{\rho}}$
(`eq:H-HP-II-const-b`, line 543). -/
noncomputable def hhpB (h : HighHPParams) : ℝ :=
  Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) / 2

lemma hhpA_pos (h : HighHPParams) : 0 < hhpA h := by
  simp only [hhpA]
  have h1 : 0 < h.ρhat := h.hρhat
  have h2 : 0 < h.q.γ * h.q.σ := mul_pos h.q.hγ h.q.hσ
  have h3 : 0 < h.q.β * h.ρhat := mul_pos h.q.hβ h.hρhat
  linarith

/-- Sum-of-squares decomposition and strict positivity of the Region II Riccati discriminant
$a^2 - 4\gamma\sigma\hat{\rho} = (\hat{\rho}(\beta - 1) + \gamma\sigma)^2 + 4\beta\hat{\rho}^2
> 0$, together with $0 < b$ and $2b < a$ (`sec:H-HP-II`, line 545). -/
theorem hhpII_discriminant_pos (h : HighHPParams) :
    ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat =
        (h.ρhat * (h.q.β - 1) + h.q.γ * h.q.σ) ^ 2 + 4 * h.q.β * h.ρhat ^ 2) ∧
      0 < (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat ∧
      0 < hhpB h ∧
      2 * hhpB h < hhpA h := by
  have hid : (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat =
      (h.ρhat * (h.q.β - 1) + h.q.γ * h.q.σ) ^ 2 + 4 * h.q.β * h.ρhat ^ 2 := by
    simp only [hhpA]
    ring
  have hdisc : 0 < (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := by
    rw [hid]
    have hsq : 0 ≤ (h.ρhat * (h.q.β - 1) + h.q.γ * h.q.σ) ^ 2 := sq_nonneg _
    have hpos : 0 < 4 * h.q.β * h.ρhat ^ 2 := by
      have : 0 < h.ρhat ^ 2 := sq_pos_of_pos h.hρhat
      have : 0 < h.q.β := h.q.hβ
      nlinarith
    linarith
  have hb_pos : 0 < hhpB h := by
    simp only [hhpB]
    exact div_pos (Real.sqrt_pos.mpr hdisc) two_pos
  have h2b_sq : (2 * hhpB h) ^ 2 = (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := by
    simp only [hhpB]
    have htwo : 2 * (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) / 2) =
        Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) := by ring
    rw [htwo, Real.sq_sqrt hdisc.le]
  have h2b_lt : 2 * hhpB h < hhpA h := by
    have ha : 0 < hhpA h := hhpA_pos h
    have h4 : 0 < 4 * h.q.γ * h.q.σ * h.ρhat := by
      have := mul_pos (mul_pos h.q.hγ h.q.hσ) h.hρhat
      linarith
    nlinarith
  exact ⟨hid, hdisc, hb_pos, h2b_lt⟩

lemma hhpB_pos (h : HighHPParams) : 0 < hhpB h :=
  (hhpII_discriminant_pos h).2.2.1

lemma hhpB_sq_rel (h : HighHPParams) :
    4 * (hhpB h) ^ 2 = (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := by
  have hdisc := (hhpII_discriminant_pos h).2.1
  simp only [hhpB]
  have : (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) / 2) ^ 2 =
      (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat)) ^ 2 / 4 := by ring
  rw [this, Real.sq_sqrt hdisc.le]
  ring

/-- Region II leading-order peroxide concentration $P_0(\tau) = 1$ (`sec:H-HP-II`, line 590). -/
def hhpIIP0 (_ : HighHPParams) (_ : ℝ) : ℝ := 1

/-- Region II leading-order hypoiodous acid concentration $Q_0(\tau)$
(`eq:H-HP-II-Q0`, line 553). -/
noncomputable def hhpIIQ0 (h : HighHPParams) (τ : ℝ) : ℝ :=
  -(hhpB h / (h.q.γ * h.q.σ)) *
      ((2 * hhpB h * Real.tanh (hhpB h * τ) + hhpA h) /
        (2 * hhpB h + hhpA h * Real.tanh (hhpB h * τ))) +
    hhpA h / (2 * h.q.γ * h.q.σ)

private lemma hhpII_tanh_denom_pos (h : HighHPParams) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < 2 * hhpB h + hhpA h * Real.tanh (hhpB h * τ) := by
  have hb : 0 < hhpB h := hhpB_pos h
  have ha : 0 < hhpA h := hhpA_pos h
  have harg : 0 ≤ hhpB h * τ := mul_nonneg hb.le hτ
  have htanh : 0 ≤ Real.tanh (hhpB h * τ) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr harg) (Real.cosh_pos _).le
  nlinarith

/-- Simplified rational-hyperbolic identity $Q_0(\tau) = \frac{2\hat{\rho}\tanh(b\tau)}
{2b + a\tanh(b\tau)}$ (`eq:H-HP-II-Q0`). -/
theorem hhpII_Q0_eq (h : HighHPParams) {τ : ℝ}
    (hd : 2 * hhpB h + hhpA h * Real.tanh (hhpB h * τ) ≠ 0) :
    hhpIIQ0 h τ = 2 * h.ρhat * Real.tanh (hhpB h * τ) /
      (2 * hhpB h + hhpA h * Real.tanh (hhpB h * τ)) := by
  have hγ : h.q.γ ≠ 0 := h.q.hγ.ne'
  have hσ : h.q.σ ≠ 0 := h.q.hσ.ne'
  have hd' : hhpB h * 2 + Real.tanh (hhpB h * τ) * hhpA h ≠ 0 :=
    fun h0 ↦ hd (by linear_combination h0)
  have hb2 : 4 * (hhpB h) ^ 2 = (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := hhpB_sq_rel h
  simp only [hhpIIQ0]
  field_simp
  generalize Real.tanh (hhpB h * τ) = u
  calc
    -(hhpB h * 2 * (hhpB h * 2 * u + hhpA h)) + hhpA h * (hhpB h * 2 + u * hhpA h)
      = ((hhpA h) ^ 2 - 4 * (hhpB h) ^ 2) * u := by ring
    _ = ((hhpA h) ^ 2 - ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat)) * u := by rw [hb2]
    _ = h.q.γ * h.q.σ * 2 ^ 2 * u * h.ρhat := by ring

/-- Integration weight $w_1 = -\frac{1+\beta}{\gamma}\hat{\rho}$ (`sec:H-HP-II`, line 571). -/
noncomputable def hhpIIW1 (h : HighHPParams) : ℝ :=
  -((1 + h.q.β) / h.q.γ) * h.ρhat

/-- Integration weight $w_2 = -\frac{2\sigma\hat{\rho}}{\gamma\sigma + (1+\beta)\hat{\rho}}$
(`sec:H-HP-II`, line 572). -/
noncomputable def hhpIIW2 (h : HighHPParams) : ℝ :=
  -(2 * h.q.σ * h.ρhat) / (h.q.γ * h.q.σ + (1 + h.q.β) * h.ρhat)

/-- Integration weight $w_3 = \frac{(1+\beta)(\gamma\sigma + \hat{\rho}(1+\beta)) -
2\gamma\sigma}{2\gamma}\hat{\rho}$ (`sec:H-HP-II`, lines 573–576). -/
noncomputable def hhpIIW3 (h : HighHPParams) : ℝ :=
  (((1 + h.q.β) * (h.q.γ * h.q.σ + h.ρhat * (1 + h.q.β)) - 2 * h.q.γ * h.q.σ) /
    (2 * h.q.γ)) * h.ρhat

/-- Region II leading-order vitamin C concentration $C_0(\tau)$
(`eq:H-HP-II-C0-const`, line 592). -/
noncomputable def hhpIIC0 (h : HighHPParams) (τ : ℝ) : ℝ :=
  hhpIIW1 h *
      Real.log (Real.cosh (hhpB h * τ) + (hhpA h / (2 * hhpB h)) * Real.sinh (hhpB h * τ)) -
    hhpIIW2 h *
      (hhpA h * Real.tanh (hhpB h * τ) / (2 * hhpB h + hhpA h * Real.tanh (hhpB h * τ))) +
    hhpIIW3 h * τ + 1 - h.q.σ * h.q.φ

/-- Region II leading-order rescaled iodine concentration
$\tilde{I}_0(\tau) = \frac{\gamma\sigma(1 - Q_0(\tau))Q_0(\tau)}{C_0(\tau)}$
(`eq:H-HP-II-leading-d`, line 593). -/
noncomputable def hhpIIItilde0 (h : HighHPParams) (τ : ℝ) : ℝ :=
  h.q.γ * h.q.σ * (1 - hhpIIQ0 h τ) * hhpIIQ0 h τ / hhpIIC0 h τ

private lemma hhpII_cosh_sinh_pos (h : HighHPParams) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < Real.cosh (hhpB h * τ) + (hhpA h / (2 * hhpB h)) * Real.sinh (hhpB h * τ) := by
  have hb : 0 < hhpB h := hhpB_pos h
  have ha : 0 < hhpA h := hhpA_pos h
  have hcosh : 0 < Real.cosh (hhpB h * τ) := Real.cosh_pos _
  have hsinh : 0 ≤ Real.sinh (hhpB h * τ) := Real.sinh_nonneg_iff.mpr (mul_nonneg hb.le hτ)
  have hcoeff : 0 < hhpA h / (2 * hhpB h) := div_pos ha (mul_pos two_pos hb)
  nlinarith

private lemma hasDerivAt_tanh_mul (b τ : ℝ) :
    HasDerivAt (fun s ↦ Real.tanh (b * s)) (b * (1 - Real.tanh (b * τ) ^ 2)) τ := by
  have hlin : HasDerivAt (fun s ↦ b * s) b τ := by
    simpa using (hasDerivAt_id τ).const_mul b
  have htanh := (Real.hasDerivAt_tanh (b * τ)).comp τ hlin
  refine htanh.congr_deriv ?_
  have hcosh : Real.cosh (b * τ) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcs : Real.cosh (b * τ) ^ 2 - Real.sinh (b * τ) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  field_simp
  rw [hcs]
  ring

private lemma hasDerivAt_hhpII_Q0 (h : HighHPParams) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (hhpIIQ0 h)
      (h.ρhat * (1 - hhpIIQ0 h τ) * hhpIIP0 h τ -
        h.q.γ * h.q.σ * (1 - hhpIIQ0 h τ) * hhpIIQ0 h τ -
        h.q.β * h.ρhat * hhpIIQ0 h τ * hhpIIP0 h τ) τ := by
  set a := hhpA h
  set b := hhpB h
  have hb_pos : 0 < b := hhpB_pos h
  have hb : b ≠ 0 := hb_pos.ne'
  have hd_pos : 0 < 2 * b + a * Real.tanh (b * τ) := hhpII_tanh_denom_pos h hτ
  have hd : 2 * b + a * Real.tanh (b * τ) ≠ 0 := hd_pos.ne'
  have hu := hasDerivAt_tanh_mul b τ
  have hnum : HasDerivAt (fun s ↦ 2 * h.ρhat * Real.tanh (b * s))
      (2 * h.ρhat * (b * (1 - Real.tanh (b * τ) ^ 2))) τ :=
    hu.const_mul (2 * h.ρhat)
  have hden : HasDerivAt (fun s ↦ 2 * b + a * Real.tanh (b * s))
      (a * (b * (1 - Real.tanh (b * τ) ^ 2))) τ :=
    (hu.const_mul a).const_add (2 * b)
  have hquot := hnum.div hden hd
  have h_eq : ∀ᶠ s in nhds τ, hhpIIQ0 h s =
      2 * h.ρhat * Real.tanh (b * s) / (2 * b + a * Real.tanh (b * s)) := by
    have hcont : Continuous (fun s ↦ 2 * b + a * Real.tanh (b * s)) := by fun_prop
    filter_upwards [(hcont.isOpen_preimage _ isOpen_ne).mem_nhds hd] with s hs
    exact hhpII_Q0_eq h hs
  have hderiv := hquot.congr_of_eventuallyEq h_eq
  refine hderiv.congr_deriv ?_
  rw [hhpII_Q0_eq h hd]
  change (2 * h.ρhat * (b * (1 - Real.tanh (b * τ) ^ 2)) * (2 * b + a * Real.tanh (b * τ)) -
        2 * h.ρhat * Real.tanh (b * τ) * (a * (b * (1 - Real.tanh (b * τ) ^ 2)))) /
      (2 * b + a * Real.tanh (b * τ)) ^ 2 =
    h.ρhat * (1 - 2 * h.ρhat * Real.tanh (b * τ) / (2 * b + a * Real.tanh (b * τ))) *
        hhpIIP0 h τ -
      h.q.γ * h.q.σ *
          (1 - 2 * h.ρhat * Real.tanh (b * τ) / (2 * b + a * Real.tanh (b * τ))) *
        (2 * h.ρhat * Real.tanh (b * τ) / (2 * b + a * Real.tanh (b * τ))) -
      h.q.β * h.ρhat *
        (2 * h.ρhat * Real.tanh (b * τ) / (2 * b + a * Real.tanh (b * τ))) * hhpIIP0 h τ
  have hb2 : 4 * b ^ 2 = a ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := hhpB_sq_rel h
  have ha_def : a = h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat := rfl
  have hd' : 2 * b + Real.tanh (b * τ) * a ≠ 0 := by linarith
  simp only [hhpIIP0]
  field_simp
  generalize Real.tanh (b * τ) = u
  calc
    2 * h.ρhat * b * (1 - u ^ 2) * (2 * b + u * a - u * a)
      = h.ρhat * (4 * b ^ 2) * (1 - u ^ 2) := by ring
    _ = h.ρhat * (a ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) * (1 - u ^ 2) := by rw [hb2]
    _ = h.ρhat * ((2 * b + u * a - 2 * h.ρhat * u) *
          (2 * b + u * a - 2 * u * h.q.γ * h.q.σ) -
          2 * h.ρhat * u * (2 * b + u * a) * h.q.β) := by
      have hstep :
          h.ρhat * ((2 * b + u * a - 2 * h.ρhat * u) *
              (2 * b + u * a - 2 * u * h.q.γ * h.q.σ) -
              2 * h.ρhat * u * (2 * b + u * a) * h.q.β) =
            h.ρhat * (4 * b ^ 2) +
              h.ρhat * u * (2 * b) * (2 * a - 2 * h.ρhat - 2 * h.q.γ * h.q.σ - 2 * h.ρhat * h.q.β) +
              h.ρhat * u ^ 2 * (a ^ 2 - 2 * h.ρhat * a - 2 * h.q.γ * h.q.σ * a +
                4 * h.q.γ * h.q.σ * h.ρhat - 2 * h.ρhat * h.q.β * a) := by ring
      rw [hstep, hb2, ha_def]
      ring

private lemma hhpII_C0_num_identity {γ σ ρhat β b u : ℝ}
    (hb2 : 4 * b ^ 2 = (ρhat + γ * σ + β * ρhat) ^ 2 - 4 * γ * σ * ρhat) :
    -2 * (1 + β) * ρhat * b * (2 * b * u + (ρhat + γ * σ + β * ρhat)) *
        (2 * b + (ρhat + γ * σ + β * ρhat) * u) +
      8 * γ * σ * ρhat * b ^ 2 * (1 - u ^ 2) +
      ((1 + β) * (γ * σ + ρhat * (1 + β)) - 2 * γ * σ) * ρhat *
        (2 * b + (ρhat + γ * σ + β * ρhat) * u) ^ 2 =
    -4 * γ ^ 2 * σ ^ 2 * ρhat * u *
      (2 * b + ((ρhat + γ * σ + β * ρhat) - 2 * ρhat) * u) := by
  set a := ρhat + γ * σ + β * ρhat
  have hb3 : b ^ 3 = b * b ^ 2 := by ring
  have hstep :
      -2 * (1 + β) * ρhat * b * (2 * b * u + a) * (2 * b + a * u) +
        8 * γ * σ * ρhat * b ^ 2 * (1 - u ^ 2) +
        ((1 + β) * (γ * σ + ρhat * (1 + β)) - 2 * γ * σ) * ρhat * (2 * b + a * u) ^ 2 =
      -2 * (1 + β) * ρhat * (4 * b ^ 3) * u +
        (4 * b ^ 2) * (-2 * (1 + β) * ρhat * a * (1 + u ^ 2) / 2 +
          2 * γ * σ * ρhat * (1 - u ^ 2) +
          ((1 + β) * (γ * σ + ρhat * (1 + β)) - 2 * γ * σ) * ρhat) +
        (-2 * (1 + β) * ρhat * a ^ 2 * b * u +
          ((1 + β) * (γ * σ + ρhat * (1 + β)) - 2 * γ * σ) * ρhat *
            (4 * a * b * u + a ^ 2 * u ^ 2)) := by
    ring
  rw [hstep, hb3]
  have hb3' : 4 * (b * b ^ 2) = b * (4 * b ^ 2) := by ring
  rw [hb3', hb2]
  simp only [a]
  ring

private lemma hasDerivAt_hhpII_C0 (h : HighHPParams) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (hhpIIC0 h)
      (-h.q.γ * h.q.σ ^ 2 * (1 - hhpIIQ0 h τ) * hhpIIQ0 h τ) τ := by
  set a := hhpA h
  set b := hhpB h
  have hb_pos : 0 < b := hhpB_pos h
  have ha_pos : 0 < a := hhpA_pos h
  have hb : b ≠ 0 := hb_pos.ne'
  have ha : a ≠ 0 := ha_pos.ne'
  have hγ : h.q.γ ≠ 0 := h.q.hγ.ne'
  have hσ : h.q.σ ≠ 0 := h.q.hσ.ne'
  have hcs_pos : 0 < Real.cosh (b * τ) + (a / (2 * b)) * Real.sinh (b * τ) :=
    hhpII_cosh_sinh_pos h hτ
  have hcs : Real.cosh (b * τ) + (a / (2 * b)) * Real.sinh (b * τ) ≠ 0 := hcs_pos.ne'
  have hd_pos : 0 < 2 * b + a * Real.tanh (b * τ) := hhpII_tanh_denom_pos h hτ
  have hd : 2 * b + a * Real.tanh (b * τ) ≠ 0 := hd_pos.ne'
  have hlin : HasDerivAt (fun s ↦ b * s) b τ := by
    simpa using (hasDerivAt_id τ).const_mul b
  have hcosh_d : HasDerivAt (fun s ↦ Real.cosh (b * s)) (Real.sinh (b * τ) * b) τ :=
    (Real.hasDerivAt_cosh (b * τ)).comp τ hlin
  have hsinh_d : HasDerivAt (fun s ↦ Real.sinh (b * s)) (Real.cosh (b * τ) * b) τ :=
    (Real.hasDerivAt_sinh (b * τ)).comp τ hlin
  have harg_d := hcosh_d.add (hsinh_d.const_mul (a / (2 * b)))
  have hterm1 := ((Real.hasDerivAt_log hcs).comp τ harg_d).const_mul (hhpIIW1 h)
  have hu := hasDerivAt_tanh_mul b τ
  have hnum2 : HasDerivAt (fun s ↦ a * Real.tanh (b * s))
      (a * (b * (1 - Real.tanh (b * τ) ^ 2))) τ := hu.const_mul a
  have hden2 : HasDerivAt (fun s ↦ 2 * b + a * Real.tanh (b * s))
      (a * (b * (1 - Real.tanh (b * τ) ^ 2))) τ :=
    (hu.const_mul a).const_add (2 * b)
  have hterm2 := (hnum2.div hden2 hd).const_mul (hhpIIW2 h)
  have hterm3 := (hasDerivAt_id τ).const_mul (hhpIIW3 h)
  have hsum := (((hterm1.sub hterm2).add hterm3).add (hasDerivAt_const τ (1 : ℝ))).sub
    (hasDerivAt_const τ (h.q.σ * h.q.φ))
  refine hsum.congr_deriv ?_
  rw [hhpII_Q0_eq h hd]
  have hcosh_ne : Real.cosh (b * τ) ≠ 0 := (Real.cosh_pos _).ne'
  have htanh_rel : Real.sinh (b * τ) = Real.tanh (b * τ) * Real.cosh (b * τ) := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hcosh_ne]
  have harg_rw : Real.cosh (b * τ) + a / (2 * b) * Real.sinh (b * τ) =
      Real.cosh (b * τ) * (2 * b + a * Real.tanh (b * τ)) / (2 * b) := by
    rw [htanh_rel]
    field_simp
  rw [harg_rw, htanh_rel]
  have hb2 : 4 * b ^ 2 = (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) ^ 2 -
      4 * h.q.γ * h.q.σ * h.ρhat := hhpB_sq_rel h
  have ha_denom : h.q.γ * h.q.σ + (1 + h.q.β) * h.ρhat = a := by
    simp only [a, hhpA]
    ring
  simp only [hhpIIW1, hhpIIW2, hhpIIW3, ha_denom]
  have hnum_id := hhpII_C0_num_identity (u := Real.tanh (b * τ)) hb2
  have hnum_id' :
      -2 * (1 + h.q.β) * h.ρhat * b *
          (2 * b * Real.tanh (b * τ) + (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat)) *
          (2 * b + (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) * Real.tanh (b * τ)) +
        8 * h.q.γ * h.q.σ * h.ρhat * b ^ 2 * (1 - Real.tanh (b * τ) ^ 2) +
        ((1 + h.q.β) * (h.q.γ * h.q.σ + h.ρhat * (1 + h.q.β)) - 2 * h.q.γ * h.q.σ) * h.ρhat *
          (2 * b + (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) * Real.tanh (b * τ)) ^ 2 =
      -4 * h.q.γ ^ 2 * h.q.σ ^ 2 * h.ρhat * Real.tanh (b * τ) *
        (2 * b + ((h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) - 2 * h.ρhat) * Real.tanh (b * τ)) :=
    hnum_id
  have hclear :
      -((1 + h.q.β) / h.q.γ) * h.ρhat *
          ((Real.cosh (b * τ) * (2 * b + a * Real.tanh (b * τ)) / (2 * b))⁻¹ *
            (Real.tanh (b * τ) * Real.cosh (b * τ) * b + a / (2 * b) * (Real.cosh (b * τ) * b))) -
        -(2 * h.q.σ * h.ρhat) / a *
          ((a * (b * (1 - Real.tanh (b * τ) ^ 2)) * (2 * b + a * Real.tanh (b * τ)) -
              a * Real.tanh (b * τ) * (a * (b * (1 - Real.tanh (b * τ) ^ 2)))) /
            (2 * b + a * Real.tanh (b * τ)) ^ 2) +
        ((1 + h.q.β) * (h.q.γ * h.q.σ + h.ρhat * (1 + h.q.β)) - 2 * h.q.γ * h.q.σ) /
          (2 * h.q.γ) * h.ρhat * 1 + 0 - 0 =
      (-2 * (1 + h.q.β) * h.ρhat * b * (2 * b * Real.tanh (b * τ) + a) *
          (2 * b + a * Real.tanh (b * τ)) +
        8 * h.q.γ * h.q.σ * h.ρhat * b ^ 2 * (1 - Real.tanh (b * τ) ^ 2) +
        ((1 + h.q.β) * (h.q.γ * h.q.σ + h.ρhat * (1 + h.q.β)) - 2 * h.q.γ * h.q.σ) * h.ρhat *
          (2 * b + a * Real.tanh (b * τ)) ^ 2) /
        (2 * h.q.γ * (2 * b + a * Real.tanh (b * τ)) ^ 2) := by
    generalize hD_eq : 2 * b + a * Real.tanh (b * τ) = D
    have hD_ne : D ≠ 0 := hD_eq ▸ hd
    field_simp
    rw [← hD_eq]
    ring
  rw [hclear]
  change (-2 * (1 + h.q.β) * h.ρhat * b *
          (2 * b * Real.tanh (b * τ) + (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat)) *
          (2 * b + (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) * Real.tanh (b * τ)) +
        8 * h.q.γ * h.q.σ * h.ρhat * b ^ 2 * (1 - Real.tanh (b * τ) ^ 2) +
        ((1 + h.q.β) * (h.q.γ * h.q.σ + h.ρhat * (1 + h.q.β)) - 2 * h.q.γ * h.q.σ) * h.ρhat *
          (2 * b + (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) * Real.tanh (b * τ)) ^ 2) /
      (2 * h.q.γ *
        (2 * b + (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) * Real.tanh (b * τ)) ^ 2) =
    -h.q.γ * h.q.σ ^ 2 *
        (1 - 2 * h.ρhat * Real.tanh (b * τ) /
          (2 * b + (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) * Real.tanh (b * τ))) *
      (2 * h.ρhat * Real.tanh (b * τ) /
        (2 * b + (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) * Real.tanh (b * τ)))
  rw [hnum_id']
  set D0 := 2 * b + (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) * Real.tanh (b * τ)
  have hD0 : D0 ≠ 0 := hd
  field_simp
  ring

/-- Verification that `(hhpIIP0 h, hhpIIQ0 h, hhpIIC0 h, hhpIIItilde0 h)` satisfies the
Region II leading-order DAE/ODE system (`eq:H-HP-II-leading`, lines 529–533) together with the
matching initial conditions $P_0(0) = 1$, $Q_0(0) = 0$, $C_0(0) = 1 - \sigma\phi$
(`sec:H-HP-II`, lines 536–594) for all $\tau \ge 0$ where $C_0(\tau) \ne 0$. -/
theorem hhpII_solves_leading_ode (h : HighHPParams) :
    (∀ τ, HasDerivAt (hhpIIP0 h) 0 τ) ∧
    (∀ τ, 0 ≤ τ → HasDerivAt (hhpIIQ0 h)
      (h.ρhat * (1 - hhpIIQ0 h τ) * hhpIIP0 h τ -
        h.q.γ * h.q.σ * (1 - hhpIIQ0 h τ) * hhpIIQ0 h τ -
        h.q.β * h.ρhat * hhpIIQ0 h τ * hhpIIP0 h τ) τ) ∧
    (∀ τ, 0 ≤ τ → hhpIIC0 h τ ≠ 0 → HasDerivAt (hhpIIC0 h)
      (-h.q.σ * hhpIIItilde0 h τ * hhpIIC0 h τ) τ) ∧
    (∀ τ, hhpIIC0 h τ ≠ 0 →
      0 = h.q.γ * h.q.σ * (1 - hhpIIQ0 h τ) * hhpIIQ0 h τ -
        hhpIIItilde0 h τ * hhpIIC0 h τ) ∧
    hhpIIP0 h 0 = 1 ∧
    hhpIIQ0 h 0 = 0 ∧
    hhpIIC0 h 0 = 1 - h.q.σ * h.q.φ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    exact hasDerivAt_const τ (1 : ℝ)
  · intro τ hτ
    exact hasDerivAt_hhpII_Q0 h hτ
  · intro τ hτ hC0
    refine (hasDerivAt_hhpII_C0 h hτ).congr_deriv ?_
    simp only [hhpIIItilde0]
    field_simp
  · intro τ hC0
    simp only [hhpIIItilde0]
    field_simp
    ring
  · rfl
  · have hd : 2 * hhpB h + hhpA h * Real.tanh (hhpB h * 0) ≠ 0 :=
      (hhpII_tanh_denom_pos h le_rfl).ne'
    rw [hhpII_Q0_eq h hd]
    simp
  · simp only [hhpIIC0, mul_zero, Real.cosh_zero, Real.sinh_zero, Real.tanh_zero,
      add_zero, Real.log_one, zero_div, sub_zero]
    ring

/-! ### Switchover Time Formulas and Asymptotic Bounds (`eq:H-HP-tausw`–`eq:H-HP-tsw-simplified`) -/

/-- Closed-form exponential-approximation switchover time $\tau_{sw}$ in Region II
(`eq:H-HP-tausw`, line 609). -/
noncomputable def hhpTauswApprox (h : HighHPParams) : ℝ :=
  (-hhpIIW1 h * Real.log (1 / 2 + hhpA h / (4 * hhpB h)) +
    hhpIIW2 h * (hhpA h / (2 * hhpB h + hhpA h)) - 1 + h.q.σ * h.q.φ) *
    (hhpIIW1 h * hhpB h + hhpIIW3 h)⁻¹

/-- Simplified dimensionless switchover time $\tau_{sw}$ after neglecting the bounded
$O(\sigma/(4(1+\beta)))$ correction (`eq:H-HP-tsw-simplfied1`, line 627). -/
noncomputable def hhpTauswSimplified (h : HighHPParams) : ℝ :=
  2 * h.q.γ * (1 - h.q.σ * h.q.φ) /
    (h.ρhat * ((1 + h.q.β) *
      (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) - hhpA h) +
      2 * h.q.γ * h.q.σ))

/-- Simplified dimensional switchover time $t_{sw}$ (`eq:H-HP-tsw-dim-simplified2`,
lines 631–634). -/
noncomputable def hhpDimensionalTswSimplified (p : DimensionalParams) : ℝ :=
  2 * p.k₃ * (p.c₀ - totalIodine p * (p.ι₀ / totalIodine p)) / (totalIodine p * p.p₀) *
    ((p.k₂ + p.k₄) *
      (Real.sqrt (((p.k₂ + p.k₄) * p.p₀ / totalIodine p + p.k₃) ^ 2 -
        4 * p.k₂ * p.k₃ * p.p₀ / totalIodine p) -
        (p.k₂ + p.k₄) * p.p₀ / totalIodine p - p.k₃) +
      2 * p.k₂ * p.k₃)⁻¹

/-- Two-parameter heuristic dimensional switchover time
$t_{sw}^{\mathrm{H-HP}} := \frac{c_0 - \phi n_0}{k_2 n_0 p_0}$
(`eq:H-HP-tsw-simplified`, line 638). -/
noncomputable def hhpDimensionalTswHeuristic (p : DimensionalParams) : ℝ :=
  (p.c₀ - (p.ι₀ / totalIodine p) * totalIodine p) / (p.k₂ * totalIodine p * p.p₀)

/-- AM-GM bound on the leading-order numerator correction (`sec:H-HP-II`, line 623): for all
$\gamma, \sigma, \hat{\rho}, \beta > 0$,
$0 < \frac{\gamma\hat{\rho}}{(\hat{\rho}(1+\beta)/\sigma + \gamma)^2}
\le \frac{\sigma}{4(1+\beta)}$,
with equality if and only if $\gamma = \hat{\rho}(1+\beta)/\sigma$. -/
theorem hhpTausw_correction_bound {γ σ ρhat β : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ) (hρ : 0 < ρhat) (hβ : 0 < β) :
    0 < γ * ρhat / (ρhat * (1 + β) / σ + γ) ^ 2 ∧
    γ * ρhat / (ρhat * (1 + β) / σ + γ) ^ 2 ≤ σ / (4 * (1 + β)) ∧
    (γ * ρhat / (ρhat * (1 + β) / σ + γ) ^ 2 = σ / (4 * (1 + β)) ↔
      γ = ρhat * (1 + β) / σ) := by
  have h1β : 0 < 1 + β := by linarith
  have hm : 0 < ρhat * (1 + β) / σ := div_pos (mul_pos hρ h1β) hσ
  have hden : 0 < (ρhat * (1 + β) / σ + γ) ^ 2 := sq_pos_of_pos (add_pos hm hγ)
  have hpos : 0 < γ * ρhat / (ρhat * (1 + β) / σ + γ) ^ 2 :=
    div_pos (mul_pos hγ hρ) hden
  have hdiff : σ / (4 * (1 + β)) - γ * ρhat / (ρhat * (1 + β) / σ + γ) ^ 2 =
      ρhat * (ρhat * (1 + β) / σ - γ) ^ 2 /
        (4 * (ρhat * (1 + β) / σ) * (ρhat * (1 + β) / σ + γ) ^ 2) := by
    have hσ' : σ ≠ 0 := hσ.ne'
    have h1β' : 1 + β ≠ 0 := h1β.ne'
    have hden' : ρhat * (1 + β) / σ + γ ≠ 0 := (add_pos hm hγ).ne'
    have hρ' : ρhat ≠ 0 := hρ.ne'
    field_simp
    ring
  have hle : γ * ρhat / (ρhat * (1 + β) / σ + γ) ^ 2 ≤ σ / (4 * (1 + β)) := by
    rw [← sub_nonneg, hdiff]
    exact div_nonneg (mul_nonneg hρ.le (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hm.le) hden.le)
  have heq : γ * ρhat / (ρhat * (1 + β) / σ + γ) ^ 2 = σ / (4 * (1 + β)) ↔
      γ = ρhat * (1 + β) / σ := by
    rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, hdiff, div_eq_zero_iff]
    constructor
    · rintro (hnum | hden0)
      · rcases mul_eq_zero.mp hnum with hρ0 | hsq0
        · exact absurd hρ0 hρ.ne'
        · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm
      · have hpos_den : 0 < 4 * (ρhat * (1 + β) / σ) * (ρhat * (1 + β) / σ + γ) ^ 2 :=
          mul_pos (mul_pos (by norm_num) hm) hden
        exact absurd hden0 hpos_den.ne'
    · intro hγ_eq
      left
      rw [hγ_eq, sub_self, sq, mul_zero, mul_zero]
  exact ⟨hpos, hle, heq⟩

/-- Rewriting of the numerator of `hhpTauswApprox` in terms of $a$ and
$\sqrt{a^2 - 4\gamma\sigma\hat{\rho}}$ (`sec:H-HP-II`, line 616). -/
theorem hhpTausw_num_identity (h : HighHPParams) :
    -hhpIIW1 h * Real.log (1 / 2 + hhpA h / (4 * hhpB h)) +
      hhpIIW2 h * (hhpA h / (2 * hhpB h + hhpA h)) - 1 + h.q.σ * h.q.φ =
    ((h.ρhat * (1 + h.q.β) / h.q.γ) *
        Real.log (1 / 2 + hhpA h / (2 * Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat))) -
      2 * h.q.σ * h.ρhat /
        (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) + hhpA h)) -
      1 + h.q.σ * h.q.φ := by
  have ha : hhpA h ≠ 0 := (hhpA_pos h).ne'
  have hdisc : 0 < (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := (hhpII_discriminant_pos h).2.1
  have ha_denom : h.q.γ * h.q.σ + (1 + h.q.β) * h.ρhat = hhpA h := by
    simp only [hhpA]
    ring
  have hden1 : Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) + hhpA h ≠ 0 := by
    have := Real.sqrt_pos.mpr hdisc
    have := hhpA_pos h
    linarith
  simp only [hhpIIW1, hhpIIW2, hhpB, ha_denom]
  have h4b : 4 * (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) / 2) =
      2 * Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) := by ring
  have h2b : 2 * (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) / 2) =
      Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) := by ring
  rw [h4b, h2b]
  congr 1
  congr 1
  field_simp
  ring

/-- Leading-order algebraic simplification of the small-$4\gamma\sigma\hat{\rho}/a^2$ expansion in
`eq:H-HP-tausw-exp` (line 621):
$\frac{\hat{\rho}(1+\beta)}{\gamma}\frac{\gamma\sigma\hat{\rho}}{a^2} - \frac{\sigma\hat{\rho}}{a}
= -\frac{\gamma}{(\hat{\rho}(1+\beta)/\sigma + \gamma)^2}\hat{\rho}$. -/
theorem hhpTausw_leading_algebra (h : HighHPParams) :
    (h.ρhat * (1 + h.q.β) / h.q.γ) * (h.q.γ * h.q.σ * h.ρhat / (hhpA h) ^ 2) -
      h.q.σ * h.ρhat / hhpA h =
    -(h.q.γ / (h.ρhat * (1 + h.q.β) / h.q.σ + h.q.γ) ^ 2) * h.ρhat := by
  have ha_sum : h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat ≠ 0 := (hhpA_pos h).ne'
  have hγ : h.q.γ ≠ 0 := h.q.hγ.ne'
  have hσ : h.q.σ ≠ 0 := h.q.hσ.ne'
  have ha_rel : h.ρhat * (1 + h.q.β) / h.q.σ + h.q.γ = hhpA h / h.q.σ := by
    simp only [hhpA]
    field_simp
    ring
  rw [ha_rel]
  simp only [hhpA]
  field_simp
  ring

private lemma sqrt_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 - x / 2 - x ^ 2 ≤ Real.sqrt (1 - x) ∧ Real.sqrt (1 - x) ≤ 1 - x / 2 := by
  have h2 : 0 ≤ 1 - x / 2 - x ^ 2 := by nlinarith
  have h3 : 0 ≤ 1 - x / 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq h2]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [← Real.sqrt_sq h3]
    exact Real.sqrt_le_sqrt (by nlinarith)

/-- Small-$x$ asymptotic expansions (`eq:H-HP-tausw-exp`, lines 618–621) as $x \to 0^+$:
1. $\ln\!\left(\frac{1 + (1 - x)^{-1/2}}{2}\right) - \frac{x}{4} = O(x^2)$, and
2. $\frac{2}{1 + \sqrt{1 - x}} - \left(1 + \frac{x}{4}\right) = O(x^2)$
   (with $\frac{2}{1 + \sqrt{1 - x}} - 1 = O(x)$). -/
theorem hhpTausw_num_asymptotic :
    (fun x : ℝ ↦ Real.log ((1 + (1 - x) ^ (-(1 : ℝ) / 2)) / 2) - x / 4)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ ↦ x ^ 2) ∧
    (fun x : ℝ ↦ 2 / (1 + Real.sqrt (1 - x)) - (1 + x / 4))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ ↦ x ^ 2) ∧
    (fun x : ℝ ↦ 2 / (1 + Real.sqrt (1 - x)) - 1)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ ↦ x) := by
  have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx1 hx0
    exact ⟨hx0, hx1⟩
  have hlog : (fun x : ℝ ↦ Real.log ((1 + (1 - x) ^ (-(1 : ℝ) / 2)) / 2) - x / 4)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ ↦ x ^ 2) := by
    rw [isBigO_iff]
    refine ⟨4, ?_⟩
    filter_upwards [hev] with x ⟨hx0, hx1⟩
    have h1x : 0 < 1 - x := by linarith
    have hrpow : (1 - x) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - x))⁻¹ := by
      have hneg : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
      rw [hneg, Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow]
    rw [hrpow]
    obtain ⟨hlo, hhi⟩ := sqrt_one_sub_bounds hx0.le hx1.le
    have hs_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
    have hinv_lo : 1 + x / 2 ≤ (Real.sqrt (1 - x))⁻¹ := by
      rw [le_inv_comm₀ (by linarith) hs_pos]
      have hpos12 : 0 < 1 + x / 2 := by linarith
      calc
        Real.sqrt (1 - x) ≤ 1 - x / 2 := hhi
        _ ≤ (1 + x / 2)⁻¹ := by
          rw [← one_div, le_div_iff₀ hpos12]
          nlinarith
    have hinv_hi : (Real.sqrt (1 - x))⁻¹ ≤ 1 + x / 2 + 4 * x ^ 2 := by
      have hpos_rhs : 0 < 1 + x / 2 + 4 * x ^ 2 := by nlinarith
      rw [inv_le_comm₀ hs_pos hpos_rhs]
      calc
        (1 + x / 2 + 4 * x ^ 2)⁻¹ ≤ 1 - x / 2 - x ^ 2 := by
          rw [← one_div, div_le_iff₀ hpos_rhs]
          have hrem : 0 ≤ x ^ 2 * (11 / 4 - 5 / 2 * x - 4 * x ^ 2) :=
            mul_nonneg (sq_nonneg x) (by nlinarith)
          linarith [show (1 - x / 2 - x ^ 2) * (1 + x / 2 + 4 * x ^ 2) =
            1 + x ^ 2 * (11 / 4 - 5 / 2 * x - 4 * x ^ 2) by ring]
        _ ≤ Real.sqrt (1 - x) := hlo
    set u := (1 + (Real.sqrt (1 - x))⁻¹) / 2
    have hu_lo : 1 + x / 4 ≤ u := by
      simp only [u]
      linarith
    have hu_hi : u ≤ 1 + x / 4 + 2 * x ^ 2 := by
      simp only [u]
      linarith
    have hu_pos : 0 < u := by linarith
    have hlog_hi : Real.log u ≤ x / 4 + 2 * x ^ 2 := by
      have h1 := Real.log_le_sub_one_of_pos hu_pos
      linarith
    have hlog_lo : x / 4 - x ^ 2 ≤ Real.log u := by
      have hinv_u : 0 < u⁻¹ := inv_pos.mpr hu_pos
      have h1 := Real.log_le_sub_one_of_pos hinv_u
      rw [Real.log_inv] at h1
      have h2 : 1 - u⁻¹ ≤ Real.log u := by linarith
      have h4 : x / 4 - x ^ 2 ≤ 1 - u⁻¹ := by
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', ← one_div, div_le_iff₀ hu_pos]
        have hrem : 0 ≤ x ^ 2 * (15 / 16 + x / 4) :=
          mul_nonneg (sq_nonneg x) (by linarith)
        have hmul : (1 - (x / 4 - x ^ 2)) * (1 + x / 4) =
            1 + x ^ 2 * (15 / 16 + x / 4) := by ring
        have hnonneg : 0 ≤ 1 - (x / 4 - x ^ 2) := by nlinarith
        nlinarith
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), abs_le]
    constructor <;> nlinarith
  have hsqrt2 : (fun x : ℝ ↦ 2 / (1 + Real.sqrt (1 - x)) - (1 + x / 4))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ ↦ x ^ 2) := by
    rw [isBigO_iff]
    refine ⟨4, ?_⟩
    filter_upwards [hev] with x ⟨hx0, hx1⟩
    have h1x : 0 < 1 - x := by linarith
    obtain ⟨hlo, hhi⟩ := sqrt_one_sub_bounds hx0.le hx1.le
    have hs_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
    have hden_pos : 0 < 1 + Real.sqrt (1 - x) := by linarith
    have hq_lo : 1 + x / 4 ≤ 2 / (1 + Real.sqrt (1 - x)) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith
    have hq_hi : 2 / (1 + Real.sqrt (1 - x)) ≤ 1 + x / 4 + 4 * x ^ 2 := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg x]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), abs_le]
    constructor <;> nlinarith
  have hsqrt1 : (fun x : ℝ ↦ 2 / (1 + Real.sqrt (1 - x)) - 1)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ ↦ x) := by
    rw [isBigO_iff]
    refine ⟨4, ?_⟩
    filter_upwards [hev] with x ⟨hx0, hx1⟩
    have h1x : 0 < 1 - x := by linarith
    obtain ⟨hlo, hhi⟩ := sqrt_one_sub_bounds hx0.le hx1.le
    have hs_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
    have hden_pos : 0 < 1 + Real.sqrt (1 - x) := by linarith
    have hq_lo : 1 ≤ 2 / (1 + Real.sqrt (1 - x)) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hq_hi : 2 / (1 + Real.sqrt (1 - x)) ≤ 1 + x / 4 + 4 * x ^ 2 := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg x]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0.le, abs_le]
    constructor <;> nlinarith [sq_nonneg x]
  exact ⟨hlog, hsqrt2, hsqrt1⟩

/-- Witness showing that the square-root quotient in `eq:H-HP-tausw-exp` (line 620) has a
genuine linear $O(x)$ remainder rather than $O(x^2)$ as $x \to 0^+$:
$\frac{2}{1 + \sqrt{1 - x}} - 1 \notin O(x^2)$. -/
theorem hhpTausw_sqrt_not_isBigO_sq :
    ¬ ((fun x : ℝ ↦ 2 / (1 + Real.sqrt (1 - x)) - 1)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ ↦ x ^ 2)) := by
  intro hO
  rw [isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨r, hr, hbound⟩ := hC
  set C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set x : ℝ := min (r / 2) (min (1 / 4) (1 / (8 * C')))
  have hx0 : 0 < x :=
    lt_min (half_pos hr) (lt_min (by norm_num) (one_div_pos.mpr (by linarith)))
  have hxr : x < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hx14 : x ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hxC' : x ≤ 1 / (8 * C') := le_trans (min_le_right _ _) (min_le_right _ _)
  have hdist : dist x 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
    exact hxr
  have hb := hbound hdist hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)] at hb
  have h1x : 0 < 1 - x := by linarith
  have hhi := (sqrt_one_sub_bounds hx0.le (by linarith)).2
  have hs_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
  have hden_pos : 0 < 1 + Real.sqrt (1 - x) := by linarith
  have hq_lo : 1 + x / 4 ≤ 2 / (1 + Real.sqrt (1 - x)) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hle_abs : x / 4 ≤ C' * x ^ 2 := by
    have h1 : x / 4 ≤ C * x ^ 2 :=
      le_trans (by linarith) (le_trans (le_abs_self _) hb)
    have h2 : C * x ^ 2 ≤ C' * x ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg x)
    linarith
  have hC'x : C' * x ≤ 1 / 8 := by
    calc
      C' * x ≤ C' * (1 / (8 * C')) := mul_le_mul_of_nonneg_left hxC' hC'.le
      _ = 1 / 8 := by
        have hC'0 : C' ≠ 0 := hC'.ne'
        field_simp
  have hlt : C' * x ^ 2 < x / 4 := by
    calc
      C' * x ^ 2 = (C' * x) * x := by ring
      _ ≤ (1 / 8) * x := mul_le_mul_of_nonneg_right hC'x hx0.le
      _ < x / 4 := by linarith
  linarith

private lemma hhpTauswSimplified_denom_factor_pos (h : HighHPParams) :
    0 < (1 + h.q.β) * (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) - hhpA h) +
      2 * h.q.γ * h.q.σ := by
  set S := Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat)
  have hdisc : 0 < (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := (hhpII_discriminant_pos h).2.1
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hdisc
  have hS_sq : S ^ 2 = (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := Real.sq_sqrt hdisc.le
  have h1β : 0 < 1 + h.q.β := by linarith [h.q.hβ]
  have hdiff :
      ((1 + h.q.β) * S) ^ 2 - ((1 + h.q.β) * hhpA h - 2 * h.q.γ * h.q.σ) ^ 2 =
        4 * h.q.β * h.q.γ ^ 2 * h.q.σ ^ 2 := by
    rw [mul_pow, hS_sq]
    simp only [hhpA]
    ring
  have hpos_sq : 0 < ((1 + h.q.β) * S) ^ 2 - ((1 + h.q.β) * hhpA h - 2 * h.q.γ * h.q.σ) ^ 2 := by
    rw [hdiff]
    exact mul_pos (mul_pos (mul_pos (by norm_num) h.q.hβ) (sq_pos_of_pos h.q.hγ))
      (sq_pos_of_pos h.q.hσ)
  have hprod : 0 < ((1 + h.q.β) * S - ((1 + h.q.β) * hhpA h - 2 * h.q.γ * h.q.σ)) *
      ((1 + h.q.β) * S + ((1 + h.q.β) * hhpA h - 2 * h.q.γ * h.q.σ)) := by
    linarith
  have h1 : 0 < (1 + h.q.β) * S := mul_pos h1β hS_pos
  by_cases hsign : (1 + h.q.β) * hhpA h - 2 * h.q.γ * h.q.σ ≤ 0
  · linarith
  · have hsum_pos : 0 < (1 + h.q.β) * S + ((1 + h.q.β) * hhpA h - 2 * h.q.γ * h.q.σ) := by
      linarith
    have hlt : 0 < (1 + h.q.β) * S - ((1 + h.q.β) * hhpA h - 2 * h.q.γ * h.q.σ) :=
      pos_of_mul_pos_left hprod hsum_pos.le
    linarith

/-- Strict negativity of the denominator $w_1 b + w_3 < 0$ in `hhpTauswApprox` (`eq:H-HP-tausw`). -/
theorem hhpII_W1_mul_B_add_W3_neg (h : HighHPParams) :
    hhpIIW1 h * hhpB h + hhpIIW3 h < 0 := by
  have hγ : h.q.γ ≠ 0 := h.q.hγ.ne'
  have hfac := hhpTauswSimplified_denom_factor_pos h
  have hid : hhpIIW1 h * hhpB h + hhpIIW3 h =
      -(h.ρhat / (2 * h.q.γ)) * ((1 + h.q.β) *
        (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) - hhpA h) +
        2 * h.q.γ * h.q.σ) := by
    simp only [hhpIIW1, hhpIIW3, hhpB, hhpA]
    field_simp
    ring
  rw [hid]
  have hcoef : 0 < h.ρhat / (2 * h.q.γ) := div_pos h.hρhat (mul_pos two_pos h.q.hγ)
  nlinarith

/-- Positivity of `hhpTauswSimplified` under $\sigma\phi < 1$. -/
theorem hhpTauswSimplified_pos (h : HighHPParams) (hσφ : h.q.σ * h.q.φ < 1) :
    0 < hhpTauswSimplified h := by
  rw [hhpTauswSimplified]
  exact div_pos (mul_pos (mul_pos two_pos h.q.hγ) (sub_pos.mpr hσφ))
    (mul_pos h.hρhat (hhpTauswSimplified_denom_factor_pos h))

/-- Algebraic simplification of `hhpTauswApprox` after neglecting the bounded
$O(\sigma/(4(1+\beta)))$ numerator correction to $-1 + \sigma\phi$, yielding
`hhpTauswSimplified` (`eq:H-HP-tausw`, line 609 to `eq:H-HP-tsw-simplfied1`, line 627). -/
theorem hhpTauswSimplified_eq_approx_simplified (h : HighHPParams) :
    (-1 + h.q.σ * h.q.φ) * (hhpIIW1 h * hhpB h + hhpIIW3 h)⁻¹ =
      hhpTauswSimplified h := by
  have hγ : h.q.γ ≠ 0 := h.q.hγ.ne'
  have hρhat : h.ρhat ≠ 0 := h.hρhat.ne'
  have hfac_ne : (1 + h.q.β) *
      (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) - hhpA h) +
      2 * h.q.γ * h.q.σ ≠ 0 := (hhpTauswSimplified_denom_factor_pos h).ne'
  have hden_ne : hhpIIW1 h * hhpB h + hhpIIW3 h ≠ 0 :=
    (hhpII_W1_mul_B_add_W3_neg h).ne
  simp only [hhpTauswSimplified]
  have hid : hhpIIW1 h * hhpB h + hhpIIW3 h =
      -(h.ρhat / (2 * h.q.γ)) * ((1 + h.q.β) *
        (Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) - hhpA h) +
        2 * h.q.γ * h.q.σ) := by
    simp only [hhpIIW1, hhpIIW3, hhpB, hhpA]
    field_simp
    ring
  rw [hid]
  field_simp
  ring

/-- Exact dimensional correspondence between `hhpTauswSimplified` (`eq:H-HP-tsw-simplfied1`) and
`hhpDimensionalTswSimplified` (`eq:H-HP-tsw-dim-simplified2`, lines 627–634) under
$t = (\epsilon k_1 c_0)^{-1}\tau$ and $q = \mathrm{nondimOfDimensional}(p)$. -/
theorem hhpDimensionalTswSimplified_eq (p : DimensionalParams) (h : HighHPParams)
    (hq : h.q = nondimOfDimensional p) :
    hhpDimensionalTswSimplified p = hhpTauswSimplified h / (h.q.ε * p.k₁ * p.c₀) := by
  have hk₁ : p.k₁ ≠ 0 := p.hk₁.ne'
  have hk₂ : p.k₂ ≠ 0 := p.hk₂.ne'
  have hk₃ : p.k₃ ≠ 0 := p.hk₃.ne'
  have hp₀ : p.p₀ ≠ 0 := p.hp₀.ne'
  have hc₀ : p.c₀ ≠ 0 := p.hc₀.ne'
  have hn₀ : totalIodine p ≠ 0 := (totalIodine_pos p).ne'
  have hε : h.q.ε ≠ 0 := h.q.hε.ne'
  have hρhat : h.ρhat ≠ 0 := h.hρhat.ne'
  have hε_pos : 0 < h.q.ε := h.q.hε
  have hσ : h.q.σ = totalIodine p / p.c₀ := by rw [hq, nondimOfDimensional_σ]
  have hβ : h.q.β = p.k₄ / p.k₂ := by rw [hq, nondimOfDimensional_β]
  have hφ : h.q.φ = p.ι₀ / totalIodine p := by rw [hq, nondimOfDimensional_φ]
  have hε2 : h.q.ε ^ 2 = p.k₂ / p.k₁ := by rw [hq, nondimOfDimensional_ε_sq]
  have hεγ : h.q.ε * h.q.γ = p.k₃ / p.k₁ := by rw [hq, nondimOfDimensional_ε_mul_γ]
  have hρhat_eq : h.ρhat = h.q.ε * p.p₀ / p.c₀ := by
    have hρ : h.q.ρ = p.p₀ / p.c₀ := by rw [hq, nondimOfDimensional_ρ]
    rw [h.hρ_eq] at hρ
    calc
      h.ρhat = h.q.ε * (h.q.ε⁻¹ * h.ρhat) := by field_simp
      _ = h.q.ε * (p.p₀ / p.c₀) := by rw [hρ]
      _ = h.q.ε * p.p₀ / p.c₀ := by ring
  have hγ_eq : h.q.γ = p.k₃ / (h.q.ε * p.k₁) := by
    calc
      h.q.γ = (h.q.ε * h.q.γ) / h.q.ε := by field_simp
      _ = (p.k₃ / p.k₁) / h.q.ε := by rw [hεγ]
      _ = p.k₃ / (h.q.ε * p.k₁) := by ring
  have hk₂_eq : p.k₂ = h.q.ε ^ 2 * p.k₁ := by
    rw [hε2]
    field_simp
  let s := totalIodine p / (h.q.ε * p.k₁ * p.c₀)
  have hs_pos : 0 < s :=
    div_pos (totalIodine_pos p) (mul_pos (mul_pos hε_pos p.hk₁) p.hc₀)
  let D := ((p.k₂ + p.k₄) * p.p₀ / totalIodine p + p.k₃) ^ 2 -
    4 * p.k₂ * p.k₃ * p.p₀ / totalIodine p
  have ha_scale : hhpA h = s * ((p.k₂ + p.k₄) * p.p₀ / totalIodine p + p.k₃) := by
    simp only [hhpA, s]
    rw [hρhat_eq, hβ, hγ_eq, hσ, hk₂_eq]
    field_simp
    ring
  have hdisc_scale : (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat = s ^ 2 * D := by
    rw [ha_scale]
    simp only [D, s]
    rw [hγ_eq, hσ, hρhat_eq, hk₂_eq]
    field_simp
  have hsqrt_scale :
      Real.sqrt ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) = s * Real.sqrt D := by
    rw [hdisc_scale, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
  simp only [hhpDimensionalTswSimplified, hhpTauswSimplified]
  rw [hsqrt_scale, ha_scale]
  change 2 * p.k₃ * (p.c₀ - totalIodine p * (p.ι₀ / totalIodine p)) / (totalIodine p * p.p₀) *
      ((p.k₂ + p.k₄) *
        (Real.sqrt D - (p.k₂ + p.k₄) * p.p₀ / totalIodine p - p.k₃) +
        2 * p.k₂ * p.k₃)⁻¹ =
    2 * h.q.γ * (1 - h.q.σ * h.q.φ) /
      (h.ρhat * ((1 + h.q.β) *
        (s * Real.sqrt D - s * ((p.k₂ + p.k₄) * p.p₀ / totalIodine p + p.k₃)) +
        2 * h.q.γ * h.q.σ)) / (h.q.ε * p.k₁ * p.c₀)
  generalize Real.sqrt D = r
  dsimp only [s]
  rw [hγ_eq, hσ, hφ, hβ, hρhat_eq, hk₂_eq]
  field_simp
  congr 1
  ring

end Papers.arxiv_2408_04108
