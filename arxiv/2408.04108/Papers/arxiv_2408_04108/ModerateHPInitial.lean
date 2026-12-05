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

public import Papers.arxiv_2408_04108.ModelFormulation
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Vitamin C Clock Reaction: Moderate Hydrogen Peroxide Regime (Regions I, Ia, and II)

Formalizes Sections 3.1--3.3 (`Model M-HP: moderate hydrogen peroxide`, Regions I, Ia, and II)
of Alsaleh, Smith, and Jabbari, *"Mathematical modelling of the vitamin C clock reaction: a study
of two kinetic regimes"* (`arXiv:2408.04108`, `Author_tex.tex`),
covering:
- The M-HP rescaling $Q = \epsilon \tilde{Q}$ (`eq:M-HPrscl`).
- Region I (`sec:M-HP-I`): leading-order ODE system (`eq:M-HP-I-a`--`d`), conservation relation
  $C_0 = \sigma(I_0 - \phi) + 1$ (`eq:M-HP-C0`), closed-form solution (`eq:M-HP-I0`), and
  long-time limits $I_0(t) \to 0$, $C_0(t) \to 1 - \sigma\phi$.
- Region Ia (`eq:M-HP-Ia`): timescale $\tau = \epsilon t$, $I = \epsilon^2 \tilde{I}$, exact
  rescaled system equivalence (`mhpRescaled_iff_mhpIaRescaled`), leading-order DAE system
  (`eq:M-HP-Ia-leading-a`--`d`), closed-form solution (`eq:M-HP-Ia-PCsol`, `eq:M-HP-Ia-Q0sol`),
  and quasi-equilibrium limits as $\tau \to \infty$.
- Region II (`eq:M-HP-II`): induction timescale $T = \epsilon^2 t$, exact rescaled system
  equivalence (`mhpRescaled_iff_mhpIIRescaled`), leading-order DAE system (`eq:M-HP-II-a`--`d`),
  closed-form solution (`eq:M-HP-II_summary-c`), and dimensionless and dimensional switchover times
  $T_{sw}$ (`eq:M-HP-Tsw-nondim`) and $t_{sw}^{\mathrm{M\text{-}HP}}$ (`eq:M-HP-tsw`).

## Main declarations

- `MHPRescaledTrajectory`, `IsMHPRescaledSol`, `dimensionlessOfMHPRescaled`: M-HP rescaled
  trajectory and ODE system (`eq:M-HPrscl`).
- `IsMHPIOrder0`, `mhpI_P0`, `mhpI_Qtilde0`, `mhpI_I0`, `mhpI_C0`, `mhpI_conservation`,
  `mhpI_solves_leading_ode`, `mhpI_tendsto_atTop`: Region I leading-order dynamics.
- `IsMHPIaRescaledSol`, `mhpRescaled_iff_mhpIaRescaled`, `IsMHPIaOrder0`, `mhpIa_P0`, `mhpIa_C0`,
  `mhpIa_Qtilde0`, `mhpIa_Itilde0`, `mhpIa_solves_leading_ode`, `mhpIa_tendsto_atTop`: Region Ia
  rescaling and leading-order quasi-equilibrium evolution.
- `IsMHPIIRescaledSol`, `mhpRescaled_iff_mhpIIRescaled`, `IsMHPIIOrder0`, `mhpII_P0`,
  `mhpII_Qtilde0`, `mhpII_C0`, `mhpII_Itilde0`, `mhpII_solves_leading_ode`, `mhpTsw`,
  `mhpDimensionalTsw`, `mhpII_C0_eq_zero_iff`, `mhpDimensionalTsw_eq`: Region II induction period
  and switchover time formulae.

## Source correspondence

- `Author_tex.tex`, Sections 3--3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04108

open Filter Topology

private lemma hasDerivAt_scale_iff {f : ℝ → ℝ} {c ω : ℝ} (hc : c ≠ 0) (hω : ω ≠ 0)
    (rhs : ℝ → ℝ) :
    (∀ t, HasDerivAt (fun s ↦ c * f (ω * s)) (c * ω * rhs (ω * t)) t) ↔
      (∀ T, HasDerivAt f (rhs T) T) := by
  have htime : ∀ t, HasDerivAt (fun s ↦ ω * s) ω t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul ω
  constructor
  · intro h T
    have h1 := ((h (T / ω)).comp T ((hasDerivAt_id T).div_const ω)).const_mul c⁻¹
    convert h1 using 1
    · ext s
      dsimp
      rw [mul_div_cancel₀ s hω, inv_mul_cancel_left₀ hc]
    · rw [mul_div_cancel₀ T hω]
      field_simp
  · intro h t
    have h1 := ((h (ω * t)).comp t (htime t)).const_mul c
    convert h1 using 1
    · rfl
    · ring

/-! ### M-HP Rescaled System (`eq:M-HPrscl`) -/

/-- Four-species concentration trajectory $(P, \tilde{Q}, C, I)$ under the M-HP rescaling
$Q = \epsilon \tilde{Q}$ (`eq:M-HPrscl`). -/
@[ext]
structure MHPRescaledTrajectory where
  /-- Dimensionless hydrogen peroxide concentration $P(t)$. -/
  P : ℝ → ℝ
  /-- Rescaled hypoiodous acid concentration $\tilde{Q}(t) = Q(t)/\epsilon$. -/
  Qtilde : ℝ → ℝ
  /-- Dimensionless vitamin C concentration $C(t)$. -/
  C : ℝ → ℝ
  /-- Dimensionless molecular iodine concentration $I(t)$. -/
  I : ℝ → ℝ

/-- Predicate stating that `traj` is a global solution of the M-HP rescaled ODE system
(`eq:M-HPrscl`) with initial conditions $P(0) = 1$, $\tilde{Q}(0) = 0$, $C(0) = 1$, and
$I(0) = \phi$ (`eq:nondim_init`). -/
def IsMHPRescaledSol (q : DimensionlessParams) (traj : MHPRescaledTrajectory) : Prop :=
  (∀ t, HasDerivAt traj.P
      (-q.ε ^ 2 * q.σ * (1 - q.ε * traj.Qtilde t - 2 * traj.I t) * traj.P t -
        q.ε ^ 3 * q.β * q.σ * traj.Qtilde t * traj.P t) t) ∧
  (∀ t, HasDerivAt traj.Qtilde
      (q.ε * q.ρ * (1 - q.ε * traj.Qtilde t - 2 * traj.I t) * traj.P t -
        q.ε * q.γ * q.σ * (1 - q.ε * traj.Qtilde t - 2 * traj.I t) * traj.Qtilde t -
        q.ε ^ 2 * q.β * q.ρ * traj.Qtilde t * traj.P t) t) ∧
  (∀ t, HasDerivAt traj.C (-q.σ * traj.I t * traj.C t) t) ∧
  (∀ t, HasDerivAt traj.I
      (q.ε ^ 2 * q.γ * q.σ * (1 - q.ε * traj.Qtilde t - 2 * traj.I t) * traj.Qtilde t -
        traj.I t * traj.C t) t) ∧
  traj.P 0 = 1 ∧ traj.Qtilde 0 = 0 ∧ traj.C 0 = 1 ∧ traj.I 0 = q.φ

/-- Map an M-HP rescaled trajectory $(P, \tilde{Q}, C, I)$ to the dimensionless trajectory
$(P, \epsilon \tilde{Q}, C, I)$ (`eq:M-HPrscl`). -/
@[expose] def dimensionlessOfMHPRescaled (q : DimensionlessParams)
    (traj : MHPRescaledTrajectory) : ReducedTrajectory where
  P := traj.P
  Q := fun t ↦ q.ε * traj.Qtilde t
  C := traj.C
  I := traj.I

/-- Exact equivalence between solutions of the dimensionless ODE system (`eq:5fullmodelnond`) and
the M-HP rescaled ODE system (`eq:M-HPrscl`) under $Q = \epsilon\tilde{Q}$. -/
theorem dimensionless_iff_mhpRescaled (q : DimensionlessParams) (traj : MHPRescaledTrajectory) :
    IsDimensionlessSol q (dimensionlessOfMHPRescaled q traj) ↔ IsMHPRescaledSol q traj := by
  rw [isDimensionlessSol_iff]
  have hε : q.ε ≠ 0 := q.hε.ne'
  constructor
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨?_, ?_, hC, ?_, hP0, ?_, hC0, hI0⟩
    · intro t
      refine (hP t).congr_deriv ?_
      simp only [dimensionlessOfMHPRescaled]
      ring
    · intro t
      have h1 := (hQ t).const_mul q.ε⁻¹
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [dimensionlessOfMHPRescaled]
        rw [inv_mul_cancel_left₀ hε]
      · simp only [dimensionlessOfMHPRescaled]
        field_simp
    · intro t
      refine (hI t).congr_deriv ?_
      simp only [dimensionlessOfMHPRescaled]
      ring
    · simp only [dimensionlessOfMHPRescaled] at hQ0
      exact mul_left_cancel₀ hε (hQ0.trans (mul_zero _).symm)
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨?_, ?_, hC, ?_, hP0, ?_, hC0, hI0⟩
    · intro t
      refine (hP t).congr_deriv ?_
      simp only [dimensionlessOfMHPRescaled]
      ring
    · intro t
      refine ((hQ t).const_mul q.ε).congr_deriv ?_
      simp only [dimensionlessOfMHPRescaled]
      ring
    · intro t
      refine (hI t).congr_deriv ?_
      simp only [dimensionlessOfMHPRescaled]
      ring
    · simp only [dimensionlessOfMHPRescaled]
      rw [hQ0, mul_zero]

/-! ### Region I: Initial Adjustment (`sec:M-HP-I`) -/

/-- Predicate stating that `traj` solves the leading-order Region I ODE system
(`eq:M-HP-I-a`--`eq:M-HP-I-d`) with initial conditions $P_0(0) = 1$, $\tilde{Q}_0(0) = 0$,
$C_0(0) = 1$, and $I_0(0) = \phi$. -/
def IsMHPIOrder0 (q : DimensionlessParams) (traj : MHPRescaledTrajectory) : Prop :=
  (∀ t, HasDerivAt traj.P 0 t) ∧
  (∀ t, HasDerivAt traj.Qtilde 0 t) ∧
  (∀ t, HasDerivAt traj.C (-q.σ * traj.I t * traj.C t) t) ∧
  (∀ t, HasDerivAt traj.I (-traj.I t * traj.C t) t) ∧
  traj.P 0 = 1 ∧ traj.Qtilde 0 = 0 ∧ traj.C 0 = 1 ∧ traj.I 0 = q.φ

/-- Conservation relation $C_0(t) = \sigma(I_0(t) - \phi) + 1$ (`eq:M-HP-C0`) along any solution
of the leading-order Region I system. -/
theorem mhpI_conservation {q : DimensionlessParams} {traj : MHPRescaledTrajectory}
    (hsol : IsMHPIOrder0 q traj) (t : ℝ) :
    traj.C t = q.σ * (traj.I t - q.φ) + 1 := by
  obtain ⟨_, _, hC, hI, _, _, hC0, hI0⟩ := hsol
  let inv : ℝ → ℝ := fun s ↦ traj.C s - q.σ * traj.I s
  have hderiv : ∀ s, HasDerivAt inv 0 s := by
    intro s
    have hsub := (hC s).sub ((hI s).const_mul q.σ)
    have hzero : -q.σ * traj.I s * traj.C s - q.σ * (-traj.I s * traj.C s) = 0 := by ring
    rwa [hzero] at hsub
  have hconst : inv t = inv 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  dsimp [inv] at hconst
  rw [hC0, hI0] at hconst
  linarith

/-- Leading-order Region I hydrogen peroxide concentration $P_0(t) = 1$. -/
@[expose] def mhpI_P0 (_q : DimensionlessParams) (_t : ℝ) : ℝ := 1

/-- Leading-order Region I rescaled hypoiodous acid concentration $\tilde{Q}_0(t) = 0$. -/
@[expose] def mhpI_Qtilde0 (_q : DimensionlessParams) (_t : ℝ) : ℝ := 0

/-- Leading-order Region I molecular iodine concentration
$I_0(t) = \frac{\phi(1 - \sigma\phi)e^{-(1 - \sigma\phi)t}}{1 - \sigma\phi e^{-(1 - \sigma\phi)t}}$
(`eq:M-HP-I0`). -/
@[expose] noncomputable def mhpI_I0 (q : DimensionlessParams) (t : ℝ) : ℝ :=
  q.φ * (1 - q.σ * q.φ) * Real.exp (-(1 - q.σ * q.φ) * t) /
    (1 - q.σ * q.φ * Real.exp (-(1 - q.σ * q.φ) * t))

lemma mhpI_I0_def (q : DimensionlessParams) (t : ℝ) :
    mhpI_I0 q t =
      q.φ * (1 - q.σ * q.φ) * Real.exp (-(1 - q.σ * q.φ) * t) /
        (1 - q.σ * q.φ * Real.exp (-(1 - q.σ * q.φ) * t)) := rfl

/-- Leading-order Region I vitamin C concentration
$C_0(t) = \sigma(I_0(t) - \phi) + 1$ (`eq:M-HP-C0`, line 220). -/
@[expose] noncomputable def mhpI_C0 (q : DimensionlessParams) (t : ℝ) : ℝ :=
  q.σ * (mhpI_I0 q t - q.φ) + 1

/-- Expanded form of $C_0(t)$ matching line 220 of `Author_tex.tex`. -/
lemma mhpI_C0_eq_expanded (q : DimensionlessParams) (t : ℝ) :
    mhpI_C0 q t =
      q.σ * q.φ * (1 - q.σ * q.φ) * Real.exp (-(1 - q.σ * q.φ) * t) /
        (1 - q.σ * q.φ * Real.exp (-(1 - q.σ * q.φ) * t)) + (1 - q.σ * q.φ) := by
  rw [mhpI_C0, mhpI_I0]
  ring

/-- Positivity of the denominator $1 - \sigma\phi e^{-(1 - \sigma\phi)t}$ for $t \ge 0$ when
$\sigma\phi < 1$. -/
lemma mhpI_denom_pos {q : DimensionlessParams} (hσφ : q.σ * q.φ < 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 - q.σ * q.φ * Real.exp (-(1 - q.σ * q.φ) * t) := by
  have ha : 0 < 1 - q.σ * q.φ := sub_pos.mpr hσφ
  have hexp : Real.exp (-(1 - q.σ * q.φ) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hprod : q.σ * q.φ * Real.exp (-(1 - q.σ * q.φ) * t) ≤ q.σ * q.φ :=
    mul_le_of_le_one_right (mul_pos q.hσ q.hφ).le hexp
  linarith

/-- Nonnegativity and exponential upper bound $0 \le I_0(t) \le \phi e^{-(1 - \sigma\phi)t}$
for $t \ge 0$ when $\sigma\phi < 1$. -/
lemma mhpI_I0_bounds {q : DimensionlessParams} (hσφ : q.σ * q.φ < 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ mhpI_I0 q t ∧ mhpI_I0 q t ≤ q.φ * Real.exp (-(1 - q.σ * q.φ) * t) := by
  have ha : 0 < 1 - q.σ * q.φ := sub_pos.mpr hσφ
  have hden_pos : 0 < 1 - q.σ * q.φ * Real.exp (-(1 - q.σ * q.φ) * t) := mhpI_denom_pos hσφ ht
  have hexp_le : Real.exp (-(1 - q.σ * q.φ) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hden_ge : 1 - q.σ * q.φ ≤ 1 - q.σ * q.φ * Real.exp (-(1 - q.σ * q.φ) * t) := by
    nlinarith [mul_pos q.hσ q.hφ]
  rw [mhpI_I0_def]
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg q.hφ.le ha.le) (Real.exp_pos _).le) hden_pos.le, ?_⟩
  calc q.φ * (1 - q.σ * q.φ) * Real.exp (-(1 - q.σ * q.φ) * t) /
        (1 - q.σ * q.φ * Real.exp (-(1 - q.σ * q.φ) * t))
      ≤ q.φ * (1 - q.σ * q.φ) * Real.exp (-(1 - q.σ * q.φ) * t) / (1 - q.σ * q.φ) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg q.hφ.le ha.le) (Real.exp_pos _).le) ha hden_ge
    _ = q.φ * Real.exp (-(1 - q.σ * q.φ) * t) := by
        have ha' : 1 - q.σ * q.φ ≠ 0 := ha.ne'
        rw [mul_comm (q.φ * (1 - q.σ * q.φ)), mul_div_assoc,
          mul_div_cancel_right₀ q.φ ha', mul_comm]

private lemma mhpI_I0_hasDerivAt_of_ne {q : DimensionlessParams} {t : ℝ}
    (hden : 1 - q.σ * q.φ * Real.exp (-(1 - q.σ * q.φ) * t) ≠ 0) :
    HasDerivAt (mhpI_I0 q) (-mhpI_I0 q t * mhpI_C0 q t) t := by
  set a := 1 - q.σ * q.φ
  set b := q.σ * q.φ
  have hexp : HasDerivAt (fun s ↦ Real.exp (-a * s)) (Real.exp (-a * t) * -a) t := by
    have hlin : HasDerivAt (fun s ↦ -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    exact (Real.hasDerivAt_exp (-a * t)).comp t hlin
  have hnum : HasDerivAt (fun s ↦ q.φ * a * Real.exp (-a * s))
      (q.φ * a * (Real.exp (-a * t) * -a)) t :=
    hexp.const_mul (q.φ * a)
  have hden' : HasDerivAt (fun s ↦ 1 - b * Real.exp (-a * s))
      (0 - b * (Real.exp (-a * t) * -a)) t :=
    (hasDerivAt_const t 1).sub (hexp.const_mul b)
  have hquot := hnum.div hden' hden
  convert hquot using 1
  · ext s
    rw [mhpI_I0]
    rfl
  · simp only [mhpI_I0, mhpI_C0, a, b] at hden ⊢
    generalize Real.exp (-(1 - q.σ * q.φ) * t) = E at hden ⊢
    rw [mul_comm q.σ q.φ] at hden
    field_simp
    ring

/-- The closed-form expressions `(mhpI_P0, mhpI_Qtilde0, mhpI_C0, mhpI_I0)` (`eq:M-HP-I0`) satisfy
the leading-order Region I ODE system (`eq:M-HP-I-a`--`d`) on $[0, \infty)$ together with the
initial conditions at $t = 0$. -/
theorem mhpI_solves_leading_ode {q : DimensionlessParams} (hσφ : q.σ * q.φ < 1) :
    (∀ t, 0 ≤ t → HasDerivAt (mhpI_P0 q) 0 t) ∧
    (∀ t, 0 ≤ t → HasDerivAt (mhpI_Qtilde0 q) 0 t) ∧
    (∀ t, 0 ≤ t → HasDerivAt (mhpI_C0 q) (-q.σ * mhpI_I0 q t * mhpI_C0 q t) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt (mhpI_I0 q) (-mhpI_I0 q t * mhpI_C0 q t) t) ∧
    mhpI_P0 q 0 = 1 ∧ mhpI_Qtilde0 q 0 = 0 ∧ mhpI_C0 q 0 = 1 ∧ mhpI_I0 q 0 = q.φ := by
  have ha : 1 - q.σ * q.φ ≠ 0 := (sub_pos.mpr hσφ).ne'
  have hI0 : mhpI_I0 q 0 = q.φ := by
    rw [mhpI_I0, mul_zero, Real.exp_zero, mul_one, mul_one]
    exact mul_div_cancel_right₀ q.φ ha
  have hC0 : mhpI_C0 q 0 = 1 := by
    rw [mhpI_C0, hI0]
    ring
  refine ⟨fun t _ ↦ hasDerivAt_const t (1 : ℝ), fun t _ ↦ hasDerivAt_const t (0 : ℝ),
    ?_, ?_, rfl, rfl, hC0, hI0⟩
  · intro t ht
    have hI := mhpI_I0_hasDerivAt_of_ne (mhpI_denom_pos hσφ ht).ne'
    have hC := ((hI.sub_const q.φ).const_mul q.σ).add_const 1
    convert hC using 1
    · ext s
      rw [mhpI_C0]
    · ring
  · intro t ht
    exact mhpI_I0_hasDerivAt_of_ne (mhpI_denom_pos hσφ ht).ne'

/-- Long-time limits of the Region I leading-order solution (`line 222`): $I_0(t) \to 0$ and
$C_0(t) \to 1 - \sigma\phi$ as $t \to \infty$ under $\sigma\phi < 1$. -/
theorem mhpI_tendsto_atTop {q : DimensionlessParams} (hσφ : q.σ * q.φ < 1) :
    Tendsto (mhpI_I0 q) atTop (nhds 0) ∧
    Tendsto (mhpI_C0 q) atTop (nhds (1 - q.σ * q.φ)) := by
  have ha : -(1 - q.σ * q.φ) < 0 := by linarith
  have hexp : Tendsto (fun t ↦ Real.exp (-(1 - q.σ * q.φ) * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  have hnum : Tendsto (fun t ↦ q.φ * (1 - q.σ * q.φ) * Real.exp (-(1 - q.σ * q.φ) * t))
      atTop (nhds 0) := by
    simpa using hexp.const_mul (q.φ * (1 - q.σ * q.φ))
  have hden : Tendsto (fun t ↦ 1 - q.σ * q.φ * Real.exp (-(1 - q.σ * q.φ) * t))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hexp.const_mul (q.σ * q.φ))
  have hI : Tendsto (mhpI_I0 q) atTop (nhds 0) := by
    have hdiv := hnum.div hden one_ne_zero
    convert hdiv using 1
    · ext t
      rw [mhpI_I0]
      rfl
    · simp
  have hC : Tendsto (mhpI_C0 q) atTop (nhds (1 - q.σ * q.φ)) := by
    have h1 := ((hI.sub (tendsto_const_nhds (x := q.φ))).const_mul q.σ).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    convert h1 using 1
    · ext t
      rw [mhpI_C0]
    · congr 1; ring
  exact ⟨hI, hC⟩

/-! ### Region Ia: Quasi-Equilibrium Established for $Q$ (`eq:M-HP-Ia`) -/

/-- Predicate stating that `traj` (with fields $(P, \tilde{Q}, C, \tilde{I})$ as functions of
$\tau = \epsilon t$) solves the Region Ia rescaled ODE system (`eq:M-HP-Ia`, lines 230--235)
with initial conditions $P(0) = 1$, $\tilde{Q}(0) = 0$, $C(0) = 1$, and
$\tilde{I}(0) = \phi / \epsilon^2$. -/
def IsMHPIaRescaledSol (q : DimensionlessParams) (traj : MHPRescaledTrajectory) : Prop :=
  (∀ τ, HasDerivAt traj.P
      (-q.ε * q.σ * (1 - q.ε * traj.Qtilde τ - 2 * q.ε ^ 2 * traj.I τ) * traj.P τ -
        q.ε ^ 2 * q.β * q.σ * traj.Qtilde τ * traj.P τ) τ) ∧
  (∀ τ, HasDerivAt traj.Qtilde
      (q.ρ * (1 - q.ε * traj.Qtilde τ - 2 * q.ε ^ 2 * traj.I τ) * traj.P τ -
        q.γ * q.σ * (1 - q.ε * traj.Qtilde τ - 2 * q.ε ^ 2 * traj.I τ) * traj.Qtilde τ -
        q.ε * q.β * q.ρ * traj.Qtilde τ * traj.P τ) τ) ∧
  (∀ τ, HasDerivAt traj.C (-q.ε * q.σ * traj.I τ * traj.C τ) τ) ∧
  (∀ τ, HasDerivAt (fun s ↦ q.ε * traj.I s)
      (q.γ * q.σ * (1 - q.ε * traj.Qtilde τ - 2 * q.ε ^ 2 * traj.I τ) * traj.Qtilde τ -
        traj.I τ * traj.C τ) τ) ∧
  traj.P 0 = 1 ∧ traj.Qtilde 0 = 0 ∧ traj.C 0 = 1 ∧ traj.I 0 = q.φ / q.ε ^ 2

/-- Map a Region Ia trajectory $(P(\tau), \tilde{Q}(\tau), C(\tau), \tilde{I}(\tau))$ in
$\tau = \epsilon t$ to an M-HP rescaled trajectory $(P(t), \tilde{Q}(t), C(t), I(t))$ via
$I(t) = \epsilon^2 \tilde{I}(\epsilon t)$. -/
@[expose] def mhpRescaledOfMHPIa (q : DimensionlessParams)
    (ia : MHPRescaledTrajectory) : MHPRescaledTrajectory where
  P := fun t ↦ ia.P (q.ε * t)
  Qtilde := fun t ↦ ia.Qtilde (q.ε * t)
  C := fun t ↦ ia.C (q.ε * t)
  I := fun t ↦ q.ε ^ 2 * ia.I (q.ε * t)

/-- Exact equivalence between solutions of the M-HP rescaled system (`eq:M-HPrscl`) and the
Region Ia rescaled system (`eq:M-HP-Ia`, lines 230--235) under $\tau = \epsilon t$ and
$I = \epsilon^2 \tilde{I}$. -/
theorem mhpRescaled_iff_mhpIaRescaled (q : DimensionlessParams) (ia : MHPRescaledTrajectory) :
    IsMHPRescaledSol q (mhpRescaledOfMHPIa q ia) ↔ IsMHPIaRescaledSol q ia := by
  have hε : q.ε ≠ 0 := q.hε.ne'
  have hP := hasDerivAt_scale_iff (f := ia.P) one_ne_zero hε
    (fun τ ↦ -q.ε * q.σ * (1 - q.ε * ia.Qtilde τ - 2 * q.ε ^ 2 * ia.I τ) * ia.P τ -
      q.ε ^ 2 * q.β * q.σ * ia.Qtilde τ * ia.P τ)
  have hQ := hasDerivAt_scale_iff (f := ia.Qtilde) one_ne_zero hε
    (fun τ ↦ q.ρ * (1 - q.ε * ia.Qtilde τ - 2 * q.ε ^ 2 * ia.I τ) * ia.P τ -
      q.γ * q.σ * (1 - q.ε * ia.Qtilde τ - 2 * q.ε ^ 2 * ia.I τ) * ia.Qtilde τ -
      q.ε * q.β * q.ρ * ia.Qtilde τ * ia.P τ)
  have hC := hasDerivAt_scale_iff (f := ia.C) one_ne_zero hε
    (fun τ ↦ -q.ε * q.σ * ia.I τ * ia.C τ)
  have hI := hasDerivAt_scale_iff (f := fun s ↦ q.ε * ia.I s) hε hε
    (fun τ ↦ q.γ * q.σ * (1 - q.ε * ia.Qtilde τ - 2 * q.ε ^ 2 * ia.I τ) * ia.Qtilde τ -
      ia.I τ * ia.C τ)
  simp only [IsMHPRescaledSol, IsMHPIaRescaledSol, mhpRescaledOfMHPIa, mul_zero]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))))))
  · convert hP using 3 with t
    · ext s; ring
    · ring
  · convert hQ using 3 with t
    · ext s; ring
    · ring
  · convert hC using 3 with t
    · ext s; ring
    · ring
  · convert hI using 3 with t
    · ext s; ring
    · ring
  · rw [eq_div_iff (pow_ne_zero 2 hε), mul_comm]

/-- Predicate stating that `traj` (with fields $(P_0, \tilde{Q}_0, C_0, \tilde{I}_0)$) solves the
leading-order Region Ia differential-algebraic system (`eq:M-HP-Ia-leading-a`--`d`) with matching
conditions $P_0(0) = 1$, $\tilde{Q}_0(0) = 0$, $C_0(0) = 1 - \sigma\phi$, and
$\tilde{I}_0(0) = 0$. -/
def IsMHPIaOrder0 (q : DimensionlessParams) (traj : MHPRescaledTrajectory) : Prop :=
  (∀ τ, HasDerivAt traj.P 0 τ) ∧
  (∀ τ, HasDerivAt traj.Qtilde (q.ρ * traj.P τ - q.γ * q.σ * traj.Qtilde τ) τ) ∧
  (∀ τ, HasDerivAt traj.C 0 τ) ∧
  (∀ τ, 0 = q.γ * q.σ * traj.Qtilde τ - traj.I τ * traj.C τ) ∧
  traj.P 0 = 1 ∧ traj.Qtilde 0 = 0 ∧ traj.C 0 = 1 - q.σ * q.φ ∧ traj.I 0 = 0

/-- Leading-order Region Ia hydrogen peroxide concentration $P_0(\tau) = 1$
(`eq:M-HP-Ia-PCsol`). -/
@[expose] def mhpIa_P0 (_q : DimensionlessParams) (_τ : ℝ) : ℝ := 1

/-- Leading-order Region Ia vitamin C concentration $C_0(\tau) = 1 - \sigma\phi$
(`eq:M-HP-Ia-PCsol`). -/
@[expose] def mhpIa_C0 (q : DimensionlessParams) (_τ : ℝ) : ℝ := 1 - q.σ * q.φ

/-- Leading-order Region Ia rescaled hypoiodous acid concentration
$\tilde{Q}_0(\tau) = \frac{\rho}{\gamma\sigma}(1 - e^{-\gamma\sigma\tau})$
(`eq:M-HP-Ia-Q0sol`). -/
@[expose] noncomputable def mhpIa_Qtilde0 (q : DimensionlessParams) (τ : ℝ) : ℝ :=
  q.ρ / (q.γ * q.σ) * (1 - Real.exp (-q.γ * q.σ * τ))

/-- Leading-order Region Ia rescaled molecular iodine concentration
$\tilde{I}_0(\tau) = \frac{\rho}{1 - \sigma\phi}(1 - e^{-\gamma\sigma\tau})$
(line 260). -/
@[expose] noncomputable def mhpIa_Itilde0 (q : DimensionlessParams) (τ : ℝ) : ℝ :=
  q.ρ / (1 - q.σ * q.φ) * (1 - Real.exp (-q.γ * q.σ * τ))

/-- The closed-form Region Ia functions (`eq:M-HP-Ia-PCsol`, `eq:M-HP-Ia-Q0sol`, line 260) solve
the leading-order Region Ia differential-algebraic system (`eq:M-HP-Ia-leading-a`--`d`) under
$\sigma\phi < 1$. -/
theorem mhpIa_solves_leading_ode {q : DimensionlessParams} (hσφ : q.σ * q.φ < 1) :
    IsMHPIaOrder0 q
      { P := mhpIa_P0 q
        Qtilde := mhpIa_Qtilde0 q
        C := mhpIa_C0 q
        I := mhpIa_Itilde0 q } := by
  have hγ : q.γ ≠ 0 := q.hγ.ne'
  have hσ : q.σ ≠ 0 := q.hσ.ne'
  have ha : 1 - q.σ * q.φ ≠ 0 := (sub_pos.mpr hσφ).ne'
  refine ⟨fun τ ↦ hasDerivAt_const τ (1 : ℝ), ?_, fun τ ↦ hasDerivAt_const τ (1 - q.σ * q.φ),
    ?_, rfl, ?_, rfl, ?_⟩
  · intro τ
    have hlin : HasDerivAt (fun s ↦ -q.γ * q.σ * s) (-q.γ * q.σ) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-q.γ * q.σ)
    have hexp := (Real.hasDerivAt_exp (-q.γ * q.σ * τ)).comp τ hlin
    have hQ := ((hasDerivAt_const τ (1 : ℝ)).sub hexp).const_mul (q.ρ / (q.γ * q.σ))
    convert hQ using 1
    · ext s
      simp only [mhpIa_Qtilde0]
      rfl
    · simp only [mhpIa_P0, mhpIa_Qtilde0]
      field_simp
      ring
  · intro τ
    simp only [mhpIa_Qtilde0, mhpIa_Itilde0, mhpIa_C0]
    field_simp
    ring
  · simp only [mhpIa_Qtilde0, mul_zero, Real.exp_zero, sub_self, mul_zero]
  · simp only [mhpIa_Itilde0, mul_zero, Real.exp_zero, sub_self, mul_zero]

/-- Limiting quasi-equilibrium values in Region Ia (`line 264`):
$\tilde{Q}_0(\tau) \to \rho / (\gamma\sigma)$ and
$\tilde{I}_0(\tau) \to \rho / (1 - \sigma\phi)$ as $\tau \to \infty$. -/
theorem mhpIa_tendsto_atTop (q : DimensionlessParams) :
    Tendsto (mhpIa_Qtilde0 q) atTop (nhds (q.ρ / (q.γ * q.σ))) ∧
    Tendsto (mhpIa_Itilde0 q) atTop (nhds (q.ρ / (1 - q.σ * q.φ))) := by
  have hγσ : -q.γ * q.σ < 0 := by nlinarith [q.hγ, q.hσ]
  have hexp : Tendsto (fun τ ↦ Real.exp (-q.γ * q.σ * τ)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hγσ)
  have h1 : Tendsto (fun τ ↦ 1 - Real.exp (-q.γ * q.σ * τ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hexp
  refine ⟨?_, ?_⟩
  · convert h1.const_mul (q.ρ / (q.γ * q.σ)) using 1
    · ext τ
      rw [mhpIa_Qtilde0]
    · simp
  · convert h1.const_mul (q.ρ / (1 - q.σ * q.φ)) using 1
    · ext τ
      rw [mhpIa_Itilde0]
    · simp

/-! ### Region II: Induction Period (`eq:M-HP-II`) -/

/-- Predicate stating that `traj` (with fields $(P, \tilde{Q}, C, \tilde{I})$ as functions of
$T = \epsilon^2 t$) solves the Region II rescaled ODE system (`eq:M-HP-II`, lines 270--277)
with initial conditions $P(0) = 1$, $\tilde{Q}(0) = 0$, $C(0) = 1$, and
$\tilde{I}(0) = \phi / \epsilon^2$. -/
def IsMHPIIRescaledSol (q : DimensionlessParams) (traj : MHPRescaledTrajectory) : Prop :=
  (∀ T, HasDerivAt traj.P
      (-q.σ * (1 - q.ε * traj.Qtilde T - 2 * q.ε ^ 2 * traj.I T) * traj.P T -
        q.ε * q.β * q.σ * traj.Qtilde T * traj.P T) T) ∧
  (∀ T, HasDerivAt (fun s ↦ q.ε * traj.Qtilde s)
      (q.ρ * (1 - q.ε * traj.Qtilde T - 2 * q.ε ^ 2 * traj.I T) * traj.P T -
        q.γ * q.σ * (1 - q.ε * traj.Qtilde T - 2 * q.ε ^ 2 * traj.I T) * traj.Qtilde T -
        q.ε * q.β * q.ρ * traj.Qtilde T * traj.P T) T) ∧
  (∀ T, HasDerivAt traj.C (-q.σ * traj.I T * traj.C T) T) ∧
  (∀ T, HasDerivAt (fun s ↦ q.ε ^ 2 * traj.I s)
      (q.γ * q.σ * (1 - q.ε * traj.Qtilde T - 2 * q.ε ^ 2 * traj.I T) * traj.Qtilde T -
        traj.I T * traj.C T) T) ∧
  traj.P 0 = 1 ∧ traj.Qtilde 0 = 0 ∧ traj.C 0 = 1 ∧ traj.I 0 = q.φ / q.ε ^ 2

/-- Map a Region II trajectory $(P(T), \tilde{Q}(T), C(T), \tilde{I}(T))$ in $T = \epsilon^2 t$
to an M-HP rescaled trajectory $(P(t), \tilde{Q}(t), C(t), I(t))$ via
$I(t) = \epsilon^2 \tilde{I}(\epsilon^2 t)$. -/
@[expose] def mhpRescaledOfMHPII (q : DimensionlessParams)
    (ii : MHPRescaledTrajectory) : MHPRescaledTrajectory where
  P := fun t ↦ ii.P (q.ε ^ 2 * t)
  Qtilde := fun t ↦ ii.Qtilde (q.ε ^ 2 * t)
  C := fun t ↦ ii.C (q.ε ^ 2 * t)
  I := fun t ↦ q.ε ^ 2 * ii.I (q.ε ^ 2 * t)

/-- Exact equivalence between solutions of the M-HP rescaled system (`eq:M-HPrscl`) and the
Region II rescaled system (`eq:M-HP-II`, lines 270--277) under $T = \epsilon^2 t$ and
$I = \epsilon^2 \tilde{I}$. -/
theorem mhpRescaled_iff_mhpIIRescaled (q : DimensionlessParams) (ii : MHPRescaledTrajectory) :
    IsMHPRescaledSol q (mhpRescaledOfMHPII q ii) ↔ IsMHPIIRescaledSol q ii := by
  have hε : q.ε ≠ 0 := q.hε.ne'
  have hε2 : q.ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have hP := hasDerivAt_scale_iff (f := ii.P) one_ne_zero hε2
    (fun T ↦ -q.σ * (1 - q.ε * ii.Qtilde T - 2 * q.ε ^ 2 * ii.I T) * ii.P T -
      q.ε * q.β * q.σ * ii.Qtilde T * ii.P T)
  have hQ := hasDerivAt_scale_iff (f := fun s ↦ q.ε * ii.Qtilde s) (inv_ne_zero hε) hε2
    (fun T ↦ q.ρ * (1 - q.ε * ii.Qtilde T - 2 * q.ε ^ 2 * ii.I T) * ii.P T -
      q.γ * q.σ * (1 - q.ε * ii.Qtilde T - 2 * q.ε ^ 2 * ii.I T) * ii.Qtilde T -
      q.ε * q.β * q.ρ * ii.Qtilde T * ii.P T)
  have hC := hasDerivAt_scale_iff (f := ii.C) one_ne_zero hε2
    (fun T ↦ -q.σ * ii.I T * ii.C T)
  have hI := hasDerivAt_scale_iff (f := fun s ↦ q.ε ^ 2 * ii.I s) one_ne_zero hε2
    (fun T ↦ q.γ * q.σ * (1 - q.ε * ii.Qtilde T - 2 * q.ε ^ 2 * ii.I T) * ii.Qtilde T -
      ii.I T * ii.C T)
  simp only [IsMHPRescaledSol, IsMHPIIRescaledSol, mhpRescaledOfMHPII, mul_zero]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))))))
  · convert hP using 3 with t
    · ext s; ring
    · ring
  · convert hQ using 3 with t
    · ext s; field_simp
    · field_simp
  · convert hC using 3 with t
    · ext s; ring
    · ring
  · convert hI using 3 with t
    · ext s; ring
    · ring
  · rw [eq_div_iff hε2, mul_comm]

/-- Predicate stating that `traj` (with fields $(P_0, \tilde{Q}_0, C_0, \tilde{I}_0)$) solves the
leading-order Region II differential-algebraic system (`eq:M-HP-II-a`--`d`) with matching
conditions $P_0(0) = 1$ and $C_0(0) = 1 - \sigma\phi$. -/
def IsMHPIIOrder0 (q : DimensionlessParams) (traj : MHPRescaledTrajectory) : Prop :=
  (∀ T, HasDerivAt traj.P (-q.σ * traj.P T) T) ∧
  (∀ T, 0 = q.ρ * traj.P T - q.γ * q.σ * traj.Qtilde T) ∧
  (∀ T, HasDerivAt traj.C (-q.σ * traj.I T * traj.C T) T) ∧
  (∀ T, 0 = q.γ * q.σ * traj.Qtilde T - traj.I T * traj.C T) ∧
  traj.P 0 = 1 ∧ traj.C 0 = 1 - q.σ * q.φ

/-- Leading-order Region II hydrogen peroxide concentration $P_0(T) = e^{-\sigma T}$
(line 290). -/
@[expose] noncomputable def mhpII_P0 (q : DimensionlessParams) (T : ℝ) : ℝ :=
  Real.exp (-q.σ * T)

/-- Leading-order Region II rescaled hypoiodous acid concentration
$\tilde{Q}_0(T) = \frac{\rho}{\gamma\sigma} e^{-\sigma T}$ (line 291). -/
@[expose] noncomputable def mhpII_Qtilde0 (q : DimensionlessParams) (T : ℝ) : ℝ :=
  q.ρ / (q.γ * q.σ) * Real.exp (-q.σ * T)

/-- Leading-order Region II vitamin C concentration
$C_0(T) = \rho e^{-\sigma T} + (1 - \sigma\phi - \rho)$ (`eq:M-HP-II_summary-c`). -/
@[expose] noncomputable def mhpII_C0 (q : DimensionlessParams) (T : ℝ) : ℝ :=
  q.ρ * Real.exp (-q.σ * T) + (1 - q.σ * q.φ - q.ρ)

/-- Leading-order Region II rescaled molecular iodine concentration
$\tilde{I}_0(T) = \frac{\rho e^{-\sigma T}}{\rho e^{-\sigma T} + (1 - \sigma\phi - \rho)}$
(line 293). -/
@[expose] noncomputable def mhpII_Itilde0 (q : DimensionlessParams) (T : ℝ) : ℝ :=
  q.ρ * Real.exp (-q.σ * T) / (q.ρ * Real.exp (-q.σ * T) + (1 - q.σ * q.φ - q.ρ))

/-- The closed-form Region II functions (`eq:M-HP-II_summary-c`, lines 290--293) solve the
leading-order Region II differential-algebraic system (`eq:M-HP-II-a`--`d`) wherever
$C_0(T) \ne 0$, and satisfy the matching conditions at $T = 0$. -/
theorem mhpII_solves_leading_ode (q : DimensionlessParams) :
    (∀ T, HasDerivAt (mhpII_P0 q) (-q.σ * mhpII_P0 q T) T) ∧
    (∀ T, 0 = q.ρ * mhpII_P0 q T - q.γ * q.σ * mhpII_Qtilde0 q T) ∧
    (∀ T, mhpII_C0 q T ≠ 0 →
      HasDerivAt (mhpII_C0 q) (-q.σ * mhpII_Itilde0 q T * mhpII_C0 q T) T) ∧
    (∀ T, mhpII_C0 q T ≠ 0 →
      0 = q.γ * q.σ * mhpII_Qtilde0 q T - mhpII_Itilde0 q T * mhpII_C0 q T) ∧
    mhpII_P0 q 0 = 1 ∧ mhpII_Qtilde0 q 0 = q.ρ / (q.γ * q.σ) ∧
    mhpII_C0 q 0 = 1 - q.σ * q.φ := by
  have hγ : q.γ ≠ 0 := q.hγ.ne'
  have hσ : q.σ ≠ 0 := q.hσ.ne'
  have hexp : ∀ T, HasDerivAt (fun s ↦ Real.exp (-q.σ * s)) (Real.exp (-q.σ * T) * -q.σ) T := by
    intro T
    have hlin : HasDerivAt (fun s ↦ -q.σ * s) (-q.σ) T := by
      simpa using (hasDerivAt_id T).const_mul (-q.σ)
    exact (Real.hasDerivAt_exp (-q.σ * T)).comp T hlin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T
    convert hexp T using 1
    · ext s
      rw [mhpII_P0]
    · rw [mhpII_P0]
      ring
  · intro T
    rw [mhpII_P0, mhpII_Qtilde0]
    field_simp
    ring
  · intro T hC
    have h1 := ((hexp T).const_mul q.ρ).add_const (1 - q.σ * q.φ - q.ρ)
    convert h1 using 1
    · ext s
      rw [mhpII_C0]
    · simp only [mhpII_C0, mhpII_Itilde0, neg_mul] at hC ⊢
      field_simp
  · intro T hC
    simp only [mhpII_Qtilde0, mhpII_Itilde0, mhpII_C0, neg_mul] at hC ⊢
    field_simp
    ring
  · rw [mhpII_P0, mul_zero, Real.exp_zero]
  · rw [mhpII_Qtilde0, mul_zero, Real.exp_zero, mul_one]
  · rw [mhpII_C0, mul_zero, Real.exp_zero]
    ring

/-- Initial value $\tilde{I}_0(0) = \rho / (1 - \sigma\phi)$ matching the Region Ia
quasi-equilibrium limit. -/
lemma mhpII_Itilde0_zero (q : DimensionlessParams) :
    mhpII_Itilde0 q 0 = q.ρ / (1 - q.σ * q.φ) := by
  rw [mhpII_Itilde0, mul_zero, Real.exp_zero]
  ring

/-- Dimensionless M-HP switchover time
$T_{sw} = \frac{1}{\sigma} \ln\left(\frac{\rho}{\rho + \sigma\phi - 1}\right)$
(`eq:M-HP-Tsw-nondim`). -/
@[expose] noncomputable def mhpTsw (q : DimensionlessParams) : ℝ :=
  (1 / q.σ) * Real.log (q.ρ / (q.ρ + q.σ * q.φ - 1))

/-- Dimensional M-HP switchover time
$t_{sw}^{\mathrm{M\text{-}HP}} = \frac{1}{k_2 n_0} \ln\left(\frac{p_0}{p_0 + \iota_0 - c_0}\right)$
(`eq:M-HP-tsw`, where $\phi n_0 = \iota_0$). -/
@[expose] noncomputable def mhpDimensionalTsw (p : DimensionalParams) : ℝ :=
  (1 / (p.k₂ * totalIodine p)) * Real.log (p.p₀ / (p.p₀ + p.ι₀ - p.c₀))

/-- Under $\sigma\phi < 1$ and $\rho + \sigma\phi > 1$, the leading-order Region II vitamin C
concentration vanishes uniquely at $T = T_{sw} > 0$ (`eq:M-HP-Tsw-nondim`). -/
theorem mhpII_C0_eq_zero_iff {q : DimensionlessParams}
    (hσφ : q.σ * q.φ < 1) (hρσφ : 1 < q.ρ + q.σ * q.φ) (T : ℝ) :
    (mhpII_C0 q T = 0 ↔ T = mhpTsw q) ∧ 0 < mhpTsw q := by
  have hσ : q.σ ≠ 0 := q.hσ.ne'
  have hρ : q.ρ ≠ 0 := q.hρ.ne'
  have hnum_pos : 0 < q.ρ + q.σ * q.φ - 1 := sub_pos.mpr hρσφ
  have hratio_gt_one : 1 < q.ρ / (q.ρ + q.σ * q.φ - 1) := by
    rw [one_lt_div hnum_pos]
    linarith
  have hTsw_pos : 0 < mhpTsw q :=
    mul_pos (one_div_pos.mpr q.hσ) (Real.log_pos hratio_gt_one)
  refine ⟨?_, hTsw_pos⟩
  constructor
  · intro hC
    rw [mhpII_C0] at hC
    have hexp_eq : Real.exp (-q.σ * T) = (q.ρ + q.σ * q.φ - 1) / q.ρ := by
      rw [eq_div_iff hρ]
      linarith
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp] at hlog
    have hlog_inv : Real.log ((q.ρ + q.σ * q.φ - 1) / q.ρ) =
        -Real.log (q.ρ / (q.ρ + q.σ * q.φ - 1)) := by
      rw [← inv_div, Real.log_inv]
    rw [hlog_inv] at hlog
    rw [mhpTsw]
    have hT : T = -(-q.σ * T) / q.σ := by field_simp
    rw [hT, hlog]
    field_simp
  · rintro rfl
    rw [mhpII_C0, mhpTsw]
    have harg : -q.σ * ((1 / q.σ) * Real.log (q.ρ / (q.ρ + q.σ * q.φ - 1))) =
        Real.log ((q.ρ + q.σ * q.φ - 1) / q.ρ) := by
      have h1 : -q.σ * ((1 / q.σ) * Real.log (q.ρ / (q.ρ + q.σ * q.φ - 1))) =
          -Real.log (q.ρ / (q.ρ + q.σ * q.φ - 1)) := by
        field_simp
      rw [h1, ← Real.log_inv, inv_div]
    rw [harg, Real.exp_log (div_pos hnum_pos q.hρ)]
    field_simp
    ring

/-- Relating the dimensional M-HP switchover time (`eq:M-HP-tsw`) to the dimensionless switchover
time (`eq:M-HP-Tsw-nondim`) via $T = k_2 c_0 t$ and $\phi n_0 = \iota_0$, with
$t_{sw}^{\mathrm{M\text{-}HP}} > 0$ when $\iota_0 < c_0 < p_0 + \iota_0$. -/
theorem mhpDimensionalTsw_eq {p : DimensionalParams}
    (hιc : p.ι₀ < p.c₀) (hc : p.c₀ < p.p₀ + p.ι₀) :
    mhpDimensionalTsw p = mhpTsw (nondimOfDimensional p) / (p.k₂ * p.c₀) ∧
    mhpDimensionalTsw p =
      (1 / (p.k₂ * totalIodine p)) *
        Real.log (p.p₀ / (p.p₀ + (nondimOfDimensional p).φ * totalIodine p - p.c₀)) ∧
    0 < mhpDimensionalTsw p := by
  have hk₂ : p.k₂ ≠ 0 := p.hk₂.ne'
  have hc₀ : p.c₀ ≠ 0 := p.hc₀.ne'
  have hn₀ : totalIodine p ≠ 0 := (totalIodine_pos p).ne'
  have hφn₀ : (nondimOfDimensional p).φ * totalIodine p = p.ι₀ := by
    rw [nondimOfDimensional_φ]
    field_simp
  have hratio_gt_one : 1 < p.p₀ / (p.p₀ + p.ι₀ - p.c₀) := by
    rw [one_lt_div (sub_pos.mpr hc)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [mhpDimensionalTsw, mhpTsw, nondimOfDimensional_σ, nondimOfDimensional_ρ,
      nondimOfDimensional_φ]
    have harg : p.p₀ / p.c₀ / (p.p₀ / p.c₀ + totalIodine p / p.c₀ * (p.ι₀ / totalIodine p) - 1) =
        p.p₀ / (p.p₀ + p.ι₀ - p.c₀) := by
      field_simp
    rw [harg]
    field_simp
  · rw [mhpDimensionalTsw, hφn₀]
  · exact mul_pos (one_div_pos.mpr (mul_pos p.hk₂ (totalIodine_pos p)))
      (Real.log_pos hratio_gt_one)

end Papers.arxiv_2408_04108
