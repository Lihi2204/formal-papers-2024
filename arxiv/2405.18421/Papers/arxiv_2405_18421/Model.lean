module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittal Srinivasan, Nak-seung Patrick Hyun,
   "Bifurcations in Latch-Mediated Spring Actuation (LaMSA) Systems", arXiv:2405.18421 (v1),
   https://arxiv.org/abs/2405.18421v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Contact Latch-Based LaMSA Dynamic Model

This module formalizes Section 2 of Vittal Srinivasan and
Nak-seung Patrick Hyun, *"Bifurcations in Latch-Mediated Spring Actuation (LaMSA) Systems"*
(`arXiv:2405.18421v1`).

The contact latch-based LaMSA mechanism consists of a projectile of mass $m > 0$ driven by a
Hookean spring of stiffness $k > 0$ and natural length $p_0 > R$, together with a rounded
physical latch of mass $M > 0$ and radius $R > 0$ subject to a horizontal control force $F_L$.
The state vector is $x = (p, \dot{p}, l, \dot{l}) \in \mathbb{R}^4$ (`Fin 4 → ℝ`).

## Main declarations

* `Papers.arxiv_2405_18421.mkState`: constructs a state vector
  $x = (p, \dot{p}, l, \dot{l}) \in \mathbb{R}^4$.
* `Papers.arxiv_2405_18421.projPos`, `projVel`, `latchPos`, `latchVel`: coordinate projections
  $p, \dot{p}, l, \dot{l}$ of a state $x \in \mathbb{R}^4$.
* `Papers.arxiv_2405_18421.holonomicConstraint`: the holonomic contact constraint
  $h(q) = l^2 + (R - p)^2 - R^2$ from Equation (1).
* `Papers.arxiv_2405_18421.latchPosOfProjPos`: the constrained latch position
  $l = \sqrt{R^2 - (R - p)^2}$ along the circular latch profile.
* `Papers.arxiv_2405_18421.springForce`: the Hookean spring force $F_s(p) = -k(p - p_0)$.
* `Papers.arxiv_2405_18421.effectiveMassDenom`: the effective inverse-mass denominator
  $\frac{(R - p)^2}{m} + \frac{l^2}{M}$.
* `Papers.arxiv_2405_18421.contactTermVel`, `contactTermSpring`, `contactTermLatch`: the terms
  $n_1(q, \dot{q}, R)$, $g_1(q, R)$, and $g_2(q, R)$ of the constrained contact force.
* `Papers.arxiv_2405_18421.activeContactForce`: the active constraint contact force
  $\tau = n_1 + g_1 F_s + g_2 F_L$.
* `Papers.arxiv_2405_18421.latchedManifold`, `switchingManifold`: the latched manifold
  $\mathrm{M} = \{x \in \mathbb{R}^4 \mid h(q) = 0 \wedge \tau > 0\}$ and its boundary
  $\partial \mathrm{M}$.
* `Papers.arxiv_2405_18421.IsLatchedMode`, `IsUnlatchedMode`: Definitions 1 and 2 characterizing
  the latched mode ($x \in \mathrm{M}$) and unlatched mode ($x \notin \mathrm{M}$).
* `Papers.arxiv_2405_18421.contactForce`, `vectorField`: the switching multiplier $\lambda$ and
  the 4-dimensional switched vector field $f(x, F_L)$ from Equation (2).
* `Papers.arxiv_2405_18421.latchedVectorField`, `unlatchedVectorField`: the smooth vector field
  branches corresponding to active contact ($\lambda = \tau$) and free flight ($\lambda = 0$).
* `Papers.arxiv_2405_18421.contactTermLatchLagrangian`, `activeContactForceLagrangian`,
  `latchedVectorFieldLagrangian`: the exact constrained Lagrangian contact-force coupling
  $g_{2,\mathrm{Lag}} = -\left(\frac{(R - p)^2}{m} + \frac{l^2}{M}\right)^{-1}\frac{l}{M}$ and
  corresponding latched vector field branch.

## Source correspondence

* Equation (1) (`initial_submission.tex:83-85`): `holonomicConstraint`,
  `holonomicConstraint_mkState_eq_zero_iff`.
* Equation (2) (`initial_submission.tex:88-126`): `springForce`,
  `contactTermVel`, `contactTermSpring`, `contactTermLatch`, `activeContactForce`,
  `contactForce`, `vectorField`, together with `contactTermLatchLagrangian`,
  `activeContactForceLagrangian`, `latchedVectorFieldLagrangian`.
* Latched and switching manifolds (`initial_submission.tex:128-131`): `latchedManifold`,
  `switchingManifold`.
* Definition 1 (`initial_submission.tex:134-136`): `IsLatchedMode`.
* Definition 2 (`initial_submission.tex:137-139`): `IsUnlatchedMode`.
* Remark 1 (`initial_submission.tex:189`): `latchPos_bounds_of_holonomicConstraint_eq_zero`,
  `vectorField_projAccel_at_takeoff`.
* Remark 5 (`initial_submission.tex:486-502`): `unlatchedVectorField_eq_zero_iff`.

## Formalization Notes

In Section 2 (`initial_submission.tex:124`), the displayed formula for $g_2(q, R)$ has mass
denominator $m$ (`contactTermLatch`) rather than the latch mass $M$ arising from differentiating
the holonomic constraint twice (`contactTermLatchLagrangian`). See
`README.md#formalization-notes` Section 1 for details and full-equilibrium consequences.
-/

public section

namespace Papers.arxiv_2405_18421

/-! ### State space coordinates on $\mathbb{R}^4$ -/

/-- Constructs a 4-dimensional LaMSA state vector $x = (p, \dot{p}, l, \dot{l}) \in \mathbb{R}^4$
from projectile position $p$, projectile velocity $\dot{p}$, latch position $l$, and latch
velocity $\dot{l}$. -/
@[expose] def mkState (p dp l dl : ℝ) : Fin 4 → ℝ :=
  ![p, dp, l, dl]

lemma mkState_def (p dp l dl : ℝ) : mkState p dp l dl = ![p, dp, l, dl] := rfl

/-- The projectile position $p = x_1$ of a state $x \in \mathbb{R}^4$. -/
@[expose] def projPos (x : Fin 4 → ℝ) : ℝ :=
  x 0

lemma projPos_def (x : Fin 4 → ℝ) : projPos x = x 0 := rfl

/-- The projectile velocity $\dot{p} = x_2$ of a state $x \in \mathbb{R}^4$. -/
@[expose] def projVel (x : Fin 4 → ℝ) : ℝ :=
  x 1

lemma projVel_def (x : Fin 4 → ℝ) : projVel x = x 1 := rfl

/-- The latch position $l = x_3$ of a state $x \in \mathbb{R}^4$. -/
@[expose] def latchPos (x : Fin 4 → ℝ) : ℝ :=
  x 2

lemma latchPos_def (x : Fin 4 → ℝ) : latchPos x = x 2 := rfl

/-- The latch velocity $\dot{l} = x_4$ of a state $x \in \mathbb{R}^4$. -/
@[expose] def latchVel (x : Fin 4 → ℝ) : ℝ :=
  x 3

lemma latchVel_def (x : Fin 4 → ℝ) : latchVel x = x 3 := rfl

@[simp]
lemma projPos_mkState (p dp l dl : ℝ) : projPos (mkState p dp l dl) = p := rfl

@[simp]
lemma projVel_mkState (p dp l dl : ℝ) : projVel (mkState p dp l dl) = dp := rfl

@[simp]
lemma latchPos_mkState (p dp l dl : ℝ) : latchPos (mkState p dp l dl) = l := rfl

@[simp]
lemma latchVel_mkState (p dp l dl : ℝ) : latchVel (mkState p dp l dl) = dl := rfl

@[simp]
lemma mkState_eta (x : Fin 4 → ℝ) :
    mkState (projPos x) (projVel x) (latchPos x) (latchVel x) = x := by
  ext i
  fin_cases i <;> rfl

/-- Two states in $\mathbb{R}^4$ are equal if and only if their projectile position, projectile
velocity, latch position, and latch velocity coincide. -/
lemma state_ext {x y : Fin 4 → ℝ}
    (hp : projPos x = projPos y) (hdp : projVel x = projVel y)
    (hl : latchPos x = latchPos y) (hdl : latchVel x = latchVel y) : x = y := by
  rw [← mkState_eta x, ← mkState_eta y, hp, hdp, hl, hdl]

@[simp]
lemma mkState_eq_zero_iff (p dp l dl : ℝ) :
    mkState p dp l dl = 0 ↔ p = 0 ∧ dp = 0 ∧ l = 0 ∧ dl = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext i
    fin_cases i <;> rfl

/-! ### Holonomic constraint and circular latch geometry (Equation (1) and Remark 1) -/

/-- The holonomic contact constraint $h(q) = l^2 + (R - p)^2 - R^2$ from Equation (1). -/
@[expose] def holonomicConstraint (R : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (latchPos x) ^ 2 + (R - projPos x) ^ 2 - R ^ 2

@[simp]
lemma holonomicConstraint_mkState (R p dp l dl : ℝ) :
    holonomicConstraint R (mkState p dp l dl) = l ^ 2 + (R - p) ^ 2 - R ^ 2 := rfl

/-- Algebraic expansion $l^2 + (R - p)^2 - R^2 = l^2 - (2Rp - p^2)$. -/
lemma holonomicConstraint_mkState_eq (R p dp l dl : ℝ) :
    holonomicConstraint R (mkState p dp l dl) = l ^ 2 - (2 * R * p - p ^ 2) := by
  simp only [holonomicConstraint_mkState]
  ring

/-- The constrained latch position $l(p) = \sqrt{R^2 - (R - p)^2}$ as a function of the
projectile position $p$ for latch radius $R$. -/
@[expose] noncomputable def latchPosOfProjPos (R p : ℝ) : ℝ :=
  Real.sqrt (R ^ 2 - (R - p) ^ 2)

lemma latchPosOfProjPos_def (R p : ℝ) :
    latchPosOfProjPos R p = Real.sqrt (R ^ 2 - (R - p) ^ 2) := rfl

@[simp]
lemma latchPosOfProjPos_zero (R : ℝ) : latchPosOfProjPos R 0 = 0 := by
  simp [latchPosOfProjPos]

@[simp]
lemma latchPosOfProjPos_two_mul (R : ℝ) : latchPosOfProjPos R (2 * R) = 0 := by
  unfold latchPosOfProjPos
  have h : R ^ 2 - (R - 2 * R) ^ 2 = 0 := by ring
  rw [h, Real.sqrt_zero]

@[simp]
lemma latchPosOfProjPos_self {R : ℝ} (hR : 0 ≤ R) : latchPosOfProjPos R R = R := by
  unfold latchPosOfProjPos
  simpa using Real.sqrt_sq hR

private lemma rad_sub_sq_eq (R p : ℝ) : R ^ 2 - (R - p) ^ 2 = p * (2 * R - p) := by
  ring

private lemma rad_sub_sq_nonneg {R p : ℝ} (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2 * R) :
    0 ≤ R ^ 2 - (R - p) ^ 2 := by
  rw [rad_sub_sq_eq]
  exact mul_nonneg hp₀ (sub_nonneg.mpr hp₂)

private lemma rad_sub_sq_pos {R p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2 * R) :
    0 < R ^ 2 - (R - p) ^ 2 := by
  rw [rad_sub_sq_eq]
  exact mul_pos hp₀ (sub_pos.mpr hp₂)

lemma latchPosOfProjPos_nonneg (R p : ℝ) : 0 ≤ latchPosOfProjPos R p :=
  Real.sqrt_nonneg _

lemma latchPosOfProjPos_pos {R p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2 * R) :
    0 < latchPosOfProjPos R p :=
  Real.sqrt_pos.mpr (rad_sub_sq_pos hp₀ hp₂)

lemma latchPosOfProjPos_eq_zero_iff {R p : ℝ} (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2 * R) :
    latchPosOfProjPos R p = 0 ↔ p = 0 ∨ p = 2 * R := by
  unfold latchPosOfProjPos
  rw [Real.sqrt_eq_zero (rad_sub_sq_nonneg hp₀ hp₂), rad_sub_sq_eq, mul_eq_zero, sub_eq_zero]
  tauto

lemma latchPosOfProjPos_lt_latchPosOfProjPos {R p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : p₂ ≤ R) (hlt : p₁ < p₂) :
    latchPosOfProjPos R p₁ < latchPosOfProjPos R p₂ := by
  unfold latchPosOfProjPos
  apply Real.sqrt_lt_sqrt (rad_sub_sq_nonneg hp₁ (by linarith))
  nlinarith

lemma latchPosOfProjPos_lt_radius {R p : ℝ} (hp₀ : 0 ≤ p) (hpR : p < R) :
    latchPosOfProjPos R p < R := by
  have hR : 0 < R := lt_of_le_of_lt hp₀ hpR
  calc
    latchPosOfProjPos R p = Real.sqrt (R ^ 2 - (R - p) ^ 2) := rfl
    _ < Real.sqrt (R ^ 2) := by
      apply Real.sqrt_lt_sqrt (rad_sub_sq_nonneg hp₀ (by linarith))
      have hpos : 0 < (R - p) ^ 2 := sq_pos_of_pos (sub_pos.mpr hpR)
      linarith
    _ = R := Real.sqrt_sq hR.le

lemma latchPosOfProjPos_le_radius {R p : ℝ} (hR : 0 ≤ R) :
    latchPosOfProjPos R p ≤ R := by
  calc
    latchPosOfProjPos R p = Real.sqrt (R ^ 2 - (R - p) ^ 2) := rfl
    _ ≤ Real.sqrt (R ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hpos : 0 ≤ (R - p) ^ 2 := sq_nonneg (R - p)
      linarith
    _ = R := Real.sqrt_sq hR

@[simp]
lemma sq_latchPosOfProjPos {R p : ℝ} (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2 * R) :
    (latchPosOfProjPos R p) ^ 2 = R ^ 2 - (R - p) ^ 2 :=
  Real.sq_sqrt (rad_sub_sq_nonneg hp₀ hp₂)

/-- Every state of the form $(p, \dot{p}, \sqrt{R^2 - (R - p)^2}, \dot{l})$ with
$p \in [0, 2R]$ satisfies the holonomic constraint $h(q) = 0$. -/
lemma holonomicConstraint_latchPosOfProjPos {R p : ℝ} (dp dl : ℝ)
    (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2 * R) :
    holonomicConstraint R (mkState p dp (latchPosOfProjPos R p) dl) = 0 := by
  simp only [holonomicConstraint_mkState, sq_latchPosOfProjPos hp₀ hp₂]
  ring

/-- For non-negative latch position $l \ge 0$ and $p \in [0, 2R]$, the holonomic constraint
$h(q) = 0$ holds if and only if $l = \sqrt{R^2 - (R - p)^2}$. -/
lemma holonomicConstraint_mkState_eq_zero_iff {R p dp l dl : ℝ}
    (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2 * R) (hl : 0 ≤ l) :
    holonomicConstraint R (mkState p dp l dl) = 0 ↔ l = latchPosOfProjPos R p := by
  simp only [holonomicConstraint_mkState, latchPosOfProjPos]
  constructor
  · intro h
    have hl2 : l ^ 2 = R ^ 2 - (R - p) ^ 2 := by linarith
    rw [← hl2, Real.sqrt_sq hl]
  · intro h
    rw [h, Real.sq_sqrt (rad_sub_sq_nonneg hp₀ hp₂)]
    ring

/-- **Remark 1** (`initial_submission.tex:189`): when the projectile position is physically
constrained to $0 \le p \le R$ and the holonomic constraint $h(q) = 0$ holds with $l \ge 0$,
the latch position is constrained within $0 \le l \le R$ (and $0 < l < R$ whenever $0 < p < R$). -/
theorem latchPos_bounds_of_holonomicConstraint_eq_zero {R p dp l dl : ℝ}
    (hp₀ : 0 ≤ p) (hpR : p ≤ R) (hl₀ : 0 ≤ l)
    (hhol : holonomicConstraint R (mkState p dp l dl) = 0) :
    0 ≤ l ∧ l ≤ R := by
  have hR : 0 ≤ R := le_trans hp₀ hpR
  have hl_eq : l = latchPosOfProjPos R p :=
    (holonomicConstraint_mkState_eq_zero_iff hp₀ (by linarith) hl₀).mp hhol
  rw [hl_eq]
  exact ⟨latchPosOfProjPos_nonneg R p, latchPosOfProjPos_le_radius hR⟩

/-! ### Hookean spring force, constrained contact force $\tau$, and Latched Manifold $\mathrm{M}$ -/

/-- The Hookean spring force $F_s(p) = -k(p - p_0)$ with stiffness $k$ and natural length $p_0$. -/
@[expose] def springForce (k p₀ p : ℝ) : ℝ :=
  -k * (p - p₀)

lemma springForce_def (k p₀ p : ℝ) : springForce k p₀ p = -k * (p - p₀) := rfl

lemma springForce_eq_mul_sub (k p₀ p : ℝ) : springForce k p₀ p = k * (p₀ - p) := by
  unfold springForce
  ring

lemma springForce_pos {k p₀ p : ℝ} (hk : 0 < k) (hp : p < p₀) :
    0 < springForce k p₀ p := by
  rw [springForce_eq_mul_sub]
  exact mul_pos hk (sub_pos.mpr hp)

/-- The effective inverse-mass denominator $\frac{(R - p)^2}{m} + \frac{l^2}{M}$ appearing in the
constrained Lagrangian contact force expressions $n_1, g_1, g_2$. -/
@[expose] noncomputable def effectiveMassDenom (m M R p l : ℝ) : ℝ :=
  (R - p) ^ 2 / m + l ^ 2 / M

lemma effectiveMassDenom_def (m M R p l : ℝ) :
    effectiveMassDenom m M R p l = (R - p) ^ 2 / m + l ^ 2 / M := rfl

lemma effectiveMassDenom_nonneg {m M : ℝ} (R p l : ℝ) (hm : 0 < m) (hM : 0 < M) :
    0 ≤ effectiveMassDenom m M R p l :=
  add_nonneg (div_nonneg (sq_nonneg _) hm.le) (div_nonneg (sq_nonneg _) hM.le)

lemma effectiveMassDenom_pos_of_lt_radius {m M R p : ℝ} (l : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hpR : p < R) :
    0 < effectiveMassDenom m M R p l := by
  unfold effectiveMassDenom
  have h1 : 0 < (R - p) ^ 2 / m := div_pos (sq_pos_of_pos (sub_pos.mpr hpR)) hm
  have h2 : 0 ≤ l ^ 2 / M := div_nonneg (sq_nonneg l) hM.le
  linarith

/-- On the holonomic constraint surface $h(q) = 0$ with $R > 0$, $(R - p)^2$ and $l^2$ sum to
$R^2 > 0$, so the effective inverse-mass denominator $\frac{(R - p)^2}{m} + \frac{l^2}{M}$ is
strictly positive. -/
lemma effectiveMassDenom_pos_of_holonomicConstraint_eq_zero {m M R : ℝ} {x : Fin 4 → ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hhol : holonomicConstraint R x = 0) :
    0 < effectiveMassDenom m M R (projPos x) (latchPos x) := by
  unfold effectiveMassDenom holonomicConstraint at *
  have hsum : (latchPos x) ^ 2 + (R - projPos x) ^ 2 = R ^ 2 := by linarith
  by_cases hl : latchPos x = 0
  · have hRp : (R - projPos x) ^ 2 = R ^ 2 := by
      rw [hl] at hsum
      linarith
    have h1 : 0 < (R - projPos x) ^ 2 / m := by
      rw [hRp]
      exact div_pos (sq_pos_of_pos hR) hm
    have h2 : 0 ≤ (latchPos x) ^ 2 / M := div_nonneg (sq_nonneg _) hM.le
    linarith
  · have h1 : 0 ≤ (R - projPos x) ^ 2 / m := div_nonneg (sq_nonneg _) hm.le
    have h2 : 0 < (latchPos x) ^ 2 / M := div_pos (sq_pos_of_ne_zero hl) hM
    linarith

/-- The velocity-dependent normal acceleration term
$n_1(q, \dot{q}, R) = -\left(\frac{(R - p)^2}{m} + \frac{l^2}{M}\right)^{-1}(\dot{p}^2 + \dot{l}^2)$
of the contact force $\tau$ (`initial_submission.tex:122`). -/
@[expose] noncomputable def contactTermVel (m M R : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  -(effectiveMassDenom m M R (projPos x) (latchPos x))⁻¹ * ((projVel x) ^ 2 + (latchVel x) ^ 2)

lemma contactTermVel_def (m M R : ℝ) (x : Fin 4 → ℝ) :
    contactTermVel m M R x =
      -(effectiveMassDenom m M R (projPos x) (latchPos x))⁻¹ *
        ((projVel x) ^ 2 + (latchVel x) ^ 2) := rfl

/-- The spring-force coupling coefficient
$g_1(q, R) = -\left(\frac{(R - p)^2}{m} + \frac{l^2}{M}\right)^{-1} \frac{p - R}{m}$
of the contact force $\tau$ (`initial_submission.tex:123`). -/
@[expose] noncomputable def contactTermSpring (m M R p l : ℝ) : ℝ :=
  -(effectiveMassDenom m M R p l)⁻¹ * ((p - R) / m)

lemma contactTermSpring_def (m M R p l : ℝ) :
    contactTermSpring m M R p l = -(effectiveMassDenom m M R p l)⁻¹ * ((p - R) / m) := rfl

/-- The latch-force coupling coefficient
$g_2(q, R) = -\left(\frac{(R - p)^2}{m} + \frac{l^2}{M}\right)^{-1} \frac{l}{m}$
of the contact force $\tau$ as written in `initial_submission.tex:124`. -/
@[expose] noncomputable def contactTermLatch (m M R p l : ℝ) : ℝ :=
  -(effectiveMassDenom m M R p l)⁻¹ * (l / m)

lemma contactTermLatch_def (m M R p l : ℝ) :
    contactTermLatch m M R p l = -(effectiveMassDenom m M R p l)⁻¹ * (l / m) := rfl

/-- The constrained Lagrangian latch-force coupling coefficient
$g_{2,\mathrm{Lag}}(q, R) = -\left(\frac{(R - p)^2}{m} + \frac{l^2}{M}\right)^{-1} \frac{l}{M}$
with the latch mass $M$ in the denominator of $\frac{l}{M}$. -/
@[expose] noncomputable def contactTermLatchLagrangian (m M R p l : ℝ) : ℝ :=
  -(effectiveMassDenom m M R p l)⁻¹ * (l / M)

lemma contactTermLatchLagrangian_def (m M R p l : ℝ) :
    contactTermLatchLagrangian m M R p l = -(effectiveMassDenom m M R p l)⁻¹ * (l / M) := rfl

/-- The active contact force $\tau(R, q, \dot{q}, F_s, F_L) = n_1 + g_1 F_s + g_2 F_L$ when the
holonomic constraint is active (`initial_submission.tex:117`). -/
@[expose] noncomputable def activeContactForce (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  contactTermVel m M R x +
    contactTermSpring m M R (projPos x) (latchPos x) * springForce k p₀ (projPos x) +
    contactTermLatch m M R (projPos x) (latchPos x) * F_L

lemma activeContactForce_def (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) :
    activeContactForce m M R k p₀ F_L x =
      contactTermVel m M R x +
        contactTermSpring m M R (projPos x) (latchPos x) * springForce k p₀ (projPos x) +
        contactTermLatch m M R (projPos x) (latchPos x) * F_L := rfl

@[simp]
lemma contactTermVel_mkState_zero_vel (m M R p l : ℝ) :
    contactTermVel m M R (mkState p 0 l 0) = 0 := by
  simp [contactTermVel]

@[simp]
lemma activeContactForce_mkState_zero_vel (m M R k p₀ F_L p l : ℝ) :
    activeContactForce m M R k p₀ F_L (mkState p 0 l 0) =
      contactTermSpring m M R p l * springForce k p₀ p +
        contactTermLatch m M R p l * F_L := by
  simp [activeContactForce]

/-- At the stationary origin state $x = (0, 0, 0, 0)$, the active contact force evaluates to
$\tau = \frac{k p_0}{R}$. -/
lemma activeContactForce_origin {m M R k p₀ : ℝ} (F_L : ℝ)
    (hm : m ≠ 0) (hM : M ≠ 0) (hR : R ≠ 0) :
    activeContactForce m M R k p₀ F_L (mkState 0 0 0 0) = k * p₀ / R := by
  have _ := hM
  simp only [activeContactForce_mkState_zero_vel, contactTermSpring, contactTermLatch,
    effectiveMassDenom, springForce]
  field_simp [hm, hR]
  ring

/-- The Latched Manifold $\mathrm{M} = \{x \in \mathbb{R}^4 \mid h(q) = 0 \wedge \tau > 0\}$
(`initial_submission.tex:129`). -/
@[expose] def latchedManifold (m M R k p₀ F_L : ℝ) : Set (Fin 4 → ℝ) :=
  {x | holonomicConstraint R x = 0 ∧ 0 < activeContactForce m M R k p₀ F_L x}

/-- The switching manifold $\partial \mathrm{M}$, defined as the topological boundary (frontier) of
the latched manifold $\mathrm{M}$ in $\mathbb{R}^4$ (`initial_submission.tex:131`). -/
@[expose] def switchingManifold (m M R k p₀ F_L : ℝ) : Set (Fin 4 → ℝ) :=
  frontier (latchedManifold m M R k p₀ F_L)

/-- **Definition 1 (Latched Mode)** (`initial_submission.tex:134-136`): the system is in the
latched mode when the projectile is in contact with the latch and there is a positive contact
force pushing them against each other, namely $x \in \mathrm{M}$. -/
@[expose] def IsLatchedMode (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) : Prop :=
  x ∈ latchedManifold m M R k p₀ F_L

/-- **Definition 2 (Unlatched Mode)** (`initial_submission.tex:137-139`): the system is in the
unlatched mode when the projectile and latch are not pushing against each other, namely
$x \notin \mathrm{M}$. -/
@[expose] def IsUnlatchedMode (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) : Prop :=
  x ∉ latchedManifold m M R k p₀ F_L

@[simp]
lemma isLatchedMode_iff (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) :
    IsLatchedMode m M R k p₀ F_L x ↔
      holonomicConstraint R x = 0 ∧ 0 < activeContactForce m M R k p₀ F_L x :=
  Iff.rfl

@[simp]
lemma isUnlatchedMode_iff (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) :
    IsUnlatchedMode m M R k p₀ F_L x ↔ ¬IsLatchedMode m M R k p₀ F_L x :=
  Iff.rfl

/-- The origin state $(0, 0, 0, 0)$ lies in the latched manifold $\mathrm{M}$ for every latch
force $F_L \in \mathbb{R}$ whenever $m > 0$, $M > 0$, $R > 0$, $k > 0$, and $p_0 > 0$. -/
theorem origin_mem_latchedManifold {m M R k p₀ : ℝ} (F_L : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : 0 < p₀) :
    mkState 0 0 0 0 ∈ latchedManifold m M R k p₀ F_L := by
  refine ⟨?_, ?_⟩
  · simp [holonomicConstraint]
  · rw [activeContactForce_origin F_L hm.ne' hM.ne' hR.ne']
    exact div_pos (mul_pos hk hp₀) hR

/-! ### Switching contact multiplier $\lambda$ and vector field $f(x, F_L)$ (Equation (2)) -/

/-- The switching contact force multiplier $\lambda$, equal to $\tau$ in the latched mode
($h(q) = 0 \wedge \tau > 0$) and $0$ in the unlatched mode (`initial_submission.tex:103-106`). -/
@[expose] noncomputable def contactForce (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  by
    classical
    exact if holonomicConstraint R x = 0 ∧ 0 < activeContactForce m M R k p₀ F_L x then
      activeContactForce m M R k p₀ F_L x
    else
      0

lemma contactForce_of_mem_latchedManifold {m M R k p₀ F_L : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ latchedManifold m M R k p₀ F_L) :
    contactForce m M R k p₀ F_L x = activeContactForce m M R k p₀ F_L x := by
  unfold contactForce
  split_ifs with h
  · rfl
  · exact False.elim (h hx)

lemma contactForce_of_not_mem_latchedManifold {m M R k p₀ F_L : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∉ latchedManifold m M R k p₀ F_L) :
    contactForce m M R k p₀ F_L x = 0 := by
  unfold contactForce
  split_ifs with h
  · exact False.elim (hx h)
  · rfl

lemma contactForce_nonneg (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) :
    0 ≤ contactForce m M R k p₀ F_L x := by
  unfold contactForce
  split_ifs with h
  · exact h.2.le
  · exact le_rfl

/-- The 4-dimensional switched LaMSA system vector field $f(x, F_L) \in \mathbb{R}^4$ from
Equation (2) (`initial_submission.tex:88-100`). -/
@[expose] noncomputable def vectorField (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let lam := contactForce m M R k p₀ F_L x
  mkState
    (projVel x)
    ((springForce k p₀ (projPos x) + (projPos x - R) * lam) / m)
    (latchVel x)
    ((F_L + latchPos x * lam) / M)

/-- The smooth latched-mode vector field branch obtained by substituting the active contact force
$\lambda = \tau$ directly into Equation (2). -/
@[expose] noncomputable def latchedVectorField
    (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let tau := activeContactForce m M R k p₀ F_L x
  mkState
    (projVel x)
    ((springForce k p₀ (projPos x) + (projPos x - R) * tau) / m)
    (latchVel x)
    ((F_L + latchPos x * tau) / M)

lemma latchedVectorField_def (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) :
    latchedVectorField m M R k p₀ F_L x =
      mkState
        (projVel x)
        ((springForce k p₀ (projPos x) + (projPos x - R) * activeContactForce m M R k p₀ F_L x) / m)
        (latchVel x)
        ((F_L + latchPos x * activeContactForce m M R k p₀ F_L x) / M) := rfl

/-- The active contact force $\tau_{\mathrm{Lag}} = n_1 + g_1 F_s + g_{2,\mathrm{Lag}} F_L$
obtained from the constrained Lagrangian formula with $g_{2,\mathrm{Lag}} =
-\left(\frac{(R - p)^2}{m} + \frac{l^2}{M}\right)^{-1} \frac{l}{M}$. -/
@[expose] noncomputable def activeContactForceLagrangian
    (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  contactTermVel m M R x +
    contactTermSpring m M R (projPos x) (latchPos x) * springForce k p₀ (projPos x) +
    contactTermLatchLagrangian m M R (projPos x) (latchPos x) * F_L

@[simp]
lemma activeContactForceLagrangian_mkState_zero_vel (m M R k p₀ F_L p l : ℝ) :
    activeContactForceLagrangian m M R k p₀ F_L (mkState p 0 l 0) =
      contactTermSpring m M R p l * springForce k p₀ p +
        contactTermLatchLagrangian m M R p l * F_L := by
  simp [activeContactForceLagrangian]

/-- The smooth unlatched-mode vector field branch obtained by substituting $\lambda = 0$ into
Equation (2) (**Remark 5**, `initial_submission.tex:486-499`). -/
@[expose] noncomputable def unlatchedVectorField (m M k p₀ F_L : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  mkState
    (projVel x)
    (springForce k p₀ (projPos x) / m)
    (latchVel x)
    (F_L / M)

lemma unlatchedVectorField_def (m M k p₀ F_L : ℝ) (x : Fin 4 → ℝ) :
    unlatchedVectorField m M k p₀ F_L x =
      mkState (projVel x) (springForce k p₀ (projPos x) / m) (latchVel x) (F_L / M) := rfl

/-- The smooth latched-mode vector field branch using the constrained Lagrangian contact force
$\tau_{\mathrm{Lag}}$. -/
@[expose] noncomputable def latchedVectorFieldLagrangian
    (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let tau := activeContactForceLagrangian m M R k p₀ F_L x
  mkState
    (projVel x)
    ((springForce k p₀ (projPos x) + (projPos x - R) * tau) / m)
    (latchVel x)
    ((F_L + latchPos x * tau) / M)

lemma latchedVectorFieldLagrangian_def (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) :
    latchedVectorFieldLagrangian m M R k p₀ F_L x =
      mkState
        (projVel x)
        ((springForce k p₀ (projPos x) +
          (projPos x - R) * activeContactForceLagrangian m M R k p₀ F_L x) / m)
        (latchVel x)
        ((F_L + latchPos x * activeContactForceLagrangian m M R k p₀ F_L x) / M) := rfl

lemma vectorField_eq_latchedVectorField {m M R k p₀ F_L : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ latchedManifold m M R k p₀ F_L) :
    vectorField m M R k p₀ F_L x = latchedVectorField m M R k p₀ F_L x := by
  simp [vectorField, latchedVectorField, contactForce_of_mem_latchedManifold hx]

lemma vectorField_eq_unlatchedVectorField {m M R k p₀ F_L : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∉ latchedManifold m M R k p₀ F_L) :
    vectorField m M R k p₀ F_L x = unlatchedVectorField m M k p₀ F_L x := by
  simp [vectorField, unlatchedVectorField, contactForce_of_not_mem_latchedManifold hx]

/-- **Remark 1 (Takeoff condition at $p = R$)** (`initial_submission.tex:189`): when the projectile
reaches $p = R$, the contact force multiplier $\lambda$ vanishes in the projectile acceleration
equation $\ddot{p} = \frac{1}{m}(F_s + (p - R)\lambda) = \frac{1}{m} F_s$, so no contact force from
the latch can hold the projectile in the latched position. -/
theorem vectorField_projAccel_at_takeoff {m : ℝ} (hm : 0 < m) (M R k p₀ F_L dp l dl : ℝ) :
    projVel (vectorField m M R k p₀ F_L (mkState R dp l dl)) =
      springForce k p₀ R / m := by
  have _ := hm
  simp [vectorField]

/-- **Remark 5 (Unlatched equilibrium characterization)** (`initial_submission.tex:486-502`): in
the unlatched mode ($\lambda = 0$), the decoupled ODE system $\dot{x} = 0$ has an equilibrium at
$(x, F_L)$ if and only if $\dot{p} = 0$, $\dot{l} = 0$, $p = p_0$ (the spring is at its natural
length with $F_s = 0$), and $F_L = 0$. -/
theorem unlatchedVectorField_eq_zero_iff {m M k p₀ F_L : ℝ} {x : Fin 4 → ℝ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < k) :
    unlatchedVectorField m M k p₀ F_L x = 0 ↔
      projVel x = 0 ∧ latchVel x = 0 ∧ projPos x = p₀ ∧ F_L = 0 := by
  unfold unlatchedVectorField
  rw [mkState_eq_zero_iff]
  simp only [springForce, div_eq_zero_iff, hm.ne', hM.ne', or_false, mul_eq_zero,
    neg_eq_zero, hk.ne', false_or, sub_eq_zero]
  tauto

end Papers.arxiv_2405_18421
