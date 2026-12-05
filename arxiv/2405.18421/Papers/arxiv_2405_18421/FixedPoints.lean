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

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2405_18421.Model

/-!
# Fixed Points in the Latched Mode

This module formalizes Section 3.2 of Vittal Srinivasan and
Nak-seung Patrick Hyun, *"Bifurcations in Latch-Mediated Spring Actuation (LaMSA) Systems"*
(`arXiv:2405.18421v1`).

## Main declarations

* `Papers.arxiv_2405_18421.IsProjectileLatchedEquilibrium`: the 1-DoF constrained projectile
  equilibrium condition $\dot{p}^* = 0$, $\dot{l}^* = 0$, $\frac{1}{m}(F_s + (p^* - R)\lambda) = 0$
  on the latched manifold $\mathrm{M}$ (`initial_submission.tex:216`).
* `Papers.arxiv_2405_18421.IsMovingLatchedEquilibrium`: the moving fixed-point force balance
  $F_s(p^*) \frac{\sqrt{R^2 - (R - p^*)^2}}{M} = \frac{p^* - R}{m} F_L^*$ from Equation (3).
* `Papers.arxiv_2405_18421.latchForce_nonpos_of_vectorField_eq_zero`,
  `latchForce_nonpos_of_movingLatchedEquilibrium`,
  `latchForce_neg_of_pos_movingLatchedEquilibrium`: Proposition 3.1, proving
  $F_L^* \le 0$ (Equation (4)).
* `Papers.arxiv_2405_18421.projPos_eq_zero_of_latchForce_eq_zero`,
  `projPos_eq_zero_of_isProjectileLatchedEquilibrium_zero`: Corollary 3.1.1,
  proving $p^* = 0$ when $F_L^* = 0$.
* `Papers.arxiv_2405_18421.fixedPointQuartic`: the 4th-degree polynomial $D(p^*)$ from
  Equation (6).
* `Papers.arxiv_2405_18421.existsUnique_movingLatchedEquilibrium_Ioo`,
  `latchedEquilibriumPair_subset_latchedManifold`, `projectileLatchedEquilibrium_set_eq_pair`:
  Proposition 3.2, proving that for every $F_L^* < 0$ there is a unique
  moving equilibrium $p^* \in (0, R)$ with $l^* = \sqrt{R^2 - (R - p^*)^2} \in (0, R)$, yielding
  the exact two-point latched equilibrium set of Equation (5) (`initial_submission.tex:249-251`),
  $E_{F_L^*} = \{(0,0,0,0)^\top, (p^*, 0, l^*, 0)^\top\} \subset \mathrm{M}$.

## Source correspondence

* Proposition 3.1 (`\label{prop:FL}`, `initial_submission.tex:211-236`), Equation (3), and
  Equation (4):
  `projectile_equilibrium_iff`, `latchForce_nonpos_of_vectorField_eq_zero`,
  `latchForce_nonpos_of_movingLatchedEquilibrium`,
  `latchForce_neg_of_pos_movingLatchedEquilibrium`, `origin_isProjectileLatchedEquilibrium`,
  `origin_vectorField_ne_zero_of_ne_zero`.
* Corollary 3.1.1 (`\label{col:fp}`, `initial_submission.tex:237-244`):
  `projPos_eq_zero_of_latchForce_eq_zero`, `projPos_eq_zero_of_isProjectileLatchedEquilibrium_zero`,
  `movingLatchedEquilibrium_zero_iff`.
* Proposition 3.2 (`\label{prop:fixed}`, `initial_submission.tex:247-358`), Equation (5)
  (`initial_submission.tex:249-251`), and Equation (6) (`\label{eq:fixedpoint}`,
  `initial_submission.tex:258-263`): `fixedPointQuartic`, `latchedEquilibriumPair`,
  `existsUnique_movingLatchedEquilibrium_Ioo`, `latchedEquilibriumPair_subset_latchedManifold`,
  `projectileLatchedEquilibrium_set_eq_pair`.

## Formalization Notes

In Proposition 3.1 (`\label{prop:FL}`, `initial_submission.tex:211-236`), the proof solves the
1-DoF projectile equilibrium equations $\dot{p}^* = 0$, $\dot{l}^* = 0$,
$\frac{1}{m}(F_s + (p^* - R)\lambda) = 0$ on the holonomic constraint surface $h(q^*) = 0$ to
obtain Equation (3), and deduces $F_L^* \le 0$ from the moving branch
$F_s \frac{\sqrt{R^2 - (R - p^*)^2}}{M} = \frac{p^* - R}{m} F_L^*$. For the full 4-component
system $f(x^*, F_L^*) = 0$ on $\mathrm{M}$ with $p^* \in [0, R]$, $l^* \ge 0$, Proposition 3.1
holds unconditionally (`latchForce_nonpos_of_vectorField_eq_zero`). Under the 3-component
projectile condition of line 216, the stationary boundary root $(0,0,0,0) \in \mathrm{M}$ satisfies
it for any $F_L^* \in \mathbb{R}$ (`origin_isProjectileLatchedEquilibrium`), while its fourth ODE
component is $\dot{x}_4 = F_L^*/M \neq 0$ whenever $F_L^* \neq 0$
(`origin_vectorField_ne_zero_of_ne_zero`); requiring the fourth component $\dot{x}_4 = 0$ with
line 124's $g_2$ (containing $\frac{l}{m}$ instead of $\frac{l}{M}$) gives
$\dot{x}_4 = \frac{F_L^*}{M}(1 - \frac{M}{m})$ on the moving branch
(`latchedVectorField_latchAccel_of_movingLatchedEquilibrium`), while the constrained Lagrangian
coupling $g_{2,\mathrm{Lag}}$ makes all four components vanish simultaneously on the balanced
branch (`latchedVectorFieldLagrangian_eq_zero_of_balance`).
-/

@[expose] public section

namespace Papers.arxiv_2405_18421

/-! ### Constrained projectile equilibria and Equation (3) -/

/-- The 1-DoF constrained projectile equilibrium condition in Latched Mode used in the proof of
Proposition 3.1 (`initial_submission.tex:216`): $x \in \mathrm{M}$, $\dot{p}^* = 0$,
$\dot{l}^* = 0$, and $\frac{1}{m}(F_s(p^*) + (p^* - R)\lambda) = 0$. -/
def IsProjectileLatchedEquilibrium (m M R k p₀ F_L : ℝ) (x : Fin 4 → ℝ) : Prop :=
  x ∈ latchedManifold m M R k p₀ F_L ∧
    projVel x = 0 ∧
    latchVel x = 0 ∧
    (springForce k p₀ (projPos x) + (projPos x - R) * contactForce m M R k p₀ F_L x) / m = 0

/-- The moving fixed-point force balance equation
$F_s(p^*) \frac{\sqrt{R^2 - (R - p^*)^2}}{M} = \frac{p^* - R}{m} F_L^*$
from Equation (3) (`\label{eq:fp}`, `initial_submission.tex:229`). -/
def IsMovingLatchedEquilibrium (m M R k p₀ F_L p : ℝ) : Prop :=
  springForce k p₀ p * (latchPosOfProjPos R p / M) = (p - R) / m * F_L

@[simp]
lemma isMovingLatchedEquilibrium_iff (m M R k p₀ F_L p : ℝ) :
    IsMovingLatchedEquilibrium m M R k p₀ F_L p ↔
      springForce k p₀ p * (latchPosOfProjPos R p / M) = (p - R) / m * F_L :=
  Iff.rfl

/-- Algebraic reduction in the proof of Proposition 3.1 (`initial_submission.tex:216-225`): for a
stationary state $x^* = (p^*, 0, l^*, 0)$ with $\frac{(R - p^*)^2}{m} + \frac{l^{*2}}{M} \neq 0$,
the projectile force balance $F_s(p^*) + (p^* - R)\tau = 0$ is equivalent to
$l^* \left(F_s(p^*) \frac{l^*}{M} - \frac{p^* - R}{m} F_L^*\right) = 0$. -/
lemma projectile_force_balance_iff {m M R k p₀ F_L p l : ℝ}
    (hdenom : effectiveMassDenom m M R p l ≠ 0) :
    springForce k p₀ p + (p - R) * activeContactForce m M R k p₀ F_L (mkState p 0 l 0) = 0 ↔
      l * (springForce k p₀ p * (l / M) - (p - R) / m * F_L) = 0 := by
  rw [activeContactForce_mkState_zero_vel, contactTermSpring_def, contactTermLatch_def]
  have hcalc :
      springForce k p₀ p +
          (p - R) *
            (-(effectiveMassDenom m M R p l)⁻¹ * ((p - R) / m) * springForce k p₀ p +
              -(effectiveMassDenom m M R p l)⁻¹ * (l / m) * F_L) =
        (effectiveMassDenom m M R p l)⁻¹ *
          (springForce k p₀ p * effectiveMassDenom m M R p l -
            ((p - R) ^ 2 / m * springForce k p₀ p + (p - R) * (l / m) * F_L)) := by
    field_simp [hdenom]
    ring
  rw [hcalc]
  have hinner :
      springForce k p₀ p * effectiveMassDenom m M R p l -
          ((p - R) ^ 2 / m * springForce k p₀ p + (p - R) * (l / m) * F_L) =
        l * (springForce k p₀ p * (l / M) - (p - R) / m * F_L) := by
    rw [effectiveMassDenom_def]
    ring
  rw [hinner, mul_eq_zero, inv_eq_zero, or_iff_right hdenom]

/-- **Derivation of Equation (3)** (`\label{eq:fp}`, `initial_submission.tex:224-230`): for
$p^* \in [0, 2R]$ and $l^* = \sqrt{R^2 - (R - p^*)^2}$, the projectile acceleration vanishes at
$x^* = (p^*, 0, l^*, 0)$ if and only if $p^* = 0$, $p^* = 2R$, or $(p^*, F_L^*)$ satisfies the
moving equilibrium balance `IsMovingLatchedEquilibrium`. -/
theorem projectile_equilibrium_iff {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2 * R) :
    (springForce k p₀ p +
        (p - R) *
          activeContactForce m M R k p₀ F_L (mkState p 0 (latchPosOfProjPos R p) 0)) / m = 0 ↔
      p = 0 ∨ p = 2 * R ∨ IsMovingLatchedEquilibrium m M R k p₀ F_L p := by
  have hhol : holonomicConstraint R (mkState p 0 (latchPosOfProjPos R p) 0) = 0 :=
    holonomicConstraint_latchPosOfProjPos 0 0 hp₀ hp₂
  have hdenom : effectiveMassDenom m M R p (latchPosOfProjPos R p) ≠ 0 :=
    (effectiveMassDenom_pos_of_holonomicConstraint_eq_zero hm hM hR hhol).ne'
  rw [div_eq_zero_iff, or_iff_left hm.ne',
    projectile_force_balance_iff hdenom, mul_eq_zero, sub_eq_zero]
  simp only [IsMovingLatchedEquilibrium]
  rw [latchPosOfProjPos_eq_zero_iff hp₀ hp₂]
  tauto

/-- At any moving equilibrium $p^* \in [0, R)$ satisfying Equation (3), the active contact force is
$\tau = \frac{F_s(p^*)}{R - p^*} > 0$. -/
lemma activeContactForce_of_movingLatchedEquilibrium {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hp₀ : 0 ≤ p) (hpR : p < R)
    (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    activeContactForce m M R k p₀ F_L (mkState p 0 (latchPosOfProjPos R p) 0) =
      springForce k p₀ p / (R - p) := by
  have hbal :
      (springForce k p₀ p +
          (p - R) *
            activeContactForce m M R k p₀ F_L (mkState p 0 (latchPosOfProjPos R p) 0)) / m = 0 := by
    rw [projectile_equilibrium_iff hm hM hR hp₀ (by linarith)]
    exact Or.inr (Or.inr heq)
  rw [div_eq_zero_iff, or_iff_left hm.ne'] at hbal
  have hRp : R - p ≠ 0 := (sub_pos.mpr hpR).ne'
  rw [eq_div_iff hRp]
  linarith

/-- Any moving equilibrium $p^* \in [0, R)$ satisfying Equation (3) with $p_0 > R$ automatically
lies in the latched manifold $\mathrm{M}$ and satisfies `IsProjectileLatchedEquilibrium`. -/
theorem mem_latchedManifold_of_movingLatchedEquilibrium {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀_gt : R < p₀)
    (hp₀ : 0 ≤ p) (hpR : p < R)
    (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    mkState p 0 (latchPosOfProjPos R p) 0 ∈ latchedManifold m M R k p₀ F_L := by
  refine ⟨holonomicConstraint_latchPosOfProjPos 0 0 hp₀ (by linarith), ?_⟩
  rw [activeContactForce_of_movingLatchedEquilibrium hm hM hR hp₀ hpR heq]
  exact div_pos (springForce_pos hk (lt_trans hpR hp₀_gt)) (sub_pos.mpr hpR)

theorem isProjectileLatchedEquilibrium_of_movingLatchedEquilibrium {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀_gt : R < p₀)
    (hp₀ : 0 ≤ p) (hpR : p < R)
    (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    IsProjectileLatchedEquilibrium m M R k p₀ F_L (mkState p 0 (latchPosOfProjPos R p) 0) := by
  have hmem := mem_latchedManifold_of_movingLatchedEquilibrium hm hM hR hk hp₀_gt hp₀ hpR heq
  refine ⟨hmem, rfl, rfl, ?_⟩
  rw [contactForce_of_mem_latchedManifold hmem]
  simp only [projPos_mkState]
  rw [projectile_equilibrium_iff hm hM hR hp₀ (by linarith)]
  exact Or.inr (Or.inr heq)

/-! ### Proposition 3.1 and Corollary 3.1.1 -/

/-- **Proposition 3.1** (`\label{prop:FL}`, `initial_submission.tex:211-236`) and **Equation
(4)**: if $p^* \in [0, R)$ is a fixed point of the system satisfying the
moving equilibrium balance Equation (3) with latch force $F_L^*$, then
$F_L^* \le 0$. -/
theorem latchForce_nonpos_of_movingLatchedEquilibrium {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < k) (hp₀_gt : R < p₀)
    (hpR : p < R) (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    F_L ≤ 0 := by
  unfold IsMovingLatchedEquilibrium at heq
  have hFs : 0 < springForce k p₀ p := springForce_pos hk (lt_trans hpR hp₀_gt)
  have hl : 0 ≤ latchPosOfProjPos R p / M := div_nonneg (latchPosOfProjPos_nonneg R p) hM.le
  have hlhs : 0 ≤ springForce k p₀ p * (latchPosOfProjPos R p / M) := mul_nonneg hFs.le hl
  rw [heq] at hlhs
  have hcoeff : (p - R) / m < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hpR) hm
  exact nonpos_of_mul_nonneg_right hlhs hcoeff

/-- Strict form of Proposition 3.1: for any interior moving equilibrium $p^* \in (0, R)$, the latch
force $F_L^*$ is strictly negative ($F_L^* < 0$). -/
theorem latchForce_neg_of_pos_movingLatchedEquilibrium {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < k) (hp₀_gt : R < p₀)
    (hp_pos : 0 < p) (hpR : p < R) (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    F_L < 0 := by
  unfold IsMovingLatchedEquilibrium at heq
  have hFs : 0 < springForce k p₀ p := springForce_pos hk (lt_trans hpR hp₀_gt)
  have hl : 0 < latchPosOfProjPos R p / M :=
    div_pos (latchPosOfProjPos_pos hp_pos (by linarith)) hM
  have hlhs : 0 < springForce k p₀ p * (latchPosOfProjPos R p / M) := mul_pos hFs hl
  rw [heq] at hlhs
  have hcoeff : (p - R) / m < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hpR) hm
  exact neg_of_mul_pos_right hlhs hcoeff.le

/-- Any interior projectile latched equilibrium $x^* \in \mathrm{M}$ with $p^* \in (0, R)$ and
$l^* \ge 0$ satisfies Equation (3) and hence has strictly negative latch force $F_L^* < 0$. -/
theorem latchForce_neg_of_isProjectileLatchedEquilibrium {m M R k p₀ F_L : ℝ} {x : Fin 4 → ℝ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < k) (hp₀_gt : R < p₀)
    (hp_pos : 0 < projPos x) (hpR : projPos x < R) (hl_nonneg : 0 ≤ latchPos x)
    (heq : IsProjectileLatchedEquilibrium m M R k p₀ F_L x) :
    F_L < 0 := by
  have hR : 0 < R := lt_trans hp_pos hpR
  rcases heq with ⟨hmem, hdp, hdl, hacc⟩
  rw [contactForce_of_mem_latchedManifold hmem] at hacc
  have hx_eq : x = mkState (projPos x) 0 (latchPosOfProjPos R (projPos x)) 0 := by
    have hl_eq : latchPos x = latchPosOfProjPos R (projPos x) := by
      have hhol : holonomicConstraint R (mkState (projPos x) 0 (latchPos x) 0) = 0 := by
        have h1 := hmem.1
        rwa [← mkState_eta x, hdp, hdl] at h1
      exact (holonomicConstraint_mkState_eq_zero_iff hp_pos.le (by linarith) hl_nonneg).mp hhol
    exact state_ext rfl hdp hl_eq hdl
  rw [hx_eq] at hacc
  simp only [projPos_mkState] at hacc
  rw [projectile_equilibrium_iff hm hM hR hp_pos.le (by linarith)] at hacc
  rcases hacc with hp0 | hp2R | hmov
  · linarith
  · linarith
  · exact latchForce_neg_of_pos_movingLatchedEquilibrium hm hM hk hp₀_gt hp_pos hpR hmov

/-- **Proposition 3.1 (Full 4-component equilibrium form)** (`\label{prop:FL}`,
`initial_submission.tex:208-236`): if $x^* \in \mathrm{M}$ with $0 \le p^* \le R$ and $l^* \ge 0$
satisfies all four components $f(x^*, F_L^*) = 0$ of Equation (2), then $F_L^* \le 0$
unconditionally (with $F_L^* = 0$ when $p^* = 0$, $F_L^* < 0$ when $p^* \in (0, R)$, and no
solution at $p^* = R$). -/
theorem latchForce_nonpos_of_vectorField_eq_zero {m M R k p₀ F_L : ℝ} {x : Fin 4 → ℝ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < k) (hp₀_gt : R < p₀)
    (hp₀ : 0 ≤ projPos x) (hpR : projPos x ≤ R) (hl_nonneg : 0 ≤ latchPos x)
    (hmem : x ∈ latchedManifold m M R k p₀ F_L)
    (hvf : vectorField m M R k p₀ F_L x = 0) :
    F_L ≤ 0 := by
  have hdp : projVel x = 0 := congrFun hvf 0
  have hacc : (springForce k p₀ (projPos x) +
      (projPos x - R) * contactForce m M R k p₀ F_L x) / m = 0 := congrFun hvf 1
  have hdl : latchVel x = 0 := congrFun hvf 2
  have hlacc : (F_L + latchPos x * contactForce m M R k p₀ F_L x) / M = 0 := congrFun hvf 3
  rcases eq_or_lt_of_le hpR with hpR_eq | hpR_lt
  · rw [hpR_eq, sub_self, zero_mul, add_zero, div_eq_zero_iff, or_iff_left hm.ne'] at hacc
    linarith [springForce_pos hk hp₀_gt]
  · rcases eq_or_lt_of_le hp₀ with hp_eq | hp_pos
    · have hhol : holonomicConstraint R (mkState 0 0 (latchPos x) 0) = 0 := by
        have h1 := hmem.1
        rwa [← mkState_eta x, ← hp_eq, hdp, hdl] at h1
      have hl0 : latchPos x = 0 := by
        have hR : 0 < R := by linarith
        have hl_eq := (holonomicConstraint_mkState_eq_zero_iff (le_refl 0)
          (by linarith) hl_nonneg).mp hhol
        simpa using hl_eq
      rw [hl0, zero_mul, add_zero, div_eq_zero_iff, or_iff_left hM.ne'] at hlacc
      exact hlacc.le
    · have hproj : IsProjectileLatchedEquilibrium m M R k p₀ F_L x := ⟨hmem, hdp, hdl, hacc⟩
      exact (latchForce_neg_of_isProjectileLatchedEquilibrium hm hM hk hp₀_gt
        hp_pos hpR_lt hl_nonneg hproj).le

/-- **Errata note on Proposition 3.1**: the stationary boundary state
$x^* = (0, 0, 0, 0) \in \mathrm{M}$ satisfies the 3-component projectile equilibrium condition of
`initial_submission.tex:216` for every $F_L^* \in \mathbb{R}$, including positive pulling forces
$F_L^* > 0$ (consistent with `initial_submission.tex:667`). -/
theorem origin_isProjectileLatchedEquilibrium {m M R k p₀ : ℝ} (F_L : ℝ)
    (hm : 0 < m) (hR : 0 < R) (hk : 0 < k) (hp₀ : 0 < p₀) :
    IsProjectileLatchedEquilibrium m M R k p₀ F_L (mkState 0 0 0 0) := by
  have hmem : mkState 0 0 0 0 ∈ latchedManifold m M R k p₀ F_L :=
    origin_mem_latchedManifold F_L hm hR hk hp₀
  refine ⟨hmem, rfl, rfl, ?_⟩
  rw [contactForce_of_mem_latchedManifold hmem, activeContactForce_origin F_L hm.ne' hR.ne']
  simp only [projPos_mkState, springForce_def]
  field_simp [hm.ne', hR.ne']
  ring

/-- At the stationary boundary state $x^* = (0, 0, 0, 0) \in \mathrm{M}$, the latch coordinate is
$l^* = 0$, so the fourth component of the full Equation (2) vector field is
$\dot{x}_4 = (F_L + 0 \cdot \tau)/M = F_L/M \neq 0$ whenever $F_L \neq 0$. Thus $(0, 0, 0, 0)$ in
$E_{F_L^*}$ of Proposition 3.2 is an equilibrium of the 1-DoF projectile condition
`IsProjectileLatchedEquilibrium` rather than of the 4-component ODE when $F_L^* < 0$. -/
theorem origin_vectorField_ne_zero_of_ne_zero {m M R k p₀ F_L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : 0 < p₀) (hFL : F_L ≠ 0) :
    latchVel (vectorField m M R k p₀ F_L (mkState 0 0 0 0)) = F_L / M ∧
      vectorField m M R k p₀ F_L (mkState 0 0 0 0) ≠ 0 := by
  have hmem : mkState 0 0 0 0 ∈ latchedManifold m M R k p₀ F_L :=
    origin_mem_latchedManifold F_L hm hR hk hp₀
  have hlacc : latchVel (vectorField m M R k p₀ F_L (mkState 0 0 0 0)) = F_L / M := by
    rw [vectorField_eq_latchedVectorField hmem, latchedVectorField_def]
    simp
  refine ⟨hlacc, ?_⟩
  intro hzero
  have hdiv : F_L / M = 0 := by
    rw [← hlacc, hzero]
    rfl
  exact hFL ((div_eq_zero_iff.mp hdiv).resolve_right hM.ne')

/-- At any moving equilibrium $p^* \in (0, R)$ satisfying Equation (3), the fourth component
$\dot{x}_4 = \frac{1}{M}(F_L^* + l^*\tau)$ of the vector field in Equation (2) equals
$\frac{F_L^*}{M}\left(1 - \frac{M}{m}\right)$, which vanishes for $F_L^* < 0$ if and only if
$M = m$. -/
theorem latchedVectorField_latchAccel_of_movingLatchedEquilibrium {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hp₀ : 0 < p) (hpR : p < R)
    (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    latchVel (latchedVectorField m M R k p₀ F_L (mkState p 0 (latchPosOfProjPos R p) 0)) =
      F_L / M * (1 - M / m) := by
  simp only [latchedVectorField_def, latchVel_mkState, projPos_mkState, latchPos_mkState]
  rw [activeContactForce_of_movingLatchedEquilibrium hm hM hR hp₀.le hpR heq]
  unfold IsMovingLatchedEquilibrium at heq
  have hRp : R - p ≠ 0 := (sub_pos.mpr hpR).ne'
  have hFs : springForce k p₀ p * latchPosOfProjPos R p = -(R - p) * F_L * (M / m) := by
    have h1 : springForce k p₀ p * (latchPosOfProjPos R p / M) * M = (p - R) / m * F_L * M := by
      rw [heq]
    have h2 : springForce k p₀ p * (latchPosOfProjPos R p / M) * M =
        springForce k p₀ p * latchPosOfProjPos R p := by
      field_simp [hM.ne']
    rw [h2] at h1
    rw [h1]
    ring
  calc
    (F_L + latchPosOfProjPos R p * (springForce k p₀ p / (R - p))) / M =
        (F_L + springForce k p₀ p * latchPosOfProjPos R p / (R - p)) / M := by ring
    _ = (F_L + -(R - p) * F_L * (M / m) / (R - p)) / M := by rw [hFs]
    _ = F_L / M * (1 - M / m) := by
        field_simp [hRp, hM.ne', hm.ne']
        ring

/-- Under the constrained Lagrangian latch-force coupling $g_{2,\mathrm{Lag}} =
-\left(\frac{(R - p)^2}{m} + \frac{l^2}{M}\right)^{-1} \frac{l}{M}$, the geometric force balance
$F_s(p^*) l^* = (p^* - R) F_L^*$ makes all four components of `latchedVectorFieldLagrangian`
vanish simultaneously at $(p^*, 0, l^*, 0)$ for any positive masses $m, M > 0$. -/
theorem latchedVectorFieldLagrangian_eq_zero_of_balance {m M R k p₀ F_L p l : ℝ}
    (hdenom : effectiveMassDenom m M R p l ≠ 0)
    (hbal : springForce k p₀ p * l = (p - R) * F_L) :
    latchedVectorFieldLagrangian m M R k p₀ F_L (mkState p 0 l 0) = 0 := by
  rw [latchedVectorFieldLagrangian_def, mkState_eq_zero_iff]
  simp only [projVel_mkState, latchVel_mkState, projPos_mkState, latchPos_mkState,
    activeContactForceLagrangian_mkState_zero_vel, contactTermSpring_def,
    contactTermLatchLagrangian_def]
  refine ⟨trivial, ?_, trivial, ?_⟩
  · have hnum :
        springForce k p₀ p +
          (p - R) * (-(effectiveMassDenom m M R p l)⁻¹ * ((p - R) / m) * springForce k p₀ p +
            -(effectiveMassDenom m M R p l)⁻¹ * (l / M) * F_L) = 0 := by
      have hmul :
          effectiveMassDenom m M R p l *
            (springForce k p₀ p +
              (p - R) * (-(effectiveMassDenom m M R p l)⁻¹ * ((p - R) / m) * springForce k p₀ p +
                -(effectiveMassDenom m M R p l)⁻¹ * (l / M) * F_L)) = 0 := by
        have hstep :
            effectiveMassDenom m M R p l *
              (springForce k p₀ p +
                (p - R) * (-(effectiveMassDenom m M R p l)⁻¹ * ((p - R) / m) * springForce k p₀ p +
                  -(effectiveMassDenom m M R p l)⁻¹ * (l / M) * F_L)) =
              springForce k p₀ p * effectiveMassDenom m M R p l -
                ((p - R) ^ 2 / m * springForce k p₀ p + (p - R) * (l / M) * F_L) := by
          field_simp [hdenom]
          ring
        rw [hstep, effectiveMassDenom_def]
        have hdiv :
            springForce k p₀ p * ((R - p) ^ 2 / m + l ^ 2 / M) -
              ((p - R) ^ 2 / m * springForce k p₀ p + (p - R) * (l / M) * F_L) =
              (l / M) * (springForce k p₀ p * l - (p - R) * F_L) := by
          ring
        rw [hdiv, hbal, sub_self, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hdenom
    rw [hnum, zero_div]
  · have hnum :
        F_L +
          l * (-(effectiveMassDenom m M R p l)⁻¹ * ((p - R) / m) * springForce k p₀ p +
            -(effectiveMassDenom m M R p l)⁻¹ * (l / M) * F_L) = 0 := by
      have hmul :
          effectiveMassDenom m M R p l *
            (F_L +
              l * (-(effectiveMassDenom m M R p l)⁻¹ * ((p - R) / m) * springForce k p₀ p +
                -(effectiveMassDenom m M R p l)⁻¹ * (l / M) * F_L)) = 0 := by
        have hstep :
            effectiveMassDenom m M R p l *
              (F_L +
                l * (-(effectiveMassDenom m M R p l)⁻¹ * ((p - R) / m) * springForce k p₀ p +
                  -(effectiveMassDenom m M R p l)⁻¹ * (l / M) * F_L)) =
              F_L * effectiveMassDenom m M R p l -
                (l * ((p - R) / m) * springForce k p₀ p + l ^ 2 / M * F_L) := by
          field_simp [hdenom]
          ring
        rw [hstep, effectiveMassDenom_def]
        have hdiv :
            F_L * ((R - p) ^ 2 / m + l ^ 2 / M) -
              (l * ((p - R) / m) * springForce k p₀ p + l ^ 2 / M * F_L) =
              -((p - R) / m) * (springForce k p₀ p * l - (p - R) * F_L) := by
          ring
        rw [hdiv, hbal, sub_self, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hdenom
    rw [hnum, zero_div]

/-- **Corollary 3.1.1** (`\label{col:fp}`, `initial_submission.tex:237-244`): when the latch force
is $F_L^* = 0$ in the latched mode ($p^* \in [0, R]$), the corresponding fixed point satisfying
Equation (3) is $p^* = 0$. -/
theorem projPos_eq_zero_of_latchForce_eq_zero {m M R k p₀ p : ℝ}
    (hM : 0 < M) (hk : 0 < k) (hp₀_gt : R < p₀) (hp₀ : 0 ≤ p) (hpR : p ≤ R)
    (heq : IsMovingLatchedEquilibrium m M R k p₀ 0 p) :
    p = 0 := by
  unfold IsMovingLatchedEquilibrium at heq
  rw [mul_zero] at heq
  have hFs : springForce k p₀ p ≠ 0 := (springForce_pos hk (lt_of_le_of_lt hpR hp₀_gt)).ne'
  rcases mul_eq_zero.mp heq with h1 | h2
  · exact False.elim (hFs h1)
  · rw [div_eq_zero_iff, or_iff_left hM.ne',
      latchPosOfProjPos_eq_zero_iff hp₀ (by linarith)] at h2
    rcases h2 with rfl | h2R
    · rfl
    · linarith

/-- **Corollary 3.1.1 (4D state-space form)** (`\label{col:fp}`, `initial_submission.tex:237-244`):
when $F_L^* = 0$, the unique constrained projectile latched equilibrium $x^* \in \mathrm{M}$ with
$0 \le p^* \le R$ and $l^* \ge 0$ is the origin state $x^* = (0, 0, 0, 0)^\top$ ($p^* = 0$). -/
theorem projPos_eq_zero_of_isProjectileLatchedEquilibrium_zero {m M R k p₀ : ℝ} {x : Fin 4 → ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀_gt : R < p₀)
    (hp₀ : 0 ≤ projPos x) (hpR : projPos x ≤ R) (hl_nonneg : 0 ≤ latchPos x)
    (heq : IsProjectileLatchedEquilibrium m M R k p₀ 0 x) :
    projPos x = 0 ∧ x = mkState 0 0 0 0 := by
  rcases heq with ⟨hmem, hdp, hdl, hacc⟩
  rw [contactForce_of_mem_latchedManifold hmem] at hacc
  have hl_eq : latchPos x = latchPosOfProjPos R (projPos x) := by
    have hhol : holonomicConstraint R (mkState (projPos x) 0 (latchPos x) 0) = 0 := by
      have h1 := hmem.1
      rwa [← mkState_eta x, hdp, hdl] at h1
    exact (holonomicConstraint_mkState_eq_zero_iff hp₀ (by linarith) hl_nonneg).mp hhol
  have hx_eq : x = mkState (projPos x) 0 (latchPosOfProjPos R (projPos x)) 0 :=
    state_ext rfl hdp hl_eq hdl
  rw [hx_eq] at hacc
  simp only [projPos_mkState] at hacc
  rw [projectile_equilibrium_iff hm hM hR hp₀ (by linarith)] at hacc
  have hp_zero : projPos x = 0 := by
    rcases hacc with hp0 | hp2R | hmov
    · exact hp0
    · linarith
    · exact projPos_eq_zero_of_latchForce_eq_zero hM hk hp₀_gt hp₀ hpR hmov
  refine ⟨hp_zero, ?_⟩
  rw [hx_eq, hp_zero, latchPosOfProjPos_zero]

theorem movingLatchedEquilibrium_zero_iff {m M R k p₀ p : ℝ}
    (hM : 0 < M) (hk : 0 < k) (hp₀_gt : R < p₀) (hp₀ : 0 ≤ p) (hpR : p ≤ R) :
    IsMovingLatchedEquilibrium m M R k p₀ 0 p ↔ p = 0 := by
  constructor
  · exact projPos_eq_zero_of_latchForce_eq_zero hM hk hp₀_gt hp₀ hpR
  · rintro rfl
    simp [IsMovingLatchedEquilibrium]

/-! ### Quartic polynomial $D(p^*)$ (Equation (6)) and Proposition 3.2 -/

/-- The 4th-degree polynomial $D(p^*)$ from Equation (6) (`\label{eq:fixedpoint}`,
`initial_submission.tex:258-263`):
$$D(p^*) = -\frac{k^2}{M^2}p^{*4} + \left(\frac{2Rk^2}{M^2} + \frac{2k^2p_0}{M^2}\right)p^{*3}
- \left(\frac{F_L^{*2}}{m^2} + \frac{k^2p_0^2}{M^2} + \frac{4Rk^2p_0}{M^2}\right)p^{*2}
+ \left(\frac{2F_L^{*2}R}{m^2} + \frac{2Rk^2p_0^2}{M^2}\right)p^* - \frac{F_L^{*2}R^2}{m^2}.$$ -/
noncomputable def fixedPointQuartic (m M R k p₀ F_L p : ℝ) : ℝ :=
  -k ^ 2 / M ^ 2 * p ^ 4 +
    (2 * R * k ^ 2 / M ^ 2 + 2 * k ^ 2 * p₀ / M ^ 2) * p ^ 3 -
    (F_L ^ 2 / m ^ 2 + k ^ 2 * p₀ ^ 2 / M ^ 2 + 4 * R * k ^ 2 * p₀ / M ^ 2) * p ^ 2 +
    (2 * F_L ^ 2 * R / m ^ 2 + 2 * R * k ^ 2 * p₀ ^ 2 / M ^ 2) * p -
    F_L ^ 2 * R ^ 2 / m ^ 2

lemma fixedPointQuartic_def (m M R k p₀ F_L p : ℝ) :
    fixedPointQuartic m M R k p₀ F_L p =
      -k ^ 2 / M ^ 2 * p ^ 4 +
        (2 * R * k ^ 2 / M ^ 2 + 2 * k ^ 2 * p₀ / M ^ 2) * p ^ 3 -
        (F_L ^ 2 / m ^ 2 + k ^ 2 * p₀ ^ 2 / M ^ 2 + 4 * R * k ^ 2 * p₀ / M ^ 2) * p ^ 2 +
        (2 * F_L ^ 2 * R / m ^ 2 + 2 * R * k ^ 2 * p₀ ^ 2 / M ^ 2) * p -
        F_L ^ 2 * R ^ 2 / m ^ 2 := rfl

/-- Equation (6) is the exact expansion of the squared moving fixed-point balance
$k^2(p_0^2 - 2p^*p_0 + p^{*2})\frac{2Rp^* - p^{*2}}{M^2} -
\frac{p^{*2} + R^2 - 2Rp^*}{m^2}F_L^{*2}$ (`initial_submission.tex:257-263`). -/
lemma fixedPointQuartic_eq_sq_balance (m M R k p₀ F_L p : ℝ) :
    fixedPointQuartic m M R k p₀ F_L p =
      k ^ 2 * (p₀ ^ 2 - 2 * p * p₀ + p ^ 2) * ((2 * R * p - p ^ 2) / M ^ 2) -
        (p ^ 2 + R ^ 2 - 2 * R * p) / m ^ 2 * F_L ^ 2 := by
  unfold fixedPointQuartic
  ring

/-- For $p \in [0, 2R]$, $D(p)$ is the difference of the squares of the two sides of Equation (3):
$D(p) = \left(F_s(p) \frac{\sqrt{R^2 - (R - p)^2}}{M}\right)^2 -
\left(\frac{p - R}{m} F_L\right)^2$. -/
lemma fixedPointQuartic_eq_sq_sub_sq {m M R k p₀ F_L p : ℝ}
    (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2 * R) :
    fixedPointQuartic m M R k p₀ F_L p =
      (springForce k p₀ p * (latchPosOfProjPos R p / M)) ^ 2 - ((p - R) / m * F_L) ^ 2 := by
  rw [fixedPointQuartic_eq_sq_balance, mul_pow, div_pow, sq_latchPosOfProjPos hp₀ hp₂,
    springForce_def]
  ring

/-- For $p^* \in [0, R]$ and non-positive latch force $F_L^* \le 0$, the moving equilibrium balance
Equation (3) holds if and only if $D(p^*) = 0$. -/
theorem isMovingLatchedEquilibrium_iff_fixedPointQuartic_eq_zero {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < k) (hp₀_gt : R < p₀)
    (hp₀ : 0 ≤ p) (hpR : p ≤ R) (hFL : F_L ≤ 0) :
    IsMovingLatchedEquilibrium m M R k p₀ F_L p ↔ fixedPointQuartic m M R k p₀ F_L p = 0 := by
  rw [IsMovingLatchedEquilibrium, fixedPointQuartic_eq_sq_sub_sq hp₀ (by linarith), sub_eq_zero]
  have hlhs : 0 ≤ springForce k p₀ p * (latchPosOfProjPos R p / M) :=
    mul_nonneg (springForce_pos hk (lt_of_le_of_lt hpR hp₀_gt)).le
      (div_nonneg (latchPosOfProjPos_nonneg R p) hM.le)
  have hrhs : 0 ≤ (p - R) / m * F_L :=
    mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpR) hm.le) hFL
  constructor
  · intro h
    rw [h]
  · intro hsq
    nlinarith [sq_nonneg (springForce k p₀ p * (latchPosOfProjPos R p / M) - (p - R) / m * F_L)]

@[simp]
lemma fixedPointQuartic_zero (m M R k p₀ F_L : ℝ) :
    fixedPointQuartic m M R k p₀ F_L 0 = -(F_L ^ 2 * R ^ 2 / m ^ 2) := by
  unfold fixedPointQuartic
  ring

@[simp]
lemma fixedPointQuartic_radius (m M R k p₀ F_L : ℝ) :
    fixedPointQuartic m M R k p₀ F_L R = k ^ 2 * R ^ 2 * (R - p₀) ^ 2 / M ^ 2 := by
  unfold fixedPointQuartic
  ring

@[simp]
lemma fixedPointQuartic_two_mul_radius (m M R k p₀ F_L : ℝ) :
    fixedPointQuartic m M R k p₀ F_L (2 * R) = -(F_L ^ 2 * R ^ 2 / m ^ 2) := by
  unfold fixedPointQuartic
  ring

lemma fixedPointQuartic_zero_lt_zero {m R F_L : ℝ} (M k p₀ : ℝ)
    (hm : 0 < m) (hR : 0 < R) (hFL : F_L ≠ 0) :
    fixedPointQuartic m M R k p₀ F_L 0 < 0 := by
  rw [fixedPointQuartic_zero, neg_lt_zero]
  exact div_pos (mul_pos (sq_pos_of_ne_zero hFL) (sq_pos_of_pos hR)) (sq_pos_of_pos hm)

lemma fixedPointQuartic_radius_gt_zero {M R k p₀ : ℝ} (m F_L : ℝ)
    (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) :
    0 < fixedPointQuartic m M R k p₀ F_L R := by
  rw [fixedPointQuartic_radius]
  exact div_pos
    (mul_pos (mul_pos (sq_pos_of_pos hk) (sq_pos_of_pos hR))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hp₀.ne)))
    (sq_pos_of_pos hM)

lemma fixedPointQuartic_two_mul_radius_lt_zero {m R F_L : ℝ} (M k p₀ : ℝ)
    (hm : 0 < m) (hR : 0 < R) (hFL : F_L ≠ 0) :
    fixedPointQuartic m M R k p₀ F_L (2 * R) < 0 := by
  rw [fixedPointQuartic_two_mul_radius, neg_lt_zero]
  exact div_pos (mul_pos (sq_pos_of_ne_zero hFL) (sq_pos_of_pos hR)) (sq_pos_of_pos hm)

lemma continuous_fixedPointQuartic (m M R k p₀ F_L : ℝ) :
    Continuous (fixedPointQuartic m M R k p₀ F_L) := by
  unfold fixedPointQuartic
  fun_prop

/-- By the Intermediate Value Theorem on $[R, 2R]$, $D(p^*) = 0$ also has a root in $(R, 2R)$
whenever $F_L^* \neq 0$ (`initial_submission.tex:274`). -/
theorem exists_root_fixedPointQuartic_Ioo_radius_two_mul_radius {m M R k p₀ F_L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) (hFL : F_L ≠ 0) :
    ∃ p ∈ Set.Ioo R (2 * R), fixedPointQuartic m M R k p₀ F_L p = 0 := by
  have hlt : R ≤ 2 * R := by linarith
  have hcont : ContinuousOn (fixedPointQuartic m M R k p₀ F_L) (Set.Icc R (2 * R)) :=
    (continuous_fixedPointQuartic m M R k p₀ F_L).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Ioo (fixedPointQuartic m M R k p₀ F_L (2 * R))
      (fixedPointQuartic m M R k p₀ F_L R) :=
    ⟨fixedPointQuartic_two_mul_radius_lt_zero M k p₀ hm hR hFL,
      fixedPointQuartic_radius_gt_zero m F_L hM hR hk hp₀⟩
  exact intermediate_value_Ioo' hlt hcont hmem

/-- **Proposition 3.2 (Existence and Uniqueness of Moving Latched Fixed Point)**
(`\label{prop:fixed}`, `initial_submission.tex:247-358`): for every strictly negative latch force
$F_L^* < 0$, there exists a unique projectile position $p^* \in (0, R)$ satisfying Equation (3)
(and equivalently $D(p^*) = 0$), with $l^* = \sqrt{R^2 - (R - p^*)^2} \in (0, R)$ satisfying
the holonomic constraint Equation (1). -/
theorem existsUnique_movingLatchedEquilibrium_Ioo {m M R k p₀ F_L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) (hFL : F_L < 0) :
    ∃! p, p ∈ Set.Ioo 0 R ∧ IsMovingLatchedEquilibrium m M R k p₀ F_L p := by
  have hcont : ContinuousOn (fixedPointQuartic m M R k p₀ F_L) (Set.Icc 0 R) :=
    (continuous_fixedPointQuartic m M R k p₀ F_L).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Ioo (fixedPointQuartic m M R k p₀ F_L 0)
      (fixedPointQuartic m M R k p₀ F_L R) :=
    ⟨fixedPointQuartic_zero_lt_zero M k p₀ hm hR hFL.ne,
      fixedPointQuartic_radius_gt_zero m F_L hM hR hk hp₀⟩
  rcases intermediate_value_Ioo hR.le hcont hmem with ⟨p, hpIoo, hpRoot⟩
  refine ⟨p, ⟨hpIoo, ?_⟩, ?_⟩
  · exact (isMovingLatchedEquilibrium_iff_fixedPointQuartic_eq_zero hm hM hk hp₀
      hpIoo.1.le hpIoo.2.le hFL.le).mpr hpRoot
  · rintro q ⟨hqIoo, hqEq⟩
    have hqRoot : fixedPointQuartic m M R k p₀ F_L q = 0 :=
      (isMovingLatchedEquilibrium_iff_fixedPointQuartic_eq_zero hm hM hk hp₀
        hqIoo.1.le hqIoo.2.le hFL.le).mp hqEq
    have hfactor : ∀ r ∈ Set.Ioo 0 R,
        fixedPointQuartic m M R k p₀ F_L r / (R - r) ^ 2 =
          (k / M) ^ 2 * ((p₀ - r) / (R - r)) ^ 2 * (2 * R * r - r ^ 2) - (F_L / m) ^ 2 := by
      intro r hr
      have hRr : R - r ≠ 0 := (sub_pos.mpr hr.2).ne'
      rw [fixedPointQuartic_eq_sq_balance]
      field_simp [hRr, hm.ne', hM.ne']
      ring
    have hmono : ∀ {r₁ r₂ : ℝ}, r₁ ∈ Set.Ioo 0 R → r₂ ∈ Set.Ioo 0 R → r₁ < r₂ →
        fixedPointQuartic m M R k p₀ F_L r₁ / (R - r₁) ^ 2 <
          fixedPointQuartic m M R k p₀ F_L r₂ / (R - r₂) ^ 2 := by
      intro r₁ r₂ hr₁ hr₂ hlt
      rw [hfactor r₁ hr₁, hfactor r₂ hr₂]
      apply sub_lt_sub_right
      have hkM : 0 < (k / M) ^ 2 := sq_pos_of_pos (div_pos hk hM)
      have hRr₁ : 0 < R - r₁ := sub_pos.mpr hr₁.2
      have hRr₂ : 0 < R - r₂ := sub_pos.mpr hr₂.2
      have hrat_pos : 0 < (p₀ - r₁) / (R - r₁) :=
        div_pos (by linarith) hRr₁
      have hrat_lt : (p₀ - r₁) / (R - r₁) < (p₀ - r₂) / (R - r₂) := by
        rw [div_lt_div_iff₀ hRr₁ hRr₂]
        nlinarith
      have hrat_sq_lt : ((p₀ - r₁) / (R - r₁)) ^ 2 < ((p₀ - r₂) / (R - r₂)) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_pos hrat_pos, abs_of_pos (lt_trans hrat_pos hrat_lt)]
          exact hrat_lt)
      have hrad_pos : 0 < 2 * R * r₁ - r₁ ^ 2 := by
        nlinarith [hr₁.1, hr₁.2]
      have hrad_lt : 2 * R * r₁ - r₁ ^ 2 < 2 * R * r₂ - r₂ ^ 2 := by
        nlinarith [hr₁.2, hr₂.2]
      have hmul1 : (k / M) ^ 2 * ((p₀ - r₁) / (R - r₁)) ^ 2 <
          (k / M) ^ 2 * ((p₀ - r₂) / (R - r₂)) ^ 2 :=
        mul_lt_mul_of_pos_left hrat_sq_lt hkM
      exact mul_lt_mul'' hmul1 hrad_lt (mul_pos hkM (sq_pos_of_pos hrat_pos)).le hrad_pos.le
    rcases lt_trichotomy q p with hlt | rfl | hgt
    · have h1 := hmono hqIoo hpIoo hlt
      rw [hpRoot, hqRoot, zero_div, zero_div] at h1
      exact False.elim (lt_irrefl 0 h1)
    · rfl
    · have h1 := hmono hpIoo hqIoo hgt
      rw [hpRoot, hqRoot, zero_div, zero_div] at h1
      exact False.elim (lt_irrefl 0 h1)

/-- The two-element set $E_{F_L^*} = \{(0, 0, 0, 0)^\top, (p^*, 0, l^*, 0)^\top\}$ of fixed points
in the Latched Mode from Equation (5) in Proposition 3.2 (`\label{prop:fixed}`,
`initial_submission.tex:249-251`). -/
noncomputable def latchedEquilibriumPair (R p : ℝ) : Set (Fin 4 → ℝ) :=
  {mkState 0 0 0 0, mkState p 0 (latchPosOfProjPos R p) 0}

/-- **Proposition 3.2 (Inclusion $E_{F_L^*} \subset \mathrm{M}$ and Distinctness)**
(`\label{prop:fixed}`, `initial_submission.tex:248-253`): for $F_L^* < 0$ and the moving fixed point
$p^* \in (0, R)$ satisfying Equation (3), we have $l^* = \sqrt{R^2 - (R - p^*)^2} \in (0, R)$,
$E_{F_L^*} \subseteq \mathrm{M}$, and the two equilibrium states $(0, 0, 0, 0)^\top$ and
$(p^*, 0, l^*, 0)^\top$ are distinct. -/
theorem latchedEquilibriumPair_subset_latchedManifold {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀)
    (hp : p ∈ Set.Ioo 0 R) (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    latchPosOfProjPos R p ∈ Set.Ioo 0 R ∧
      latchedEquilibriumPair R p ⊆ latchedManifold m M R k p₀ F_L ∧
      mkState p 0 (latchPosOfProjPos R p) 0 ≠ mkState 0 0 0 0 := by
  refine ⟨⟨latchPosOfProjPos_pos hp.1 (by linarith [hp.2]),
      latchPosOfProjPos_lt_radius hp.1.le hp.2⟩, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl
    · exact origin_mem_latchedManifold F_L hm hR hk (lt_trans hR hp₀)
    · exact mem_latchedManifold_of_movingLatchedEquilibrium hm hM hR hk hp₀ hp.1.le hp.2 heq
  · intro h
    have hp0 : p = 0 := congrFun h 0
    linarith [hp.1]

/-- **Proposition 3.2 (Exact two-point equilibrium set)** (`\label{prop:fixed}`,
`initial_submission.tex:247-253`): for any $F_L^* < 0$ and the unique moving equilibrium
$p^* \in (0, R)$, the set of all constrained projectile latched equilibria $x^* \in \mathrm{M}$
within the physical domain $0 \le p^* \le R$, $l^* \ge 0$ is precisely the two-element set
$E_{F_L^*} = \{(0, 0, 0, 0)^\top, (p^*, 0, l^*, 0)^\top\} \subset \mathrm{M}$. -/
theorem projectileLatchedEquilibrium_set_eq_pair {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) (hFL : F_L < 0)
    (hp : p ∈ Set.Ioo 0 R) (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    {x : Fin 4 → ℝ | 0 ≤ projPos x ∧ projPos x ≤ R ∧ 0 ≤ latchPos x ∧
      IsProjectileLatchedEquilibrium m M R k p₀ F_L x} = latchedEquilibriumPair R p := by
  ext x
  simp only [Set.mem_ofPred_eq, latchedEquilibriumPair, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx0, hxR, hxl, hmem, hdp, hdl, hacc⟩
    rw [contactForce_of_mem_latchedManifold hmem] at hacc
    have hl_eq : latchPos x = latchPosOfProjPos R (projPos x) := by
      have hhol : holonomicConstraint R (mkState (projPos x) 0 (latchPos x) 0) = 0 := by
        have h1 := hmem.1
        rwa [← mkState_eta x, hdp, hdl] at h1
      exact (holonomicConstraint_mkState_eq_zero_iff hx0 (by linarith) hxl).mp hhol
    have hx_eq : x = mkState (projPos x) 0 (latchPosOfProjPos R (projPos x)) 0 :=
      state_ext rfl hdp hl_eq hdl
    rw [hx_eq] at hacc
    simp only [projPos_mkState] at hacc
    rw [projectile_equilibrium_iff hm hM hR hx0 (by linarith)] at hacc
    rcases hacc with hp0 | hp2R | hmov
    · left
      rw [hx_eq, hp0, latchPosOfProjPos_zero]
    · linarith
    · rcases eq_or_lt_of_le hx0 with hp0 | hpos
      · left
        rw [hx_eq, ← hp0, latchPosOfProjPos_zero]
      · rcases eq_or_lt_of_le hxR with hpR | hltR
        · unfold IsMovingLatchedEquilibrium at hmov
          rw [hpR, sub_self, zero_div, zero_mul, latchPosOfProjPos_self hR.le] at hmov
          have hFs : 0 < springForce k p₀ R := springForce_pos hk hp₀
          have hRM : 0 < R / M := div_pos hR hM
          linarith [mul_pos hFs hRM]
        · right
          have huniq := (existsUnique_movingLatchedEquilibrium_Ioo hm hM hR hk hp₀ hFL).unique
            ⟨⟨hpos, hltR⟩, hmov⟩ ⟨hp, heq⟩
          rw [hx_eq, huniq]
  · rintro (rfl | rfl)
    · refine ⟨le_rfl, hR.le, le_rfl, origin_isProjectileLatchedEquilibrium F_L hm hR hk
        (lt_trans hR hp₀)⟩
    · refine ⟨hp.1.le, hp.2.le, latchPosOfProjPos_nonneg R p,
        isProjectileLatchedEquilibrium_of_movingLatchedEquilibrium hm hM hR hk hp₀
          hp.1.le hp.2 heq⟩

end Papers.arxiv_2405_18421
