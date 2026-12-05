module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2405_20502.ClosedLoopODE
public import Papers.arxiv_2405_20502.UniformBounds

import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.OrderClosed

/-!
# Clamped Regularity, A Priori Bounds, and Uniqueness for the Closed-Loop Quadrotor ODE

This module provides the global Lipschitz regularization (`clampedQuadRHS`), uniform a priori
state/force bounds (`closedLoopQuadrotor_state_bound`), and local uniqueness theorems
(`closedLoopQuadrotor_unique_of_pos_third`, `closedLoopQuadrotor_unique_from_first`) used to prove
Theorem 12 and Corollary 3 of Mohamed
Serry, Haocheng Chang, and Jun Liu, *"Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal
Safety Guarantees"*, arXiv:2405.20502v1, under standard Lean axioms.

## Main declarations

- **Clamping and Lipschitz regularization**: `quadState`, `clampReal`, `clampFd`, `clampState`,
  `clampedQuadRHS`, `continuousOn_clampedQuadRHS`, `lipschitz_clampedQuadRHS`,
  `clampedQuadRHS_eq_of_mem`.
- **A priori bounds and uniqueness**: `closedLoopQuadrotor_state_bound`,
  `closedLoopQuadrotor_unique_of_pos_third_on`, `closedLoopQuadrotor_unique_of_pos_third`,
  `closedLoopQuadrotor_unique_from_first`, `closedLoopQuadrotor_mono`.

## Source correspondence

- Preparation for Section VI-C (lines 807–901): ODE vectorization (`quadState`), compact
  box clamping for Picard–Lindelöf / `PaperLib.Analysis.ODE.NonautonomousFlow`, a priori
  Lyapunov-derived state bounds, and uniqueness up to loss of positive vertical force.

## Formalization Notes

None in this module (the printed $\dot{F}_d$ formula erratum in `\label{eq:Fd_dot}` is
formalized in `ClosedLoopODE`, and the printed $t_m$ prefactor erratum in `\label{eq:Tm}` is
formalized in `UniformBounds`).
-/

namespace Papers.arxiv_2405_20502

open Matrix Set Function
open scoped Matrix Topology

public section

/-! ### 1. State Carrier, Clamping, and Compact-Box Regularization -/

/-- Canonical Euclidean/Pi sup-norm state carrier `(p, v, R, ω)` for the closed-loop quadrotor
ODE, equipping `R` with the entrywise sup-norm via `Fin 3 → Fin 3 → ℝ`. -/
abbrev quadState : Type :=
  (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- Clamp a real number `x` to the closed interval `[lo, hi]`. -/
def clampReal (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem clampReal_def (lo hi x : ℝ) : clampReal lo hi x = max lo (min hi x) := by rfl

theorem clampReal_mem {lo hi : ℝ} (hle : lo ≤ hi) (x : ℝ) :
    clampReal lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

@[simp] theorem clampReal_eq_self {lo hi x : ℝ} (hx : x ∈ Icc lo hi) :
    clampReal lo hi x = x := by
  rw [clampReal_def, min_eq_right hx.2, max_eq_right hx.1]

theorem abs_clampReal_sub_le (lo hi x y : ℝ) :
    |clampReal lo hi x - clampReal lo hi y| ≤ |x - y| := by
  have hmin : |min hi x - min hi y| ≤ |x - y| := by
    rw [show min hi x = -max (-hi) (-x) by rw [← min_neg_neg, neg_neg, neg_neg],
      show min hi y = -max (-hi) (-y) by rw [← min_neg_neg, neg_neg, neg_neg],
      neg_sub_neg, max_comm (-hi) (-x), max_comm (-hi) (-y)]
    simpa only [neg_sub_neg, abs_neg] using abs_max_sub_max_le_abs (-y) (-x) (-hi)
  rw [clampReal_def, clampReal_def, max_comm lo, max_comm lo]
  exact (abs_max_sub_max_le_abs _ _ lo).trans hmin

theorem continuous_clampReal (lo hi : ℝ) : Continuous (clampReal lo hi) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      abs_clampReal_sub_le lo hi x y).continuous

/-- Clamp desired force `F : Fin 3 → ℝ` into `[-BF, BF] × [-BF, BF] × [εHalf, BF]`. -/
def clampFd (εHalf BF : ℝ) (F : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![clampReal (-BF) BF (F 0), clampReal (-BF) BF (F 1), clampReal εHalf BF (F 2)]

theorem clampFd_def (εHalf BF : ℝ) (F : Fin 3 → ℝ) :
    clampFd εHalf BF F =
      ![clampReal (-BF) BF (F 0), clampReal (-BF) BF (F 1), clampReal εHalf BF (F 2)] := by rfl

theorem clampFd_mem {εHalf BF : ℝ} (hε : εHalf ≤ BF) (hB : 0 ≤ BF) (F : Fin 3 → ℝ) :
    clampFd εHalf BF F 0 ∈ Icc (-BF) BF ∧
      clampFd εHalf BF F 1 ∈ Icc (-BF) BF ∧
      clampFd εHalf BF F 2 ∈ Icc εHalf BF :=
  ⟨clampReal_mem (by linarith) (F 0), clampReal_mem (by linarith) (F 1),
    clampReal_mem hε (F 2)⟩

theorem clampFd_eq_self {εHalf BF : ℝ} {F : Fin 3 → ℝ} (h0 : |F 0| ≤ BF) (h1 : |F 1| ≤ BF)
    (h2 : F 2 ∈ Icc εHalf BF) : clampFd εHalf BF F = F := by
  ext i; fin_cases i <;> [exact clampReal_eq_self (abs_le.mp h0);
    exact clampReal_eq_self (abs_le.mp h1); exact clampReal_eq_self h2]

theorem norm_clampFd_sub_le (εHalf BF : ℝ) (F G : Fin 3 → ℝ) :
    ‖clampFd εHalf BF F - clampFd εHalf BF G‖ ≤ ‖F - G‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
  have hi (k : Fin 3) : |F k - G k| ≤ ‖F - G‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (F - G) k
  fin_cases i
  · exact (abs_clampReal_sub_le (-BF) BF (F 0) (G 0)).trans (hi 0)
  · exact (abs_clampReal_sub_le (-BF) BF (F 1) (G 1)).trans (hi 1)
  · exact (abs_clampReal_sub_le εHalf BF (F 2) (G 2)).trans (hi 2)

theorem continuous_clampFd (εHalf BF : ℝ) : Continuous (clampFd εHalf BF) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun F G ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      norm_clampFd_sub_le εHalf BF F G).continuous

private def clampSym {ι : Type*} (B : ℝ) (x : ι → ℝ) : ι → ℝ := fun i ↦ clampReal (-B) B (x i)

private lemma norm_clampSym_le {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B) (x : ι → ℝ) :
    ‖clampSym B x‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr fun i ↦ by
  simpa only [clampSym, Real.norm_eq_abs] using abs_le.mpr (clampReal_mem (by linarith) (x i))

private lemma clampSym_eq_self {ι : Type*} [Fintype ι] {B : ℝ} {x : ι → ℝ} (hx : ‖x‖ ≤ B) :
    clampSym B x = x := funext fun i ↦ clampReal_eq_self (abs_le.mp <| by
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hx)

private lemma norm_clampSym_sub_le {ι : Type*} [Fintype ι] (B : ℝ) (x y : ι → ℝ) :
    ‖clampSym B x - clampSym B y‖ ≤ ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ (abs_clampReal_sub_le (-B) B _ _).trans
    (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) i)

/-- Clamp all coordinates of `X : quadState` to `[-BX, BX]`. -/
def clampState (BX : ℝ) (X : quadState) : quadState :=
  (clampSym BX X.1, clampSym BX X.2.1, (fun i ↦ clampSym BX (X.2.2.1 i)), clampSym BX X.2.2.2)

theorem clampState_def (BX : ℝ) (X : quadState) :
    clampState BX X = ((fun i ↦ clampReal (-BX) BX (X.1 i)),
      (fun i ↦ clampReal (-BX) BX (X.2.1 i)), (fun i j ↦ clampReal (-BX) BX (X.2.2.1 i j)),
      (fun i ↦ clampReal (-BX) BX (X.2.2.2 i))) := by rfl

theorem norm_clampState_le {BX : ℝ} (hB : 0 ≤ BX) (X : quadState) : ‖clampState BX X‖ ≤ BX :=
  max_le (norm_clampSym_le hB _) (max_le (norm_clampSym_le hB _)
    (max_le ((pi_norm_le_iff_of_nonneg hB).mpr fun _ ↦ norm_clampSym_le hB _)
      (norm_clampSym_le hB _)))

theorem clampState_eq_self {BX : ℝ} {X : quadState} (hX : ‖X‖ ≤ BX) : clampState BX X = X := by
  rcases X with ⟨p, v, R, ω⟩
  have h1 : ‖p‖ ≤ BX := (le_max_left _ _).trans hX
  have h2 : ‖v‖ ≤ BX := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have h3 : ‖R‖ ≤ BX := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have h4 : ‖ω‖ ≤ BX := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  change (clampSym BX p, clampSym BX v, (fun i ↦ clampSym BX (R i)), clampSym BX ω) = _
  rw [clampSym_eq_self h1, clampSym_eq_self h2,
    show (fun i ↦ clampSym BX (R i)) = R from
      funext fun i ↦ clampSym_eq_self ((norm_le_pi_norm R i).trans h3), clampSym_eq_self h4]

theorem norm_clampState_sub_le (BX : ℝ) (X Y : quadState) :
    ‖clampState BX X - clampState BX Y‖ ≤ ‖X - Y‖ := by
  refine max_le ((norm_clampSym_sub_le BX X.1 Y.1).trans (le_max_left ‖X.1 - Y.1‖ _))
    (max_le ((norm_clampSym_sub_le BX X.2.1 Y.2.1).trans
      ((le_max_left ‖X.2.1 - Y.2.1‖ _).trans (le_max_right ‖X.1 - Y.1‖ _))) (max_le ?_ ?_))
  · exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      (norm_clampSym_sub_le BX (X.2.2.1 i) (Y.2.2.1 i)).trans
        (norm_le_pi_norm (X.2.2.1 - Y.2.2.1) i)).trans ((le_max_left ‖X.2.2.1 - Y.2.2.1‖ _).trans
          ((le_max_right ‖X.2.1 - Y.2.1‖ _).trans (le_max_right ‖X.1 - Y.1‖ _)))
  · exact (norm_clampSym_sub_le BX X.2.2.2 Y.2.2.2).trans
      ((le_max_right _ ‖X.2.2.2 - Y.2.2.2‖).trans
        ((le_max_right ‖X.2.1 - Y.2.1‖ _).trans (le_max_right ‖X.1 - Y.1‖ _)))

theorem continuous_clampState (BX : ℝ) : Continuous (clampState BX) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun X Y ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      norm_clampState_sub_le BX X Y).continuous

/-- Clamped globally Lipschitz right-hand side for the closed-loop quadrotor ODE on `quadState`. -/
noncomputable def clampedQuadRHS (m g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (kp kv kR kω : ℝ)
    (pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ) (BX εHalf BF : ℝ) (t : ℝ) (X : quadState) :
    quadState :=
  let Xc := clampState BX X
  let pc := Xc.1; let vc := Xc.2.1; let Rc : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of Xc.2.2.1
  let ωc := Xc.2.2.2
  let Fd := closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) pc vc
  let Fc := clampFd εHalf BF Fd
  let Fd1 := closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) pc vc Rc
  let Fd2 :=
    closedLoopForceDeriv2At m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t) pc vc Rc ωc
  let f := thrustControl Fd Rc
  let Rd := desiredAttitude Fc
  let ωd := desiredAngVel Fc Fd1
  let ωd_dot := desiredAngVelDeriv Fc Fd1 Fd2
  let τ := torqueControl J kR kω Rd Rc ωc ωd ωd_dot
  (vc, -(g • e3Vec) + (m⁻¹ * f) • (Rc *ᵥ e3Vec),
    (fun i j ↦ (Rc * hatMap ωc) i j), J⁻¹ *ᵥ (-(ωc ⨯₃ (J *ᵥ ωc)) + τ))

theorem clampedQuadRHS_def (m g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (kp kv kR kω : ℝ)
    (pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ) (BX εHalf BF : ℝ) (t : ℝ) (X : quadState) :
    clampedQuadRHS m g J kp kv kR kω pd pd1 pd2 pd3 pd4 BX εHalf BF t X =
      let Xc := clampState BX X
      let pc := Xc.1; let vc := Xc.2.1; let Rc : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of Xc.2.2.1
      let ωc := Xc.2.2.2
      let Fd := closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) pc vc
      let Fc := clampFd εHalf BF Fd
      let Fd1 := closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) pc vc Rc
      let Fd2 :=
        closedLoopForceDeriv2At m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t) pc vc Rc ωc
      let f := thrustControl Fd Rc
      let Rd := desiredAttitude Fc
      let ωd := desiredAngVel Fc Fd1
      let ωd_dot := desiredAngVelDeriv Fc Fd1 Fd2
      let τ := torqueControl J kR kω Rd Rc ωc ωd ωd_dot
      (vc, -(g • e3Vec) + (m⁻¹ * f) • (Rc *ᵥ e3Vec),
        (fun i j ↦ (Rc * hatMap ωc) i j), J⁻¹ *ᵥ (-(ωc ⨯₃ (J *ᵥ ωc)) + τ)) := by rfl

theorem clampedQuadRHS_eq_of_mem {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ} {kp kv kR kω : ℝ}
    {pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ} {BX εHalf BF t : ℝ} {X : quadState}
    (hX : ‖X‖ ≤ BX)
    (hFd0 : |closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) X.1 X.2.1 0| ≤ BF)
    (hFd1 : |closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) X.1 X.2.1 1| ≤ BF)
    (hFd2 : closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) X.1 X.2.1 2 ∈ Icc εHalf BF) :
    clampedQuadRHS m g J kp kv kR kω pd pd1 pd2 pd3 pd4 BX εHalf BF t X =
      (X.2.1, -(g • e3Vec) +
          (m⁻¹ * closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t) X.1 X.2.1
              (Matrix.of X.2.2.1)) • (Matrix.of X.2.2.1 *ᵥ e3Vec),
        (fun i j ↦ (Matrix.of X.2.2.1 * hatMap X.2.2.2) i j),
        J⁻¹ *ᵥ (-(X.2.2.2 ⨯₃ (J *ᵥ X.2.2.2)) +
          closedLoopTorqueAt m g J kp kv kR kω (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t)
            X.1 X.2.1 (Matrix.of X.2.2.1) X.2.2.2)) := by
  rw [clampedQuadRHS_def]; dsimp only
  rw [clampState_eq_self hX, clampFd_eq_self hFd0 hFd1 hFd2,
    ← closedLoopThrustAt_def, ← closedLoopDesiredAttitudeAt_def, ← closedLoopDesiredAngVelAt_def,
    ← closedLoopDesiredAngVelDerivAt_def, ← closedLoopTorqueAt_def]

/-! ### 2. Continuity and Global Lipschitz Property of `clampedQuadRHS` -/

section ClampedRegularity

private lemma continuousOn_sum3 {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : Fin 3 → α → ℝ} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin 3, f i x) s := by
  simpa only [Fin.sum_univ_three] using ((hf 0).fun_add (hf 1)).fun_add (hf 2)

private lemma continuousOn_dot3 {α : Type*} [TopologicalSpace α] {s : Set α}
    {u v : α → Fin 3 → ℝ} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ u x ⬝ᵥ v x) s := continuousOn_sum3 fun i ↦
  ((continuous_apply i).continuousOn.comp hu (mapsTo_univ _ _)).mul
    ((continuous_apply i).continuousOn.comp hv (mapsTo_univ _ _))

private lemma continuousOn_mulVec3 {α : Type*} [TopologicalSpace α] {s : Set α}
    {A : α → Matrix (Fin 3) (Fin 3) ℝ} {v : α → Fin 3 → ℝ}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ A x *ᵥ v x) s := continuousOn_pi.mpr fun i ↦ continuousOn_sum3
  fun j ↦ (hA i j).mul ((continuous_apply j).continuousOn.comp hv (mapsTo_univ _ _))

private lemma continuousOn_cross3 {α : Type*} [TopologicalSpace α] {s : Set α}
    {u v : α → Fin 3 → ℝ} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ u x ⨯₃ v x) s := by
  have hc (w : α → Fin 3 → ℝ) (hw : ContinuousOn w s) (i : Fin 3) :
      ContinuousOn (fun x ↦ w x i) s := (continuous_apply i).continuousOn.comp hw (mapsTo_univ _ _)
  rw [continuousOn_pi]; intro i; fin_cases i
  · exact ((hc u hu 1).mul (hc v hv 2)).sub ((hc u hu 2).mul (hc v hv 1))
  · exact ((hc u hu 2).mul (hc v hv 0)).sub ((hc u hu 0).mul (hc v hv 2))
  · exact ((hc u hu 0).mul (hc v hv 1)).sub ((hc u hu 1).mul (hc v hv 0))

private lemma continuousOn_hatMap3 {α : Type*} [TopologicalSpace α] {s : Set α}
    {v : α → Fin 3 → ℝ} (hv : ContinuousOn v s) :
    ∀ i j, ContinuousOn (fun x ↦ hatMap (v x) i j) s := fun i j ↦ by
  have hc (k : Fin 3) := (continuous_apply k).continuousOn.comp hv (mapsTo_univ _ _)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, hatMap_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    first | exact continuousOn_const | exact hc _ | exact (hc _).fun_neg

private lemma continuousOn_veeMap3 {α : Type*} [TopologicalSpace α] {s : Set α}
    {A : α → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) s) :
    ContinuousOn (fun x ↦ veeMap (A x)) s := continuousOn_pi.mpr fun i ↦ by
  fin_cases i
  · exact (hA 1 2).fun_neg.congr fun x _ ↦ by simp [veeMap_zero_apply]
  · exact (hA 0 2).congr fun x _ ↦ by simp [veeMap_one_apply]
  · exact (hA 0 1).fun_neg.congr fun x _ ↦ by simp [veeMap_two_apply]

private lemma continuousOn_matMul3 {α : Type*} [TopologicalSpace α] {s : Set α}
    {A B : α → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) s)
    (hB : ∀ i j, ContinuousOn (fun x ↦ B x i j) s) :
    ∀ i j, ContinuousOn (fun x ↦ (A x * B x) i j) s := fun i j ↦ by
  simpa only [Matrix.mul_apply] using continuousOn_sum3 fun k ↦ (hA i k).fun_mul (hB k j)

theorem continuousOn_clampedQuadRHS {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ} {kp kv kR kω : ℝ}
    {pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ} {a b BX εHalf BF : ℝ}
    (hε : 0 < εHalf) (hεB : εHalf ≤ BF)
    (hpd0 : ContinuousOn pd (Icc a b)) (hpd1 : ContinuousOn pd1 (Icc a b))
    (hpd2 : ContinuousOn pd2 (Icc a b)) (hpd3 : ContinuousOn pd3 (Icc a b))
    (hpd4 : ContinuousOn pd4 (Icc a b)) :
    ContinuousOn (uncurry (clampedQuadRHS m g J kp kv kR kω pd pd1 pd2 pd3 pd4 BX εHalf BF))
      (Icc a b ×ˢ univ) := by
  set S : Set (ℝ × quadState) := Icc a b ×ˢ univ
  set Xc : ℝ × quadState → quadState := fun q ↦ clampState BX q.2
  set pc := fun q ↦ (Xc q).1; set vc := fun q ↦ (Xc q).2.1
  set Rc : ℝ × quadState → Matrix (Fin 3) (Fin 3) ℝ := fun q ↦ Matrix.of (Xc q).2.2.1
  set ωc := fun q ↦ (Xc q).2.2.2
  set Fd := fun q ↦ closedLoopForceAt m g kp kv (pd q.1) (pd1 q.1) (pd2 q.1) (pc q) (vc q)
  set Fc := fun q ↦ clampFd εHalf BF (Fd q); set f := fun q ↦ thrustControl (Fd q) (Rc q)
  set Fd1 := fun q ↦
    closedLoopForceDerivAt m g kp kv (pd q.1) (pd1 q.1) (pd2 q.1) (pd3 q.1) (pc q) (vc q) (Rc q)
  set Fd2 := fun q ↦ closedLoopForceDeriv2At m g kp kv
    (pd q.1) (pd1 q.1) (pd2 q.1) (pd3 q.1) (pd4 q.1) (pc q) (vc q) (Rc q) (ωc q)
  set Rd := fun q ↦ desiredAttitude (Fc q); set ωd := fun q ↦ desiredAngVel (Fc q) (Fd1 q)
  set ωd_dot := fun q ↦ desiredAngVelDeriv (Fc q) (Fd1 q) (Fd2 q)
  have ht : ContinuousOn (fun q : ℝ × quadState ↦ q.1) S := continuous_fst.continuousOn
  have hXc : ContinuousOn Xc S := ((continuous_clampState BX).comp continuous_snd).continuousOn
  have hpc : ContinuousOn pc S := hXc.fst; have hvc : ContinuousOn vc S := hXc.snd.fst
  have hRc_e : ∀ i j, ContinuousOn (fun q ↦ Rc q i j) S := fun i j ↦
    continuousOn_pi.mp (continuousOn_pi.mp hXc.snd.snd.fst i) j
  have hωc : ContinuousOn ωc S := hXc.snd.snd.snd
  have hpd0_s := hpd0.comp ht fun _ hq ↦ hq.1; have hpd1_s := hpd1.comp ht fun _ hq ↦ hq.1
  have hpd2_s := hpd2.comp ht fun _ hq ↦ hq.1; have hpd3_s := hpd3.comp ht fun _ hq ↦ hq.1
  have hpd4_s := hpd4.comp ht fun _ hq ↦ hq.1
  have hFd : ContinuousOn Fd S := by
    rw [show Fd = fun q ↦ -(kp • pc q - kp • pd q.1) - kv • (vc q - pd1 q.1) +
        (m * g) • e3Vec + m • pd2 q.1 from by ext q i; simp [Fd, closedLoopForceAt_apply]; ring]
    exact ((((hpc.const_smul kp).sub (hpd0_s.const_smul kp)).fun_neg.sub
      ((hvc.sub hpd1_s).const_smul kv)).add (continuousOn_const (c := (m * g) • e3Vec))).add
      (hpd2_s.const_smul m)
  have hFc : ContinuousOn Fc S :=
    (continuous_clampFd εHalf BF).continuousOn.comp hFd (mapsTo_univ _ _)
  have hFc_wd : ∀ q ∈ S, forceWellDefined (Fc q) := fun q _ ↦
    forceWellDefined_of_pos_third (hε.trans_le (clampFd_mem hεB (hε.le.trans hεB) (Fd q)).2.2.1)
  have hb3 := continuousOn_mulVec3 hRc_e (continuousOn_const (c := e3Vec))
  have hf : ContinuousOn f S := by
    rw [show f = fun q ↦ Fd q ⬝ᵥ (Rc q *ᵥ e3Vec) from funext fun _ ↦ thrustControl_def _ _]
    exact continuousOn_dot3 hFd hb3
  have hFd1 : ContinuousOn Fd1 S := by
    rw [show Fd1 = fun q ↦ -(kp • (vc q - pd1 q.1)) -
        kv • (-(g • e3Vec) + (m⁻¹ * f q) • (Rc q *ᵥ e3Vec) - pd2 q.1) + m • pd3 q.1 from by
      ext q i; simp [Fd1, f, Fd, closedLoopForceDerivAt_def, velError_def]]
    exact ((((hvc.sub hpd1_s).const_smul kp).fun_neg).sub
      ((((continuousOn_const (c := -(g • e3Vec))).add ((hf.const_mul m⁻¹).smul hb3)).sub
        hpd2_s).const_smul kv)).add (hpd3_s.const_smul m)
  have hFd2 : ContinuousOn Fd2 S := by
    rw [show Fd2 = fun q ↦
        let b3 := Rc q *ᵥ e3Vec; let b3_1 := (Rc q * hatMap (ωc q)) *ᵥ e3Vec
        let v1 := -(g • e3Vec) + (m⁻¹ * f q) • b3; let f1 := Fd1 q ⬝ᵥ b3 + Fd q ⬝ᵥ b3_1
        let v2 := (m⁻¹ * f1) • b3 + (m⁻¹ * f q) • b3_1;
        -(kp • (v1 - pd2 q.1)) - kv • (v2 - pd3 q.1) + m • pd4 q.1 from by
      ext q i; simp [Fd2, Fd1, f, Fd, closedLoopForceDeriv2At_def]]
    have hb3_1 := continuousOn_mulVec3 (continuousOn_matMul3 hRc_e (continuousOn_hatMap3 hωc))
      (continuousOn_const (c := e3Vec))
    have hv1 := (continuousOn_const (c := -(g • e3Vec))).add ((hf.const_mul m⁻¹).smul hb3)
    have hf1 := (continuousOn_dot3 hFd1 hb3).add (continuousOn_dot3 hFd hb3_1)
    have hv2 := ((hf1.const_mul m⁻¹).smul hb3).add ((hf.const_mul m⁻¹).smul hb3_1)
    exact ((((hv1.sub hpd2_s).const_smul kp).fun_neg).sub ((hv2.sub hpd3_s).const_smul kv)).add
      (hpd4_s.const_smul m)
  have hRd_e : ∀ i j, ContinuousOn (fun q ↦ Rd q i j) S :=
    fun i j ↦ (continuousOn_desiredAttitude_entry i j).comp hFc hFc_wd
  have hωd := continuousOn_desiredAngVel.comp (hFc.prodMk hFd1) fun q hq ↦ ⟨hFc_wd q hq, mem_univ _⟩
  have hωd_dot := continuousOn_desiredAngVelDeriv.comp (hFc.prodMk (hFd1.prodMk hFd2))
    fun q hq ↦ ⟨hFc_wd q hq, mem_univ _⟩
  have hRtRd_e := continuousOn_matMul3 (fun i j ↦ hRc_e j i) hRd_e
  have hRdtR_e := continuousOn_matMul3 (fun i j ↦ hRd_e j i) hRc_e
  have heR : ContinuousOn (fun q ↦ rotError (Rd q) (Rc q)) S := by
    rw [show (fun q ↦ rotError (Rd q) (Rc q)) =
        fun q ↦ (1 / 2 : ℝ) • veeMap ((Rd q)ᵀ * Rc q - (Rc q)ᵀ * Rd q) from by
      ext q i; simp [rotError_def]]
    exact (continuousOn_const (c := (1 / 2 : ℝ))).smul (continuousOn_veeMap3
      (A := fun q ↦ (Rd q)ᵀ * Rc q - (Rc q)ᵀ * Rd q) fun i j ↦ (hRdtR_e i j).sub (hRtRd_e i j))
  have heω : ContinuousOn (fun q ↦ angVelError (Rd q) (Rc q) (ωd q) (ωc q)) S := by
    rw [show (fun q ↦ angVelError (Rd q) (Rc q) (ωd q) (ωc q)) =
        fun q ↦ ωc q - ((Rc q)ᵀ * Rd q) *ᵥ ωd q from by ext q i; simp [angVelError_def]]
    exact hωc.sub (continuousOn_mulVec3 hRtRd_e hωd)
  have hJ_c : ∀ i j, ContinuousOn (fun _ : ℝ × quadState ↦ J i j) S := fun _ _ ↦ continuousOn_const
  have hτ : ContinuousOn (fun q ↦ torqueControl J kR kω (Rd q) (Rc q) (ωc q) (ωd q) (ωd_dot q))
      S := by
    rw [show (fun q ↦ torqueControl J kR kω (Rd q) (Rc q) (ωc q) (ωd q) (ωd_dot q)) =
        fun q ↦ -(kR • rotError (Rd q) (Rc q)) - kω • angVelError (Rd q) (Rc q) (ωd q) (ωc q) +
          (ωc q ⨯₃ (J *ᵥ ωc q)) -
          J *ᵥ (hatMap (ωc q) *ᵥ (((Rc q)ᵀ * Rd q) *ᵥ ωd q) - ((Rc q)ᵀ * Rd q) *ᵥ ωd_dot q) from
      by ext q i; simp [torqueControl_def]]
    exact (((heR.const_smul kR).fun_neg.sub (heω.const_smul kω)).add
      (continuousOn_cross3 hωc (continuousOn_mulVec3 hJ_c hωc))).sub (continuousOn_mulVec3 hJ_c
        ((continuousOn_mulVec3 (continuousOn_hatMap3 hωc) (continuousOn_mulVec3 hRtRd_e hωd)).sub
          (continuousOn_mulVec3 hRtRd_e hωd_dot)))
  have hc2 := (continuousOn_const (c := -(g • e3Vec))).add ((hf.const_mul m⁻¹).smul hb3)
  have hc3 := continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    continuousOn_matMul3 hRc_e (continuousOn_hatMap3 hωc) i j
  have hc4 := continuousOn_mulVec3 (fun i j ↦ continuousOn_const (c := J⁻¹ i j))
    ((continuousOn_cross3 hωc (continuousOn_mulVec3 hJ_c hωc)).fun_neg.add hτ)
  exact hvc.prodMk (hc2.prodMk (hc3.prodMk hc4))

private def forceBox (εHalf BF : ℝ) : Set (Fin 3 → ℝ) :=
  {G | G 0 ∈ Icc (-BF) BF ∧ G 1 ∈ Icc (-BF) BF ∧ G 2 ∈ Icc εHalf BF}

private lemma forceBox_eq_pi (εHalf BF : ℝ) :
    forceBox εHalf BF = Set.pi univ (fun i : Fin 3 ↦ match i with
      | 0 => Icc (-BF) BF | 1 => Icc (-BF) BF | 2 => Icc εHalf BF) := by
  ext G; simp [forceBox, Fin.forall_fin_succ]

private lemma isCompact_forceBox (εHalf BF : ℝ) : IsCompact (forceBox εHalf BF) := by
  rw [forceBox_eq_pi]; exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

private lemma exists_bound_and_lipschitz_on_forceBox {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {εHalf BF : ℝ} (h : (Fin 3 → ℝ) → E)
    (hcont : ∀ G ∈ forceBox εHalf BF, ContinuousAt h G)
    (hdiff : ∀ G ∈ forceBox εHalf BF, DifferentiableAt ℝ h G)
    (hfcont : ∀ G ∈ forceBox εHalf BF, ContinuousAt (fderiv ℝ h) G) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ G ∈ forceBox εHalf BF, ‖h G‖ ≤ C) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ G₁ ∈ forceBox εHalf BF, ∀ G₂ ∈ forceBox εHalf BF,
        ‖h G₁ - h G₂‖ ≤ K * ‖G₁ - G₂‖) := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_forceBox εHalf BF).exists_bound_of_continuousOn
    fun G hG ↦ (hcont G hG).continuousWithinAt
  obtain ⟨K₀, hK₀⟩ := (isCompact_forceBox εHalf BF).exists_bound_of_continuousOn
    fun G hG ↦ (hfcont G hG).continuousWithinAt
  have hcv : Convex ℝ (forceBox εHalf BF) := by
    rw [forceBox_eq_pi]; exact convex_pi fun i _ ↦ by fin_cases i <;> exact convex_Icc _ _
  exact ⟨⟨max C₀ 0, le_max_right _ _, fun G hG ↦ (hC₀ G hG).trans (le_max_left _ _)⟩,
    ⟨max K₀ 0, le_max_right _ _, fun G₁ h₁ G₂ h₂ ↦ hcv.norm_image_sub_le_of_norm_fderiv_le
      (fun G hG ↦ hdiff G hG) (fun G hG ↦ (hK₀ G hG).trans (le_max_left _ _)) h₂ h₁⟩⟩

private def BoundedLipOn (a b : ℝ) {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → quadState → E) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ X : quadState, ‖f t X‖ ≤ C) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ X Y : quadState, ‖f t X - f t Y‖ ≤ K * ‖X - Y‖)

private lemma boundedLipOn_const_state {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) :
    BoundedLipOn a b (fun t (_ : quadState) ↦ g t) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨⟨max C 0, le_max_right _ _, fun t ht _ ↦ (hC t ht).trans (le_max_left _ _)⟩,
    ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩⟩

private lemma boundedLipOn_const {a b : ℝ} {E : Type*} [NormedAddCommGroup E] (c : E) :
    BoundedLipOn a b (fun (_ : ℝ) (_ : quadState) ↦ c) :=
  ⟨⟨‖c‖, norm_nonneg _, fun _ _ _ ↦ le_rfl⟩, ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩⟩

private lemma boundedLipOn_add {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → quadState → E} (hf : BoundedLipOn a b f) (hg : BoundedLipOn a b g) :
    BoundedLipOn a b (fun t X ↦ f t X + g t X) := by
  rcases hf with ⟨⟨Cf, hCf, hfB⟩, ⟨Kf, hKf, hfL⟩⟩
  rcases hg with ⟨⟨Cg, hCg, hgB⟩, ⟨Kg, hKg, hgL⟩⟩
  exact ⟨⟨Cf + Cg, add_nonneg hCf hCg,
      fun t ht X ↦ (norm_add_le _ _).trans (add_le_add (hfB t ht X) (hgB t ht X))⟩,
    ⟨Kf + Kg, add_nonneg hKf hKg, fun t ht X Y ↦ by
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add (hfL t ht X Y) (hgL t ht X Y)).trans_eq
        (by ring))⟩⟩

private lemma boundedLipOn_neg {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → quadState → E} (hf : BoundedLipOn a b f) : BoundedLipOn a b (fun t X ↦ -f t X) := by
  rcases hf with ⟨⟨Cf, hCf, hfB⟩, ⟨Kf, hKf, hfL⟩⟩
  exact ⟨⟨Cf, hCf, fun t ht X ↦ by rw [norm_neg]; exact hfB t ht X⟩,
    ⟨Kf, hKf, fun t ht X Y ↦ by rw [neg_sub_neg, norm_sub_rev]; exact hfL t ht X Y⟩⟩

private lemma boundedLipOn_sub {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → quadState → E} (hf : BoundedLipOn a b f) (hg : BoundedLipOn a b g) :
    BoundedLipOn a b (fun t X ↦ f t X - g t X) := by
  simpa only [sub_eq_add_neg] using boundedLipOn_add hf (boundedLipOn_neg hg)

private lemma boundedLipOn_congr {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → quadState → E} (hf : BoundedLipOn a b f) (h : ∀ t X, g t X = f t X) :
    BoundedLipOn a b g := by
  rcases hf with ⟨⟨C, hC, hB⟩, ⟨K, hK, hL⟩⟩
  exact ⟨⟨C, hC, fun t ht X ↦ h t X ▸ hB t ht X⟩,
    ⟨K, hK, fun t ht X Y ↦ by rw [h t X, h t Y]; exact hL t ht X Y⟩⟩

private lemma boundedLipOn_smul_const {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {f : ℝ → quadState → E} (hf : BoundedLipOn a b f) :
    BoundedLipOn a b (fun t X ↦ c • f t X) := by
  rcases hf with ⟨⟨Cf, hCf, hfB⟩, ⟨Kf, hKf, hfL⟩⟩
  refine ⟨⟨|c| * Cf, mul_nonneg (abs_nonneg _) hCf, fun t ht X ↦ ?_⟩,
    ⟨|c| * Kf, mul_nonneg (abs_nonneg _) hKf, fun t ht X Y ↦ ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hfB t ht X) (abs_nonneg _)
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hfL t ht X Y) (abs_nonneg _)

private lemma boundedLipOn_smul_scalar {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → quadState → ℝ} {f : ℝ → quadState → E}
    (hφ : BoundedLipOn a b φ) (hf : BoundedLipOn a b f) :
    BoundedLipOn a b (fun t X ↦ φ t X • f t X) := by
  rcases hφ with ⟨⟨Cφ, hCφ, hφB⟩, ⟨Kφ, hKφ, hφL⟩⟩
  rcases hf with ⟨⟨Cf, hCf, hfB⟩, ⟨Kf, hKf, hfL⟩⟩
  refine ⟨⟨Cφ * Cf, mul_nonneg hCφ hCf, fun t ht X ↦
      norm_smul (φ t X) (f t X) ▸ mul_le_mul (hφB t ht X) (hfB t ht X) (norm_nonneg _) hCφ⟩,
    ⟨Kφ * Cf + Cφ * Kf, add_nonneg (mul_nonneg hKφ hCf) (mul_nonneg hCφ hKf), fun t ht X Y ↦ ?_⟩⟩
  calc
    ‖φ t X • f t X - φ t Y • f t Y‖
      = ‖(φ t X - φ t Y) • f t X + φ t Y • (f t X - f t Y)‖ := by
        rw [show φ t X • f t X - φ t Y • f t Y =
          (φ t X - φ t Y) • f t X + φ t Y • (f t X - f t Y) by rw [sub_smul, smul_sub]; abel]
    _ ≤ ‖(φ t X - φ t Y) • f t X‖ + ‖φ t Y • (f t X - f t Y)‖ := norm_add_le _ _
    _ = ‖φ t X - φ t Y‖ * ‖f t X‖ + ‖φ t Y‖ * ‖f t X - f t Y‖ := by
        rw [norm_smul, norm_smul]
    _ ≤ (Kφ * ‖X - Y‖) * Cf + Cφ * (Kf * ‖X - Y‖) :=
        add_le_add
          (mul_le_mul (hφL t ht X Y) (hfB t ht X) (norm_nonneg _) (mul_nonneg hKφ (norm_nonneg _)))
          (mul_le_mul (hφB t ht Y) (hfL t ht X Y) (norm_nonneg _) hCφ)
    _ = (Kφ * Cf + Cφ * Kf) * ‖X - Y‖ := by ring

private lemma boundedLipOn_clm_apply {a b : ℝ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {L : ℝ → quadState → (E₁ →L[ℝ] E₂)} {u : ℝ → quadState → E₁}
    (hL : BoundedLipOn a b L) (hu : BoundedLipOn a b u) :
    BoundedLipOn a b (fun t X ↦ L t X (u t X)) := by
  rcases hL with ⟨⟨CL, hCL, hLB⟩, ⟨KL, hKL, hLL⟩⟩
  rcases hu with ⟨⟨Cu, hCu, huB⟩, ⟨Ku, hKu, huL⟩⟩
  refine ⟨⟨CL * Cu, mul_nonneg hCL hCu, fun t ht X ↦
      ((L t X).le_opNorm _).trans (mul_le_mul (hLB t ht X) (huB t ht X) (norm_nonneg _) hCL)⟩,
    ⟨KL * Cu + CL * Ku, add_nonneg (mul_nonneg hKL hCu) (mul_nonneg hCL hKu), fun t ht X Y ↦ ?_⟩⟩
  calc
    ‖L t X (u t X) - L t Y (u t Y)‖
      = ‖(L t X - L t Y) (u t X) + L t Y (u t X - u t Y)‖ := by simp [map_sub]
    _ ≤ ‖(L t X - L t Y) (u t X)‖ + ‖L t Y (u t X - u t Y)‖ := norm_add_le _ _
    _ ≤ ‖L t X - L t Y‖ * ‖u t X‖ + ‖L t Y‖ * ‖u t X - u t Y‖ :=
        add_le_add ((L t X - L t Y).le_opNorm _) ((L t Y).le_opNorm _)
    _ ≤ (KL * ‖X - Y‖) * Cu + CL * (Ku * ‖X - Y‖) :=
        add_le_add
          (mul_le_mul (hLL t ht X Y) (huB t ht X) (norm_nonneg _) (mul_nonneg hKL (norm_nonneg _)))
          (mul_le_mul (hLB t ht Y) (huL t ht X Y) (norm_nonneg _) hCL)
    _ = (KL * Cu + CL * Ku) * ‖X - Y‖ := by ring

private lemma boundedLipOn_pi {a b : ℝ} {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] {f : ι → ℝ → quadState → E} (hf : ∀ i, BoundedLipOn a b (f i)) :
    BoundedLipOn a b (fun t X i ↦ f i t X) := by
  choose C hC hB using fun i ↦ (hf i).1; choose K hK hL using fun i ↦ (hf i).2
  exact ⟨⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC i, fun t ht X ↦
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ hC i)).mpr fun i ↦
        (hB i t ht X).trans (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ i))⟩,
    ⟨∑ i, K i, Finset.sum_nonneg fun i _ ↦ hK i, fun t ht X Y ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hK i)
        (norm_nonneg _))).mpr fun i ↦ (hL i t ht X Y).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ hK j) (Finset.mem_univ i)) (norm_nonneg _))⟩⟩

private lemma boundedLipOn_proj {a b : ℝ} {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → quadState → (ι → E)} (hf : BoundedLipOn a b f) (i : ι) :
    BoundedLipOn a b (fun t X ↦ f t X i) := by
  rcases hf with ⟨⟨C, hC, hB⟩, ⟨K, hK, hL⟩⟩
  exact ⟨⟨C, hC, fun t ht X ↦ (norm_le_pi_norm (f t X) i).trans (hB t ht X)⟩,
    ⟨K, hK, fun t ht X Y ↦ (norm_le_pi_norm (f t X - f t Y) i).trans (hL t ht X Y)⟩⟩

private lemma boundedLipOn_fst {a b : ℝ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {f : ℝ → quadState → E₁ × E₂}
    (hf : BoundedLipOn a b f) : BoundedLipOn a b (fun t X ↦ (f t X).1) :=
  ⟨⟨hf.1.choose, hf.1.choose_spec.1,
      fun t ht X ↦ (le_max_left _ _).trans (hf.1.choose_spec.2 t ht X)⟩,
    ⟨hf.2.choose, hf.2.choose_spec.1,
      fun t ht X Y ↦ (le_max_left _ _).trans (hf.2.choose_spec.2 t ht X Y)⟩⟩

private lemma boundedLipOn_snd {a b : ℝ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {f : ℝ → quadState → E₁ × E₂}
    (hf : BoundedLipOn a b f) : BoundedLipOn a b (fun t X ↦ (f t X).2) :=
  ⟨⟨hf.1.choose, hf.1.choose_spec.1,
      fun t ht X ↦ (le_max_right _ _).trans (hf.1.choose_spec.2 t ht X)⟩,
    ⟨hf.2.choose, hf.2.choose_spec.1,
      fun t ht X Y ↦ (le_max_right _ _).trans (hf.2.choose_spec.2 t ht X Y)⟩⟩

private lemma boundedLipOn_prodMk {a b : ℝ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {f : ℝ → quadState → E₁}
    {g : ℝ → quadState → E₂} (hf : BoundedLipOn a b f) (hg : BoundedLipOn a b g) :
    BoundedLipOn a b (fun t X ↦ (f t X, g t X)) := by
  rcases hf with ⟨⟨Cf, hCf, hfB⟩, ⟨Kf, hKf, hfL⟩⟩
  rcases hg with ⟨⟨Cg, hCg, hgB⟩, ⟨Kg, hKg, hgL⟩⟩
  exact ⟨⟨max Cf Cg, le_max_of_le_left hCf, fun t ht X ↦
      max_le ((hfB t ht X).trans (le_max_left _ _)) ((hgB t ht X).trans (le_max_right _ _))⟩,
    ⟨max Kf Kg, le_max_of_le_left hKf, fun t ht X Y ↦ max_le
      ((hfL t ht X Y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      ((hgL t ht X Y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))⟩⟩

private lemma boundedLipOn_sum3 {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : Fin 3 → ℝ → quadState → E} (hf : ∀ i, BoundedLipOn a b (f i)) :
    BoundedLipOn a b (fun t X ↦ ∑ i : Fin 3, f i t X) := by
  simpa only [Fin.sum_univ_three] using boundedLipOn_add (boundedLipOn_add (hf 0) (hf 1)) (hf 2)

private lemma boundedLipOn_dot3 {a b : ℝ} {u v : ℝ → quadState → Fin 3 → ℝ}
    (hu : BoundedLipOn a b u) (hv : BoundedLipOn a b v) :
    BoundedLipOn a b (fun t X ↦ u t X ⬝ᵥ v t X) := boundedLipOn_sum3 fun i ↦
  boundedLipOn_smul_scalar (boundedLipOn_proj hu i) (boundedLipOn_proj hv i)

private lemma boundedLipOn_cross3 {a b : ℝ} {u v : ℝ → quadState → Fin 3 → ℝ}
    (hu : BoundedLipOn a b u) (hv : BoundedLipOn a b v) :
    BoundedLipOn a b (fun t X ↦ u t X ⨯₃ v t X) := boundedLipOn_pi fun i ↦ by
  let p (j k : Fin 3) := boundedLipOn_smul_scalar (boundedLipOn_proj hu j) (boundedLipOn_proj hv k)
  fin_cases i <;> [exact boundedLipOn_sub (p 1 2) (p 2 1);
    exact boundedLipOn_sub (p 2 0) (p 0 2); exact boundedLipOn_sub (p 0 1) (p 1 0)]

private lemma boundedLipOn_mulVec3 {a b : ℝ} {A : ℝ → quadState → Matrix (Fin 3) (Fin 3) ℝ}
    {v : ℝ → quadState → Fin 3 → ℝ}
    (hA : ∀ i j, BoundedLipOn a b (fun t X ↦ A t X i j)) (hv : BoundedLipOn a b v) :
    BoundedLipOn a b (fun t X ↦ A t X *ᵥ v t X) := boundedLipOn_pi fun i ↦
  boundedLipOn_sum3 fun j ↦ boundedLipOn_smul_scalar (hA i j) (boundedLipOn_proj hv j)

private lemma boundedLipOn_hatMap3 {a b : ℝ} {v : ℝ → quadState → Fin 3 → ℝ}
    (hv : BoundedLipOn a b v) : ∀ i j, BoundedLipOn a b (fun t X ↦ hatMap (v t X) i j) :=
  fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, hatMap_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      first | exact boundedLipOn_const 0 | exact boundedLipOn_proj hv _ |
        exact boundedLipOn_neg (boundedLipOn_proj hv _)

private lemma boundedLipOn_veeMap3 {a b : ℝ} {A : ℝ → quadState → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, BoundedLipOn a b (fun t X ↦ A t X i j)) :
    BoundedLipOn a b (fun t X ↦ veeMap (A t X)) := boundedLipOn_pi fun i ↦ by
  fin_cases i
  · exact boundedLipOn_congr (boundedLipOn_neg (hA 1 2)) fun _ _ ↦ veeMap_zero_apply _
  · exact boundedLipOn_congr (hA 0 2) fun _ _ ↦ veeMap_one_apply _
  · exact boundedLipOn_congr (boundedLipOn_neg (hA 0 1)) fun _ _ ↦ veeMap_two_apply _

private lemma boundedLipOn_matMul3 {a b : ℝ} {A B : ℝ → quadState → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, BoundedLipOn a b (fun t X ↦ A t X i j))
    (hB : ∀ i j, BoundedLipOn a b (fun t X ↦ B t X i j)) :
    ∀ i j, BoundedLipOn a b (fun t X ↦ (A t X * B t X) i j) := fun i j ↦ by
  simpa only [Matrix.mul_apply, smul_eq_mul] using
    boundedLipOn_sum3 fun k ↦ boundedLipOn_smul_scalar (hA i k) (hB k j)

private lemma boundedLipOn_comp_forceBox {a b εHalf BF : ℝ} {E : Type*} [NormedAddCommGroup E]
    {h : (Fin 3 → ℝ) → E}
    (hh : (∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ G ∈ forceBox εHalf BF, ‖h G‖ ≤ Ch) ∧
      (∃ Kh : ℝ, 0 ≤ Kh ∧ ∀ G₁ ∈ forceBox εHalf BF, ∀ G₂ ∈ forceBox εHalf BF,
        ‖h G₁ - h G₂‖ ≤ Kh * ‖G₁ - G₂‖))
    {Fc : ℝ → quadState → Fin 3 → ℝ} (hFc : BoundedLipOn a b Fc)
    (hmem : ∀ t X, Fc t X ∈ forceBox εHalf BF) :
    BoundedLipOn a b (fun t X ↦ h (Fc t X)) := by
  rcases hh with ⟨⟨Ch, hCh, hB⟩, ⟨Kh, hKh, hL⟩⟩; rcases hFc with ⟨_, ⟨KFc, hKFc, hFcL⟩⟩
  exact ⟨⟨Ch, hCh, fun t _ X ↦ hB (Fc t X) (hmem t X)⟩,
    ⟨Kh * KFc, mul_nonneg hKh hKFc, fun t ht X Y ↦ (hL (Fc t X) (hmem t X) (Fc t Y)
      (hmem t Y)).trans ((mul_le_mul_of_nonneg_left (hFcL t ht X Y) hKh).trans_eq
        (mul_assoc _ _ _).symm)⟩⟩

private lemma desiredAttitude_forceBox_lipschitz {a b εHalf BF : ℝ}
    (hFc_wd : ∀ G ∈ forceBox εHalf BF, forceWellDefined G)
    {Fc : ℝ → quadState → Fin 3 → ℝ} (hFc : BoundedLipOn a b Fc)
    (hFc_mem : ∀ t X, Fc t X ∈ forceBox εHalf BF)
    {Fd1 Fd2 : ℝ → quadState → Fin 3 → ℝ} (hFd1 : BoundedLipOn a b Fd1)
    (hFd2 : BoundedLipOn a b Fd2) :
    (∀ i j, BoundedLipOn a b (fun t X ↦ desiredAttitude (Fc t X) i j)) ∧
      (∀ i j, BoundedLipOn a b (fun t X ↦ desiredAttitudeDeriv (Fc t X) (Fd1 t X) i j)) ∧
      (∀ i j,
        BoundedLipOn a b (fun t X ↦ desiredAttitudeDeriv2 (Fc t X) (Fd1 t X) (Fd2 t X) i j)) := by
  have hcd (i j : Fin 3) {G : Fin 3 → ℝ} (hG : G ∈ forceBox εHalf BF) :=
    contDiffAt_desiredAttitude_entry (hFc_wd G hG) i j
  have hcd2 (i j : Fin 3) {G : Fin 3 → ℝ} (hG : G ∈ forceBox εHalf BF) :=
    (hcd i j hG).fderiv_right (m := 2) (by decide)
  have hcd3 (i j : Fin 3) {G : Fin 3 → ℝ} (hG : G ∈ forceBox εHalf BF) :=
    (hcd2 i j hG).fderiv_right (m := 1) (by decide)
  have hb0 (i j : Fin 3) := exists_bound_and_lipschitz_on_forceBox
    (fun G ↦ desiredAttitude G i j) (fun G hG ↦ (hcd i j hG).continuousAt)
    (fun G hG ↦ (hcd i j hG).differentiableAt (by decide))
    (fun G hG ↦ ((hcd i j hG).fderiv_right (m := 1) (by decide)).continuousAt)
  have hb1 (i j : Fin 3) := exists_bound_and_lipschitz_on_forceBox
    (fun G ↦ fderiv ℝ (fun H ↦ desiredAttitude H i j) G)
    (fun G hG ↦ (hcd2 i j hG).continuousAt) (fun G hG ↦ (hcd2 i j hG).differentiableAt (by decide))
    (fun G hG ↦ (hcd3 i j hG).continuousAt)
  have hb2 (i j : Fin 3) := exists_bound_and_lipschitz_on_forceBox
    (fun G ↦ fderiv ℝ (fun K ↦ fderiv ℝ (fun H ↦ desiredAttitude H i j) K) G)
    (fun G hG ↦ (hcd3 i j hG).continuousAt)
    (fun G hG ↦ (hcd3 i j hG).differentiableAt one_ne_zero)
    (fun G hG ↦ ((hcd3 i j hG).fderiv_right (m := 0) le_rfl).continuousAt)
  refine ⟨fun i j ↦ boundedLipOn_comp_forceBox (hb0 i j) hFc hFc_mem, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [show (fun t X ↦ desiredAttitudeDeriv (Fc t X) (Fd1 t X) i j) =
        fun t X ↦ fderiv ℝ (fun G ↦ desiredAttitude G i j) (Fc t X) (Fd1 t X) from
      funext fun _ ↦ funext fun _ ↦ desiredAttitudeDeriv_apply _ _ i j]
    exact boundedLipOn_clm_apply (boundedLipOn_comp_forceBox (hb1 i j) hFc hFc_mem) hFd1
  · rw [show (fun t X ↦ desiredAttitudeDeriv2 (Fc t X) (Fd1 t X) (Fd2 t X) i j) =
        fun t X ↦ fderiv ℝ (fun G ↦ fderiv ℝ (fun H ↦ desiredAttitude H i j) G)
          (Fc t X) (Fd1 t X) (Fd1 t X) +
          fderiv ℝ (fun G ↦ desiredAttitude G i j) (Fc t X) (Fd2 t X) from
      funext fun _ ↦ funext fun _ ↦ desiredAttitudeDeriv2_apply _ _ _ i j]
    exact boundedLipOn_add (boundedLipOn_clm_apply
      (boundedLipOn_clm_apply (boundedLipOn_comp_forceBox (hb2 i j) hFc hFc_mem) hFd1) hFd1)
      (boundedLipOn_clm_apply (boundedLipOn_comp_forceBox (hb1 i j) hFc hFc_mem) hFd2)

theorem lipschitz_clampedQuadRHS {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ} {kp kv kR kω : ℝ}
    {pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ} {a b BX εHalf BF : ℝ}
    (hBX : 0 ≤ BX) (hε : 0 < εHalf) (hεB : εHalf ≤ BF)
    (hpd0 : ContinuousOn pd (Icc a b)) (hpd1 : ContinuousOn pd1 (Icc a b))
    (hpd2 : ContinuousOn pd2 (Icc a b)) (hpd3 : ContinuousOn pd3 (Icc a b))
    (hpd4 : ContinuousOn pd4 (Icc a b)) :
    ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ X Y : quadState,
      ‖clampedQuadRHS m g J kp kv kR kω pd pd1 pd2 pd3 pd4 BX εHalf BF t X -
        clampedQuadRHS m g J kp kv kR kω pd pd1 pd2 pd3 pd4 BX εHalf BF t Y‖ ≤
        K * ‖X - Y‖ := by
  have hXc : BoundedLipOn a b (fun _ X ↦ clampState BX X) :=
    ⟨⟨BX, hBX, fun _ _ X ↦ norm_clampState_le hBX X⟩,
      ⟨1, zero_le_one, fun _ _ X Y ↦ (one_mul ‖X - Y‖).symm ▸ norm_clampState_sub_le BX X Y⟩⟩
  set pc := fun (_ : ℝ) X ↦ (clampState BX X).1; set vc := fun (_ : ℝ) X ↦ (clampState BX X).2.1
  set Rc : ℝ → quadState → Matrix (Fin 3) (Fin 3) ℝ := fun _ X ↦ Matrix.of (clampState BX X).2.2.1
  set ωc := fun (_ : ℝ) X ↦ (clampState BX X).2.2.2
  have hpc := boundedLipOn_fst hXc; have hvc := boundedLipOn_fst (boundedLipOn_snd hXc)
  have hRc_e : ∀ i j, BoundedLipOn a b (fun t X ↦ Rc t X i j) := fun i j ↦
    boundedLipOn_proj (boundedLipOn_proj (boundedLipOn_fst (boundedLipOn_snd
      (boundedLipOn_snd hXc))) i) j
  have hωc := boundedLipOn_snd (boundedLipOn_snd (boundedLipOn_snd hXc))
  have hpd0_s := boundedLipOn_const_state hpd0; have hpd1_s := boundedLipOn_const_state hpd1
  have hpd2_s := boundedLipOn_const_state hpd2; have hpd3_s := boundedLipOn_const_state hpd3
  have hpd4_s := boundedLipOn_const_state hpd4
  set Fd := fun t X ↦ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (pc t X) (vc t X)
  have hFd : BoundedLipOn a b Fd := boundedLipOn_congr
    (boundedLipOn_add (boundedLipOn_sub (boundedLipOn_neg (boundedLipOn_sub
        (boundedLipOn_smul_const kp hpc) (boundedLipOn_smul_const kp hpd0_s)))
        (boundedLipOn_smul_const kv (boundedLipOn_sub hvc hpd1_s)))
      (boundedLipOn_add (boundedLipOn_const ((m * g) • e3Vec)) (boundedLipOn_smul_const m hpd2_s)))
    fun t X ↦ by ext i; dsimp only [Fd, pc, vc]; simp [closedLoopForceAt_apply]; ring
  set Fc := fun t X ↦ clampFd εHalf BF (Fd t X)
  have hFc_mem : ∀ t X, Fc t X ∈ forceBox εHalf BF :=
    fun t X ↦ clampFd_mem hεB (hε.le.trans hεB) (Fd t X)
  have hFc : BoundedLipOn a b Fc := by
    rcases hFd with ⟨_, ⟨KFd, hKFd, hFdL⟩⟩
    refine ⟨⟨BF, hε.le.trans hεB, fun t _ X ↦ (pi_norm_le_iff_of_nonneg (hε.le.trans hεB)).mpr
        fun i ↦ ?_⟩, ⟨KFd, hKFd, fun t ht X Y ↦ (norm_clampFd_sub_le _ _ _ _).trans
        (hFdL t ht X Y)⟩⟩
    have hm := hFc_mem t X; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Real.norm_eq_abs, abs_le]
    · exact hm.1
    · exact hm.2.1
    · exact ⟨by linarith [hm.2.2.1, hε, hεB], hm.2.2.2⟩
  set f := fun t X ↦ thrustControl (Fd t X) (Rc t X)
  have hb3 := boundedLipOn_mulVec3 hRc_e (boundedLipOn_const e3Vec)
  have hf : BoundedLipOn a b f :=
    boundedLipOn_congr (boundedLipOn_dot3 hFd hb3) fun _ _ ↦ thrustControl_def _ _
  set Fd1 := fun t X ↦
    closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (pc t X) (vc t X) (Rc t X)
  have hFd1 : BoundedLipOn a b Fd1 := by
    have hacc := boundedLipOn_sub (boundedLipOn_add (boundedLipOn_const (-(g • e3Vec)))
      (boundedLipOn_smul_scalar (boundedLipOn_smul_const m⁻¹ hf) hb3)) hpd2_s
    exact boundedLipOn_congr (boundedLipOn_add (boundedLipOn_sub (boundedLipOn_neg
        (boundedLipOn_smul_const kp (boundedLipOn_sub hvc hpd1_s)))
        (boundedLipOn_smul_const kv hacc))
      (boundedLipOn_smul_const m hpd3_s))
      fun t X ↦ by ext i; dsimp only [Fd1, f, Fd, pc, vc, Rc]
                   simp [closedLoopForceDerivAt_def, velError_def]
  set Fd2 := fun t X ↦ closedLoopForceDeriv2At m g kp kv
    (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t) (pc t X) (vc t X) (Rc t X) (ωc t X)
  have hFd2 : BoundedLipOn a b Fd2 := by
    have hb3_1 := boundedLipOn_mulVec3
      (boundedLipOn_matMul3 hRc_e (boundedLipOn_hatMap3 hωc)) (boundedLipOn_const e3Vec)
    have hv1 := boundedLipOn_add (boundedLipOn_const (-(g • e3Vec)))
      (boundedLipOn_smul_scalar (boundedLipOn_smul_const m⁻¹ hf) hb3)
    have hf1 := boundedLipOn_add (boundedLipOn_dot3 hFd1 hb3) (boundedLipOn_dot3 hFd hb3_1)
    have hv2 := boundedLipOn_add (boundedLipOn_smul_scalar (boundedLipOn_smul_const m⁻¹ hf1) hb3)
      (boundedLipOn_smul_scalar (boundedLipOn_smul_const m⁻¹ hf) hb3_1)
    exact boundedLipOn_congr (boundedLipOn_add (boundedLipOn_sub (boundedLipOn_neg
        (boundedLipOn_smul_const kp (boundedLipOn_sub hv1 hpd2_s)))
        (boundedLipOn_smul_const kv (boundedLipOn_sub hv2 hpd3_s)))
      (boundedLipOn_smul_const m hpd4_s))
      fun t X ↦ by ext i; dsimp only [Fd2, Fd1, f, Fd, pc, vc, Rc, ωc]
                   simp [closedLoopForceDeriv2At_def]
  obtain ⟨hRd_e, hRd1_e, hRd2_e⟩ := desiredAttitude_forceBox_lipschitz
    (fun G hG ↦ forceWellDefined_of_pos_third (hε.trans_le hG.2.2.1)) hFc hFc_mem hFd1 hFd2
  set Rd := fun t X ↦ desiredAttitude (Fc t X); set ωd := fun t X ↦ desiredAngVel (Fc t X) (Fd1 t X)
  set ωd_dot := fun t X ↦ desiredAngVelDeriv (Fc t X) (Fd1 t X) (Fd2 t X)
  have hωd := boundedLipOn_congr
    (boundedLipOn_veeMap3 (boundedLipOn_matMul3 (fun i j ↦ hRd_e j i) hRd1_e))
    fun _ _ ↦ desiredAngVel_def _ _
  have hωd_dot := boundedLipOn_congr (boundedLipOn_veeMap3 fun i j ↦ boundedLipOn_add
      (boundedLipOn_matMul3 (fun i j ↦ hRd1_e j i) hRd1_e i j)
      (boundedLipOn_matMul3 (fun i j ↦ hRd_e j i) hRd2_e i j))
    fun _ _ ↦ desiredAngVelDeriv_def _ _ _
  have hRtRd_e := boundedLipOn_matMul3 (fun i j ↦ hRc_e j i) hRd_e
  have hRdtR_e := boundedLipOn_matMul3 (fun i j ↦ hRd_e j i) hRc_e
  have heR := boundedLipOn_congr (boundedLipOn_smul_const (1 / 2 : ℝ)
    (boundedLipOn_veeMap3 fun i j ↦ boundedLipOn_sub (hRdtR_e i j) (hRtRd_e i j)))
    fun _ _ ↦ rotError_def _ _
  have heω := boundedLipOn_congr (boundedLipOn_sub hωc (boundedLipOn_mulVec3 hRtRd_e hωd))
    fun _ _ ↦ angVelError_def _ _ _ _
  have hJ_c : ∀ i j, BoundedLipOn a b (fun (_ : ℝ) (_ : quadState) ↦ J i j) :=
    fun i j ↦ boundedLipOn_const (J i j)
  have hτ := boundedLipOn_congr (boundedLipOn_sub (boundedLipOn_add (boundedLipOn_sub
      (boundedLipOn_neg (boundedLipOn_smul_const kR heR)) (boundedLipOn_smul_const kω heω))
      (boundedLipOn_cross3 hωc (boundedLipOn_mulVec3 hJ_c hωc)))
    (boundedLipOn_mulVec3 hJ_c (boundedLipOn_sub
      (boundedLipOn_mulVec3 (boundedLipOn_hatMap3 hωc) (boundedLipOn_mulVec3 hRtRd_e hωd))
      (boundedLipOn_mulVec3 hRtRd_e hωd_dot)))) fun _ _ ↦ torqueControl_def _ _ _ _ _ _ _ _
  have hc2 := boundedLipOn_add (boundedLipOn_const (-(g • e3Vec)))
    (boundedLipOn_smul_scalar (boundedLipOn_smul_const m⁻¹ hf) hb3)
  have hc3 : BoundedLipOn a b (fun t X i j ↦ (Rc t X * hatMap (ωc t X)) i j) :=
    boundedLipOn_pi fun i ↦ boundedLipOn_pi fun j ↦
      boundedLipOn_matMul3 hRc_e (boundedLipOn_hatMap3 hωc) i j
  have hc4 := boundedLipOn_mulVec3 (fun i j ↦ boundedLipOn_const (J⁻¹ i j))
    (boundedLipOn_add (boundedLipOn_neg (boundedLipOn_cross3 hωc
      (boundedLipOn_mulVec3 hJ_c hωc))) hτ)
  have hrhs := boundedLipOn_congr
    (boundedLipOn_prodMk hvc (boundedLipOn_prodMk hc2 (boundedLipOn_prodMk hc3 hc4)))
    fun _ _ ↦ clampedQuadRHS_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rcases hrhs.2 with ⟨K, _, hK⟩
  exact ⟨K, hK⟩

end ClampedRegularity

/-! ### 3. A Priori State Bounds and Uniqueness -/

section BoundsAndUniqueness

theorem hasDerivWithinAt_quadState_iff {p v ω : ℝ → Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {p' v' ω' : Fin 3 → ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun s ↦ ((p s, v s, (fun i j ↦ R s i j), ω s) : quadState))
        ((p', v', (fun i j ↦ R' i j), ω') : quadState) I t ↔
      HasDerivWithinAt p p' I t ∧ HasDerivWithinAt v v' I t ∧
        (∀ i j, HasDerivWithinAt (fun s ↦ R s i j) (R' i j) I t) ∧
        HasDerivWithinAt ω ω' I t := by
  constructor
  · intro h
    have hR : HasDerivWithinAt (fun s i j ↦ R s i j) (fun i j ↦ R' i j) I t := h.snd.snd.fst
    exact ⟨h.fst, h.snd.fst, fun i j ↦ hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hR i) j,
      h.snd.snd.snd⟩
  · rintro ⟨hp, hv, hR, hω⟩
    exact hp.prodMk (hv.prodMk
      ((hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ hR i j).prodMk hω))

theorem norm_mat3_le_one_of_mem_SO {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖(fun i j ↦ R i j : Fin 3 → Fin 3 → ℝ)‖ ≤ 1 := by
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR.1
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
  have hrow := congrFun₂ hRRt i i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_three] at hrow
  have hsq : R i j ^ 2 ≤ 1 := by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      nlinarith [sq_nonneg (R i 0), sq_nonneg (R i 1), sq_nonneg (R i 2)]
  have habs : |R i j| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  simpa only [Real.norm_eq_abs] using habs

private lemma euclideanNorm_le_three_mul_norm (x : Fin 3 → ℝ) :
    euclideanNorm x ≤ 3 * ‖x‖ := by
  have hi (i : Fin 3) : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  have hsq : euclideanNorm x ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
    rw [euclideanNorm_sq, dotProduct, Fin.sum_univ_three]
    have h0 := abs_le.mp (hi 0); have h1 := abs_le.mp (hi 1); have h2 := abs_le.mp (hi 2)
    nlinarith [norm_nonneg x]
  have h3 : 0 ≤ 3 * ‖x‖ := by positivity
  rw [← Real.sqrt_sq (euclideanNorm_nonneg x), ← Real.sqrt_sq h3]
  exact Real.sqrt_le_sqrt hsq

theorem continuousOn_closedLoopForce {m g kp kv : ℝ} {s : Set ℝ}
    {pd pd1 pd2 p v : ℝ → Fin 3 → ℝ} (hpd : ContinuousOn pd s) (hpd1 : ContinuousOn pd1 s)
    (hpd2 : ContinuousOn pd2 s) (hp : ContinuousOn p s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)) s := by
  have heq : (fun t ↦ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)) =
      fun t ↦ -(kp • p t - kp • pd t) - kv • (v t - pd1 t) + (m * g) • e3Vec + m • pd2 t := by
    ext t i; simp [closedLoopForceAt_apply]; ring
  rw [heq]
  exact ((((hp.const_smul kp).sub (hpd.const_smul kp)).fun_neg.sub
    ((hv.sub hpd1).const_smul kv)).add (continuousOn_const (c := (m * g) • e3Vec))).add
    (hpd2.const_smul m)

theorem closedLoopQuadrotor_hasDeriv_quadState {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {I : Set ℝ} {pd pd1 pd2 pd3 pd4 p v ω : ℝ → Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω) :
    ∀ t ∈ I, HasDerivWithinAt (fun s ↦ ((p s, v s, (fun i j ↦ R s i j), ω s) : quadState))
      (v t, -(g • e3Vec) +
          (m⁻¹ * closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t)) •
            (R t *ᵥ e3Vec),
        (fun i j ↦ (R t * hatMap (ω t)) i j),
        J⁻¹ *ᵥ (-(ω t ⨯₃ (J *ᵥ ω t)) +
          closedLoopTorqueAt m g J kp kv kR kω (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t)
            (p t) (v t) (R t) (ω t))) I t := fun t ht ↦ by
  rcases quadrotorODE_iff.mp (closedLoopQuadrotor_iff.mp hODE) with ⟨_, hp_d, hv_d, hR_d, hω_d⟩
  exact hasDerivWithinAt_quadState_iff.mpr ⟨hp_d t ht, hv_d t ht, hR_d t ht, hω_d t ht⟩

theorem continuousOn_quadState_of_closedLoop {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {I : Set ℝ} {pd pd1 pd2 pd3 pd4 p v ω : ℝ → Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω) :
    ContinuousOn (fun t ↦ ((p t, v t, (fun i j ↦ R t i j), ω t) : quadState)) I :=
  fun t ht ↦ (closedLoopQuadrotor_hasDeriv_quadState hODE t ht).continuousWithinAt

theorem quadState_eq_unpack {p₁ v₁ ω₁ p₂ v₂ ω₂ : Fin 3 → ℝ}
    {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ((p₁, v₁, (fun i j ↦ R₁ i j), ω₁) : quadState) = (p₂, v₂, (fun i j ↦ R₂ i j), ω₂)) :
    p₁ = p₂ ∧ v₁ = v₂ ∧ R₁ = R₂ ∧ ω₁ = ω₂ :=
  ⟨congrArg Prod.fst h, congrArg (fun q ↦ q.2.1) h,
    by ext i j; exact congrFun₂ (congrArg (fun q : quadState ↦ q.2.2.1) h) i j,
    congrArg (fun q ↦ q.2.2.2) h⟩

theorem closedLoopQuadrotor_to_quadrotorODE {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {I : Set ℝ} {pd pd1 pd2 pd3 pd4 p v ω : ℝ → Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hpd : hasFourContDerivsOn I pd pd1 pd2 pd3 pd4)
    (hODE : closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω)
    (hFd_wd : ∀ t ∈ I,
      forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))) :
    let Fd := fun s ↦ closedLoopForceAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s)
    let Rd := fun s ↦ closedLoopDesiredAttitudeAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s)
    let ωd := fun s ↦
      closedLoopDesiredAngVelAt m g kp kv (pd s) (pd1 s) (pd2 s) (pd3 s) (p s) (v s) (R s)
    let ωd_dot := fun s ↦ closedLoopDesiredAngVelDerivAt m g kp kv
      (pd s) (pd1 s) (pd2 s) (pd3 s) (pd4 s) (p s) (v s) (R s) (ω s)
    quadrotorODE m g J I p v R ω (fun s ↦ thrustControl (Fd s) (R s))
      (fun s ↦ torqueControl J kR kω (Rd s) (R s) (ω s) (ωd s) (ωd_dot s)) ∧
      (∀ s ∈ I, Fd s =
        desiredForce m g kp kv (posError (p s) (pd s)) (velError (v s) (pd1 s)) (pd2 s)) ∧
      (∀ s ∈ I, Rd s = desiredAttitude (Fd s)) ∧
      (∀ s ∈ I, ∀ i j,
        HasDerivWithinAt (fun u ↦ Rd u i j) ((Rd s * hatMap (ωd s)) i j) I s) ∧
      (∀ s ∈ I, HasDerivWithinAt ωd (ωd_dot s) I s) := by
  refine ⟨?_, fun _ _ ↦ closedLoopForceAt_def _ _ _ _ _ _ _ _ _,
    fun _ _ ↦ closedLoopDesiredAttitudeAt_def _ _ _ _ _ _ _ _ _,
    fun s hs ↦ hasDerivWithinAt_closedLoopDesiredAttitude hODE hpd hs (hFd_wd s hs),
    fun s hs ↦ hasDerivWithinAt_closedLoopDesiredAngVel hODE hpd hs (hFd_wd s hs)⟩
  convert closedLoopQuadrotor_iff.mp hODE using 2 <;>
    simp only [closedLoopThrustAt_def, closedLoopTorqueAt_def]

open scoped Matrix.Norms.L2Operator in
/-- Uniform a priori bound on `quadState` and `Fd` along any `closedLoopQuadrotor` solution on
`[0, b]` whose desired force stays bounded below away from zero by `ε > 0`. -/
theorem closedLoopQuadrotor_state_bound {m g kp kv kR kω c1 c2 αψ Ψbar ε : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ} {Bpd0 Bpd1 Bpd3 V1bar V2bar : ℝ}
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2) (hε : 0 < ε)
    (hBpd3 : 0 ≤ Bpd3) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {b : ℝ}, 0 ≤ b →
      ∀ {pd pd1 pd2 pd3 pd4 p v ω : ℝ → Fin 3 → ℝ} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
        hasFourContDerivsOn (Icc 0 b) pd pd1 pd2 pd3 pd4 →
        closedLoopQuadrotor m g J kp kv kR kω (Icc 0 b) pd pd1 pd2 pd3 pd4 p v R ω →
        (∀ t ∈ Icc 0 b, vecAbs (g • e3Vec + pd2 t) ≤ aMax) →
        (∀ t ∈ Icc 0 b, euclideanNorm (pd t) ≤ Bpd0 ∧ euclideanNorm (pd1 t) ≤ Bpd1 ∧
          euclideanNorm (pd3 t) ≤ Bpd3) →
        (∀ t ∈ Icc 0 b,
          ε ≤ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) 2) →
        let Rd0 := closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) (p 0) (v 0)
        let ωd0 :=
          closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) (p 0) (v 0) (R 0)
        lyapV1 m kp c1 (posError (p 0) (pd 0)) (velError (v 0) (pd1 0)) ≤ V1bar →
        lyapV2 J kR c2 Rd0 (R 0) ωd0 (ω 0) ≤ V2bar →
        configError Rd0 (R 0) ≤ αψ * Ψbar →
        (1 / 2 : ℝ) * (angVelError Rd0 (R 0) ωd0 (ω 0) ⬝ᵥ
          (J *ᵥ angVelError Rd0 (R 0) ωd0 (ω 0))) ≤ kR * (1 - αψ) * Ψbar →
        ∀ t ∈ Icc 0 b,
          ‖((p t, v t, (fun i j ↦ R t i j), ω t) : quadState)‖ ≤ M ∧
          ‖closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)‖ ≤ M := by
  set CR := ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖
  set Cω := ‖blockRow3x6 0 1 * posDefInvSqrt (lyapMatM21 J kR c2)‖
  have hCR : 0 ≤ CR := norm_nonneg _; have hCω : 0 ≤ Cω := norm_nonneg _
  set β := lyapBeta J kR kω c2 Ψbar; set α₀ := lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar
  set α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar; set α₂ := lyapAlpha2 m kp c1 J kR c2 Ψbar aMax
  set Lu := uniformLyapunovBound β α₀ α₁ α₂ V1bar V2bar
  set Lep := posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
  set Lev := velErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
  set Lf := forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
  set LeR := CR * Lu; set Leω := Cω * Lu; set BF0 := Lf + m * euclideanNorm aMax
  set BF1 := kp * Lev + (kv / m) * (Lf + BF0 * (Real.sqrt (2 / (2 - Ψbar)) * LeR)) + m * Bpd3
  have hLu_nn : 0 ≤ Lu :=
    uniformLyapunovBound_nonneg (lyapAlpha2_nonneg hm.le kp c1 J kR c2 Ψbar aMax) V1bar V2bar
  have hLf_nn : 0 ≤ Lf := forceErrorBound_nonneg hm.le kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
  have hBF0_nn : 0 ≤ BF0 := add_nonneg hLf_nn (mul_nonneg hm.le (euclideanNorm_nonneg aMax))
  have hBF1_nn : 0 ≤ BF1 := by
    have := velErrorBound_nonneg hm.le kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
    have : 0 ≤ LeR := mul_nonneg hCR hLu_nn; positivity
  set K_Fω : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    forceBox ε (max BF0 ε) ×ˢ Set.pi univ (fun _ : Fin 3 ↦ Icc (-BF1) BF1)
  obtain ⟨Cωd₀, hCωd₀⟩ := ((isCompact_forceBox ε (max BF0 ε)).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).exists_bound_of_continuousOn
    (continuousOn_desiredAngVel.mono fun _ hq ↦
      ⟨forceWellDefined_of_pos_third (hε.trans_le hq.1.2.2.1), mem_univ _⟩)
  set Cωd := max Cωd₀ 0
  set M := max (max (Lep + Bpd0) (Lev + Bpd1)) (max (max 1 (Leω + 3 * Cωd)) BF0) + 1
  refine ⟨M, by have : 1 ≤ max (max (Lep + Bpd0) (Lev + Bpd1)) (max (max 1 (Leω + 3 * Cωd)) BF0) :=
      ((le_max_left 1 _).trans (le_max_left _ _)).trans (le_max_right _ _); linarith, ?_⟩
  intro b hb pd pd1 pd2 pd3 pd4 p v ω R hpd hODE hAcc hBpd hFd_lb _ _ hV1_0 hV2_0 hΨ0 heω0 t ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
  have hI_nn : ∀ s ∈ Icc 0 b, 0 ≤ s := fun _ hs ↦ hs.1
  rcases hasFourContDerivsOn_iff.mp hpd with ⟨hpd0, hpd1, _, _, _⟩
  have hFd_wd : ∀ s ∈ Icc 0 b,
      forceWellDefined (closedLoopForceAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s)) :=
    fun s hs ↦ forceWellDefined_of_pos_third (hε.trans_le (hFd_lb s hs))
  set Fd := fun s ↦ closedLoopForceAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s)
  set Rd := fun s ↦ closedLoopDesiredAttitudeAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s)
  set ωd := fun s ↦
    closedLoopDesiredAngVelAt m g kp kv (pd s) (pd1 s) (pd2 s) (pd3 s) (p s) (v s) (R s)
  obtain ⟨hqODE, hFd_eq, hRd_eq, hRd_d, hωd_d⟩ :=
    closedLoopQuadrotor_to_quadrotorODE hpd hODE hFd_wd
  obtain ⟨hep_b, hev_b, hef_b⟩ := uniform_pos_vel_force_bounds h0_mem hI_nn hm hkp hkv hkR hkω hJ
    hΨbar hc1 hc2 hqODE hFd_eq hFd_wd hRd_eq hpd0 hpd1 hRd_d hωd_d hAcc hΨ0 heω0 t ht
  obtain ⟨heR_b, heω_b⟩ := uniform_rot_angVel_bounds h0_mem hI_nn hm hkp hkv hkR hkω hJ
    hΨbar hc1 hc2 hqODE hFd_eq hFd_wd hRd_eq hpd0 hpd1 hRd_d hωd_d hAcc hΨ0 heω0 t ht
  have hstab := lyapunov_stability h0_mem hI_nn hm hkp hkv hkR hkω hJ hΨbar hc1 hc2
    hqODE hFd_eq hFd_wd hRd_eq hpd0 hpd1 hRd_d hωd_d hAcc hΨ0 heω0
  have hLu_le := uniformLyapunovBound_mono
    (lyapAlpha0_pos hm hkp hkv hkR hkω hJ hΨbar hc1 hc2) (lyapBeta_pos hJ hkR hkω hΨbar hc2)
    (lyapAlpha0_div_two_le_lyapBeta m kp kv c1 J kR kω c2 Ψbar)
    (lyapAlpha1_nonneg m kp kv c1 J kR c2 Ψbar) (lyapAlpha2_nonneg hm.le kp c1 J kR c2 Ψbar aMax)
    hV1_0 hV2_0
  have hep_le := hep_b.trans (posErrorBound_mono hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hV1_0 hV2_0)
  have hev_le := hev_b.trans (velErrorBound_mono hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hV1_0 hV2_0)
  have hef_le :=
    hef_b.trans (forceErrorBound_mono hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hV1_0 hV2_0)
  have heR_le := heR_b.trans (mul_le_mul_of_nonneg_left hLu_le hCR)
  have heω_le := heω_b.trans (mul_le_mul_of_nonneg_left hLu_le hCω)
  have hp_le : euclideanNorm (p t) ≤ Lep + Bpd0 := by
    rw [show p t = posError (p t) (pd t) + pd t by ext i; simp [posError_apply]]
    exact (euclideanNorm_add_le _ _).trans (add_le_add hep_le (hBpd t ht).1)
  have hv_le : euclideanNorm (v t) ≤ Lev + Bpd1 := by
    rw [show v t = velError (v t) (pd1 t) + pd1 t by ext i; simp [velError_apply]]
    exact (euclideanNorm_add_le _ _).trans (add_le_add hev_le (hBpd t ht).2.1)
  have hR_SO := (quadrotorODE_iff.mp hqODE).1 t ht
  have hRd_SO := desiredAttitude_mem_specialOrthogonalGroup (hFd_wd t ht)
  have hR_le := norm_mat3_le_one_of_mem_SO hR_SO
  have hFd_le : euclideanNorm (Fd t) ≤ BF0 := by
    rw [show Fd t = desiredForce m g kp kv (posError (p t) (pd t)) (velError (v t) (pd1 t)) (pd2 t)
      from hFd_eq t ht]
    exact (euclideanNorm_desiredForce_le hm.le (hAcc t ht)).trans (add_le_add hef_le le_rfl)
  have hΔf_le : euclideanNorm (thrustMismatch (Fd t) (R t)) ≤
      BF0 * (Real.sqrt (2 / (2 - Ψbar)) * LeR) :=
    (euclideanNorm_thrustMismatch_le (hFd_wd t ht) hR_SO hΨbar.2
      (by rw [← hRd_eq t ht]; exact hstab.2.2.2.2.2.1 t ht)).trans (mul_le_mul hFd_le
        (mul_le_mul_of_nonneg_left (by rw [← hRd_eq t ht]; exact heR_le) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (euclideanNorm_nonneg _)) hBF0_nn)
  set Fd1 := closedLoopForceDerivAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (p t) (v t) (R t)
  have hFd1_le : euclideanNorm Fd1 ≤ BF1 := by
    dsimp only [Fd1]; rw [closedLoopForceDerivAt_eq_thrustMismatch hm.ne' (hFd_wd t ht)]
    have hsum : -(kp • posError (p t) (pd t)) - kv • velError (v t) (pd1 t) =
        -(kp • posError (p t) (pd t) + kv • velError (v t) (pd1 t)) := by ext i; simp; ring
    have ht1 : euclideanNorm (-(kp • velError (v t) (pd1 t))) ≤ kp * Lev := by
      rw [euclideanNorm_neg, euclideanNorm_smul, abs_of_pos hkp]
      exact mul_le_mul_of_nonneg_left hev_le hkp.le
    have ht2 : euclideanNorm ((kv / m) • (-(kp • posError (p t) (pd t)) -
          kv • velError (v t) (pd1 t) + thrustMismatch (Fd t) (R t))) ≤
        (kv / m) * (Lf + BF0 * (Real.sqrt (2 / (2 - Ψbar)) * LeR)) := by
      rw [euclideanNorm_smul, abs_of_nonneg (div_nonneg hkv.le hm.le), hsum]
      refine mul_le_mul_of_nonneg_left ((euclideanNorm_add_le _ _).trans ?_)
        (div_nonneg hkv.le hm.le)
      rw [euclideanNorm_neg]; exact add_le_add hef_le hΔf_le
    have ht3 : euclideanNorm (m • pd3 t) ≤ m * Bpd3 := by
      rw [euclideanNorm_smul, abs_of_pos hm]; exact mul_le_mul_of_nonneg_left (hBpd t ht).2.2 hm.le
    exact (euclideanNorm_add_le _ _).trans
      (add_le_add ((euclideanNorm_sub_le _ _).trans (add_le_add ht1 ht2)) ht3)
  have hmem_K : (Fd t, Fd1) ∈ K_Fω := by
    have hFi (i : Fin 3) : |Fd t i| ≤ max BF0 ε :=
      (abs_apply_le_euclideanNorm (Fd t) i).trans (hFd_le.trans (le_max_left _ _))
    exact ⟨⟨abs_le.mp (hFi 0), abs_le.mp (hFi 1), hFd_lb t ht, (abs_le.mp (hFi 2)).2⟩,
      fun i _ ↦ abs_le.mp ((abs_apply_le_euclideanNorm Fd1 i).trans hFd1_le)⟩
  have hωd_le : euclideanNorm (ωd t) ≤ 3 * Cωd := by
    dsimp only [ωd]; rw [closedLoopDesiredAngVelAt_def]
    exact (euclideanNorm_le_three_mul_norm _).trans (mul_le_mul_of_nonneg_left
      ((hCωd₀ (Fd t, Fd1) hmem_K).trans (le_max_left _ _)) (by norm_num))
  have hω_le : euclideanNorm (ω t) ≤ Leω + 3 * Cωd := by
    rw [show ω t = angVelError (Rd t) (R t) (ωd t) (ω t) + ((R t)ᵀ * Rd t) *ᵥ ωd t by
      ext i; simp [angVelError_def]]
    have hGt_SO := Submonoid.mul_mem _ (Dynamics.transpose_mem_specialOrthogonalGroup hR_SO) hRd_SO
    rw [← hRd_eq t ht] at hGt_SO
    rw [← euclideanNorm_mulVec_of_mem_specialOrthogonalGroup hGt_SO (ωd t)] at hωd_le
    exact (euclideanNorm_add_le _ _).trans (add_le_add heω_le hωd_le)
  have hp_n := (inftyNorm_def (p t) ▸ inftyNorm_le_euclideanNorm (p t)).trans hp_le
  have hv_n := (inftyNorm_def (v t) ▸ inftyNorm_le_euclideanNorm (v t)).trans hv_le
  have hω_n := (inftyNorm_def (ω t) ▸ inftyNorm_le_euclideanNorm (ω t)).trans hω_le
  have hFd_n : ‖Fd t‖ ≤ M := by
    have h1 := (inftyNorm_def (Fd t) ▸ inftyNorm_le_euclideanNorm (Fd t)).trans hFd_le
    have h2 : BF0 ≤ M := by
      dsimp only [M]
      linarith [le_max_right (max 1 (Leω + 3 * Cωd)) BF0,
        le_max_right (max (Lep + Bpd0) (Lev + Bpd1)) (max (max 1 (Leω + 3 * Cωd)) BF0)]
    exact h1.trans h2
  refine ⟨?_, hFd_n⟩
  change max ‖p t‖ (max ‖v t‖ (max ‖(fun i j ↦ R t i j : Fin 3 → Fin 3 → ℝ)‖ ‖ω t‖)) ≤ M
  have h1_le : (1 : ℝ) ≤ M := by
    dsimp only [M]
    linarith [le_max_left 1 (Leω + 3 * Cωd),
      le_max_left (max 1 (Leω + 3 * Cωd)) BF0,
      le_max_right (max (Lep + Bpd0) (Lev + Bpd1)) (max (max 1 (Leω + 3 * Cωd)) BF0)]
  have h2_le : Lep + Bpd0 ≤ M := by
    dsimp only [M]
    linarith [le_max_left (Lep + Bpd0) (Lev + Bpd1),
      le_max_left (max (Lep + Bpd0) (Lev + Bpd1)) (max (max 1 (Leω + 3 * Cωd)) BF0)]
  have h3_le : Lev + Bpd1 ≤ M := by
    dsimp only [M]
    linarith [le_max_right (Lep + Bpd0) (Lev + Bpd1),
      le_max_left (max (Lep + Bpd0) (Lev + Bpd1)) (max (max 1 (Leω + 3 * Cωd)) BF0)]
  have h4_le : Leω + 3 * Cωd ≤ M := by
    dsimp only [M]
    linarith [le_max_right 1 (Leω + 3 * Cωd),
      le_max_left (max 1 (Leω + 3 * Cωd)) BF0,
      le_max_right (max (Lep + Bpd0) (Lev + Bpd1)) (max (max 1 (Leω + 3 * Cωd)) BF0)]
  exact max_le (hp_n.trans h2_le)
    (max_le (hv_n.trans h3_le) (max_le (hR_le.trans h1_le) (hω_n.trans h4_le)))

/-- Local uniqueness of `closedLoopQuadrotor` solutions on `[a, b]` sharing a common value at
`t₀ ∈ [a, b]` whenever both desired forces have strictly positive vertical component on `[a, b]`. -/
theorem closedLoopQuadrotor_unique_of_pos_third_on {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {pd pd1 pd2 pd3 pd4 p₁ v₁ ω₁ p₂ v₂ ω₂ : ℝ → Fin 3 → ℝ}
    {R₁ R₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hpd : hasFourContDerivsOn (Icc a b) pd pd1 pd2 pd3 pd4)
    (h1 : closedLoopQuadrotor m g J kp kv kR kω (Icc a b) pd pd1 pd2 pd3 pd4 p₁ v₁ R₁ ω₁)
    (h2 : closedLoopQuadrotor m g J kp kv kR kω (Icc a b) pd pd1 pd2 pd3 pd4 p₂ v₂ R₂ ω₂)
    (hp0 : p₁ t₀ = p₂ t₀) (hv0 : v₁ t₀ = v₂ t₀) (hR0 : R₁ t₀ = R₂ t₀) (hω0 : ω₁ t₀ = ω₂ t₀)
    (hFd1_pos : ∀ t ∈ Icc a b,
      0 < closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p₁ t) (v₁ t) 2)
    (hFd2_pos : ∀ t ∈ Icc a b,
      0 < closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p₂ t) (v₂ t) 2) :
    ∀ t ∈ Icc a b, p₁ t = p₂ t ∧ v₁ t = v₂ t ∧ R₁ t = R₂ t ∧ ω₁ t = ω₂ t := by
  let X₁ : ℝ → quadState := fun t ↦ (p₁ t, v₁ t, (fun i j ↦ R₁ t i j), ω₁ t)
  let X₂ : ℝ → quadState := fun t ↦ (p₂ t, v₂ t, (fun i j ↦ R₂ t i j), ω₂ t)
  let Fd₁ := fun t ↦ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p₁ t) (v₁ t)
  let Fd₂ := fun t ↦ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p₂ t) (v₂ t)
  rcases hasFourContDerivsOn_iff.mp hpd with ⟨hpd0, hpd1, hpd2, hpd3, hcont_pd4⟩
  have hc0 : ContinuousOn pd (Icc a b) := fun t ht ↦ (hpd0 t ht).continuousWithinAt
  have hc1 : ContinuousOn pd1 (Icc a b) := fun t ht ↦ (hpd1 t ht).continuousWithinAt
  have hc2 : ContinuousOn pd2 (Icc a b) := fun t ht ↦ (hpd2 t ht).continuousWithinAt
  have hc3 : ContinuousOn pd3 (Icc a b) := fun t ht ↦ (hpd3 t ht).continuousWithinAt
  have hcont_X₁ := continuousOn_quadState_of_closedLoop h1
  have hcont_X₂ := continuousOn_quadState_of_closedLoop h2
  have hcont_Fd₁ := continuousOn_closedLoopForce (m := m) (g := g) (kp := kp) (kv := kv) hc0 hc1 hc2
    (fun t ht ↦ (hcont_X₁ t ht).fst) (fun t ht ↦ (hcont_X₁ t ht).snd.fst)
  have hcont_Fd₂ := continuousOn_closedLoopForce (m := m) (g := g) (kp := kp) (kv := kv) hc0 hc1 hc2
    (fun t ht ↦ (hcont_X₂ t ht).fst) (fun t ht ↦ (hcont_X₂ t ht).snd.fst)
  obtain ⟨BX₁, hBX₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_X₁
  obtain ⟨BX₂, hBX₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_X₂
  obtain ⟨BF₁, hBF₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Fd₁
  obtain ⟨BF₂, hBF₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Fd₂
  have hcont_min : ContinuousOn (fun t ↦ min (Fd₁ t 2) (Fd₂ t 2)) (Icc a b) :=
    continuous_min.comp_continuousOn
      (((continuous_apply 2).continuousOn.comp hcont_Fd₁ (mapsTo_univ _ _)).prodMk
        ((continuous_apply 2).continuousOn.comp hcont_Fd₂ (mapsTo_univ _ _)))
  obtain ⟨tm, htm, htm_min⟩ := isCompact_Icc.exists_isMinOn ⟨t₀, ht₀⟩ hcont_min
  set εHalf := min (Fd₁ tm 2) (Fd₂ tm 2)
  have hεHalf : 0 < εHalf := lt_min (hFd1_pos tm htm) (hFd2_pos tm htm)
  set BX := max (max BX₁ BX₂) 0; set BF := max (max BF₁ BF₂) εHalf
  have hrhs_cont := continuousOn_clampedQuadRHS (m := m) (g := g) (J := J) (kp := kp) (kv := kv)
    (kR := kR) (kω := kω) hεHalf (le_max_right _ _) hc0 hc1 hc2 hc3 hcont_pd4 (BX := BX) (BF := BF)
  obtain ⟨K, hK⟩ := lipschitz_clampedQuadRHS (m := m) (g := g) (J := J) (kp := kp) (kv := kv)
    (kR := kR) (kω := kω) (a := a) (b := b) (BX := BX) (εHalf := εHalf) (BF := BF)
    (le_max_right _ _) hεHalf (le_max_right _ _) hc0 hc1 hc2 hc3 hcont_pd4
  have hflow (p v ω : ℝ → Fin 3 → ℝ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (hODE : closedLoopQuadrotor m g J kp kv kR kω (Icc a b) pd pd1 pd2 pd3 pd4 p v R ω)
      (hcont_X : ContinuousOn (fun t ↦ ((p t, v t, (fun i j ↦ R t i j), ω t) : quadState))
        (Icc a b))
      (hinit : ((p t₀, v t₀, (fun i j ↦ R t₀ i j), ω t₀) : quadState) = X₁ t₀)
      (hBX : ∀ t ∈ Icc a b, ‖((p t, v t, (fun i j ↦ R t i j), ω t) : quadState)‖ ≤ BX)
      (hBF : ∀ t ∈ Icc a b, ‖closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)‖ ≤ BF)
      (hF2 : ∀ t ∈ Icc a b,
        εHalf ≤ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) 2) :=
    ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀ hrhs_cont hK hcont_X hinit fun t ht ↦ by
      have hF_i (i : Fin 3) :
          |closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) i| ≤ BF := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans (hBF t ht)
      have hrhs := clampedQuadRHS_eq_of_mem (m := m) (g := g) (J := J) (kp := kp) (kv := kv)
        (kR := kR) (kω := kω) (pd := pd) (pd1 := pd1) (pd2 := pd2) (pd3 := pd3) (pd4 := pd4)
        (t := t) (hBX t ht) (hF_i 0) (hF_i 1) ⟨hF2 t ht, (abs_le.mp (hF_i 2)).2⟩
      exact (closedLoopQuadrotor_hasDeriv_quadState hODE t ht).congr_deriv hrhs.symm
  have hX₁_eq := hflow p₁ v₁ ω₁ R₁ h1 hcont_X₁ rfl
    (fun t ht ↦ (hBX₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun t ht ↦ (hBF₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun t ht ↦ (htm_min ht).trans (min_le_left _ _))
  have hX₂_eq := hflow p₂ v₂ ω₂ R₂ h2 hcont_X₂ (by simp [X₁, hp0, hv0, hR0, hω0])
    (fun t ht ↦ (hBX₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun t ht ↦ (hBF₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun t ht ↦ (htm_min ht).trans (min_le_right _ _))
  exact fun t ht ↦ quadState_eq_unpack ((hX₁_eq ht).trans (hX₂_eq ht).symm)

/-- Uniqueness of `closedLoopQuadrotor` solutions on `[0, b]` sharing the initial state at `0`
whenever both desired forces have strictly positive vertical component on `[0, b]`. -/
theorem closedLoopQuadrotor_unique_of_pos_third {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {b : ℝ} (hb : 0 ≤ b)
    {pd pd1 pd2 pd3 pd4 p₁ v₁ ω₁ p₂ v₂ ω₂ : ℝ → Fin 3 → ℝ}
    {R₁ R₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hpd : hasFourContDerivsOn (Icc 0 b) pd pd1 pd2 pd3 pd4)
    (h1 : closedLoopQuadrotor m g J kp kv kR kω (Icc 0 b) pd pd1 pd2 pd3 pd4 p₁ v₁ R₁ ω₁)
    (h2 : closedLoopQuadrotor m g J kp kv kR kω (Icc 0 b) pd pd1 pd2 pd3 pd4 p₂ v₂ R₂ ω₂)
    (hp0 : p₁ 0 = p₂ 0) (hv0 : v₁ 0 = v₂ 0) (hR0 : R₁ 0 = R₂ 0) (hω0 : ω₁ 0 = ω₂ 0)
    (hFd1_pos : ∀ t ∈ Icc 0 b,
      0 < closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p₁ t) (v₁ t) 2)
    (hFd2_pos : ∀ t ∈ Icc 0 b,
      0 < closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p₂ t) (v₂ t) 2) :
    ∀ t ∈ Icc 0 b, p₁ t = p₂ t ∧ v₁ t = v₂ t ∧ R₁ t = R₂ t ∧ ω₁ t = ω₂ t :=
  closedLoopQuadrotor_unique_of_pos_third_on ⟨le_rfl, hb⟩ hpd h1 h2 hp0 hv0 hR0 hω0
    hFd1_pos hFd2_pos

theorem closedLoopQuadrotor_mono {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ} {kp kv kR kω : ℝ}
    {I K : Set ℝ} (hKI : K ⊆ I) {pd pd1 pd2 pd3 pd4 p v ω : ℝ → Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω) :
    closedLoopQuadrotor m g J kp kv kR kω K pd pd1 pd2 pd3 pd4 p v R ω := by
  rcases quadrotorODE_iff.mp (closedLoopQuadrotor_iff.mp hODE) with ⟨hR_SO, hp_d, hv_d, hR_d, hω_d⟩
  rw [closedLoopQuadrotor_iff, quadrotorODE_iff]
  exact ⟨fun t ht ↦ hR_SO t (hKI ht), fun t ht ↦ (hp_d t (hKI ht)).mono hKI,
    fun t ht ↦ (hv_d t (hKI ht)).mono hKI, fun t ht i j ↦ (hR_d t (hKI ht) i j).mono hKI,
    fun t ht ↦ (hω_d t (hKI ht)).mono hKI⟩

/-- Uniqueness of `closedLoopQuadrotor` solutions on `[0, b]` sharing initial conditions at `0`
requiring positivity of the vertical desired force along only the first solution. -/
theorem closedLoopQuadrotor_unique_from_first {m g : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kp kv kR kω : ℝ} {b : ℝ} {pd pd1 pd2 pd3 pd4 p₁ v₁ ω₁ p₂ v₂ ω₂ : ℝ → Fin 3 → ℝ}
    {R₁ R₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hpd : hasFourContDerivsOn (Icc 0 b) pd pd1 pd2 pd3 pd4)
    (h1 : closedLoopQuadrotor m g J kp kv kR kω (Icc 0 b) pd pd1 pd2 pd3 pd4 p₁ v₁ R₁ ω₁)
    (h2 : closedLoopQuadrotor m g J kp kv kR kω (Icc 0 b) pd pd1 pd2 pd3 pd4 p₂ v₂ R₂ ω₂)
    (hp0 : p₁ 0 = p₂ 0) (hv0 : v₁ 0 = v₂ 0) (hR0 : R₁ 0 = R₂ 0) (hω0 : ω₁ 0 = ω₂ 0)
    (hFd1_pos : ∀ t ∈ Icc 0 b,
      0 < closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p₁ t) (v₁ t) 2) :
    ∀ t ∈ Icc 0 b, p₁ t = p₂ t ∧ v₁ t = v₂ t ∧ R₁ t = R₂ t ∧ ω₁ t = ω₂ t := by
  let X₁ : ℝ → quadState := fun t ↦ (p₁ t, v₁ t, (fun i j ↦ R₁ t i j), ω₁ t)
  let X₂ : ℝ → quadState := fun t ↦ (p₂ t, v₂ t, (fun i j ↦ R₂ t i j), ω₂ t)
  let S_diff : Set ℝ := {t ∈ Icc 0 b | X₁ t ≠ X₂ t}
  by_contra! hne; rcases hne with ⟨tbad, htbad, hbad⟩
  have htbad_mem : tbad ∈ S_diff := ⟨htbad, fun h ↦ by
    obtain ⟨a, b, c, d⟩ := quadState_eq_unpack h; exact hbad a b c d⟩
  have hS_ne : S_diff.Nonempty := ⟨tbad, htbad_mem⟩
  have hS_bdd : BddBelow S_diff := ⟨0, fun _ hs ↦ hs.1.1⟩
  set tStar := sInf S_diff
  have htStar_nn : 0 ≤ tStar := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have htStar_le : tStar ≤ b := (csInf_le hS_bdd htbad_mem).trans htbad.2
  have hcont_X₁ := continuousOn_quadState_of_closedLoop h1
  have hcont_X₂ := continuousOn_quadState_of_closedLoop h2
  have hX_eq_lt : ∀ s ∈ Ico 0 tStar, X₁ s = X₂ s := fun s hs ↦ by_contra fun hneq ↦
    absurd (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htStar_le⟩, hneq⟩) (not_le_of_gt hs.2)
  have hX_eq_tStar : X₁ tStar = X₂ tStar := by
    rcases eq_or_lt_of_le htStar_nn with h0 | hpos
    · rw [← h0]; simp [X₁, X₂, hp0, hv0, hR0, hω0]
    · have hcl : IsClosed {s ∈ Icc 0 tStar | X₁ s = X₂ s} := by
        have hcl0 := ((hcont_X₁.mono (Icc_subset_Icc_right htStar_le)).sub
          (hcont_X₂.mono (Icc_subset_Icc_right htStar_le))).preimage_isClosed_of_isClosed
          isClosed_Icc (isClosed_singleton (x := (0 : quadState)))
        change IsClosed (Icc 0 tStar ∩ (fun s ↦ X₁ s - X₂ s) ⁻¹' {0}) at hcl0
        rwa [show Icc 0 tStar ∩ (fun s ↦ X₁ s - X₂ s) ⁻¹' {0} =
            {s ∈ Icc 0 tStar | X₁ s = X₂ s} from by
          ext s; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
            sub_eq_zero]] at hcl0
      have hsub_cl := hcl.closure_subset_iff.mpr fun s (hs : s ∈ Ico 0 tStar) ↦
        ⟨⟨hs.1, hs.2.le⟩, hX_eq_lt s hs⟩
      rw [closure_Ico hpos.ne] at hsub_cl
      exact (hsub_cl ⟨htStar_nn, le_rfl⟩).2
  have htStar_lt : tStar < b := lt_of_le_of_ne htStar_le fun heq ↦ by
    have : ∀ s ∈ S_diff, s = tStar := fun s hs ↦
      le_antisymm (hs.1.2.trans heq.symm.le) (csInf_le hS_bdd hs)
    exact (by simpa only [this tbad htbad_mem] using htbad_mem : tStar ∈ S_diff).2 hX_eq_tStar
  rcases hasFourContDerivsOn_iff.mp hpd with ⟨hpd0, hpd1, hpd2, _, _⟩
  let Fd₂ := fun t ↦ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p₂ t) (v₂ t)
  have hcont_Fd₂ := continuousOn_closedLoopForce (m := m) (g := g) (kp := kp) (kv := kv)
    (fun t ht ↦ (hpd0 t ht).continuousWithinAt) (fun t ht ↦ (hpd1 t ht).continuousWithinAt)
    (fun t ht ↦ (hpd2 t ht).continuousWithinAt)
    (fun t ht ↦ (hcont_X₂ t ht).fst) (fun t ht ↦ (hcont_X₂ t ht).snd.fst)
  have hFd₂_pos_tStar : 0 < Fd₂ tStar 2 := by
    obtain ⟨hp_eq, hv_eq, _, _⟩ := quadState_eq_unpack hX_eq_tStar
    change closedLoopForceAt m g kp kv (pd tStar) (pd1 tStar) (pd2 tStar)
      (p₂ tStar) (v₂ tStar) 2 > 0
    rw [← hp_eq, ← hv_eq]; exact hFd1_pos tStar ⟨htStar_nn, htStar_le⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (((continuous_apply 2).continuousOn.comp hcont_Fd₂ (mapsTo_univ _ _)).continuousWithinAt
      ⟨htStar_nn, htStar_le⟩ (isOpen_Ioi.mem_nhds hFd₂_pos_tStar))
  set b' := min b (tStar + δ / 2)
  have hb'_gt : tStar < b' := lt_min htStar_lt (by linarith)
  have hsub_b : Icc tStar b' ⊆ Icc 0 b :=
    fun t ht ↦ ⟨htStar_nn.trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have hFd₂_pos_sub : ∀ t ∈ Icc tStar b', 0 < Fd₂ t 2 := fun t ht ↦ hδ_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2.trans (min_le_right _ _)], hsub_b ht⟩
  obtain ⟨hp_eq, hv_eq, hR_eq, hω_eq⟩ := quadState_eq_unpack hX_eq_tStar
  have huniq := closedLoopQuadrotor_unique_of_pos_third_on
    ⟨le_rfl, hb'_gt.le⟩ (hasFourContDerivsOn_mono hpd hsub_b)
    (closedLoopQuadrotor_mono hsub_b h1) (closedLoopQuadrotor_mono hsub_b h2)
    hp_eq hv_eq hR_eq hω_eq (fun t ht ↦ hFd1_pos t (hsub_b ht)) hFd₂_pos_sub
  have hb'_lb : ∀ s ∈ S_diff, b' ≤ s := fun s hs ↦ by
    by_contra! hs_lt
    rcases lt_or_ge s tStar with hlt | hge
    · exact hs.2 (hX_eq_lt s ⟨hs.1.1, hlt⟩)
    · obtain ⟨hp, hv, hR, hω⟩ := huniq s ⟨hge, hs_lt.le⟩
      exact hs.2 (by simp [X₁, X₂, hp, hv, hR, hω])
  exact absurd (le_csInf hS_ne hb'_lb) (not_le_of_gt hb'_gt)

end BoundsAndUniqueness

end

end Papers.arxiv_2405_20502
