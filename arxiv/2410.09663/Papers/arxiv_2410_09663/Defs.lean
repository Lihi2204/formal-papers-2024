module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.Conv2D

/-!
# Core Definitions: 2D CNN Surrogate, Rollout Dynamics, and Matrix MPC Objective

This module defines the foundational data structures and objectives of Sections I and III of Ali
Vaziri and Huazhen Fang, *Optimal Inferential Control of Convolutional Neural Networks*
(`arXiv:2410.09663v1`):

1. **Parameterized 2D CNN spatio-temporal surrogate (`SpatiotemporalConvNet`)**: wraps a multi-layer
   2D convolutional neural network (`NeuralNetwork.Conv2DNet`) with row-dimension compatibility
   witnesses `inCh * inH = n + l` and `outCh * outH = n` realizing `X_{k+1} = CNN_θ(X_k, U_k)`
   on `Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ`, with multi-channel (`ofChannelNet`)
   and arbitrary-dimension single-channel (`ofSingleChannel`) constructors, joint continuity, and
   steady-state equilibrium (`IsSteadyState`).
2. **Incremental control and horizon rollout (`rolloutIncrement`, `rolloutControl`,
   `rolloutState`, `IsFeasibleMPCTrajectory`)**: formalizes the incremental input dynamics
   `U_{t+1} = U_t + ΔU_{t+1}` and `H`-step horizon trajectory rollout from an initial state-input
   triple `(X₀, U₀, dU₀)`, establishing closed-form partial sums for `rolloutControl`, continuity
   with respect to the decision sequence, constant rollout at a steady-state reference, and the
   exact bijection (`feasibleMPCTrajectoryEquiv`) between feasible horizon trajectories and control
   increment sequences `Fin H → Matrix (Fin l) (Fin m) ℝ`.
3. **Matrix-based MPC objective (`mpcStageMatrix`, `mpcStageCost`, `mpcHorizonCost`,
   `mpcRolloutCost`, `mpcActiveIncrementCost`, `mpcActiveRolloutCost`)**: proves additivity and
   cyclic-trace formulas together with the exact constant-offset equivalence between full-horizon
   and active-increment objectives (`mpcRolloutCost_eq_active_add_const`,
   `isMinOn_mpcRolloutCost_iff`).

## Main declarations (`Papers.arxiv_2410_09663.*`)

- CNN spatio-temporal surrogate: `SpatiotemporalConvNet`, `SpatiotemporalConvNet.length`,
  `SpatiotemporalConvNet.paramCount`, `SpatiotemporalConvNet.eval`,
  `SpatiotemporalConvNet.ofChannelNet`, `SpatiotemporalConvNet.eval_ofChannelNet`,
  `SpatiotemporalConvNet.ofSingleChannel`, `SpatiotemporalConvNet.continuous_eval_comp`,
  `SpatiotemporalConvNet.continuous_eval`, `SpatiotemporalConvNet.IsSteadyState`.
- Incremental control and horizon rollout: `rolloutIncrement`, `rolloutControl`,
  `rolloutControl_eq_add_sum`, `rolloutState`, `continuous_rolloutControl`,
  `continuous_rolloutState`, `rolloutState_eq_of_isSteadyState`, `IsFeasibleMPCTrajectory`,
  `isFeasibleMPCTrajectory_iff_eq_rollout`, `feasibleMPCTrajectoryEquiv`.
- Matrix-based MPC objective: `mpcStageMatrix`, `mpcStageCost`, `mpcHorizonCost`,
  `mpcRolloutCost`, `mpcActiveIncrementCost`, `mpcActiveRolloutCost`,
  `mpcRolloutCost_eq_active_add_const`, `isMinOn_mpcRolloutCost_iff`.

## Source correspondence

From `ArXiv_OIC_CNN.tex` (`arXiv:2410.09663v1`):

- `\label{CNN-spatio-temporal-surrogate-model}` (Section I, Eq. (1); Section III steady state):
  `SpatiotemporalConvNet`, `SpatiotemporalConvNet.eval`, `SpatiotemporalConvNet.ofChannelNet`,
  `SpatiotemporalConvNet.ofSingleChannel`, `SpatiotemporalConvNet.continuous_eval`,
  `SpatiotemporalConvNet.IsSteadyState`.
- `\label{incremental-input-model}` and `\label{original-MPC}` (Section III, Eqs. (2)–(3)):
  `rolloutIncrement`, `rolloutControl`, `rolloutState`, `IsFeasibleMPCTrajectory`,
  `feasibleMPCTrajectoryEquiv`, `mpcStageMatrix`, `mpcStageCost`, `mpcHorizonCost`,
  `mpcRolloutCost`, `mpcActiveIncrementCost`, `mpcActiveRolloutCost`,
  `mpcRolloutCost_eq_active_add_const`.

## Formalization Notes

- **Initial-increment index convention in the horizon cost**:
  Section III writes `+ ΔU_{t+1}ᵀ Q_{ΔU}⁻¹ ΔU_{t+1}` in the matrix stage-cost display,
  `+ vec(ΔU_t)ᵀ (I ⊗ Q_{ΔU})⁻¹ vec(ΔU_t)` in the vectorized stage-cost display, and sums active
  increments over `t = k + 1, …, k + H` in the log-posterior before re-indexing over
  `t = k, …, k + H`. Because `ΔU_k` is fixed at step `k`, `mpcRolloutCost_eq_active_add_const` and
  `isMinOn_mpcRolloutCost_iff` show that the two horizon objectives differ by the constant
  `tr(ΔU_kᵀ Q_{ΔU}⁻¹ ΔU_k)` and therefore have identical minimizers.
-/

public section

namespace Papers.arxiv_2410_09663

open NeuralNetwork PaperLib.NeuralNetwork
open scoped Matrix

/-! ### Parameterized 2D CNN Spatio-Temporal Surrogates -/

/-- Parameterized two-dimensional convolutional neural network surrogate
`CNN_θ : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ`
wrapping a multi-layer `NeuralNetwork.Conv2DNet` whose input and output channel-height products
match the stacked row dimension `n + l` and state row dimension `n`. -/
@[ext]
structure SpatiotemporalConvNet (n l m : ℕ) where
  /-- Number of input feature channels feeding the convolutional network. -/
  inCh : ℕ
  /-- Input spatial grid height per channel. -/
  inH : ℕ
  /-- Number of output feature channels emitted by the convolutional network. -/
  outCh : ℕ
  /-- Output spatial grid height per channel. -/
  outH : ℕ
  /-- Input channel-height product equals the stacked state-control row count `n + l`. -/
  in_dim_eq : inCh * inH = n + l
  /-- Output channel-height product equals the state row count `n`. -/
  out_dim_eq : outCh * outH = n
  /-- Underlying multi-layer two-dimensional convolutional neural network. -/
  net : Conv2DNet inCh inH m outCh outH m
  /-- Scalar activation function applied entrywise after every hidden convolutional layer. -/
  act : ℝ → ℝ

namespace SpatiotemporalConvNet

section Basic
variable {n l m : ℕ}

/-- Number of convolutional layers in `Θ`. -/
def length (Θ : SpatiotemporalConvNet n l m) : ℕ := Θ.net.length

lemma length_def (Θ : SpatiotemporalConvNet n l m) : Θ.length = Θ.net.length := by rfl

/-- Every `SpatiotemporalConvNet` has at least one convolutional layer. -/
theorem one_le_length (Θ : SpatiotemporalConvNet n l m) : 1 ≤ Θ.length :=
  Θ.net.one_le_length

/-- Total number of scalar convolutional filter and bias parameters in `Θ`. -/
def paramCount (Θ : SpatiotemporalConvNet n l m) : ℕ := Θ.net.paramCount

lemma paramCount_def (Θ : SpatiotemporalConvNet n l m) :
    Θ.paramCount = Θ.net.paramCount := by rfl

/-- Evaluate the spatio-temporal CNN surrogate `CNN_θ(X, U)` by stacking `X` and `U` along the row
axis via `Matrix.fromRows`, reindexing into `Fin (Θ.inCh * Θ.inH) × Fin m`, evaluating
`Θ.net.evalMatrix Θ.act`, and reindexing back into `Fin n × Fin m`. -/
def eval (Θ : SpatiotemporalConvNet n l m)
    (X : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin l) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  (Θ.net.evalMatrix Θ.act
    ((Matrix.fromRows X U).reindex
      (finSumFinEquiv.trans (finCongr Θ.in_dim_eq.symm)) (Equiv.refl (Fin m)))).reindex
    (finCongr Θ.out_dim_eq) (Equiv.refl (Fin m))

lemma eval_def (Θ : SpatiotemporalConvNet n l m)
    (X : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin l) (Fin m) ℝ) :
    Θ.eval X U =
      (Θ.net.evalMatrix Θ.act
        ((Matrix.fromRows X U).reindex
          (finSumFinEquiv.trans (finCongr Θ.in_dim_eq.symm)) (Equiv.refl (Fin m)))).reindex
        (finCongr Θ.out_dim_eq) (Equiv.refl (Fin m)) := by rfl

/-- Canonical multi-channel constructor building a `SpatiotemporalConvNet (C_x * H_g) (C_u * H_g) m`
from a `(C_x + C_u) → C_x` channel `Conv2DNet` on an `H_g × m` spatial grid. -/
def ofChannelNet {C_x C_u H_g m : ℕ}
    (Φ : Conv2DNet (C_x + C_u) H_g m C_x H_g m) (act : ℝ → ℝ) :
    SpatiotemporalConvNet (C_x * H_g) (C_u * H_g) m :=
  ⟨C_x + C_u, H_g, C_x, H_g, Nat.add_mul C_x C_u H_g, rfl, Φ, act⟩

lemma ofChannelNet_def {C_x C_u H_g m : ℕ}
    (Φ : Conv2DNet (C_x + C_u) H_g m C_x H_g m) (act : ℝ → ℝ) :
    ofChannelNet Φ act =
      ⟨C_x + C_u, H_g, C_x, H_g, Nat.add_mul C_x C_u H_g, rfl, Φ, act⟩ := by rfl

@[simp, grind =]
lemma length_ofChannelNet {C_x C_u H_g m : ℕ}
    (Φ : Conv2DNet (C_x + C_u) H_g m C_x H_g m) (act : ℝ → ℝ) :
    (ofChannelNet Φ act).length = Φ.length := by rfl

@[simp, grind =]
lemma paramCount_ofChannelNet {C_x C_u H_g m : ℕ}
    (Φ : Conv2DNet (C_x + C_u) H_g m C_x H_g m) (act : ℝ → ℝ) :
    (ofChannelNet Φ act).paramCount = Φ.paramCount := by rfl

@[simp, grind =]
lemma act_ofChannelNet {C_x C_u H_g m : ℕ}
    (Φ : Conv2DNet (C_x + C_u) H_g m C_x H_g m) (act : ℝ → ℝ) :
    (ofChannelNet Φ act).act = act := by rfl

/-- Evaluating `ofChannelNet Φ act` reproduces `Φ.evalMatrixPair act` identically. -/
@[simp, grind =]
theorem eval_ofChannelNet {C_x C_u H_g m : ℕ}
    (Φ : Conv2DNet (C_x + C_u) H_g m C_x H_g m) (act : ℝ → ℝ)
    (X : Matrix (Fin (C_x * H_g)) (Fin m) ℝ) (U : Matrix (Fin (C_u * H_g)) (Fin m) ℝ) :
    (ofChannelNet Φ act).eval X U = Φ.evalMatrixPair act X U := by
  rw [eval_def, Φ.evalMatrixPair_eq_fromRows act X U, ofChannelNet_def]
  dsimp only
  rw [← rowStackFinEquiv_def, finCongr_refl]
  ext i j
  rfl

/-- Canonical single-channel constructor building a `SpatiotemporalConvNet n l m` for arbitrary
dimensions `n, l, m : ℕ` without channel-divisibility constraints. -/
def ofSingleChannel {n l m : ℕ}
    (Φ : Conv2DNet 1 (n + l) m 1 n m) (act : ℝ → ℝ) :
    SpatiotemporalConvNet n l m :=
  ⟨1, n + l, 1, n, Nat.one_mul (n + l), Nat.one_mul n, Φ, act⟩

lemma ofSingleChannel_def {n l m : ℕ}
    (Φ : Conv2DNet 1 (n + l) m 1 n m) (act : ℝ → ℝ) :
    ofSingleChannel Φ act =
      ⟨1, n + l, 1, n, Nat.one_mul (n + l), Nat.one_mul n, Φ, act⟩ := by rfl

@[simp, grind =]
lemma length_ofSingleChannel {n l m : ℕ}
    (Φ : Conv2DNet 1 (n + l) m 1 n m) (act : ℝ → ℝ) :
    (ofSingleChannel Φ act).length = Φ.length := by rfl

@[simp, grind =]
lemma paramCount_ofSingleChannel {n l m : ℕ}
    (Φ : Conv2DNet 1 (n + l) m 1 n m) (act : ℝ → ℝ) :
    (ofSingleChannel Φ act).paramCount = Φ.paramCount := by rfl

@[simp, grind =]
lemma act_ofSingleChannel {n l m : ℕ}
    (Φ : Conv2DNet 1 (n + l) m 1 n m) (act : ℝ → ℝ) :
    (ofSingleChannel Φ act).act = act := by rfl

@[simp, grind =]
theorem eval_ofSingleChannel {n l m : ℕ}
    (Φ : Conv2DNet 1 (n + l) m 1 n m) (act : ℝ → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin l) (Fin m) ℝ) :
    (ofSingleChannel Φ act).eval X U =
      (Φ.evalMatrix act
        ((Matrix.fromRows X U).reindex
          (finSumFinEquiv.trans (finCongr (Nat.one_mul (n + l)).symm))
          (Equiv.refl (Fin m)))).reindex
        (finCongr (Nat.one_mul n)) (Equiv.refl (Fin m)) := by rfl

/-- Composition continuity for `Θ.eval` on an arbitrary topological space without passing through
product-matrix uniformities. -/
theorem continuous_eval_comp {α : Type*} [TopologicalSpace α]
    (Θ : SpatiotemporalConvNet n l m) (hact : Continuous Θ.act)
    {f : α → Matrix (Fin n) (Fin m) ℝ} {g : α → Matrix (Fin l) (Fin m) ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ Θ.eval (f a) (g a) := by
  have hfromRows : Continuous fun a : α ↦ Matrix.fromRows (f a) (g a) :=
    continuous_matrix fun r j ↦ r.casesOn (fun i ↦ hf.matrix_elem i j)
      (fun i ↦ hg.matrix_elem i j)
  have hreIn : Continuous fun M : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ ↦
      M.reindex (finSumFinEquiv.trans (finCongr Θ.in_dim_eq.symm)) (Equiv.refl (Fin m)) :=
    continuous_matrix fun _ _ ↦ continuous_id.matrix_elem _ _
  have hreOut : Continuous fun M : Matrix (Fin (Θ.outCh * Θ.outH)) (Fin m) ℝ ↦
      M.reindex (finCongr Θ.out_dim_eq) (Equiv.refl (Fin m)) :=
    continuous_matrix fun _ _ ↦ continuous_id.matrix_elem _ _
  have hfn : (fun a : α ↦ Θ.eval (f a) (g a)) = fun a ↦
      (Θ.net.evalMatrix Θ.act
        ((Matrix.fromRows (f a) (g a)).reindex
          (finSumFinEquiv.trans (finCongr Θ.in_dim_eq.symm)) (Equiv.refl (Fin m)))).reindex
        (finCongr Θ.out_dim_eq) (Equiv.refl (Fin m)) :=
    funext fun a ↦ Θ.eval_def (f a) (g a)
  rw [hfn]
  exact hreOut.comp ((Θ.net.continuous_evalMatrix hact).comp (hreIn.comp hfromRows))

/-- Whenever the scalar activation `Θ.act` is continuous, `(X, U) ↦ Θ.eval X U` is jointly
continuous. -/
theorem continuous_eval (Θ : SpatiotemporalConvNet n l m) (hact : Continuous Θ.act) :
    Continuous fun p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ ↦ Θ.eval p.1 p.2 :=
  Θ.continuous_eval_comp hact continuous_fst continuous_snd

/-- Steady-state equilibrium predicate `Xref = Θ.eval Xref Uref` for a reference pair
`(Xref, Uref)`. -/
def IsSteadyState (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ) : Prop :=
  Xref = Θ.eval Xref Uref

lemma isSteadyState_def (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ) :
    Θ.IsSteadyState Xref Uref = (Xref = Θ.eval Xref Uref) := by rfl

@[simp, grind =]
theorem isSteadyState_iff (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ) :
    Θ.IsSteadyState Xref Uref ↔ Xref = Θ.eval Xref Uref := by exact Iff.rfl

/-- At a steady-state reference `(Xref, Uref)`, `Θ.eval Xref Uref` simplifies to `Xref`. -/
theorem IsSteadyState.eval_eq {Θ : SpatiotemporalConvNet n l m}
    {Xref : Matrix (Fin n) (Fin m) ℝ} {Uref : Matrix (Fin l) (Fin m) ℝ}
    (h : Θ.IsSteadyState Xref Uref) : Θ.eval Xref Uref = Xref :=
  ((isSteadyState_iff Θ Xref Uref).mp h).symm

end Basic

end SpatiotemporalConvNet

/-! ### Incremental Control Dynamics and Horizon Trajectory Rollout -/

section Rollout

/-- Horizon control-increment trajectory `(dU₀, dU_0, …, dU_{H-1})` indexed by `Fin (H + 1)`,
placing the known initial increment `dU₀` at `0` and `dU s` at `s.succ`. -/
def rolloutIncrement {l m H : ℕ} (dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) : Matrix (Fin l) (Fin m) ℝ :=
  Fin.cases dU₀ dU t

lemma rolloutIncrement_def {l m H : ℕ} (dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) :
    rolloutIncrement dU₀ dU t = Fin.cases dU₀ dU t := by rfl

@[simp, grind =]
theorem rolloutIncrement_zero {l m H : ℕ} (dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) : rolloutIncrement dU₀ dU 0 = dU₀ := by rfl

@[simp, grind =]
theorem rolloutIncrement_succ {l m H : ℕ} (dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) (s : Fin H) :
    rolloutIncrement dU₀ dU s.succ = dU s := by rfl

@[simp, grind =]
theorem rolloutIncrement_zero_zero {l m H : ℕ} (t : Fin (H + 1)) :
    rolloutIncrement (0 : Matrix (Fin l) (Fin m) ℝ)
      (0 : Fin H → Matrix (Fin l) (Fin m) ℝ) t = 0 := by
  exact Fin.cases rfl (fun _ ↦ rfl) t

/-- At every horizon step `t : Fin (H + 1)`, `dU ↦ rolloutIncrement dU₀ dU t` is continuous. -/
theorem continuous_rolloutIncrement {l m H : ℕ} (dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (t : Fin (H + 1)) :
    Continuous fun dU : Fin H → Matrix (Fin l) (Fin m) ℝ ↦ rolloutIncrement dU₀ dU t := by
  exact Fin.cases continuous_const (fun s ↦ continuous_apply s) t

/-- Horizon control trajectory `U_t` generated from initial input `U₀` and increments `dU` via the
recursion `U_0 = U₀` and `U_{s+1} = U_s + dU_s`. -/
def rolloutControl {l m : ℕ} : {H : ℕ} → Matrix (Fin l) (Fin m) ℝ →
    (Fin H → Matrix (Fin l) (Fin m) ℝ) → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ
  | 0, U₀, _, _ => U₀
  | _ + 1, U₀, dU, t =>
    Fin.cases U₀ (fun s ↦ rolloutControl (U₀ + dU 0) (fun r ↦ dU r.succ) s) t

@[simp, grind =]
theorem rolloutControl_zero {l m H : ℕ} (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) : rolloutControl U₀ dU 0 = U₀ := by
  cases H <;> rfl

@[simp, grind =]
theorem rolloutControl_succ {l m H : ℕ} (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) (s : Fin H) :
    rolloutControl U₀ dU s.succ = rolloutControl U₀ dU s.castSucc + dU s := by
  induction H generalizing U₀ with
  | zero => exact Fin.elim0 s
  | succ H ih =>
    refine Fin.cases ?_ (fun q ↦ ?_) s
    · change rolloutControl (U₀ + dU 0) (fun r ↦ dU r.succ) 0 =
        rolloutControl U₀ dU 0 + dU 0
      rw [rolloutControl_zero, rolloutControl_zero]
    · change rolloutControl (U₀ + dU 0) (fun r ↦ dU r.succ) q.succ =
        rolloutControl U₀ dU q.succ.castSucc + dU q.succ
      rw [ih, Fin.castSucc_succ]
      rfl

/-- Closed-form partial-sum representation of `rolloutControl`: at horizon index `t`, `U_t` equals
`U₀` plus the sum of all increments `dU s` with `s < t`. -/
theorem rolloutControl_eq_add_sum {l m H : ℕ} (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) :
    rolloutControl U₀ dU t = U₀ + ∑ s : Fin H, if s.1 < t.1 then dU s else 0 := by
  refine Fin.induction ?_ (fun r ih ↦ ?_) t
  · simp
  · rw [rolloutControl_succ, ih, add_assoc]
    congr 1
    have hsplit : ∀ s : Fin H,
        (if s.1 < r.succ.1 then dU s else 0) =
          (if s.1 < r.castSucc.1 then dU s else 0) + (if s = r then dU s else 0) := by
      intro s
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases hlt : s.1 < r.1
      · have hne : s ≠ r := fun heq ↦ by subst heq; omega
        have hlt1 : s.1 < r.1 + 1 := by omega
        simp [hlt, hlt1, hne]
      · by_cases heq : s = r
        · subst heq; simp
        · have hne_val : s.1 ≠ r.1 := fun hv ↦ heq (Fin.ext hv)
          have hnot : ¬ s.1 < r.1 + 1 := by omega
          simp [hlt, hnot, heq]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

lemma rolloutControl_def {l m H : ℕ} (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) :
    rolloutControl U₀ dU t = U₀ + ∑ s : Fin H, if s.1 < t.1 then dU s else 0 :=
  rolloutControl_eq_add_sum U₀ dU t

/-- Terminal control at `Fin.last H` equals `U₀ + ∑ s : Fin H, dU s`. -/
theorem rolloutControl_last {l m H : ℕ} (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    rolloutControl U₀ dU (Fin.last H) = U₀ + ∑ s : Fin H, dU s := by
  rw [rolloutControl_eq_add_sum]
  exact congrArg (U₀ + ·) (Finset.sum_congr rfl fun s _ ↦ ite_eq_left s.2)

/-- Under zero control increments `dU = 0`, `rolloutControl` remains constant at `U₀`. -/
@[simp, grind =]
theorem rolloutControl_zero_seq {l m H : ℕ} (U₀ : Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) :
    rolloutControl U₀ (0 : Fin H → Matrix (Fin l) (Fin m) ℝ) t = U₀ := by
  rw [rolloutControl_eq_add_sum]; simp

/-- At every horizon step `t : Fin (H + 1)`, `dU ↦ rolloutControl U₀ dU t` is continuous. -/
theorem continuous_rolloutControl {l m H : ℕ} (U₀ : Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) :
    Continuous fun dU : Fin H → Matrix (Fin l) (Fin m) ℝ ↦ rolloutControl U₀ dU t := by
  refine Fin.induction
    (by simpa only [rolloutControl_zero] using continuous_const) (fun s ih ↦ ?_) t
  have hstep : (fun dU : Fin H → Matrix (Fin l) (Fin m) ℝ ↦ rolloutControl U₀ dU s.succ) =
      fun dU ↦ rolloutControl U₀ dU s.castSucc + dU s :=
    funext fun dU ↦ rolloutControl_succ U₀ dU s
  rw [hstep]
  exact ih.add (continuous_apply s)

/-- Horizon state trajectory `X_t` generated from initial state `X₀`, initial input `U₀`, and
control increments `dU` via `X_0 = X₀` and `X_{s+1} = Θ.eval X_s U_s`. -/
def rolloutState {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m) : {H : ℕ} →
    Matrix (Fin n) (Fin m) ℝ → Matrix (Fin l) (Fin m) ℝ →
    (Fin H → Matrix (Fin l) (Fin m) ℝ) → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ
  | 0, X₀, _, _, _ => X₀
  | _ + 1, X₀, U₀, dU, t =>
    Fin.cases X₀ (fun s ↦ rolloutState Θ (Θ.eval X₀ U₀) (U₀ + dU 0) (fun r ↦ dU r.succ) s) t

@[simp, grind =]
theorem rolloutState_zero {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    rolloutState Θ X₀ U₀ dU 0 = X₀ := by
  cases H <;> rfl

@[simp, grind =]
theorem rolloutState_succ {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (dU : Fin H → Matrix (Fin l) (Fin m) ℝ) (s : Fin H) :
    rolloutState Θ X₀ U₀ dU s.succ =
      Θ.eval (rolloutState Θ X₀ U₀ dU s.castSucc) (rolloutControl U₀ dU s.castSucc) := by
  induction H generalizing X₀ U₀ with
  | zero => exact Fin.elim0 s
  | succ H ih =>
    refine Fin.cases ?_ (fun q ↦ ?_) s
    · change rolloutState Θ (Θ.eval X₀ U₀) (U₀ + dU 0) (fun r ↦ dU r.succ) 0 =
        Θ.eval (rolloutState Θ X₀ U₀ dU 0) (rolloutControl U₀ dU 0)
      rw [rolloutState_zero, rolloutState_zero, rolloutControl_zero]
    · change rolloutState Θ (Θ.eval X₀ U₀) (U₀ + dU 0) (fun r ↦ dU r.succ) q.succ =
        Θ.eval (rolloutState Θ X₀ U₀ dU q.succ.castSucc) (rolloutControl U₀ dU q.succ.castSucc)
      rw [ih, Fin.castSucc_succ]
      rfl

/-- Whenever `Θ.act` is continuous, the state rollout map `dU ↦ rolloutState Θ X₀ U₀ dU t` is
continuous at every horizon step `t : Fin (H + 1)`. -/
theorem continuous_rolloutState {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (hact : Continuous Θ.act) (X₀ : Matrix (Fin n) (Fin m) ℝ)
    (U₀ : Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) :
    Continuous fun dU : Fin H → Matrix (Fin l) (Fin m) ℝ ↦ rolloutState Θ X₀ U₀ dU t := by
  refine Fin.induction
    (by simpa only [rolloutState_zero] using continuous_const) (fun s ih ↦ ?_) t
  have hstep : (fun dU : Fin H → Matrix (Fin l) (Fin m) ℝ ↦ rolloutState Θ X₀ U₀ dU s.succ) =
      fun dU ↦ Θ.eval (rolloutState Θ X₀ U₀ dU s.castSucc) (rolloutControl U₀ dU s.castSucc) :=
    funext fun dU ↦ rolloutState_succ Θ X₀ U₀ dU s
  rw [hstep]
  exact Θ.continuous_eval_comp hact ih (continuous_rolloutControl U₀ s.castSucc)

/-- Starting from a steady-state reference `(Xref, Uref)` with zero control increments `dU = 0`,
`rolloutState` remains constant at `Xref` across the entire horizon. -/
theorem rolloutState_eq_of_isSteadyState {n l m H : ℕ} {Θ : SpatiotemporalConvNet n l m}
    {Xref : Matrix (Fin n) (Fin m) ℝ} {Uref : Matrix (Fin l) (Fin m) ℝ}
    (hss : Θ.IsSteadyState Xref Uref) (t : Fin (H + 1)) :
    rolloutState Θ Xref Uref (0 : Fin H → Matrix (Fin l) (Fin m) ℝ) t = Xref := by
  refine Fin.induction (rolloutState_zero Θ Xref Uref 0) (fun s ih ↦ ?_) t
  rw [rolloutState_succ, ih, rolloutControl_zero_seq, hss.eval_eq]

/-- Combined steady-state rollout invariance: if `Θ.IsSteadyState Xref Uref`, then under zero
increments both state and control rollouts remain at `(Xref, Uref)` for all `t : Fin (H + 1)`. -/
theorem rollout_eq_of_isSteadyState {n l m H : ℕ} {Θ : SpatiotemporalConvNet n l m}
    {Xref : Matrix (Fin n) (Fin m) ℝ} {Uref : Matrix (Fin l) (Fin m) ℝ}
    (hss : Θ.IsSteadyState Xref Uref) (t : Fin (H + 1)) :
    rolloutState Θ Xref Uref (0 : Fin H → Matrix (Fin l) (Fin m) ℝ) t = Xref ∧
      rolloutControl Uref (0 : Fin H → Matrix (Fin l) (Fin m) ℝ) t = Uref :=
  ⟨rolloutState_eq_of_isSteadyState hss t, rolloutControl_zero_seq Uref t⟩

/-- Feasibility predicate for an `(H + 1)`-step MPC horizon trajectory `(X, U, dU)` starting from
initial condition `(X₀, U₀, dU₀)` under CNN surrogate dynamics `Θ` and incremental input updates. -/
def IsFeasibleMPCTrajectory {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) : Prop :=
  X 0 = X₀ ∧ U 0 = U₀ ∧ dU 0 = dU₀ ∧
    (∀ s : Fin H, X s.succ = Θ.eval (X s.castSucc) (U s.castSucc)) ∧
    (∀ s : Fin H, U s.succ = U s.castSucc + dU s.succ)

lemma isFeasibleMPCTrajectory_def {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ X U dU =
      (X 0 = X₀ ∧ U 0 = U₀ ∧ dU 0 = dU₀ ∧
        (∀ s : Fin H, X s.succ = Θ.eval (X s.castSucc) (U s.castSucc)) ∧
        (∀ s : Fin H, U s.succ = U s.castSucc + dU s.succ)) := by rfl

@[grind =]
theorem isFeasibleMPCTrajectory_iff {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ X U dU ↔
      X 0 = X₀ ∧ U 0 = U₀ ∧ dU 0 = dU₀ ∧
        (∀ s : Fin H, X s.succ = Θ.eval (X s.castSucc) (U s.castSucc)) ∧
        (∀ s : Fin H, U s.succ = U s.castSucc + dU s.succ) := by exact Iff.rfl

/-- For every increment sequence `w : Fin H → Matrix (Fin l) (Fin m) ℝ`, the rollout triple
`(rolloutState Θ X₀ U₀ w, rolloutControl U₀ w, rolloutIncrement dU₀ w)` satisfies
`IsFeasibleMPCTrajectory`. -/
theorem isFeasibleMPCTrajectory_rollout {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀
      (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w) :=
  ⟨rolloutState_zero Θ X₀ U₀ w, rolloutControl_zero U₀ w, rfl,
    rolloutState_succ Θ X₀ U₀ w, fun s ↦ rolloutControl_succ U₀ w s⟩

/-- Every feasible horizon trajectory `(X, U, dU)` is uniquely determined as the rollout of its
active increments `fun s ↦ dU s.succ`. -/
theorem IsFeasibleMPCTrajectory.eq_rollout {n l m H : ℕ} {Θ : SpatiotemporalConvNet n l m}
    {X₀ : Matrix (Fin n) (Fin m) ℝ} {U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ}
    {X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    (h : IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ X U dU) :
    X = rolloutState Θ X₀ U₀ (fun s ↦ dU s.succ) ∧
      U = rolloutControl U₀ (fun s ↦ dU s.succ) ∧
      dU = rolloutIncrement dU₀ (fun s ↦ dU s.succ) := by
  rw [isFeasibleMPCTrajectory_iff] at h
  rcases h with ⟨hX0, hU0, hdU0, hXstep, hUstep⟩
  have hU_eq : ∀ t : Fin (H + 1), U t = rolloutControl U₀ (fun s ↦ dU s.succ) t :=
    Fin.induction (by rw [hU0, rolloutControl_zero]) fun s ih ↦ by
      rw [hUstep s, ih, rolloutControl_succ]
  have hX_eq : ∀ t : Fin (H + 1), X t = rolloutState Θ X₀ U₀ (fun s ↦ dU s.succ) t :=
    Fin.induction (by rw [hX0, rolloutState_zero]) fun s ih ↦ by
      rw [hXstep s, ih, hU_eq s.castSucc, rolloutState_succ]
  have hdU_eq : ∀ t : Fin (H + 1), dU t = rolloutIncrement dU₀ (fun s ↦ dU s.succ) t :=
    Fin.cases hdU0 fun _ ↦ rfl
  exact ⟨funext hX_eq, funext hU_eq, funext hdU_eq⟩

/-- Exact characterization of feasible horizon trajectories in terms of `rolloutState`,
`rolloutControl`, and `rolloutIncrement`. -/
theorem isFeasibleMPCTrajectory_iff_eq_rollout {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ X U dU ↔
      X = rolloutState Θ X₀ U₀ (fun s ↦ dU s.succ) ∧
        U = rolloutControl U₀ (fun s ↦ dU s.succ) ∧
        dU = rolloutIncrement dU₀ (fun s ↦ dU s.succ) :=
  ⟨IsFeasibleMPCTrajectory.eq_rollout, fun ⟨hX, hU, hdU⟩ ↦ by
    rw [hX, hU, hdU]; exact isFeasibleMPCTrajectory_rollout Θ X₀ U₀ dU₀ _⟩

/-- A trajectory `(X, U, dU)` is feasible if and only if it arises from rolling out some increment
sequence `w : Fin H → Matrix (Fin l) (Fin m) ℝ`. -/
theorem isFeasibleMPCTrajectory_iff_exists_rollout {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ X U dU ↔
      ∃ w : Fin H → Matrix (Fin l) (Fin m) ℝ,
        X = rolloutState Θ X₀ U₀ w ∧ U = rolloutControl U₀ w ∧ dU = rolloutIncrement dU₀ w :=
  ⟨fun h ↦ ⟨fun s ↦ dU s.succ, h.eq_rollout⟩,
    fun ⟨w, hX, hU, hdU⟩ ↦ by rw [hX, hU, hdU]; exact isFeasibleMPCTrajectory_rollout Θ X₀ U₀ dU₀ w⟩

/-- Canonical bijection between increment decision sequences `Fin H → Matrix (Fin l) (Fin m) ℝ`
and feasible `(H + 1)`-step MPC horizon trajectories starting at `(X₀, U₀, dU₀)`. -/
def feasibleMPCTrajectoryEquiv {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ) :
    (Fin H → Matrix (Fin l) (Fin m) ℝ) ≃
      { traj : (Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) ×
          (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) ×
          (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) //
        IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ traj.1 traj.2.1 traj.2.2 } where
  toFun w := ⟨(rolloutState Θ X₀ U₀ w, rolloutControl U₀ w, rolloutIncrement dU₀ w),
    isFeasibleMPCTrajectory_rollout Θ X₀ U₀ dU₀ w⟩
  invFun traj s := traj.1.2.2 s.succ
  left_inv w := by ext s i j; rfl
  right_inv traj := by
    rcases traj with ⟨⟨X, U, dU⟩, hfeas⟩
    rcases hfeas.eq_rollout with ⟨hX, hU, hdU⟩
    ext <;> simp [← hX, ← hU, ← hdU]

@[simp, grind =]
lemma feasibleMPCTrajectoryEquiv_apply_val {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    (feasibleMPCTrajectoryEquiv Θ X₀ U₀ dU₀ w).1 =
      (rolloutState Θ X₀ U₀ w, rolloutControl U₀ w, rolloutIncrement dU₀ w) := by rfl

@[simp, grind =]
lemma feasibleMPCTrajectoryEquiv_symm_apply {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (traj : { traj : (Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) ×
        (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) ×
        (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) //
      IsFeasibleMPCTrajectory Θ X₀ U₀ dU₀ traj.1 traj.2.1 traj.2.2 })
    (s : Fin H) :
    (feasibleMPCTrajectoryEquiv Θ X₀ U₀ dU₀).symm traj s = traj.1.2.2 s.succ := by rfl

end Rollout

/-! ### Matrix-Based MPC Objective and Active-Increment Equivalence -/

section MPCCost

/-- Matrix-valued quadratic tracking and control-increment stage cost
`(Xt - Xref)ᵀ R⁻¹ (Xt - Xref) + (Ut - Uref)ᵀ QU⁻¹ (Ut - Uref) + dUtᵀ QdU⁻¹ dUt`
in `Matrix (Fin m) (Fin m) ℝ`. -/
noncomputable def mpcStageMatrix {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (Xt - Xref)ᵀ * R⁻¹ * (Xt - Xref) + (Ut - Uref)ᵀ * QU⁻¹ * (Ut - Uref) + dUtᵀ * QdU⁻¹ * dUt

lemma mpcStageMatrix_def {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    mpcStageMatrix Xref Uref R QU QdU Xt Ut dUt =
      (Xt - Xref)ᵀ * R⁻¹ * (Xt - Xref) + (Ut - Uref)ᵀ * QU⁻¹ * (Ut - Uref) +
        dUtᵀ * QdU⁻¹ * dUt := by rfl

/-- Scalar MPC stage cost `tr[J(Xt, Ut, dUt)]`. -/
noncomputable def mpcStageCost {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  (mpcStageMatrix Xref Uref R QU QdU Xt Ut dUt).trace

lemma mpcStageCost_def {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    mpcStageCost Xref Uref R QU QdU Xt Ut dUt =
      (mpcStageMatrix Xref Uref R QU QdU Xt Ut dUt).trace := by rfl

/-- Additivity decomposition of `mpcStageCost` into state, control, and increment traces. -/
theorem mpcStageCost_eq_add_trace {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    mpcStageCost Xref Uref R QU QdU Xt Ut dUt =
      ((Xt - Xref)ᵀ * R⁻¹ * (Xt - Xref)).trace +
        ((Ut - Uref)ᵀ * QU⁻¹ * (Ut - Uref)).trace +
        (dUtᵀ * QdU⁻¹ * dUt).trace := by
  simp only [mpcStageCost_def, mpcStageMatrix_def, Matrix.trace_add]

/-- Cyclic-trace rewrite expressing `mpcStageCost` in row-first Mahalanobis form
`tr(R⁻¹ (Xt - Xref) (Xt - Xref)ᵀ) + tr(QU⁻¹ (Ut - Uref) (Ut - Uref)ᵀ) + tr(QdU⁻¹ dUt dUtᵀ)`. -/
theorem mpcStageCost_eq_row_trace {n l m : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (Xt : Matrix (Fin n) (Fin m) ℝ) (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    mpcStageCost Xref Uref R QU QdU Xt Ut dUt =
      (R⁻¹ * (Xt - Xref) * (Xt - Xref)ᵀ).trace +
        (QU⁻¹ * (Ut - Uref) * (Ut - Uref)ᵀ).trace +
        (QdU⁻¹ * dUt * dUtᵀ).trace := by
  rw [mpcStageCost_eq_add_trace]
  have htr {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin m) ℝ) :
      (Zᵀ * W * Z).trace = (W * Z * Zᵀ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Zᵀ (W * Z), Matrix.mul_assoc]
  rw [htr, htr, htr]

/-- Full `(H + 1)`-step horizon MPC cost summing `mpcStageCost` over `t : Fin (H + 1)`. -/
noncomputable def mpcHorizonCost {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  ∑ t : Fin (H + 1), mpcStageCost Xref Uref R QU QdU (X t) (U t) (dU t)

lemma mpcHorizonCost_def {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    mpcHorizonCost Xref Uref R QU QdU X U dU =
      ∑ t : Fin (H + 1), mpcStageCost Xref Uref R QU QdU (X t) (U t) (dU t) := by rfl

/-- Reduced rollout MPC objective mapping an increment decision sequence
`w : Fin H → Matrix (Fin l) (Fin m) ℝ` to the horizon cost of its CNN rollout from
`(X₀, U₀, dU₀)`. -/
noncomputable def mpcRolloutCost {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  mpcHorizonCost Xref Uref R QU QdU
    (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w)

lemma mpcRolloutCost_def {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w =
      mpcHorizonCost Xref Uref R QU QdU
        (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w) := by rfl

/-- Trajectory-level active-increment MPC cost summing state and control tracking penalties over all
`t : Fin (H + 1)` and control-increment penalties over active horizon steps `s.succ` (`s : Fin H`).
-/
noncomputable def mpcActiveIncrementCost {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  (∑ t : Fin (H + 1),
    (((X t - Xref)ᵀ * R⁻¹ * (X t - Xref)).trace +
      ((U t - Uref)ᵀ * QU⁻¹ * (U t - Uref)).trace)) +
    ∑ s : Fin H, ((dU s.succ)ᵀ * QdU⁻¹ * dU s.succ).trace

lemma mpcActiveIncrementCost_def {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    mpcActiveIncrementCost Xref Uref R QU QdU X U dU =
      (∑ t : Fin (H + 1),
        (((X t - Xref)ᵀ * R⁻¹ * (X t - Xref)).trace +
          ((U t - Uref)ᵀ * QU⁻¹ * (U t - Uref)).trace)) +
        ∑ s : Fin H, ((dU s.succ)ᵀ * QdU⁻¹ * dU s.succ).trace := by rfl

/-- The full horizon cost `mpcHorizonCost` equals `mpcActiveIncrementCost` plus the initial
increment penalty `tr((dU 0)ᵀ QdU⁻¹ (dU 0))`. -/
theorem mpcHorizonCost_eq_active_add_init {n l m H : ℕ}
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    mpcHorizonCost Xref Uref R QU QdU X U dU =
      mpcActiveIncrementCost Xref Uref R QU QdU X U dU + ((dU 0)ᵀ * QdU⁻¹ * dU 0).trace := by
  simp only [mpcHorizonCost_def, mpcActiveIncrementCost_def, mpcStageCost_eq_add_trace,
    Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ (fun t : Fin (H + 1) ↦ ((dU t)ᵀ * QdU⁻¹ * dU t).trace)]
  ring

/-- Reduced active-increment rollout objective independent of the known initial increment `dU₀`. -/
noncomputable def mpcActiveRolloutCost {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  (∑ t : Fin (H + 1),
    (((rolloutState Θ X₀ U₀ w t - Xref)ᵀ * R⁻¹ * (rolloutState Θ X₀ U₀ w t - Xref)).trace +
      ((rolloutControl U₀ w t - Uref)ᵀ * QU⁻¹ * (rolloutControl U₀ w t - Uref)).trace)) +
    ∑ s : Fin H, ((w s)ᵀ * QdU⁻¹ * w s).trace

lemma mpcActiveRolloutCost_def {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    mpcActiveRolloutCost Θ Xref Uref R QU QdU X₀ U₀ w =
      (∑ t : Fin (H + 1),
        (((rolloutState Θ X₀ U₀ w t - Xref)ᵀ * R⁻¹ * (rolloutState Θ X₀ U₀ w t - Xref)).trace +
          ((rolloutControl U₀ w t - Uref)ᵀ * QU⁻¹ * (rolloutControl U₀ w t - Uref)).trace)) +
        ∑ s : Fin H, ((w s)ᵀ * QdU⁻¹ * w s).trace := by rfl

@[simp, grind =]
theorem mpcActiveIncrementCost_rollout {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    mpcActiveIncrementCost Xref Uref R QU QdU
      (rolloutState Θ X₀ U₀ w) (rolloutControl U₀ w) (rolloutIncrement dU₀ w) =
      mpcActiveRolloutCost Θ Xref Uref R QU QdU X₀ U₀ w := by rfl

/-- Decomposition of `mpcRolloutCost` into `mpcActiveRolloutCost` plus the constant initial penalty
`tr(dU₀ᵀ QdU⁻¹ dU₀)`. -/
theorem mpcRolloutCost_eq_active_add_const {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w =
      mpcActiveRolloutCost Θ Xref Uref R QU QdU X₀ U₀ w + (dU₀ᵀ * QdU⁻¹ * dU₀).trace := by
  rw [mpcRolloutCost_def, mpcHorizonCost_eq_active_add_init, mpcActiveIncrementCost_rollout,
    rolloutIncrement_zero]

/-- Because `mpcRolloutCost` and `mpcActiveRolloutCost` differ by a `w`-independent constant, they
have identical minimizers over every constraint set `S`. -/
theorem isMinOn_mpcRolloutCost_iff {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)} {wStar : Fin H → Matrix (Fin l) (Fin m) ℝ} :
    IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀) S wStar ↔
      IsMinOn (mpcActiveRolloutCost Θ Xref Uref R QU QdU X₀ U₀) S wStar := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    mpcRolloutCost_eq_active_add_const, add_le_add_iff_right]

end MPCCost

end Papers.arxiv_2410_09663
