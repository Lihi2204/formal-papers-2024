module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roussel Desmond Nzoyem, David A. W. Barton,
   Tom Deakin, "Neural Context Flows for Meta-Learning of Dynamical Systems", arXiv:2405.02154
   (v1), https://arxiv.org/abs/2405.02154v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Core Definitions for Neural Context Flows (`arXiv:2405.02154v1`)

This module defines the multi-environment trajectory datasets, 3-networks vector fields, Taylor
surrogate operators, Neural ODE candidate trajectories, regularized inner and meta-learning losses,
context-pool strategies, alternating-minimization/adaptation sequences, and trajectory/uncertainty
metrics introduced in Roussel Desmond Nzoyem, David A. W. Barton, and Tom Deakin, *"Neural Context
Flows for Meta-Learning of Dynamical Systems"* (`arXiv:2405.02154v1`), under standard Lean axioms.

## Main declarations

- `TrajectoryDataset`, `TrajectoryDataset.pos_steps`, `ThreeNetworksField`,
  `ThreeNetworksField.eval`, `ThreeNetworksField.ofSingleNet`,
  `ThreeNetworksField.contDiff_eval_snd`.
- `taylor1Field`, `jvpCtx`, `taylor2Field`, `TaylorOrder`, `taylorSurrogate`.
- `IsCandidateTrajectory`, `IsTrueTrajectory`, `isCandidateTrajectory_self_iff`.
- `innerLoss`, `metaLoss`, `metaLossOnDataset`, `innerLoss_nonneg`, `metaLoss_nonneg`,
  `metaLoss_eq_zero_iff`, `metaLossOnDataset_eq_metaLoss`, `metaLossOnDataset_nonneg`,
  `metaLossOnDataset_eq_zero_iff`.
- `ContextPool`, `PoolStrategy`, `IsNearestFirstPool`, `IsSmallestFirstPool`.
- `IsProxStep`, `IsExactPamSeq`, `IsInnerGdPamSeq`, `IsSeqAdaptSeq`, `IsOrdinaryAltMinSeq`,
  `IsBulkAdaptSeq`.
- `trajMSE`, `trajMAPE`, `ensembleMean`, `ensembleStdPaper`, `ensembleStdPop`,
  `confidenceInterval`, `relMSE`, `uqMAPE`, `coverageLevel`.

## Source correspondence

- `eq:ode`, `eq:neuralode`, `eq:method`, `eq:talor_1`, `prop:t2`, `fig:method`, `app:3networks`,
  `app:code` (`main.tex`): `TrajectoryDataset`,
  `ThreeNetworksField`, `taylor1Field`, `jvpCtx`, `taylor2Field`, `TaylorOrder`, `taylorSurrogate`,
  `IsCandidateTrajectory`, `IsTrueTrajectory`.
- `eq:candidates`, `eq:loss`, `eq:bigloss`: `EuclideanSpace.l1Norm`, `innerLoss`, `metaLoss`,
  `metaLossOnDataset`.
- `subsec:whatsinapool`, `app:pooling`: `ContextPool`, `PoolStrategy`, `IsNearestFirstPool`,
  `IsSmallestFirstPool`.
- `alg:ncf_proximal`, `alg:ncf_adp_seq`, `alg:ncf`, `alg:ncf_adp_bulk`: `IsProxStep`,
  `IsExactPamSeq`, `IsInnerGdPamSeq`, `IsSeqAdaptSeq`, `IsOrdinaryAltMinSeq`, `IsBulkAdaptSeq`.
- `subsec:gen-dyn`, `subsec:uncertainty`, `eq:uqmse`, `eq:uqmape`, `eq:conflevel`, `eq:meanstd`:
  `trajMSE`, `trajMAPE`, `ensembleMean`, `ensembleStdPaper`, `ensembleStdPop`,
  `confidenceInterval`, `relMSE`, `uqMAPE`, `coverageLevel`.

## Formalization Notes

- In `eq:meanstd`, the printed standard deviation divides the sum over `p` candidate predictions
  by `N` (the number of time steps) rather than the ensemble size `p`; both `ensembleStdPaper`
  (`1 / N`) and `ensembleStdPop` (`1 / p`) are formalized explicitly.
- In `subsec:gen-dyn`, trajectory `MAPE` is printed with vector bars `|(x(t_n) - x̂(t_n)) / x(t_n)|`
  for `ℝ^d`-valued states; consistent with `eq:uqmape`, `trajMAPE` sums coordinatewise relative
  absolute errors over `Fin d`.
-/

public section
namespace Papers.arxiv_2405_02154
open scoped BigOperators Gradient Interval

/-! ### Multi-environment trajectory datasets and 3-networks vector fields -/

/-- A multi-environment dataset of `S` trajectories per environment across `m` environments,
sampled at `N ≥ 2` monotone time steps spanning `[0, horizon]` in state dimension `d`. -/
@[ext] structure TrajectoryDataset (m S N d : ℕ) where
  /-- Recorded states `x^e_i(t_n) ∈ ℝ^d` indexed by environment, trajectory, and time step. -/
  trajectories : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d)
  /-- Sampling time grid `t_n ∈ ℝ`. -/
  timeGrid : Fin N → ℝ
  /-- Time horizon `T > 0`. -/
  horizon : ℝ
  /-- At least two sampling times `N ≥ 2` so `t_1 = 0 < T = t_N` is satisfiable. -/
  two_le : 2 ≤ N
  /-- Positivity of the time horizon `T > 0`. -/
  horizon_pos : 0 < horizon
  /-- Initial grid point `t_1 = 0`. -/
  time_zero : timeGrid ⟨0, Nat.lt_of_lt_of_le (by decide) two_le⟩ = 0
  /-- Terminal grid point `t_N = T`. -/
  time_last :
    timeGrid ⟨N - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) two_le) Nat.one_pos⟩ = horizon
  /-- Monotonicity of the sampling time grid. -/
  time_mono : Monotone timeGrid

/-- Positivity of the time-step count `N` in any `TrajectoryDataset`. -/
theorem TrajectoryDataset.pos_steps {m S N d : ℕ} (D : TrajectoryDataset m S N d) : 0 < N :=
  Nat.lt_of_lt_of_le (by decide) D.two_le

/-- The 3-networks Neural Context Flow vector field architecture with an optional physics prior:
state and context vectors are embedded into `ℝ^{d_s}` and `ℝ^{d_c}`, paired, passed to `mainNet`,
and added to `physicsPrior`. -/
@[ext] structure ThreeNetworksField (d d_ξ d_s d_c : ℕ) where
  /-- State embedding network `ℝ^d → ℝ^{d_s}`. -/
  stateNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_s)
  /-- Context embedding network `ℝ^{d_ξ} → ℝ^{d_c}`. -/
  ctxNet : EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d_c)
  /-- Main interaction network `ℝ^{d_s} × ℝ^{d_c} → ℝ^d`. -/
  mainNet : EuclideanSpace ℝ (Fin d_s) × EuclideanSpace ℝ (Fin d_c) → EuclideanSpace ℝ (Fin d)
  /-- Known or physics-informed prior vector field `ℝ^d → ℝ^{d_ξ} → ℝ^d` (`0` when absent). -/
  physicsPrior : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)

section ThreeNetworksAPI
variable {d d_ξ d_s d_c : ℕ}

/-- Pointwise evaluation of a `ThreeNetworksField` at state `x` and context `ξ`. -/
def ThreeNetworksField.eval (net : ThreeNetworksField d d_ξ d_s d_c)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d_ξ)) : EuclideanSpace ℝ (Fin d) :=
  net.physicsPrior x ξ + net.mainNet (net.stateNet x, net.ctxNet ξ)
theorem ThreeNetworksField.eval_def (net : ThreeNetworksField d d_ξ d_s d_c) :
    net.eval = fun x ξ ↦ net.physicsPrior x ξ + net.mainNet (net.stateNet x, net.ctxNet ξ) := by rfl
@[simp, grind =] theorem ThreeNetworksField.eval_apply (net : ThreeNetworksField d d_ξ d_s d_c)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d_ξ)) :
    net.eval x ξ = net.physicsPrior x ξ + net.mainNet (net.stateNet x, net.ctxNet ξ) := by rfl

/-- Single-network specialization (NCF* / CAVIA ablation) with `stateNet = id`, `ctxNet = id`, and
`physicsPrior = 0`. -/
def ThreeNetworksField.ofSingleNet
    (mainNet : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)) :
    ThreeNetworksField d d_ξ d d_ξ :=
  { stateNet := id, ctxNet := id, mainNet := mainNet, physicsPrior := 0 }
theorem ThreeNetworksField.ofSingleNet_def
    (mainNet : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)) :
    ThreeNetworksField.ofSingleNet mainNet =
      { stateNet := id, ctxNet := id, mainNet := mainNet, physicsPrior := 0 } := by rfl
@[simp, grind =] theorem ThreeNetworksField.ofSingleNet_stateNet
    (mainNet : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)) :
    (ThreeNetworksField.ofSingleNet mainNet).stateNet = id := by rfl
@[simp, grind =] theorem ThreeNetworksField.ofSingleNet_ctxNet
    (mainNet : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)) :
    (ThreeNetworksField.ofSingleNet mainNet).ctxNet = id := by rfl
@[simp, grind =] theorem ThreeNetworksField.ofSingleNet_mainNet
    (mainNet : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)) :
    (ThreeNetworksField.ofSingleNet mainNet).mainNet = mainNet := by rfl
@[simp, grind =] theorem ThreeNetworksField.ofSingleNet_physicsPrior
    (mainNet : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d)) :
    (ThreeNetworksField.ofSingleNet mainNet).physicsPrior = 0 := by rfl
@[grind =] theorem ThreeNetworksField.eval_ofSingleNet
    (mainNet : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d_ξ)) :
    (ThreeNetworksField.ofSingleNet mainNet).eval x ξ = mainNet (x, ξ) := by simp

/-- Smoothness of `ThreeNetworksField.eval x` in `ξ` whenever `ctxNet`, `mainNet (stateNet x, ·)`,
and `physicsPrior x` are `C^n`. -/
theorem ThreeNetworksField.contDiff_eval_snd {n : WithTop ℕ∞}
    (net : ThreeNetworksField d d_ξ d_s d_c) (x : EuclideanSpace ℝ (Fin d))
    (hctx : ContDiff ℝ n net.ctxNet)
    (hmain : ContDiff ℝ n (fun z ↦ net.mainNet (net.stateNet x, z)))
    (hphys : ContDiff ℝ n (net.physicsPrior x)) : ContDiff ℝ n (net.eval x) := by
  change ContDiff ℝ n (fun ξ ↦ net.physicsPrior x ξ +
    (fun z ↦ net.mainNet (net.stateNet x, z)) (net.ctxNet ξ))
  exact hphys.add (hmain.comp hctx)
end ThreeNetworksAPI

/-! ### Context Taylor surrogate operators and ODE trajectories -/

/-- Order `k ∈ {1, 2}` of the context Taylor expansion (`NCF-t₁` and `NCF-t₂`). -/
inductive TaylorOrder : Type
  /-- First-order Taylor expansion (`NCF-t₁`). -/
  | first : TaylorOrder
  /-- Second-order JVP Taylor expansion (`NCF-t₂`). -/
  | second : TaylorOrder
  deriving DecidableEq, Repr

section TaylorAndTrajectories
variable {d d_ξ d_c : ℕ}
  (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))

/-- First-order Taylor surrogate `f(x, ξ_j) + D_ξ f(x, ξ_j)(ξ_e - ξ_j)` around `ξ_j`. -/
noncomputable def taylor1Field (x : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)) : EuclideanSpace ℝ (Fin d) :=
  f x ξ_j + fderiv ℝ (f x) ξ_j (ξ_e - ξ_j)
theorem taylor1Field_def :
    taylor1Field f = fun x ξ_e ξ_j ↦ f x ξ_j + fderiv ℝ (f x) ξ_j (ξ_e - ξ_j) := by rfl
@[grind =] theorem taylor1Field_apply (x : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)) :
    taylor1Field f x ξ_e ξ_j = f x ξ_j + fderiv ℝ (f x) ξ_j (ξ_e - ξ_j) := by rfl
@[simp, grind =] theorem taylor1Field_self (x : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d_ξ)) : taylor1Field f x ξ ξ = f x ξ := by
  simp [taylor1Field_apply]

/-- Auxiliary JVP map `g(ξ̄) = D_ξ f(x, ξ̄)(ξ_e - ξ̄)` for second-order context Taylor expansion. -/
noncomputable def jvpCtx (x : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_bar : EuclideanSpace ℝ (Fin d_ξ)) : EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (f x) ξ_bar (ξ_e - ξ_bar)
theorem jvpCtx_def :
    jvpCtx f = fun x ξ_e ξ_bar ↦ fderiv ℝ (f x) ξ_bar (ξ_e - ξ_bar) := by rfl
@[grind =] theorem jvpCtx_apply (x : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_bar : EuclideanSpace ℝ (Fin d_ξ)) :
    jvpCtx f x ξ_e ξ_bar = fderiv ℝ (f x) ξ_bar (ξ_e - ξ_bar) := by rfl
@[simp, grind =] theorem jvpCtx_self (x : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d_ξ)) : jvpCtx f x ξ ξ = 0 := by simp [jvpCtx_apply]

/-- Second-order JVP-based Taylor surrogate `f(x, ξ_j) + (3/2) g(ξ_j) + (1/2) D g(ξ_j)(ξ_e - ξ_j)`
where `g(ξ̄) = jvpCtx f x ξ_e ξ̄`. -/
noncomputable def taylor2Field (x : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)) : EuclideanSpace ℝ (Fin d) :=
  f x ξ_j + (3 / 2 : ℝ) • jvpCtx f x ξ_e ξ_j +
    (1 / 2 : ℝ) • fderiv ℝ (jvpCtx f x ξ_e) ξ_j (ξ_e - ξ_j)
theorem taylor2Field_def : taylor2Field f = fun x ξ_e ξ_j ↦
    f x ξ_j + (3 / 2 : ℝ) • jvpCtx f x ξ_e ξ_j +
      (1 / 2 : ℝ) • fderiv ℝ (jvpCtx f x ξ_e) ξ_j (ξ_e - ξ_j) := by rfl
@[grind =] theorem taylor2Field_apply (x : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)) : taylor2Field f x ξ_e ξ_j =
      f x ξ_j + (3 / 2 : ℝ) • jvpCtx f x ξ_e ξ_j +
        (1 / 2 : ℝ) • fderiv ℝ (jvpCtx f x ξ_e) ξ_j (ξ_e - ξ_j) := by rfl
@[simp, grind =] theorem taylor2Field_self (x : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d_ξ)) : taylor2Field f x ξ ξ = f x ξ := by
  simp [taylor2Field_apply]

/-- Context Taylor surrogate `T^k_f(x, ξ_e, ξ_j)` dispatching between `first` and `second`. -/
noncomputable def taylorSurrogate (k : TaylorOrder) (x : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)) : EuclideanSpace ℝ (Fin d) :=
  match k with | .first => taylor1Field f x ξ_e ξ_j | .second => taylor2Field f x ξ_e ξ_j
theorem taylorSurrogate_def : taylorSurrogate f = fun k x ξ_e ξ_j ↦
    match k with | .first => taylor1Field f x ξ_e ξ_j | .second => taylor2Field f x ξ_e ξ_j := by
  rfl
@[simp, grind =] theorem taylorSurrogate_first (x : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)) :
    taylorSurrogate f .first x ξ_e ξ_j = taylor1Field f x ξ_e ξ_j := by rfl
@[simp, grind =] theorem taylorSurrogate_second (x : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)) :
    taylorSurrogate f .second x ξ_e ξ_j = taylor2Field f x ξ_e ξ_j := by rfl
@[simp, grind =] theorem taylorSurrogate_self (k : TaylorOrder) (x : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d_ξ)) : taylorSurrogate f k x ξ ξ = f x ξ := by cases k <;> simp

/-- Integral-form Neural ODE candidate trajectory `x̂ : ℝ → ℝ^d` on `[0, T]` starting at `x₀`. -/
def IsCandidateTrajectory (k : TaylorOrder) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)) (x_hat : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn x_hat (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T, x_hat t = x₀ + ∫ τ in (0 : ℝ)..t, taylorSurrogate f k (x_hat τ) ξ_e ξ_j
theorem isCandidateTrajectory_def (k : TaylorOrder) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)) (x_hat : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsCandidateTrajectory f k T x₀ ξ_e ξ_j x_hat = (ContinuousOn x_hat (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        x_hat t = x₀ + ∫ τ in (0 : ℝ)..t, taylorSurrogate f k (x_hat τ) ξ_e ξ_j) := by rfl
@[simp, grind =] theorem isCandidateTrajectory_iff {k : TaylorOrder} {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)}
    {x_hat : ℝ → EuclideanSpace ℝ (Fin d)} : IsCandidateTrajectory f k T x₀ ξ_e ξ_j x_hat ↔
      ContinuousOn x_hat (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
        x_hat t = x₀ + ∫ τ in (0 : ℝ)..t, taylorSurrogate f k (x_hat τ) ξ_e ξ_j := by rfl

/-- Integral-form ground-truth autonomous ODE trajectory `x : ℝ → ℝ^d` on `[0, T]` starting at
`x₀` with physical parameter `c ∈ ℝ^{d_c}`. -/
def IsTrueTrajectory
    (f_true : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_c) → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d_c))
    (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn x (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, f_true (x τ) c
theorem isTrueTrajectory_def
    (f_true : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_c) → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d_c))
    (x : ℝ → EuclideanSpace ℝ (Fin d)) : IsTrueTrajectory f_true T x₀ c x =
      (ContinuousOn x (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, f_true (x τ) c) := by rfl
@[simp, grind =] theorem isTrueTrajectory_iff
    {f_true : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_c) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d_c)}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} : IsTrueTrajectory f_true T x₀ c x ↔
      ContinuousOn x (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, f_true (x τ) c := by rfl

/-- When the pool context equals `ξ`, a candidate trajectory coincides with a true trajectory. -/
theorem isCandidateTrajectory_self_iff (k : TaylorOrder) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d_ξ)) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsCandidateTrajectory f k T x₀ ξ ξ x ↔ IsTrueTrajectory f T x₀ ξ x := by simp
end TaylorAndTrajectories

/-! ### Supervised inner loss `ℓ`, meta-loss `ℒ`, and dataset-evaluated `metaLossOnDataset` -/

section Losses
variable (m S p N d d_ξ d_θ : ℕ) (lam1 lam2 : ℝ) (t_grid : Fin N → ℝ)

/-- Supervised inner loss `ℓ(θ, ξ^e, ξ^j, x̂^{e,j}_i, x^e_i)` combining trajectory `L²` MSE with
`L¹` context regularization (`EuclideanSpace.l1Norm`) and squared `L²` weight decay. -/
noncomputable def innerLoss (x_hat x_true : ℝ → EuclideanSpace ℝ (Fin d))
    (ξ_e : EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) : ℝ :=
  ((N : ℝ) * d)⁻¹ * (∑ n : Fin N, ‖x_hat (t_grid n) - x_true (t_grid n)‖ ^ 2) +
    (lam1 / d_ξ) * EuclideanSpace.l1Norm ξ_e + (lam2 / d_θ) * ‖θ‖ ^ 2
theorem innerLoss_def : innerLoss N d d_ξ d_θ lam1 lam2 t_grid = fun x_hat x_true ξ_e θ ↦
    ((N : ℝ) * d)⁻¹ * (∑ n : Fin N, ‖x_hat (t_grid n) - x_true (t_grid n)‖ ^ 2) +
      (lam1 / d_ξ) * EuclideanSpace.l1Norm ξ_e + (lam2 / d_θ) * ‖θ‖ ^ 2 := by rfl
@[simp, grind =] theorem innerLoss_apply (x_hat x_true : ℝ → EuclideanSpace ℝ (Fin d))
    (ξ_e : EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    innerLoss N d d_ξ d_θ lam1 lam2 t_grid x_hat x_true ξ_e θ =
      ((N : ℝ) * d)⁻¹ * (∑ n : Fin N, ‖x_hat (t_grid n) - x_true (t_grid n)‖ ^ 2) +
        (lam1 / d_ξ) * EuclideanSpace.l1Norm ξ_e + (lam2 / d_θ) * ‖θ‖ ^ 2 := by rfl

/-- Overall NCF meta-training loss `ℒ(θ, ξ^{1:m}, D_tr)` averaging `innerLoss` across `m`
environments, `S` trajectories per environment, and `p` context-pool members. -/
noncomputable def metaLoss (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (x_true : Fin m → Fin S → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) : ℝ :=
  ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
    innerLoss N d d_ξ d_θ lam1 lam2 t_grid (x_hat e i j) (x_true e i) (ξ e) θ
theorem metaLoss_def : metaLoss m S p N d d_ξ d_θ lam1 lam2 t_grid = fun x_hat x_true ξ θ ↦
    ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
      innerLoss N d d_ξ d_θ lam1 lam2 t_grid (x_hat e i j) (x_true e i) (ξ e) θ := by rfl
@[simp, grind =] theorem metaLoss_apply
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (x_true : Fin m → Fin S → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    metaLoss m S p N d d_ξ d_θ lam1 lam2 t_grid x_hat x_true ξ θ =
      ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
        innerLoss N d d_ξ d_θ lam1 lam2 t_grid (x_hat e i j) (x_true e i) (ξ e) θ := by rfl
end Losses

/-- Overall NCF meta-training loss `ℒ(θ, ξ^{1:m}, D)` evaluated directly on a recorded
`TrajectoryDataset D`, comparing candidate trajectories `x_hat` at `D.timeGrid` against the
recorded states `D.trajectories`. -/
noncomputable def metaLossOnDataset {m S N d : ℕ} (D : TrajectoryDataset m S N d)
    (p d_ξ d_θ : ℕ) (lam1 lam2 : ℝ)
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) : ℝ :=
  ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
    (((N : ℝ) * d)⁻¹ * (∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2) +
      (lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e) + (lam2 / d_θ) * ‖θ‖ ^ 2)
theorem metaLossOnDataset_def {m S N d : ℕ} (D : TrajectoryDataset m S N d)
    (p d_ξ d_θ : ℕ) (lam1 lam2 : ℝ) :
    metaLossOnDataset D p d_ξ d_θ lam1 lam2 = fun x_hat ξ θ ↦
      ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
        (((N : ℝ) * d)⁻¹ *
          (∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2) +
          (lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e) + (lam2 / d_θ) * ‖θ‖ ^ 2) := by rfl
@[simp, grind =] theorem metaLossOnDataset_apply {m S N d : ℕ} (D : TrajectoryDataset m S N d)
    (p d_ξ d_θ : ℕ) (lam1 lam2 : ℝ)
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    metaLossOnDataset D p d_ξ d_θ lam1 lam2 x_hat ξ θ =
      ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p,
        (((N : ℝ) * d)⁻¹ *
          (∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2) +
          (lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e) + (lam2 / d_θ) * ‖θ‖ ^ 2) := by rfl

section LossProperties
variable {m S p N d d_ξ d_θ : ℕ} {lam1 lam2 : ℝ}

/-- Nonnegativity of `innerLoss` for nonnegative penalty coefficients `lam1, lam2 ≥ 0`. -/
theorem innerLoss_nonneg (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (t_grid : Fin N → ℝ)
    (x_hat x_true : ℝ → EuclideanSpace ℝ (Fin d))
    (ξ_e : EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    0 ≤ innerLoss N d d_ξ d_θ lam1 lam2 t_grid x_hat x_true ξ_e θ := by
  rw [innerLoss_apply]
  have h1 : 0 ≤ ((N : ℝ) * d)⁻¹ * ∑ n : Fin N, ‖x_hat (t_grid n) - x_true (t_grid n)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 := mul_nonneg (div_nonneg hlam1 (Nat.cast_nonneg d_ξ)) (EuclideanSpace.l1Norm_nonneg ξ_e)
  have h3 := mul_nonneg (div_nonneg hlam2 (Nat.cast_nonneg d_θ)) (sq_nonneg ‖θ‖)
  linarith

/-- Characterization of `innerLoss = 0` when `N, d > 0` and `lam1, lam2 ≥ 0`. -/
theorem innerLoss_eq_zero_iff (hN : 0 < N) (hd : 0 < d) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (t_grid : Fin N → ℝ) (x_hat x_true : ℝ → EuclideanSpace ℝ (Fin d))
    (ξ_e : EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    innerLoss N d d_ξ d_θ lam1 lam2 t_grid x_hat x_true ξ_e θ = 0 ↔
      (∀ n : Fin N, x_hat (t_grid n) = x_true (t_grid n)) ∧
        (lam1 / d_ξ) * EuclideanSpace.l1Norm ξ_e = 0 ∧ (lam2 / d_θ) * ‖θ‖ ^ 2 = 0 := by
  rw [innerLoss_apply]
  have hNd_pos : 0 < (N : ℝ) * d := by positivity
  have hsum_nn : 0 ≤ ∑ n : Fin N, ‖x_hat (t_grid n) - x_true (t_grid n)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1_nn := mul_nonneg (inv_nonneg.mpr hNd_pos.le) hsum_nn
  have h2_nn := mul_nonneg (div_nonneg hlam1 (Nat.cast_nonneg d_ξ))
    (EuclideanSpace.l1Norm_nonneg ξ_e)
  have h3_nn := mul_nonneg (div_nonneg hlam2 (Nat.cast_nonneg d_θ)) (sq_nonneg ‖θ‖)
  refine ⟨fun h ↦ ?_, fun ⟨hn, h20, h30⟩ ↦ ?_⟩
  · have hsum0 : ∑ n : Fin N, ‖x_hat (t_grid n) - x_true (t_grid n)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith :
        ((N : ℝ) * d)⁻¹ * ∑ n : Fin N, ‖x_hat (t_grid n) - x_true (t_grid n)‖ ^ 2 = 0)).resolve_left
        (inv_ne_zero hNd_pos.ne')
    exact ⟨fun n ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 n
        (Finset.mem_univ n)))), by linarith, by linarith⟩
  · rw [Finset.sum_eq_zero fun n _ ↦ by simp [hn n], h20, h30]; ring

/-- Nonnegativity of `metaLoss` for nonnegative penalty coefficients `lam1, lam2 ≥ 0`. -/
theorem metaLoss_nonneg (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (t_grid : Fin N → ℝ)
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (x_true : Fin m → Fin S → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    0 ≤ metaLoss m S p N d d_ξ d_θ lam1 lam2 t_grid x_hat x_true ξ θ := by
  rw [metaLoss_apply]
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun e _ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      innerLoss_nonneg hlam1 hlam2 t_grid (x_hat e i j) (x_true e i) (ξ e) θ)

/-- Vanishing of `metaLoss` when `m, S, p, N, d > 0` and `lam1, lam2 ≥ 0`: every candidate
trajectory agrees with its ground-truth trajectory at all grid points and every regularizer term
vanishes. -/
theorem metaLoss_eq_zero_iff (hm : 0 < m) (hS : 0 < S) (hp : 0 < p) (hN : 0 < N) (hd : 0 < d)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (t_grid : Fin N → ℝ)
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (x_true : Fin m → Fin S → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    metaLoss m S p N d d_ξ d_θ lam1 lam2 t_grid x_hat x_true ξ θ = 0 ↔
      (∀ e : Fin m, ∀ i : Fin S, ∀ j : Fin p, ∀ n : Fin N,
        x_hat e i j (t_grid n) = x_true e i (t_grid n)) ∧
      (∀ e : Fin m, (lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e) = 0) ∧
      (lam2 / d_θ) * ‖θ‖ ^ 2 = 0 := by
  have hmSp_pos : 0 < (m : ℝ) * S * p := by positivity
  have hnn : ∀ e i j, 0 ≤ innerLoss N d d_ξ d_θ lam1 lam2 t_grid (x_hat e i j) (x_true e i)
      (ξ e) θ := fun e i j ↦ innerLoss_nonneg hlam1 hlam2 t_grid (x_hat e i j) (x_true e i) (ξ e) θ
  refine ⟨fun h ↦ ?_, fun ⟨htraj, hξ, hθ⟩ ↦ ?_⟩
  · rw [metaLoss_apply] at h
    have hsum0 := (mul_eq_zero.mp h).resolve_left (inv_ne_zero hmSp_pos.ne')
    have hall : ∀ e i j, innerLoss N d d_ξ d_θ lam1 lam2 t_grid (x_hat e i j) (x_true e i)
        (ξ e) θ = 0 := fun e i j ↦ by
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ ↦ Finset.sum_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hnn e' i' j')).mp hsum0 e (Finset.mem_univ e)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hnn e i' j')).mp he i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hnn e i j')).mp hi j (Finset.mem_univ j)
    let e₀ : Fin m := ⟨0, hm⟩; let i₀ : Fin S := ⟨0, hS⟩; let j₀ : Fin p := ⟨0, hp⟩
    exact ⟨fun e i j n ↦ ((innerLoss_eq_zero_iff hN hd hlam1 hlam2 t_grid (x_hat e i j)
        (x_true e i) (ξ e) θ).mp (hall e i j)).1 n,
      fun e ↦ ((innerLoss_eq_zero_iff hN hd hlam1 hlam2 t_grid (x_hat e i₀ j₀)
        (x_true e i₀) (ξ e) θ).mp (hall e i₀ j₀)).2.1,
      ((innerLoss_eq_zero_iff hN hd hlam1 hlam2 t_grid (x_hat e₀ i₀ j₀)
        (x_true e₀ i₀) (ξ e₀) θ).mp (hall e₀ i₀ j₀)).2.2⟩
  · rw [metaLoss_apply, Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ (innerLoss_eq_zero_iff hN hd hlam1 hlam2 t_grid
        (x_hat e i j) (x_true e i) (ξ e) θ).mpr ⟨htraj e i j, hξ e, hθ⟩, mul_zero]

/-- Whenever `D.trajectories` samples `x_true` on `D.timeGrid`, `metaLossOnDataset` coincides
identically with `metaLoss`. -/
theorem metaLossOnDataset_eq_metaLoss (D : TrajectoryDataset m S N d)
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (x_true : Fin m → Fin S → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ))
    (htraj : ∀ e i n, D.trajectories e i n = x_true e i (D.timeGrid n)) :
    metaLossOnDataset D p d_ξ d_θ lam1 lam2 x_hat ξ θ =
      metaLoss m S p N d d_ξ d_θ lam1 lam2 D.timeGrid x_hat x_true ξ θ := by
  simp [metaLossOnDataset_apply, metaLoss_apply, innerLoss_apply, htraj]

/-- Nonnegativity of `metaLossOnDataset` for `lam1, lam2 ≥ 0`. -/
theorem metaLossOnDataset_nonneg (D : TrajectoryDataset m S N d) (hlam1 : 0 ≤ lam1)
    (hlam2 : 0 ≤ lam2) (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    0 ≤ metaLossOnDataset D p d_ξ d_θ lam1 lam2 x_hat ξ θ := by
  rw [metaLossOnDataset_apply]
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun e _ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      have h1 : 0 ≤ ((N : ℝ) * d)⁻¹ *
          ∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h2 := mul_nonneg (div_nonneg hlam1 (Nat.cast_nonneg d_ξ))
        (EuclideanSpace.l1Norm_nonneg (ξ e))
      have h3 := mul_nonneg (div_nonneg hlam2 (Nat.cast_nonneg d_θ)) (sq_nonneg ‖θ‖)
      linarith)

/-- Vanishing of `metaLossOnDataset` when `m, S, p, d > 0` and `lam1, lam2 ≥ 0` (`0 < N` holds
automatically via `D.pos_steps`). -/
theorem metaLossOnDataset_eq_zero_iff (D : TrajectoryDataset m S N d) (hm : 0 < m) (hS : 0 < S)
    (hp : 0 < p) (hd : 0 < d) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (x_hat : Fin m → Fin S → Fin p → ℝ → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ)) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    metaLossOnDataset D p d_ξ d_θ lam1 lam2 x_hat ξ θ = 0 ↔
      (∀ e : Fin m, ∀ i : Fin S, ∀ j : Fin p, ∀ n : Fin N,
        x_hat e i j (D.timeGrid n) = D.trajectories e i n) ∧
      (∀ e : Fin m, (lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e) = 0) ∧
      (lam2 / d_θ) * ‖θ‖ ^ 2 = 0 := by
  have hmSp_pos : 0 < (m : ℝ) * S * p := by positivity
  have hNd_pos : 0 < (N : ℝ) * d := by have := D.pos_steps; positivity
  let term : Fin m → Fin S → Fin p → ℝ := fun e i j ↦
    ((N : ℝ) * d)⁻¹ * (∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2) +
      (lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e) + (lam2 / d_θ) * ‖θ‖ ^ 2
  have hterm_nn : ∀ e i j, 0 ≤ term e i j := fun e i j ↦ by
    have h1 : 0 ≤ ((N : ℝ) * d)⁻¹ *
        ∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hNd_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 := mul_nonneg (div_nonneg hlam1 (Nat.cast_nonneg d_ξ))
      (EuclideanSpace.l1Norm_nonneg (ξ e))
    have h3 := mul_nonneg (div_nonneg hlam2 (Nat.cast_nonneg d_θ)) (sq_nonneg ‖θ‖)
    dsimp only [term]; linarith
  have hterm_eq : ∀ e i j, term e i j = 0 ↔
      (∀ n : Fin N, x_hat e i j (D.timeGrid n) = D.trajectories e i n) ∧
        (lam1 / d_ξ) * EuclideanSpace.l1Norm (ξ e) = 0 ∧ (lam2 / d_θ) * ‖θ‖ ^ 2 = 0 :=
    fun e i j ↦ by
      have hsum_nn : 0 ≤ ∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1_nn := mul_nonneg (inv_nonneg.mpr hNd_pos.le) hsum_nn
      have h2_nn := mul_nonneg (div_nonneg hlam1 (Nat.cast_nonneg d_ξ))
        (EuclideanSpace.l1Norm_nonneg (ξ e))
      have h3_nn := mul_nonneg (div_nonneg hlam2 (Nat.cast_nonneg d_θ)) (sq_nonneg ‖θ‖)
      refine ⟨fun h ↦ ?_, fun ⟨hn, h20, h30⟩ ↦ ?_⟩
      · have hsum0 : ∑ n : Fin N, ‖x_hat e i j (D.timeGrid n) - D.trajectories e i n‖ ^ 2 = 0 :=
          (mul_eq_zero.mp (by dsimp only [term] at h; linarith)).resolve_left
            (inv_ne_zero hNd_pos.ne')
        exact ⟨fun n ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 n
            (Finset.mem_univ n)))), by dsimp only [term] at h; linarith,
          by dsimp only [term] at h; linarith⟩
      · dsimp only [term]
        rw [Finset.sum_eq_zero fun n _ ↦ by simp [hn n], h20, h30]; ring
  rw [metaLossOnDataset_apply]
  change ((m : ℝ) * S * p)⁻¹ * ∑ e : Fin m, ∑ i : Fin S, ∑ j : Fin p, term e i j = 0 ↔ _
  refine ⟨fun h ↦ ?_, fun ⟨htraj, hξ, hθ⟩ ↦ ?_⟩
  · have hsum0 := (mul_eq_zero.mp h).resolve_left (inv_ne_zero hmSp_pos.ne')
    have hall : ∀ e i j, term e i j = 0 := fun e i j ↦ by
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ ↦ Finset.sum_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hterm_nn e' i' j')).mp hsum0 e (Finset.mem_univ e)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hterm_nn e i' j')).mp he i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hterm_nn e i j')).mp hi j
        (Finset.mem_univ j)
    let e₀ : Fin m := ⟨0, hm⟩; let i₀ : Fin S := ⟨0, hS⟩; let j₀ : Fin p := ⟨0, hp⟩
    exact ⟨fun e i j n ↦ ((hterm_eq e i j).mp (hall e i j)).1 n,
      fun e ↦ ((hterm_eq e i₀ j₀).mp (hall e i₀ j₀)).2.1,
      ((hterm_eq e₀ i₀ j₀).mp (hall e₀ i₀ j₀)).2.2⟩
  · rw [Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ (hterm_eq e i j).mpr ⟨htraj e i j, hξ e, hθ⟩, mul_zero]
end LossProperties

/-! ### Context pools and pool-filling strategies -/

/-- A context pool of size `p` drawn from `m` environments (`Fin p ↪ Fin m`). -/
abbrev ContextPool (m p : ℕ) : Type := Fin p ↪ Fin m

/-- The three tunable pool-filling strategies for selecting `p` neighboring contexts. -/
inductive PoolStrategy : Type
  /-- Random-All (`RA`): draw `p` distinct environment indices uniformly at random. -/
  | randomAll : PoolStrategy
  /-- Nearest-First (`NF`): select `p` environments closest to `ξ^e`. -/
  | nearestFirst : PoolStrategy
  /-- Smallest-First (`SF`): select `p` environments with smallest `L¹` context norm. -/
  | smallestFirst : PoolStrategy
  deriving DecidableEq, Repr

section ContextPools
variable {m p d_ξ : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin d_ξ))

/-- Nearest-First (`NF`) pool specification: every selected environment `P j` is at least as close
to `ξ e` (in `EuclideanSpace.l1Norm` distance) as any unselected environment `k`. -/
def IsNearestFirstPool (e : Fin m) (P : ContextPool m p) : Prop :=
  ∀ j : Fin p, ∀ k : Fin m, k ∉ Set.range P →
    EuclideanSpace.l1Norm (ξ (P j) - ξ e) ≤ EuclideanSpace.l1Norm (ξ k - ξ e)
theorem isNearestFirstPool_def (e : Fin m) (P : ContextPool m p) : IsNearestFirstPool ξ e P =
    (∀ j : Fin p, ∀ k : Fin m, k ∉ Set.range P →
      EuclideanSpace.l1Norm (ξ (P j) - ξ e) ≤ EuclideanSpace.l1Norm (ξ k - ξ e)) := by rfl
@[simp, grind =] theorem isNearestFirstPool_iff {e : Fin m} {P : ContextPool m p} :
    IsNearestFirstPool ξ e P ↔ ∀ j : Fin p, ∀ k : Fin m, k ∉ Set.range P →
      EuclideanSpace.l1Norm (ξ (P j) - ξ e) ≤ EuclideanSpace.l1Norm (ξ k - ξ e) := by rfl

/-- Smallest-First (`SF`) pool specification: every selected environment `P j` has
`EuclideanSpace.l1Norm` at most that of any unselected environment `k`. -/
def IsSmallestFirstPool (P : ContextPool m p) : Prop :=
  ∀ j : Fin p, ∀ k : Fin m, k ∉ Set.range P →
    EuclideanSpace.l1Norm (ξ (P j)) ≤ EuclideanSpace.l1Norm (ξ k)
theorem isSmallestFirstPool_def (P : ContextPool m p) : IsSmallestFirstPool ξ P =
    (∀ j : Fin p, ∀ k : Fin m, k ∉ Set.range P →
      EuclideanSpace.l1Norm (ξ (P j)) ≤ EuclideanSpace.l1Norm (ξ k)) := by rfl
@[simp, grind =] theorem isSmallestFirstPool_iff {P : ContextPool m p} :
    IsSmallestFirstPool ξ P ↔ ∀ j : Fin p, ∀ k : Fin m, k ∉ Set.range P →
      EuclideanSpace.l1Norm (ξ (P j)) ≤ EuclideanSpace.l1Norm (ξ k) := by rfl

/-- When all contexts are zero (`ξ = 0`), any pool `P` satisfies `IsNearestFirstPool`. -/
theorem isNearestFirstPool_zero (e : Fin m) (P : ContextPool m p) :
    IsNearestFirstPool (0 : Fin m → EuclideanSpace ℝ (Fin d_ξ)) e P := by simp

/-- When all contexts are zero (`ξ = 0`), any pool `P` satisfies `IsSmallestFirstPool`. -/
theorem isSmallestFirstPool_zero (P : ContextPool m p) :
    IsSmallestFirstPool (0 : Fin m → EuclideanSpace ℝ (Fin d_ξ)) P := by simp
end ContextPools

/-! ### Meta-training and adaptation optimization algorithms -/

/-- Exact proximal minimization step on a normed space `E`: `x_next` globally minimizes
`x ↦ φ x + (β / 2) * ‖x - x_prev‖ ^ 2`. -/
def IsProxStep {E : Type*} [NormedAddCommGroup E] (φ : E → ℝ) (β : ℝ)
    (x_prev x_next : E) : Prop :=
  ∀ x : E, φ x_next + (β / 2) * ‖x_next - x_prev‖ ^ 2 ≤ φ x + (β / 2) * ‖x - x_prev‖ ^ 2
theorem isProxStep_def {E : Type*} [NormedAddCommGroup E] (φ : E → ℝ) (β : ℝ) (x_prev x_next : E) :
    IsProxStep φ β x_prev x_next = (∀ x : E,
      φ x_next + (β / 2) * ‖x_next - x_prev‖ ^ 2 ≤ φ x + (β / 2) * ‖x - x_prev‖ ^ 2) := by rfl
@[simp, grind =] theorem isProxStep_iff {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ} {β : ℝ}
    {x_prev x_next : E} : IsProxStep φ β x_prev x_next ↔ ∀ x : E,
      φ x_next + (β / 2) * ‖x_next - x_prev‖ ^ 2 ≤ φ x + (β / 2) * ‖x - x_prev‖ ^ 2 := by rfl

/-- Sufficient decrease inequality `φ x_next + (β / 2) ‖x_next - x_prev‖² ≤ φ x_prev`. -/
theorem IsProxStep.apply_add_le {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ} {β : ℝ}
    {x_prev x_next : E} (h : IsProxStep φ β x_prev x_next) :
    φ x_next + (β / 2) * ‖x_next - x_prev‖ ^ 2 ≤ φ x_prev := by simpa using h x_prev

/-- Exact Proximal Alternating Minimization (PAM) sequence `(θ_q, ξ_q)` for `L : E₁ → E₂ → ℝ`
with proximity parameter `β`. -/
def IsExactPamSeq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (L : E₁ → E₂ → ℝ) (β : ℝ) (θ : ℕ → E₁) (ξ : ℕ → E₂) : Prop :=
  ∀ q : ℕ, IsProxStep (fun u ↦ L u (ξ q)) β (θ q) (θ (q + 1)) ∧
    IsProxStep (fun v ↦ L (θ (q + 1)) v) β (ξ q) (ξ (q + 1))
theorem isExactPamSeq_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (L : E₁ → E₂ → ℝ) (β : ℝ) (θ : ℕ → E₁) (ξ : ℕ → E₂) : IsExactPamSeq L β θ ξ =
      (∀ q : ℕ, IsProxStep (fun u ↦ L u (ξ q)) β (θ q) (θ (q + 1)) ∧
        IsProxStep (fun v ↦ L (θ (q + 1)) v) β (ξ q) (ξ (q + 1))) := by rfl
@[simp, grind =] theorem isExactPamSeq_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {L : E₁ → E₂ → ℝ} {β : ℝ} {θ : ℕ → E₁} {ξ : ℕ → E₂} : IsExactPamSeq L β θ ξ ↔
      ∀ q : ℕ, IsProxStep (fun u ↦ L u (ξ q)) β (θ q) (θ (q + 1)) ∧
        IsProxStep (fun v ↦ L (θ (q + 1)) v) β (ξ q) (ξ (q + 1)) := by rfl

section HilbertAlgorithms
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Proximal Alternating Minimization sequence via finite inner gradient-descent loops (`k_θ`
steps at rate `η_θ > 0` on `𝒢_q`, then `k_ξ` steps at rate `η_ξ > 0` on `ℋ_q`). -/
def IsInnerGdPamSeq (L : E₁ → E₂ → ℝ) (β η_θ η_ξ : ℝ) (k_θ k_ξ : ℕ → ℕ)
    (θ : ℕ → E₁) (ξ : ℕ → E₂) : Prop :=
  0 < η_θ ∧ 0 < η_ξ ∧ ∀ q : ℕ,
    let G : E₁ → ℝ := fun u ↦ L u (ξ q) + (β / 2) * ‖u - θ q‖ ^ 2
    let H : E₂ → ℝ := fun v ↦ L (θ (q + 1)) v + (β / 2) * ‖v - ξ q‖ ^ 2
    θ (q + 1) = (fun u ↦ u - η_θ • ∇ G u)^[k_θ q] (θ q) ∧
    ξ (q + 1) = (fun v ↦ v - η_ξ • ∇ H v)^[k_ξ q] (ξ q)
theorem isInnerGdPamSeq_def (L : E₁ → E₂ → ℝ) (β η_θ η_ξ : ℝ) (k_θ k_ξ : ℕ → ℕ)
    (θ : ℕ → E₁) (ξ : ℕ → E₂) : IsInnerGdPamSeq L β η_θ η_ξ k_θ k_ξ θ ξ =
      (0 < η_θ ∧ 0 < η_ξ ∧ ∀ q : ℕ,
        let G : E₁ → ℝ := fun u ↦ L u (ξ q) + (β / 2) * ‖u - θ q‖ ^ 2
        let H : E₂ → ℝ := fun v ↦ L (θ (q + 1)) v + (β / 2) * ‖v - ξ q‖ ^ 2
        θ (q + 1) = (fun u ↦ u - η_θ • ∇ G u)^[k_θ q] (θ q) ∧
        ξ (q + 1) = (fun v ↦ v - η_ξ • ∇ H v)^[k_ξ q] (ξ q)) := by rfl
@[simp, grind =] theorem isInnerGdPamSeq_iff {L : E₁ → E₂ → ℝ} {β η_θ η_ξ : ℝ} {k_θ k_ξ : ℕ → ℕ}
    {θ : ℕ → E₁} {ξ : ℕ → E₂} : IsInnerGdPamSeq L β η_θ η_ξ k_θ k_ξ θ ξ ↔
      0 < η_θ ∧ 0 < η_ξ ∧ ∀ q : ℕ,
        let G : E₁ → ℝ := fun u ↦ L u (ξ q) + (β / 2) * ‖u - θ q‖ ^ 2
        let H : E₂ → ℝ := fun v ↦ L (θ (q + 1)) v + (β / 2) * ‖v - ξ q‖ ^ 2
        θ (q + 1) = (fun u ↦ u - η_θ • ∇ G u)^[k_θ q] (θ q) ∧
        ξ (q + 1) = (fun v ↦ v - η_ξ • ∇ H v)^[k_ξ q] (ξ q) := by rfl

/-- Ordinary alternating minimization (Gauss–Seidel gradient descent) sequence `(θ_q, ξ_q)` with
context initialization `ξ 0 = 0` and learning rates `η_θ, η_ξ > 0`. -/
def IsOrdinaryAltMinSeq (L : E₁ → E₂ → ℝ) (η_θ η_ξ : ℝ) (θ : ℕ → E₁) (ξ : ℕ → E₂) : Prop :=
  0 < η_θ ∧ 0 < η_ξ ∧ ξ 0 = 0 ∧ ∀ q : ℕ,
    θ (q + 1) = θ q - η_θ • ∇ (fun u ↦ L u (ξ q)) (θ q) ∧
    ξ (q + 1) = ξ q - η_ξ • ∇ (fun v ↦ L (θ (q + 1)) v) (ξ q)
theorem isOrdinaryAltMinSeq_def (L : E₁ → E₂ → ℝ) (η_θ η_ξ : ℝ) (θ : ℕ → E₁) (ξ : ℕ → E₂) :
    IsOrdinaryAltMinSeq L η_θ η_ξ θ ξ = (0 < η_θ ∧ 0 < η_ξ ∧ ξ 0 = 0 ∧ ∀ q : ℕ,
      θ (q + 1) = θ q - η_θ • ∇ (fun u ↦ L u (ξ q)) (θ q) ∧
      ξ (q + 1) = ξ q - η_ξ • ∇ (fun v ↦ L (θ (q + 1)) v) (ξ q)) := by rfl
@[simp, grind =] theorem isOrdinaryAltMinSeq_iff {L : E₁ → E₂ → ℝ} {η_θ η_ξ : ℝ}
    {θ : ℕ → E₁} {ξ : ℕ → E₂} : IsOrdinaryAltMinSeq L η_θ η_ξ θ ξ ↔
      0 < η_θ ∧ 0 < η_ξ ∧ ξ 0 = 0 ∧ ∀ q : ℕ,
        θ (q + 1) = θ q - η_θ • ∇ (fun u ↦ L u (ξ q)) (θ q) ∧
        ξ (q + 1) = ξ q - η_ξ • ∇ (fun v ↦ L (θ (q + 1)) v) (ξ q) := by rfl

/-- Bulk adaptation gradient-descent sequence on a joint adaptation context space `E₁` with frozen
weights, initialized at `ξ 0 = 0` and updated with step size `η > 0`. -/
def IsBulkAdaptSeq (L_bulk : E₁ → ℝ) (η : ℝ) (ξ : ℕ → E₁) : Prop :=
  0 < η ∧ ξ 0 = 0 ∧ ∀ q : ℕ, ξ (q + 1) = ξ q - η • ∇ L_bulk (ξ q)
theorem isBulkAdaptSeq_def (L_bulk : E₁ → ℝ) (η : ℝ) (ξ : ℕ → E₁) : IsBulkAdaptSeq L_bulk η ξ =
    (0 < η ∧ ξ 0 = 0 ∧ ∀ q : ℕ, ξ (q + 1) = ξ q - η • ∇ L_bulk (ξ q)) := by rfl
@[simp, grind =] theorem isBulkAdaptSeq_iff {L_bulk : E₁ → ℝ} {η : ℝ} {ξ : ℕ → E₁} :
    IsBulkAdaptSeq L_bulk η ξ ↔
      0 < η ∧ ξ 0 = 0 ∧ ∀ q : ℕ, ξ (q + 1) = ξ q - η • ∇ L_bulk (ξ q) := by rfl
end HilbertAlgorithms

/-- Sequential adaptation gradient-descent sequence for an adaptation environment `e'` with frozen
weights, initialized at `ξ 0 = 0` and updated with step size `η > 0`. -/
def IsSeqAdaptSeq {d_ξ : ℕ} (L_env : EuclideanSpace ℝ (Fin d_ξ) → ℝ) (η : ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d_ξ)) : Prop :=
  0 < η ∧ ξ 0 = 0 ∧ ∀ q : ℕ, ξ (q + 1) = ξ q - η • ∇ L_env (ξ q)
theorem isSeqAdaptSeq_def {d_ξ : ℕ} (L_env : EuclideanSpace ℝ (Fin d_ξ) → ℝ) (η : ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d_ξ)) : IsSeqAdaptSeq L_env η ξ =
      (0 < η ∧ ξ 0 = 0 ∧ ∀ q : ℕ, ξ (q + 1) = ξ q - η • ∇ L_env (ξ q)) := by rfl
@[simp, grind =] theorem isSeqAdaptSeq_iff {d_ξ : ℕ} {L_env : EuclideanSpace ℝ (Fin d_ξ) → ℝ}
    {η : ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin d_ξ)} : IsSeqAdaptSeq L_env η ξ ↔
      0 < η ∧ ξ 0 = 0 ∧ ∀ q : ℕ, ξ (q + 1) = ξ q - η • ∇ L_env (ξ q) := by rfl

/-! ### Gen-Dynamics trajectory metrics and ensemble uncertainty estimation -/

section Metrics
variable {m S p N d : ℕ}

/-- Trajectory Mean Squared Error (`MSE`) over `N` discrete time steps in state dimension `d`. -/
noncomputable def trajMSE (x x_hat : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((N : ℝ) * d)⁻¹ * ∑ n : Fin N, ‖x n - x_hat n‖ ^ 2
theorem trajMSE_def : trajMSE = fun x x_hat : Fin N → EuclideanSpace ℝ (Fin d) ↦
    ((N : ℝ) * d)⁻¹ * ∑ n : Fin N, ‖x n - x_hat n‖ ^ 2 := by rfl
@[simp, grind =] theorem trajMSE_apply (x x_hat : Fin N → EuclideanSpace ℝ (Fin d)) :
    trajMSE x x_hat = ((N : ℝ) * d)⁻¹ * ∑ n : Fin N, ‖x n - x_hat n‖ ^ 2 := by rfl

/-- Trajectory Mean Absolute Percentage Error (`MAPE`, in percentage points) over `N` time steps
and `d` state coordinates. -/
noncomputable def trajMAPE (x x_hat : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (100 / ((N : ℝ) * d)) * ∑ n : Fin N, ∑ k : Fin d, |(x n k - x_hat n k) / x n k|
theorem trajMAPE_def : trajMAPE = fun x x_hat : Fin N → EuclideanSpace ℝ (Fin d) ↦
    (100 / ((N : ℝ) * d)) * ∑ n : Fin N, ∑ k : Fin d, |(x n k - x_hat n k) / x n k| := by rfl
@[simp, grind =] theorem trajMAPE_apply (x x_hat : Fin N → EuclideanSpace ℝ (Fin d)) :
    trajMAPE x x_hat =
      (100 / ((N : ℝ) * d)) * ∑ n : Fin N, ∑ k : Fin d, |(x n k - x_hat n k) / x n k| := by rfl

/-- Pointwise empirical ensemble mean `μ̂ = p⁻¹ • ∑ j, x̂ j` across `p` candidate predictions. -/
noncomputable def ensembleMean
    (preds : Fin p → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (p : ℝ)⁻¹ • ∑ j : Fin p, preds j
theorem ensembleMean_def :
    ensembleMean = fun preds : Fin p → EuclideanSpace ℝ (Fin d) ↦ (p : ℝ)⁻¹ • ∑ j, preds j := by rfl
@[simp, grind =] theorem ensembleMean_apply (preds : Fin p → EuclideanSpace ℝ (Fin d)) :
    ensembleMean preds = (p : ℝ)⁻¹ • ∑ j : Fin p, preds j := by rfl
@[grind =] theorem ensembleMean_coord (preds : Fin p → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ensembleMean preds k = (p : ℝ)⁻¹ * ∑ j : Fin p, preds j k := by simp

/-- Coordinatewise standard deviation across `p` candidate predictions using the paper's printed
prefactor `1 / N` in `eq:meanstd`. -/
noncomputable def ensembleStdPaper (N : ℕ)
    (preds : Fin p → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦
    Real.sqrt ((N : ℝ)⁻¹ * ∑ j : Fin p, (preds j k - ensembleMean preds k) ^ 2)
theorem ensembleStdPaper_def (N : ℕ) :
    ensembleStdPaper N = fun preds : Fin p → EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun k ↦
      Real.sqrt ((N : ℝ)⁻¹ * ∑ j : Fin p, (preds j k - ensembleMean preds k) ^ 2) := by rfl
@[simp, grind =] theorem ensembleStdPaper_apply (N : ℕ)
    (preds : Fin p → EuclideanSpace ℝ (Fin d)) (k : Fin d) : ensembleStdPaper N preds k =
      Real.sqrt ((N : ℝ)⁻¹ * ∑ j : Fin p, (preds j k - ensembleMean preds k) ^ 2) := by rfl

/-- Coordinatewise population standard deviation across `p` candidate predictions (`1 / p`). -/
noncomputable def ensembleStdPop
    (preds : Fin p → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦
    Real.sqrt ((p : ℝ)⁻¹ * ∑ j : Fin p, (preds j k - ensembleMean preds k) ^ 2)
theorem ensembleStdPop_def : ensembleStdPop = fun preds : Fin p → EuclideanSpace ℝ (Fin d) ↦
    WithLp.toLp 2 fun k ↦
      Real.sqrt ((p : ℝ)⁻¹ * ∑ j : Fin p, (preds j k - ensembleMean preds k) ^ 2) := by rfl
@[simp, grind =] theorem ensembleStdPop_apply (preds : Fin p → EuclideanSpace ℝ (Fin d))
    (k : Fin d) : ensembleStdPop preds k =
      Real.sqrt ((p : ℝ)⁻¹ * ∑ j : Fin p, (preds j k - ensembleMean preds k) ^ 2) := by rfl
/-- When `N = p`, `ensembleStdPaper N` coincides with `ensembleStdPop`. -/
@[simp, grind =] theorem ensembleStdPaper_self (preds : Fin p → EuclideanSpace ℝ (Fin d)) :
    ensembleStdPaper p preds = ensembleStdPop preds := by rfl

/-- Pointwise `3σ` empirical confidence interval `[μ - 3σ, μ + 3σ]`. -/
def confidenceInterval (μ σ : ℝ) : Set ℝ := Set.Icc (μ - 3 * σ) (μ + 3 * σ)
theorem confidenceInterval_def :
    confidenceInterval = fun μ σ : ℝ ↦ Set.Icc (μ - 3 * σ) (μ + 3 * σ) := by rfl
@[simp, grind =] theorem confidenceInterval_apply (μ σ : ℝ) :
    confidenceInterval μ σ = Set.Icc (μ - 3 * σ) (μ + 3 * σ) := by rfl
@[grind =] theorem mem_confidenceInterval_iff {x μ σ : ℝ} :
    x ∈ confidenceInterval μ σ ↔ μ - 3 * σ ≤ x ∧ x ≤ μ + 3 * σ := Set.mem_Icc

/-- Relative Mean Squared Error (`Rel. MSE`, in percentage points) across `m` environments, `S`
trajectories, and `N` time steps against `μ̂^e_i(t_n)`. -/
noncomputable def relMSE (x μ_hat : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (100 / ((m : ℝ) * S * N * d)) *
    ∑ e : Fin m, ∑ i : Fin S, ∑ n : Fin N, ‖x e i n - μ_hat e i n‖ ^ 2 / ‖x e i n‖ ^ 2
theorem relMSE_def : relMSE = fun x μ_hat : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d) ↦
    (100 / ((m : ℝ) * S * N * d)) *
      ∑ e : Fin m, ∑ i : Fin S, ∑ n : Fin N, ‖x e i n - μ_hat e i n‖ ^ 2 / ‖x e i n‖ ^ 2 := by rfl
@[simp, grind =] theorem relMSE_apply
    (x μ_hat : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d)) :
    relMSE x μ_hat = (100 / ((m : ℝ) * S * N * d)) *
      ∑ e : Fin m, ∑ i : Fin S, ∑ n : Fin N, ‖x e i n - μ_hat e i n‖ ^ 2 / ‖x e i n‖ ^ 2 := by rfl

/-- Ensemble uncertainty `MAPE` (in percentage points) comparing ground-truth states `x` against
`μ̂` coordinatewise across `m` environments, `S` trajectories, `N` time steps, and `d` coords. -/
noncomputable def uqMAPE (x μ_hat : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (100 / ((m : ℝ) * S * N * d)) * ∑ e : Fin m, ∑ i : Fin S, ∑ n : Fin N, ∑ k : Fin d,
    |(x e i n k - μ_hat e i n k) / x e i n k|
theorem uqMAPE_def : uqMAPE = fun x μ_hat : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d) ↦
    (100 / ((m : ℝ) * S * N * d)) * ∑ e : Fin m, ∑ i : Fin S, ∑ n : Fin N, ∑ k : Fin d,
      |(x e i n k - μ_hat e i n k) / x e i n k| := by rfl
@[simp, grind =] theorem uqMAPE_apply
    (x μ_hat : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d)) :
    uqMAPE x μ_hat = (100 / ((m : ℝ) * S * N * d)) *
      ∑ e : Fin m, ∑ i : Fin S, ∑ n : Fin N, ∑ k : Fin d,
        |(x e i n k - μ_hat e i n k) / x e i n k| := by rfl

/-- Empirical `3σ` Coverage / Confidence Level (`CL`, in percentage points) counting the fraction
of state coordinates falling inside `confidenceInterval (μ_hat e i n k) (σ_hat e i n k)`. -/
noncomputable def coverageLevel
    (x μ_hat σ_hat : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (100 / ((m : ℝ) * S * N * d)) * ∑ e : Fin m, ∑ i : Fin S, ∑ n : Fin N, ∑ k : Fin d,
    (confidenceInterval (μ_hat e i n k) (σ_hat e i n k)).indicator (1 : ℝ → ℝ) (x e i n k)
theorem coverageLevel_def :
    coverageLevel = fun x μ_hat σ_hat : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d) ↦
      (100 / ((m : ℝ) * S * N * d)) * ∑ e : Fin m, ∑ i : Fin S, ∑ n : Fin N, ∑ k : Fin d,
        (confidenceInterval (μ_hat e i n k) (σ_hat e i n k)).indicator (1 : ℝ → ℝ)
          (x e i n k) := by rfl
@[simp, grind =] theorem coverageLevel_apply
    (x μ_hat σ_hat : Fin m → Fin S → Fin N → EuclideanSpace ℝ (Fin d)) :
    coverageLevel x μ_hat σ_hat =
      (100 / ((m : ℝ) * S * N * d)) * ∑ e : Fin m, ∑ i : Fin S, ∑ n : Fin N, ∑ k : Fin d,
        (confidenceInterval (μ_hat e i n k) (σ_hat e i n k)).indicator (1 : ℝ → ℝ)
          (x e i n k) := by rfl
end Metrics

end Papers.arxiv_2405_02154
end
