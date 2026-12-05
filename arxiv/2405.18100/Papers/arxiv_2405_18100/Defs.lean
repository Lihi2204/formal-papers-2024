module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onno Eberhard, Claire Vernade, Michael
   Muehlebach, "A Pontryagin Perspective on Reinforcement Learning", arXiv:2405.18100 (v1),
   https://arxiv.org/abs/2405.18100v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Core Definitions for Open-Loop Reinforcement Learning

Foundational definitions for deterministic finite-horizon open-loop reinforcement learning,
Pontryagin's principle, approximate backward passes, Jacobian accuracy conditions, and smoothness
assumptions.

## Main declarations

- `Papers.arxiv_2405_18100.ActionTraj`, `Papers.arxiv_2405_18100.StateTraj`: action and state
  trajectories over a finite horizon $T \in \mathbb N$ in $\mathbb R^K$ and $\mathbb R^D$.
- `Papers.arxiv_2405_18100.rollout`: forward state rollout $x_{0:T}$ from $x_0$ under dynamics
  $f$ and action sequence $u_{0:T-1}$.
- `Papers.arxiv_2405_18100.valueFrom`, `Papers.arxiv_2405_18100.totalReturn`: value function
  $v_t(x_t; u_{t:T-1})$ and total return $J(u_{0:T-1})$.
- `Papers.arxiv_2405_18100.gradMap`, `Papers.arxiv_2405_18100.jacobianTranspose`: Euclidean
  gradient $\nabla \varphi$ and Jacobian transpose $(\nabla_y f)_{i,j} = \partial f_j/\partial y_i$.
- `Papers.arxiv_2405_18100.exactCostate`, `Papers.arxiv_2405_18100.pontryaginActionGrad`:
  exact Pontryagin costates $\lambda_{1:T}$ and policy gradient $\nabla_{u_t} J(u_{0:T-1})$.
- `Papers.arxiv_2405_18100.approxCostate`, `Papers.arxiv_2405_18100.approxGrad`,
  `Papers.arxiv_2405_18100.pontryaginIterates`: approximate backward pass and open-loop RL
  iterates.
- `Papers.arxiv_2405_18100.ZeroRunningReward`, `Papers.arxiv_2405_18100.JacobianErrorBound`,
  `Papers.arxiv_2405_18100.SmoothObjective`: standing assumptions for convergence analysis.

## Source correspondence

- `main.tex` (`arXiv:2405.18100v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18100

open scoped InnerProductSpace
open Matrix

/-- An open-loop action trajectory $u_{0:T-1} \in (\mathbb R^K)^T$. -/
abbrev ActionTraj (T K : ℕ) := Fin T → EuclideanSpace ℝ (Fin K)

/-- A state trajectory $x_{0:T} \in (\mathbb R^D)^{T+1}$. -/
abbrev StateTraj (T D : ℕ) := Fin (T + 1) → EuclideanSpace ℝ (Fin D)

/-- The Euclidean Hilbert space of action trajectories $u_{0:T-1} \in (\mathbb R^K)^T$ equipped
with the $\ell^2$ inner product $\langle u, v \rangle = \sum_{t=0}^{T-1} \langle u_t, v_t \rangle$.
-/
abbrev ActionTrajHilbert (T K : ℕ) :=
  PiLp 2 (fun _ : Fin T ↦ EuclideanSpace ℝ (Fin K))

/-- Maximum singular value $\bar\sigma(A)$ of a real $m \times n$ matrix. -/
@[expose]
noncomputable def smax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  A.singularValue 0

theorem smax_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    smax A = A.singularValue 0 := rfl

@[simp]
theorem smax_zero {m n : ℕ} : smax (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [smax, Matrix.singularValue_zero]

theorem smax_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ smax A :=
  Matrix.singularValue_nonneg A 0

theorem smax_eq_spectralNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    smax A = Matrix.spectralNorm A :=
  Matrix.singularValue_zero_eq_spectralNorm A

/-- Minimum singular value $\underaccent{\bar}{\sigma}(A)$ of a real $m \times n$ matrix. -/
@[expose]
noncomputable def smin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  A.minSingularValue

theorem smin_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    smin A = A.minSingularValue := rfl

@[simp]
theorem smin_zero {m n : ℕ} : smin (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [smin, Matrix.minSingularValue_zero]

theorem smin_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ smin A :=
  Matrix.minSingularValue_nonneg A

theorem smin_le_smax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    smin A ≤ smax A := by
  rw [smin_def, smax_def, Matrix.minSingularValue_def, ← Matrix.singularValue_def]
  exact Matrix.singularValue_antitone A (Nat.zero_le _)

/-- Inverse condition number $\kappa^{-1}(A) := \underaccent{\bar}{\sigma}(A) / \bar\sigma(A)$. -/
@[expose]
noncomputable def invCond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  smin A / smax A

theorem invCond_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    invCond A = smin A / smax A := rfl

@[simp]
theorem invCond_zero {m n : ℕ} : invCond (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [invCond]

theorem invCond_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ invCond A :=
  div_nonneg (smin_nonneg A) (smax_nonneg A)

theorem invCond_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : invCond A ≤ 1 := by
  rw [invCond_def]
  exact div_le_one_of_le₀ (smin_le_smax A) (smax_nonneg A)

theorem invCond_mul_smax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    invCond A * smax A = smin A := by
  rw [invCond_def]
  by_cases h : smax A = 0
  · have hsmin : smin A = 0 := le_antisymm (h ▸ smin_le_smax A) (smin_nonneg A)
    simp [h, hsmin]
  · exact div_mul_cancel₀ _ h

/-- Recursive rollout helper indexed by `k : ℕ`. -/
@[expose]
def rolloutAux {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (u : ActionTraj T K) : ℕ → EuclideanSpace ℝ (Fin D)
  | 0 => x₀
  | k + 1 => if hk : k < T then f (rolloutAux x₀ f u k) (u ⟨k, hk⟩) else x₀

/-- Deterministic rollout sequence $x_{0:T}$ generated by $x_{t+1} = f(x_t, u_t)$. -/
@[expose]
def rollout {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (u : ActionTraj T K) (t : Fin (T + 1)) : EuclideanSpace ℝ (Fin D) :=
  rolloutAux x₀ f u t.val

@[simp]
theorem rollout_zero {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (u : ActionTraj T K) :
    rollout x₀ f u 0 = x₀ := rfl

@[simp]
theorem rollout_succ {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (u : ActionTraj T K) (t : Fin T) :
    rollout x₀ f u t.succ = f (rollout x₀ f u t.castSucc) (u t) := by
  simp [rollout, rolloutAux, t.isLt]

/-- Value function $v_t(x_t; u_{t:T-1}) = \sum_{\tau=t}^{T-1} r(x_\tau, u_\tau) + r_T(x_T)$
defined along a rollout starting from $x_0$. -/
@[expose]
def valueFrom {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (t : Fin (T + 1)) : ℝ :=
  (∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t.val ≤ τ.val),
    r (rollout x₀ f u τ.castSucc) (u τ)) + rT (rollout x₀ f u (Fin.last T))

theorem valueFrom_def {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (t : Fin (T + 1)) :
    valueFrom x₀ f r rT u t =
      (∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t.val ≤ τ.val),
        r (rollout x₀ f u τ.castSucc) (u τ)) + rT (rollout x₀ f u (Fin.last T)) := rfl

@[simp]
theorem valueFrom_last {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) :
    valueFrom x₀ f r rT u (Fin.last T) = rT (rollout x₀ f u (Fin.last T)) := by
  have hempty : Finset.univ.filter (fun τ : Fin T ↦ T ≤ τ.val) = ∅ := by
    ext τ
    simp [Nat.not_le.mpr τ.isLt]
  simp [valueFrom_def, hempty]

/-- Total return $J(u_{0:T-1}) = v_0(x_0; u_{0:T-1}) = \sum_{t=0}^{T-1} r(x_t, u_t) + r_T(x_T)$. -/
@[expose]
def totalReturn {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) : ℝ :=
  (∑ t : Fin T, r (rollout x₀ f u t.castSucc) (u t)) + rT (rollout x₀ f u (Fin.last T))

theorem totalReturn_def {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) :
    totalReturn x₀ f r rT u =
      (∑ t : Fin T, r (rollout x₀ f u t.castSucc) (u t)) + rT (rollout x₀ f u (Fin.last T)) := rfl

theorem totalReturn_eq_valueFrom_zero {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) :
    totalReturn x₀ f r rT u = valueFrom x₀ f r rT u 0 := by
  simp [totalReturn_def, valueFrom_def]

/-- Euclidean gradient $\nabla \varphi(y) \in \mathbb R^n$ of a scalar function
$\varphi : \mathbb R^n \to \mathbb R$. -/
@[expose]
noncomputable def gradMap {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient φ y

theorem gradMap_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    gradMap φ y = gradient φ y := rfl

/-- Jacobian transpose matrix $(\nabla_y g(y))_{i, j} := \frac{\partial g_j}{\partial y_i}(y)
\in \mathbb R^{n \times m}$ of a map $g : \mathbb R^n \to \mathbb R^m$. -/
@[expose]
noncomputable def jacobianTranspose {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j ↦ ((fderiv ℝ g y) (EuclideanSpace.single i 1)).ofLp j

theorem jacobianTranspose_apply {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    jacobianTranspose g y i j = ((fderiv ℝ g y) (EuclideanSpace.single i 1)).ofLp j := rfl

/-- Backward recursion helper for exact costates indexed by steps remaining `m = T - t`. -/
@[expose]
noncomputable def exactCostateSteps {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) : ℕ → EuclideanSpace ℝ (Fin D)
  | 0 => gradMap rT (rollout x₀ f u (Fin.last T))
  | m + 1 =>
    if h : T - (m + 1) < T then
      let tFin : Fin T := ⟨T - (m + 1), h⟩
      let x := rollout x₀ f u tFin.castSucc
      gradMap (fun z ↦ r z (u tFin)) x +
        (jacobianTranspose (fun z ↦ f z (u tFin)) x).toEuclideanLin
          (exactCostateSteps x₀ f r rT u m)
    else 0

/-- Exact Pontryagin costates $\lambda_{0:T}$ along a rollout, computed backward from
$\lambda_T = \nabla r_T(x_T)$ via $\lambda_t = \nabla_x r(x_t, u_t) + \nabla_x f(x_t, u_t)
\lambda_{t+1}$. -/
@[expose]
noncomputable def exactCostate {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (t : Fin (T + 1)) : EuclideanSpace ℝ (Fin D) :=
  exactCostateSteps x₀ f r rT u (T - t.val)

@[simp]
theorem exactCostate_last {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) :
    exactCostate x₀ f r rT u (Fin.last T) = gradMap rT (rollout x₀ f u (Fin.last T)) := by
  simp [exactCostate, exactCostateSteps]

theorem exactCostate_castSucc {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (t : Fin T) :
    exactCostate x₀ f r rT u t.castSucc =
      gradMap (fun z ↦ r z (u t)) (rollout x₀ f u t.castSucc) +
        (jacobianTranspose (fun z ↦ f z (u t)) (rollout x₀ f u t.castSucc)).toEuclideanLin
          (exactCostate x₀ f r rT u t.succ) := by
  have hsub : T - t.castSucc.val = (T - t.succ.val) + 1 := by simp; omega
  have ht_eq : T - ((T - t.succ.val) + 1) = t.val := by simp; omega
  simp only [exactCostate, hsub, exactCostateSteps]
  split_ifs with h
  · have hfin : (⟨T - (T - t.succ.val + 1), h⟩ : Fin T) = t := Fin.ext ht_eq
    rw [hfin]
  · omega

/-- Exact Pontryagin gradient $\nabla_{u_t} J(u_{0:T-1}) = \nabla_u r(x_t, u_t) +
\nabla_u f(x_t, u_t) \lambda_{t+1}$. -/
@[expose]
noncomputable def pontryaginActionGrad {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (t : Fin T) : EuclideanSpace ℝ (Fin K) :=
  let x := rollout x₀ f u t.castSucc
  gradMap (fun v ↦ r x v) (u t) +
    (jacobianTranspose (fun v ↦ f x v) (u t)).toEuclideanLin
      (exactCostate x₀ f r rT u t.succ)

theorem pontryaginActionGrad_def {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (t : Fin T) :
    pontryaginActionGrad x₀ f r rT u t =
      gradMap (fun v ↦ r (rollout x₀ f u t.castSucc) v) (u t) +
        (jacobianTranspose (fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t)).toEuclideanLin
          (exactCostate x₀ f r rT u t.succ) := rfl

/-- Backward recursion helper for approximate costates indexed by steps remaining `m = T - t`. -/
@[expose]
noncomputable def approxCostateSteps {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (A : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (u : ActionTraj T K) : ℕ → EuclideanSpace ℝ (Fin D)
  | 0 => gradMap rT (rollout x₀ f u (Fin.last T))
  | m + 1 =>
    if h : T - (m + 1) < T then
      let tFin : Fin T := ⟨T - (m + 1), h⟩
      let x := rollout x₀ f u tFin.castSucc
      gradMap (fun z ↦ r z (u tFin)) x +
        (A tFin).toEuclideanLin (approxCostateSteps x₀ f r rT A u m)
    else 0

/-- Approximate backward costates $\tilde\lambda_{0:T}$ generated from Jacobian estimates
$A_{0:T-1}$ via $\tilde\lambda_T = \nabla r_T(x_T)$ and
$\tilde\lambda_t = \nabla_x r(x_t, u_t) + A_t \tilde\lambda_{t+1}$. -/
@[expose]
noncomputable def approxCostate {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (A : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (u : ActionTraj T K) (t : Fin (T + 1)) : EuclideanSpace ℝ (Fin D) :=
  approxCostateSteps x₀ f r rT A u (T - t.val)

@[simp]
theorem approxCostate_last {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (A : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (u : ActionTraj T K) :
    approxCostate x₀ f r rT A u (Fin.last T) = gradMap rT (rollout x₀ f u (Fin.last T)) := by
  simp [approxCostate, approxCostateSteps]

theorem approxCostate_castSucc {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (A : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (u : ActionTraj T K) (t : Fin T) :
    approxCostate x₀ f r rT A u t.castSucc =
      gradMap (fun z ↦ r z (u t)) (rollout x₀ f u t.castSucc) +
        (A t).toEuclideanLin (approxCostate x₀ f r rT A u t.succ) := by
  have hsub : T - t.castSucc.val = (T - t.succ.val) + 1 := by simp; omega
  have ht_eq : T - ((T - t.succ.val) + 1) = t.val := by simp; omega
  simp only [approxCostate, hsub, approxCostateSteps]
  split_ifs with h
  · have hfin : (⟨T - (T - t.succ.val + 1), h⟩ : Fin T) = t := Fin.ext ht_eq
    rw [hfin]
  · omega

/-- Approximate policy gradient $g_t = \nabla_u r(x_t, u_t) + B_t \tilde\lambda_{t+1}$. -/
@[expose]
noncomputable def approxGrad {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (A : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (B : Fin T → Matrix (Fin K) (Fin D) ℝ)
    (u : ActionTraj T K) (t : Fin T) : EuclideanSpace ℝ (Fin K) :=
  let x := rollout x₀ f u t.castSucc
  gradMap (fun v ↦ r x v) (u t) +
    (B t).toEuclideanLin (approxCostate x₀ f r rT A u t.succ)

theorem approxGrad_def {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (A : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (B : Fin T → Matrix (Fin K) (Fin D) ℝ)
    (u : ActionTraj T K) (t : Fin T) :
    approxGrad x₀ f r rT A B u t =
      gradMap (fun v ↦ r (rollout x₀ f u t.castSucc) v) (u t) +
        (B t).toEuclideanLin (approxCostate x₀ f r rT A u t.succ) := rfl

/-- Iterates $(u^{(k)})_{k \in \mathbb N}$ of open-loop reinforcement learning:
$u_t^{(k+1)} = u_t^{(k)} + \eta g_t^{(k)}$ using Jacobian estimates $(A^{(k)}, B^{(k)})$. -/
@[expose]
noncomputable def pontryaginIterates {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (AEst : ℕ → Fin T → Matrix (Fin D) (Fin D) ℝ)
    (BEst : ℕ → Fin T → Matrix (Fin K) (Fin D) ℝ)
    (η : ℝ) (u₀ : ActionTraj T K) : ℕ → ActionTraj T K
  | 0 => u₀
  | k + 1 =>
    let uk := pontryaginIterates x₀ f r rT AEst BEst η u₀ k
    fun t ↦ uk t + η • approxGrad x₀ f r rT (AEst k) (BEst k) uk t

@[simp]
theorem pontryaginIterates_zero {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (AEst : ℕ → Fin T → Matrix (Fin D) (Fin D) ℝ)
    (BEst : ℕ → Fin T → Matrix (Fin K) (Fin D) ℝ)
    (η : ℝ) (u₀ : ActionTraj T K) :
    pontryaginIterates x₀ f r rT AEst BEst η u₀ 0 = u₀ := rfl

@[simp]
theorem pontryaginIterates_succ {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (AEst : ℕ → Fin T → Matrix (Fin D) (Fin D) ℝ)
    (BEst : ℕ → Fin T → Matrix (Fin K) (Fin D) ℝ)
    (η : ℝ) (u₀ : ActionTraj T K) (k : ℕ) (t : Fin T) :
    pontryaginIterates x₀ f r rT AEst BEst η u₀ (k + 1) t =
      pontryaginIterates x₀ f r rT AEst BEst η u₀ k t +
        η • approxGrad x₀ f r rT (AEst k) (BEst k)
          (pontryaginIterates x₀ f r rT AEst BEst η u₀ k) t := rfl

/-- Zero running reward condition: all running rewards vanish
($r(x, u) = 0$). -/
def ZeroRunningReward {D K : ℕ}
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ) : Prop :=
  ∀ x u, r x u = 0

theorem zeroRunningReward_iff {D K : ℕ}
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ) :
    ZeroRunningReward r ↔ ∀ x u, r x u = 0 := Iff.rfl

/-- Relative Jacobian approximation error bounds along a trajectory
$u_{0:T-1}$ with parameters $\gamma, \zeta > 0$ satisfying $\gamma + \zeta + \gamma \zeta < 1$. -/
def JacobianErrorBound {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (A : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (B : Fin T → Matrix (Fin K) (Fin D) ℝ)
    (u : ActionTraj T K) (γ ζ : ℝ) : Prop :=
  0 < γ ∧ 0 < ζ ∧ γ + ζ + γ * ζ < 1 ∧
  (∀ (t : Fin T) (s : ℕ) (hs1 : 1 ≤ s) (hts : t.val + s < T),
    let ts : Fin T := ⟨t.val + s, hts⟩
    let dfx := fun τ : Fin T ↦
      jacobianTranspose (fun z ↦ f z (u τ)) (rollout x₀ f u τ.castSucc)
    let dfu := jacobianTranspose (fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t)
    smax (A ts - dfx ts) ≤
      (γ / (3 : ℝ) ^ s) * invCond dfu *
        (∏ i ∈ (Finset.Ico 1 s).attach,
          invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩)) *
        smin (dfx ts)) ∧
  (∀ t : Fin T,
    let dfu := jacobianTranspose (fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t)
    smax (B t - dfu) ≤ ζ * smin dfu)

theorem jacobianErrorBound_iff {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (A : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (B : Fin T → Matrix (Fin K) (Fin D) ℝ)
    (u : ActionTraj T K) (γ ζ : ℝ) :
    JacobianErrorBound x₀ f A B u γ ζ ↔
      0 < γ ∧ 0 < ζ ∧ γ + ζ + γ * ζ < 1 ∧
      (∀ (t : Fin T) (s : ℕ) (_hs1 : 1 ≤ s) (hts : t.val + s < T),
        let ts : Fin T := ⟨t.val + s, hts⟩
        let dfx := fun τ : Fin T ↦
          jacobianTranspose (fun z ↦ f z (u τ)) (rollout x₀ f u τ.castSucc)
        let dfu := jacobianTranspose (fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t)
        smax (A ts - dfx ts) ≤
          (γ / (3 : ℝ) ^ s) * invCond dfu *
            (∏ i ∈ (Finset.Ico 1 s).attach,
              invCond (dfx ⟨t.val + i.1, by have hi := (Finset.mem_Ico.mp i.2).2; omega⟩)) *
            smin (dfx ts)) ∧
      (∀ t : Fin T,
        let dfu := jacobianTranspose (fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t)
        smax (B t - dfu) ≤ ζ * smin dfu) := Iff.rfl

/-- Objective $L$-smoothness: $L$-smoothness of the total return objective
$J$ on the trajectory Hilbert space $(\mathbb R^K)^T$ with $L > 0$. -/
def SmoothObjective {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : ℝ) : Prop :=
  0 < L ∧
  TauCeti.HasLipschitzGrad L
    (fun u : ActionTrajHilbert T K ↦ -totalReturn x₀ f r rT (fun t ↦ u.ofLp t))
    (fun u : ActionTrajHilbert T K ↦
      WithLp.toLp 2 (fun t ↦ -pontryaginActionGrad x₀ f r rT (fun τ ↦ u.ofLp τ) t))

theorem smoothObjective_iff {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : ℝ) :
    SmoothObjective (T := T) x₀ f r rT L ↔
      0 < L ∧
      TauCeti.HasLipschitzGrad L
        (fun u : ActionTrajHilbert T K ↦ -totalReturn x₀ f r rT (fun t ↦ u.ofLp t))
        (fun u : ActionTrajHilbert T K ↦
          WithLp.toLp 2 (fun t ↦ -pontryaginActionGrad x₀ f r rT (fun τ ↦ u.ofLp τ) t)) :=
  Iff.rfl

/-- Coordinate-wise $L$-smoothness of $\nabla_{u_t} J$ (literal form in `\label{ass:smooth}`),
which implies joint `SmoothObjective` on the trajectory Hilbert space. -/
def ComponentwiseSmoothObjective {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : ℝ) : Prop :=
  0 < L ∧
  (∀ u : ActionTrajHilbert T K,
    HasFDerivAt (fun v : ActionTrajHilbert T K ↦ totalReturn x₀ f r rT (fun t ↦ v.ofLp t))
      (innerSL ℝ (WithLp.toLp 2 (fun t ↦ pontryaginActionGrad x₀ f r rT (fun τ ↦ u.ofLp τ) t)))
      u) ∧
  (∀ (uA uB : ActionTraj T K) (t : Fin T),
    ‖pontryaginActionGrad x₀ f r rT uA t - pontryaginActionGrad x₀ f r rT uB t‖ ≤
      L * ‖uA t - uB t‖)

theorem componentwiseSmoothObjective_iff {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : ℝ) :
    ComponentwiseSmoothObjective (T := T) x₀ f r rT L ↔
      0 < L ∧
      (∀ u : ActionTrajHilbert T K,
        HasFDerivAt (fun v : ActionTrajHilbert T K ↦ totalReturn x₀ f r rT (fun t ↦ v.ofLp t))
          (innerSL ℝ
            (WithLp.toLp 2 (fun t ↦ pontryaginActionGrad x₀ f r rT (fun τ ↦ u.ofLp τ) t)))
          u) ∧
      (∀ (uA uB : ActionTraj T K) (t : Fin T),
        ‖pontryaginActionGrad x₀ f r rT uA t - pontryaginActionGrad x₀ f r rT uB t‖ ≤
          L * ‖uA t - uB t‖) := Iff.rfl

/-- Component-wise $L$-smoothness implies joint $L$-smoothness on $(\mathbb R^K)^T$. -/
theorem ComponentwiseSmoothObjective.toSmoothObjective {T D K : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D)}
    {r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ}
    {rT : EuclideanSpace ℝ (Fin D) → ℝ} {L : ℝ}
    (h : ComponentwiseSmoothObjective (T := T) x₀ f r rT L) :
    SmoothObjective (T := T) x₀ f r rT L := by
  refine ⟨h.1, (TauCeti.hasLipschitzGrad_iff).2 ⟨le_of_lt h.1, ?_, ?_⟩⟩
  · intro u
    have hd := (h.2.1 u).neg
    have hneg :
        (WithLp.toLp 2 (fun t ↦ -pontryaginActionGrad x₀ f r rT (fun τ ↦ u.ofLp τ) t)) =
          -(WithLp.toLp 2 (fun t ↦ pontryaginActionGrad x₀ f r rT (fun τ ↦ u.ofLp τ) t)) := by
      ext; simp
    rw [hneg, map_neg]
    exact hd
  · intro uA uB
    have hsq :
        ‖WithLp.toLp 2 (fun t ↦ -pontryaginActionGrad x₀ f r rT (fun τ ↦ uA.ofLp τ) t) -
          WithLp.toLp 2 (fun t ↦ -pontryaginActionGrad x₀ f r rT (fun τ ↦ uB.ofLp τ) t)‖ ^ 2 ≤
          (L * ‖uA - uB‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have ht := h.2.2 (fun τ ↦ uA.ofLp τ) (fun τ ↦ uB.ofLp τ) t
      simp only [PiLp.sub_apply, neg_sub_neg] at ht ⊢
      rw [norm_sub_rev]
      nlinarith [norm_nonneg (pontryaginActionGrad x₀ f r rT (fun τ ↦ uA.ofLp τ) t -
        pontryaginActionGrad x₀ f r rT (fun τ ↦ uB.ofLp τ) t), norm_nonneg (uA.ofLp t - uB.ofLp t)]
    have hnonneg : 0 ≤ L * ‖uA - uB‖ := mul_nonneg (le_of_lt h.1) (norm_nonneg _)
    nlinarith [norm_nonneg
      (WithLp.toLp 2 (fun t ↦ -pontryaginActionGrad x₀ f r rT (fun τ ↦ uA.ofLp τ) t) -
        WithLp.toLp 2 (fun t ↦ -pontryaginActionGrad x₀ f r rT (fun τ ↦ uB.ofLp τ) t))]

end Papers.arxiv_2405_18100
