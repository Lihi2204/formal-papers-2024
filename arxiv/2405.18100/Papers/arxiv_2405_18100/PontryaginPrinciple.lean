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

public import Papers.arxiv_2405_18100.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Pontryagin's Principle, State Augmentation, Backpropagation, and RLS Stability

Formalization of the dynamic programming recursion, state augmentation reduction for zero running
rewards, Lagrange multiplier and backpropagation derivations of Pontryagin's principle, model-based
planning equivalence, and Recursive Least Squares (RLS) precision matrix closed forms and
invertibility, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_18100.valueFrom_castSucc`: one-step dynamic programming recursion for $v_t$.
- `Papers.arxiv_2405_18100.augmentedInitState`, `Papers.arxiv_2405_18100.augmentedDynamics`,
  `Papers.arxiv_2405_18100.augmentedZeroRunningReward`,
  `Papers.arxiv_2405_18100.augmentedTerminalReward`,
  `Papers.arxiv_2405_18100.totalReturn_augmented_eq`: state-augmentation reduction to zero
  running rewards.
- `Papers.arxiv_2405_18100.trajectoryLagrangian`,
  `Papers.arxiv_2405_18100.lagrangian_stationarity_iff_pontryagin`: Lagrange multiplier
  derivation of Pontryagin's costate and action gradient equations.
- `Papers.arxiv_2405_18100.jacobianTranspose_comp`, `Papers.arxiv_2405_18100.gradMap_comp`,
  `Papers.arxiv_2405_18100.gradMap_totalReturn_update`,
  `Papers.arxiv_2405_18100.gradMap_totalReturn_model_eq_approxGrad`: chain-rule /
  backpropagation derivation of Pontryagin's gradient and equivalence with model-based planning.
- `Papers.arxiv_2405_18100.rlsPrecisionUnreg`, `Papers.arxiv_2405_18100.rlsPrecisionAug`,
  `Papers.arxiv_2405_18100.rlsPrecisionUnreg_eq_sum`,
  `Papers.arxiv_2405_18100.rlsPrecisionAug_eq_sum`,
  `Papers.arxiv_2405_18100.rlsPrecisionAug_posDef`,
  `Papers.arxiv_2405_18100.rlsPrecisionAug_isUnit`: exact closed forms and uniform positive
  definiteness / invertibility of augmented Recursive Least Squares precision matrices.

## Source correspondence

- `main.tex` (`arXiv:2405.18100v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18100

open scoped InnerProductSpace
open Matrix

/-! ### Value Function Recursion -/

private lemma filter_castSucc_eq_insert {T : ℕ} (t : Fin T) :
    Finset.univ.filter (fun τ : Fin T ↦ t.castSucc.val ≤ τ.val) =
      insert t (Finset.univ.filter (fun τ : Fin T ↦ t.succ.val ≤ τ.val)) := by
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_castSucc, Fin.val_succ]
  constructor
  · intro hle
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl (Fin.ext heq.symm)
    · exact Or.inr hlt
  · rintro (rfl | hlt)
    · exact le_rfl
    · exact Nat.le_of_lt hlt

/-- One-step dynamic programming recursion
$v_t(x_t; u_{t:T-1}) = r(x_t, u_t) + v_{t+1}(f(x_t, u_t); u_{t+1:T-1})$. -/
theorem valueFrom_castSucc {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (t : Fin T) :
    valueFrom x₀ f r rT u t.castSucc =
      r (rollout x₀ f u t.castSucc) (u t) + valueFrom x₀ f r rT u t.succ := by
  have hnotmem : t ∉ Finset.univ.filter (fun τ : Fin T ↦ t.succ.val ≤ τ.val) := by
    simp
  rw [valueFrom_def, valueFrom_def, filter_castSucc_eq_insert t,
    Finset.sum_insert hnotmem, add_assoc]

/-! ### State Augmentation Reduction for Assumption 1 -/

/-- Augmented initial state $(x_0, 0) \in \mathbb R^{D+1}$ with initial cumulative reward
$\rho_0 = 0$. -/
def augmentedInitState {D : ℕ} (x₀ : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin (D + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (0 : ℝ) (fun j : Fin D ↦ x₀.ofLp j))

/-- Augmented dynamics $((x, \rho), u) \mapsto (f(x, u), \rho + r(x, u))$ on
$\mathbb R^{D+1}$. -/
def augmentedDynamics {D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (z : EuclideanSpace ℝ (Fin (D + 1))) (u : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin (D + 1)) :=
  let x : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (fun j : Fin D ↦ z.ofLp j.castSucc)
  let ρ : ℝ := z.ofLp (Fin.last D)
  WithLp.toLp 2 (Fin.lastCases (ρ + r x u) (fun j : Fin D ↦ (f x u).ofLp j))

/-- Zero running reward $r'(z, u) = 0$ on the augmented state space $\mathbb R^{D+1}$. -/
def augmentedZeroRunningReward {D K : ℕ} :
    EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin K) → ℝ :=
  fun _ _ ↦ 0

/-- Augmented terminal reward $r'_T(x, \rho) = r_T(x) + \rho$ on $\mathbb R^{D+1}$. -/
def augmentedTerminalReward {D : ℕ} (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : EuclideanSpace ℝ (Fin (D + 1))) : ℝ :=
  rT (WithLp.toLp 2 (fun j : Fin D ↦ z.ofLp j.castSucc)) + z.ofLp (Fin.last D)

/-- The augmented running reward satisfies Assumption 1 (`ZeroRunningReward`). -/
theorem zeroRunningReward_augmented {D K : ℕ} :
    ZeroRunningReward (augmentedZeroRunningReward (D := D) (K := K)) := by
  rw [zeroRunningReward_iff]
  intro _ _
  rfl

/-- Along the augmented rollout, the state component tracks $x_t$ and the auxiliary coordinate
accumulates $\rho_t = \sum_{\tau=0}^{t-1} r(x_\tau, u_\tau)$. -/
theorem rollout_augmented {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (u : ActionTraj T K) (t : Fin (T + 1)) :
    rollout (augmentedInitState x₀) (augmentedDynamics f r) u t =
      WithLp.toLp 2 (Fin.lastCases
        (∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val < t.val),
          r (rollout x₀ f u τ.castSucc) (u τ))
        (fun j : Fin D ↦ (rollout x₀ f u t).ofLp j)) := by
  induction t using Fin.induction with
  | zero =>
    have hempty : Finset.univ.filter (fun τ : Fin T ↦ τ.val < (0 : Fin (T + 1)).val) = ∅ := by
      ext τ
      simp
    rw [hempty]
    simp [rollout_zero, augmentedInitState]
  | succ k ih =>
    rw [rollout_succ, ih]
    simp only [augmentedDynamics, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hfst :
        (WithLp.toLp 2 (fun j : Fin D ↦ (rollout x₀ f u k.castSucc).ofLp j) :
          EuclideanSpace ℝ (Fin D)) = rollout x₀ f u k.castSucc := by
      ext j
      rfl
    rw [hfst]
    have hnotmem : k ∉ Finset.univ.filter (fun τ : Fin T ↦ τ.val < k.castSucc.val) := by
      simp
    have hfilter :
        Finset.univ.filter (fun τ : Fin T ↦ τ.val < k.succ.val) =
          insert k (Finset.univ.filter (fun τ : Fin T ↦ τ.val < k.castSucc.val)) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro hlt
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr hlt'
      · rintro (rfl | hlt')
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt hlt'
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.lastCases_last, hfilter, Finset.sum_insert hnotmem]
      ring
    · simp [rollout_succ]

/-- Total return is preserved identically under state augmentation with zero running rewards. -/
theorem totalReturn_augmented_eq {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) :
    totalReturn (augmentedInitState x₀) (augmentedDynamics f r)
      augmentedZeroRunningReward (augmentedTerminalReward rT) u =
      totalReturn x₀ f r rT u := by
  have huniv : Finset.univ.filter (fun τ : Fin T ↦ τ.val < (Fin.last T).val) = Finset.univ := by
    ext τ
    simp
  rw [totalReturn_def, totalReturn_def]
  simp only [augmentedZeroRunningReward, Finset.sum_const_zero, zero_add,
    augmentedTerminalReward, rollout_augmented, huniv, WithLp.ofLp_toLp,
    Fin.lastCases_castSucc, Fin.lastCases_last]
  have hlast :
      (WithLp.toLp 2 (fun j : Fin D ↦ (rollout x₀ f u (Fin.last T)).ofLp j) :
        EuclideanSpace ℝ (Fin D)) = rollout x₀ f u (Fin.last T) := by
    ext j
    rfl
  rw [hlast, add_comm]

/-! ### Calculus Helpers for Euclidean Gradients and Jacobians -/

private lemma hasGradientAt_gradMap {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ y) :
    HasGradientAt φ (gradMap φ y) y := by
  rw [gradMap_def]
  exact hφ.hasGradientAt

private lemma fderiv_eq_innerSL_gradMap {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ y) :
    fderiv ℝ φ y = innerSL ℝ (gradMap φ y) := by
  have hg := (hasGradientAt_iff_hasFDerivAt).mp (hasGradientAt_gradMap hφ)
  ext v
  have hv := ContinuousLinearMap.ext_iff.mp hg.fderiv v
  simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using hv

private lemma gradMap_apply_coord {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ y) (i : Fin n) :
    (gradMap φ y).ofLp i = (fderiv ℝ φ y) (EuclideanSpace.single i 1) := by
  rw [fderiv_eq_innerSL_gradMap hφ, innerSL_apply_apply]
  have hsingle :
      ⟪gradMap φ y, EuclideanSpace.single i 1⟫_ℝ = (gradMap φ y).ofLp i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [EuclideanSpace.single, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact hsingle.symm

private lemma gradMap_const {n : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gradMap (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) y = 0 := by
  have h : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) 0 y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa using hasFDerivAt_const c y
  rw [gradMap_def]
  exact h.gradient

private lemma gradMap_add {n : ℕ} {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) :
    gradMap (fun z ↦ φ z + ψ z) y = gradMap φ y + gradMap ψ y := by
  have h : HasGradientAt (fun z ↦ φ z + ψ z) (gradMap φ y + gradMap ψ y) y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact ((hasGradientAt_iff_hasFDerivAt).mp (hasGradientAt_gradMap hφ)).add
      ((hasGradientAt_iff_hasFDerivAt).mp (hasGradientAt_gradMap hψ))
  rw [gradMap_def]
  exact h.gradient

private lemma gradMap_sub {n : ℕ} {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) :
    gradMap (fun z ↦ φ z - ψ z) y = gradMap φ y - gradMap ψ y := by
  have h : HasGradientAt (fun z ↦ φ z - ψ z) (gradMap φ y - gradMap ψ y) y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact ((hasGradientAt_iff_hasFDerivAt).mp (hasGradientAt_gradMap hφ)).sub
      ((hasGradientAt_iff_hasFDerivAt).mp (hasGradientAt_gradMap hψ))
  rw [gradMap_def]
  exact h.gradient

private lemma innerSL_eq_toDual {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    (innerSL ℝ w : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w := by
  ext z
  simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]

private lemma gradMap_inner_left {n : ℕ} (w y : EuclideanSpace ℝ (Fin n)) :
    gradMap (fun z ↦ ⟪w, z⟫_ℝ) y = w := by
  have h : HasGradientAt (fun z ↦ ⟪w, z⟫_ℝ) w y := by
    rw [hasGradientAt_iff_hasFDerivAt, ← innerSL_eq_toDual]
    exact (innerSL ℝ w).hasFDerivAt (x := y)
  rw [gradMap_def]
  exact h.gradient

private lemma gradMap_inner_const_comp {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g y)
    (w : EuclideanSpace ℝ (Fin m)) :
    gradMap (fun z ↦ ⟪w, g z⟫_ℝ) y =
      (jacobianTranspose g y).toEuclideanLin w := by
  have hcomp : DifferentiableAt ℝ (fun z ↦ ⟪w, g z⟫_ℝ) y :=
    ((innerSL ℝ w).differentiableAt).comp y hg
  have hfd :
      HasFDerivAt (fun z ↦ ⟪w, g z⟫_ℝ) ((innerSL ℝ w).comp (fderiv ℝ g y)) y :=
    ((innerSL ℝ w).hasFDerivAt).comp y hg.hasFDerivAt
  ext i
  rw [gradMap_apply_coord hcomp i, hfd.fderiv, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, PiLp.inner_apply]
  change ∑ j : Fin m, ((fderiv ℝ g y) (EuclideanSpace.single i 1)).ofLp j * w.ofLp j =
    (Matrix.toLpLin 2 2 (jacobianTranspose g y) w).ofLp i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.row_apply, jacobianTranspose_apply, mul_comm]

/-! ### Lagrange Multiplier Derivation of Pontryagin's Principle -/

/-- Trajectory Lagrangian
$L(x_{0:T}, u_{0:T-1}, \lambda_{1:T}) = \sum_{t=0}^{T-1} (r(x_t, u_t) +
\langle \lambda_{t+1}, f(x_t, u_t) - x_{t+1}\rangle) + r_T(x_T)$. -/
@[expose]
noncomputable def trajectoryLagrangian {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : StateTraj T D) (u : ActionTraj T K)
    (lam : Fin T → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ t : Fin T, (r (x t.castSucc) (u t) + ⟪lam t, f (x t.castSucc) (u t) - x t.succ⟫_ℝ)) +
    rT (x (Fin.last T))

theorem trajectoryLagrangian_def {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : StateTraj T D) (u : ActionTraj T K)
    (lam : Fin T → EuclideanSpace ℝ (Fin D)) :
    trajectoryLagrangian f r rT x u lam =
      (∑ t : Fin T, (r (x t.castSucc) (u t) + ⟪lam t, f (x t.castSucc) (u t) - x t.succ⟫_ℝ)) +
        rT (x (Fin.last T)) := rfl

/-- Partial gradient of the trajectory Lagrangian with respect to the multiplier $\lambda_{t+1}$
recovers the dynamics residual $f(x_t, u_t) - x_{t+1}$. -/
theorem gradMap_trajectoryLagrangian_multiplier {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : StateTraj T D) (u : ActionTraj T K)
    (lam : Fin T → EuclideanSpace ℝ (Fin D)) (t : Fin T) :
    gradMap (fun μ ↦ trajectoryLagrangian f r rT x u (Function.update lam t μ)) (lam t) =
      f (x t.castSucc) (u t) - x t.succ := by
  classical
  let c : ℝ :=
    (∑ s ∈ Finset.univ.erase t,
      (r (x s.castSucc) (u s) + ⟪lam s, f (x s.castSucc) (u s) - x s.succ⟫_ℝ)) +
      r (x t.castSucc) (u t) + rT (x (Fin.last T))
  have hlag :
      (fun μ ↦ trajectoryLagrangian f r rT x u (Function.update lam t μ)) =
        (fun μ ↦ c + ⟪f (x t.castSucc) (u t) - x t.succ, μ⟫_ℝ) := by
    ext μ
    rw [trajectoryLagrangian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]
    have herase :
        ∑ s ∈ Finset.univ.erase t,
          (r (x s.castSucc) (u s) +
            ⟪Function.update lam t μ s, f (x s.castSucc) (u s) - x s.succ⟫_ℝ) =
        ∑ s ∈ Finset.univ.erase t,
          (r (x s.castSucc) (u s) + ⟪lam s, f (x s.castSucc) (u s) - x s.succ⟫_ℝ) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [herase, Function.update_self, real_inner_comm]
    dsimp only [c]
    ring
  have hinner_diff :
      DifferentiableAt ℝ (fun μ ↦ ⟪f (x t.castSucc) (u t) - x t.succ, μ⟫_ℝ) (lam t) :=
    (innerSL ℝ (f (x t.castSucc) (u t) - x t.succ)).differentiableAt
  rw [hlag]
  exact (gradMap_add (differentiableAt_const c) hinner_diff).trans
    (by rw [gradMap_const, zero_add, gradMap_inner_left])

/-- Partial gradient of the trajectory Lagrangian with respect to the terminal state $x_T$
yields $\nabla r_T(x_T) - \lambda_T$. -/
theorem gradMap_trajectoryLagrangian_stateLast {T D K : ℕ} (hT : 0 < T)
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : StateTraj T D) (u : ActionTraj T K)
    (lam : Fin T → EuclideanSpace ℝ (Fin D))
    (hrT : DifferentiableAt ℝ rT (x (Fin.last T))) :
    gradMap (fun z ↦ trajectoryLagrangian f r rT (Function.update x (Fin.last T) z) u lam)
        (x (Fin.last T)) =
      gradMap rT (x (Fin.last T)) - lam ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩ := by
  classical
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
  have htLast_succ : tLast.succ = Fin.last T := by
    ext
    simp [tLast]
    omega
  let c : ℝ :=
    (∑ s ∈ Finset.univ.erase tLast,
      (r (x s.castSucc) (u s) + ⟪lam s, f (x s.castSucc) (u s) - x s.succ⟫_ℝ)) +
      r (x tLast.castSucc) (u tLast) + ⟪lam tLast, f (x tLast.castSucc) (u tLast)⟫_ℝ
  have hlag :
      (fun z ↦ trajectoryLagrangian f r rT (Function.update x (Fin.last T) z) u lam) =
        (fun z ↦ c + (rT z - ⟪lam tLast, z⟫_ℝ)) := by
    ext z
    rw [trajectoryLagrangian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ tLast)]
    have herase :
        ∑ s ∈ Finset.univ.erase tLast,
          (r (Function.update x (Fin.last T) z s.castSucc) (u s) +
            ⟪lam s, f (Function.update x (Fin.last T) z s.castSucc) (u s) -
              Function.update x (Fin.last T) z s.succ⟫_ℝ) =
        ∑ s ∈ Finset.univ.erase tLast,
          (r (x s.castSucc) (u s) + ⟪lam s, f (x s.castSucc) (u s) - x s.succ⟫_ℝ) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hcast : s.castSucc ≠ Fin.last T := by
        intro heq
        have := congr_arg Fin.val heq
        simp at this
        omega
      have hsucc : s.succ ≠ Fin.last T := by
        intro heq
        apply Finset.ne_of_mem_erase hs
        ext
        have := congr_arg Fin.val heq
        simp [tLast] at this ⊢
        omega
      rw [Function.update_of_ne hcast, Function.update_of_ne hsucc]
    have htLast_cast : tLast.castSucc ≠ Fin.last T := by
      intro heq
      have := congr_arg Fin.val heq
      simp at this
      omega
    rw [herase, Function.update_of_ne htLast_cast, htLast_succ,
      Function.update_self (f := x), inner_sub_right]
    dsimp only [c]
    ring
  have hdiff_inner : DifferentiableAt ℝ (fun z ↦ ⟪lam tLast, z⟫_ℝ) (x (Fin.last T)) :=
    (innerSL ℝ (lam tLast)).differentiableAt
  have hdiff_tail :
      DifferentiableAt ℝ (fun z ↦ rT z - ⟪lam tLast, z⟫_ℝ) (x (Fin.last T)) :=
    hrT.sub hdiff_inner
  rw [hlag]
  refine (gradMap_add (differentiableAt_const c) hdiff_tail).trans ?_
  rw [gradMap_const, zero_add]
  have hsub := gradMap_sub hrT hdiff_inner
  rw [gradMap_inner_left] at hsub
  exact hsub

/-- Partial gradient of the trajectory Lagrangian with respect to an intermediate state $x_{t+1}$
($t + 1 < T$) yields $\nabla_x r(x_{t+1}, u_{t+1}) + \nabla_x f(x_{t+1}, u_{t+1}) \lambda_{t+2} -
\lambda_{t+1}$. -/
theorem gradMap_trajectoryLagrangian_stateSucc {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : StateTraj T D) (u : ActionTraj T K)
    (lam : Fin T → EuclideanSpace ℝ (Fin D))
    (t : Fin T) (ht : t.val + 1 < T)
    (hf : DifferentiableAt ℝ (fun z ↦ f z (u ⟨t.val + 1, ht⟩)) (x t.succ))
    (hr : DifferentiableAt ℝ (fun z ↦ r z (u ⟨t.val + 1, ht⟩)) (x t.succ)) :
    gradMap (fun z ↦ trajectoryLagrangian f r rT (Function.update x t.succ z) u lam) (x t.succ) =
      gradMap (fun z ↦ r z (u ⟨t.val + 1, ht⟩)) (x t.succ) +
        (jacobianTranspose (fun z ↦ f z (u ⟨t.val + 1, ht⟩)) (x t.succ)).toEuclideanLin
          (lam ⟨t.val + 1, ht⟩) -
        lam t := by
  classical
  let tNext : Fin T := ⟨t.val + 1, ht⟩
  have htNext_cast : tNext.castSucc = t.succ := by
    ext
    simp [tNext]
  have hne_t : tNext ≠ t := by
    intro heq
    have := congr_arg Fin.val heq
    simp [tNext] at this
  have hlast_ne : Fin.last T ≠ t.succ := by
    intro heq
    have := congr_arg Fin.val heq
    simp at this
    omega
  let c : ℝ :=
    (∑ s ∈ (Finset.univ.erase t).erase tNext,
      (r (x s.castSucc) (u s) + ⟪lam s, f (x s.castSucc) (u s) - x s.succ⟫_ℝ)) +
      r (x t.castSucc) (u t) + ⟪lam t, f (x t.castSucc) (u t)⟫_ℝ -
      ⟪lam tNext, x tNext.succ⟫_ℝ + rT (x (Fin.last T))
  have hlag :
      (fun z ↦ trajectoryLagrangian f r rT (Function.update x t.succ z) u lam) =
        (fun z ↦ c + ((r z (u tNext) + ⟪lam tNext, f z (u tNext)⟫_ℝ) - ⟪lam t, z⟫_ℝ)) := by
    ext z
    rw [trajectoryLagrangian_def]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]
    rw [← Finset.add_sum_erase (Finset.univ.erase t) _
      (Finset.mem_erase.mpr ⟨hne_t, Finset.mem_univ tNext⟩)]
    have herase :
        ∑ s ∈ (Finset.univ.erase t).erase tNext,
          (r (Function.update x t.succ z s.castSucc) (u s) +
            ⟪lam s, f (Function.update x t.succ z s.castSucc) (u s) -
              Function.update x t.succ z s.succ⟫_ℝ) =
        ∑ s ∈ (Finset.univ.erase t).erase tNext,
          (r (x s.castSucc) (u s) + ⟪lam s, f (x s.castSucc) (u s) - x s.succ⟫_ℝ) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs1 : s ≠ tNext := Finset.ne_of_mem_erase hs
      have hs2 : s ≠ t := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
      have hcast : s.castSucc ≠ t.succ := by
        intro heq
        apply hs1
        have := congr_arg Fin.val heq
        simp only [Fin.val_castSucc] at this
        exact Fin.ext this
      have hsucc : s.succ ≠ t.succ := by
        intro heq
        apply hs2
        exact Fin.succ_inj.mp heq
      rw [Function.update_of_ne hcast, Function.update_of_ne hsucc]
    have ht_cast : t.castSucc ≠ t.succ := by
      intro heq
      have := congr_arg Fin.val heq
      simp at this
    have htNext_succ : tNext.succ ≠ t.succ := by
      intro heq
      have := congr_arg Fin.val heq
      simp [tNext] at this
    rw [herase, Function.update_of_ne hlast_ne, Function.update_of_ne ht_cast,
      Function.update_self, htNext_cast, Function.update_self, Function.update_of_ne htNext_succ,
      inner_sub_right, inner_sub_right]
    dsimp only [c]
    ring
  have hdiff_inner : DifferentiableAt ℝ (fun z ↦ ⟪lam tNext, f z (u tNext)⟫_ℝ) (x t.succ) :=
    ((innerSL ℝ (lam tNext)).differentiableAt).comp (x t.succ) hf
  have hdiff_sum :
      DifferentiableAt ℝ (fun z ↦ r z (u tNext) + ⟪lam tNext, f z (u tNext)⟫_ℝ) (x t.succ) :=
    hr.add hdiff_inner
  have hdiff_lin : DifferentiableAt ℝ (fun z ↦ ⟪lam t, z⟫_ℝ) (x t.succ) :=
    (innerSL ℝ (lam t)).differentiableAt
  have hdiff_tail :
      DifferentiableAt ℝ
        (fun z ↦ (r z (u tNext) + ⟪lam tNext, f z (u tNext)⟫_ℝ) - ⟪lam t, z⟫_ℝ) (x t.succ) :=
    hdiff_sum.sub hdiff_lin
  rw [hlag]
  refine (gradMap_add (differentiableAt_const c) hdiff_tail).trans ?_
  rw [gradMap_const, zero_add]
  have hsub := gradMap_sub hdiff_sum hdiff_lin
  rw [gradMap_add hr hdiff_inner, gradMap_inner_const_comp hf (lam tNext),
    gradMap_inner_left] at hsub
  exact hsub

/-- Partial gradient of the trajectory Lagrangian with respect to the action $u_t$ yields
$\nabla_u r(x_t, u_t) + \nabla_u f(x_t, u_t) \lambda_{t+1}$. -/
theorem gradMap_trajectoryLagrangian_action {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : StateTraj T D) (u : ActionTraj T K)
    (lam : Fin T → EuclideanSpace ℝ (Fin D)) (t : Fin T)
    (hf : DifferentiableAt ℝ (fun v ↦ f (x t.castSucc) v) (u t))
    (hr : DifferentiableAt ℝ (fun v ↦ r (x t.castSucc) v) (u t)) :
    gradMap (fun v ↦ trajectoryLagrangian f r rT x (Function.update u t v) lam) (u t) =
      gradMap (fun v ↦ r (x t.castSucc) v) (u t) +
        (jacobianTranspose (fun v ↦ f (x t.castSucc) v) (u t)).toEuclideanLin (lam t) := by
  classical
  let c : ℝ :=
    (∑ s ∈ Finset.univ.erase t,
      (r (x s.castSucc) (u s) + ⟪lam s, f (x s.castSucc) (u s) - x s.succ⟫_ℝ)) -
      ⟪lam t, x t.succ⟫_ℝ + rT (x (Fin.last T))
  have hlag :
      (fun v ↦ trajectoryLagrangian f r rT x (Function.update u t v) lam) =
        (fun v ↦ c + (r (x t.castSucc) v + ⟪lam t, f (x t.castSucc) v⟫_ℝ)) := by
    ext v
    rw [trajectoryLagrangian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]
    have herase :
        ∑ s ∈ Finset.univ.erase t,
          (r (x s.castSucc) (Function.update u t v s) +
            ⟪lam s, f (x s.castSucc) (Function.update u t v s) - x s.succ⟫_ℝ) =
        ∑ s ∈ Finset.univ.erase t,
          (r (x s.castSucc) (u s) + ⟪lam s, f (x s.castSucc) (u s) - x s.succ⟫_ℝ) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [herase, Function.update_self, inner_sub_right]
    dsimp only [c]
    ring
  have hdiff_inner : DifferentiableAt ℝ (fun v ↦ ⟪lam t, f (x t.castSucc) v⟫_ℝ) (u t) :=
    ((innerSL ℝ (lam t)).differentiableAt).comp (u t) hf
  have hadd := gradMap_add hr hdiff_inner
  rw [gradMap_inner_const_comp hf (lam t)] at hadd
  rw [hlag]
  exact (gradMap_add (differentiableAt_const c) (hr.add hdiff_inner)).trans
    (by rw [gradMap_const, zero_add]; exact hadd)

private lemma traj_eq_rollout_iff {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (x : StateTraj T D) (u : ActionTraj T K) :
    (∀ t : Fin T, f (x t.castSucc) (u t) - x t.succ = 0) ↔ x = rollout (x 0) f u := by
  constructor
  · intro hstep
    funext s
    induction s using Fin.induction with
    | zero => rfl
    | succ k ih =>
      rw [rollout_succ, ← ih]
      exact (sub_eq_zero.mp (hstep k)).symm
  · intro hx t
    have hx_at := congr_fun hx
    rw [hx_at t.succ, hx_at t.castSucc, rollout_succ, sub_self]

private lemma lagrangian_costate_of_stationarity {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : StateTraj T D) (u : ActionTraj T K)
    (lam : Fin T → EuclideanSpace ℝ (Fin D))
    (hf_x : ∀ z v, DifferentiableAt ℝ (fun y ↦ f y v) z)
    (hr_x : ∀ z v, DifferentiableAt ℝ (fun y ↦ r y v) z)
    (hrT : ∀ z, DifferentiableAt ℝ rT z)
    (hx : x = rollout (x 0) f u)
    (hstate : ∀ t : Fin T,
      gradMap (fun z ↦ trajectoryLagrangian f r rT (Function.update x t.succ z) u lam)
        (x t.succ) = 0)
    (m : ℕ) :
    ∀ t : Fin T, T - 1 - t.val = m → lam t = exactCostate (x 0) f r rT u t.succ := by
  have hx_at := congr_fun hx
  induction m with
  | zero =>
    intro t hm
    have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
    have ht_eq : t = ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩ := by
      ext
      simp
      omega
    subst ht_eq
    have hlast := hstate ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
    have hsucc_last : (⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩ : Fin T).succ = Fin.last T := by
      ext
      simp
      omega
    have hx_last : x (Fin.last T) = rollout (x 0) f u (Fin.last T) := hx_at (Fin.last T)
    rw [hsucc_last] at hlast
    rw [gradMap_trajectoryLagrangian_stateLast hT f r rT x u lam (hrT _), sub_eq_zero] at hlast
    rw [← hlast, hsucc_last, hx_last, exactCostate_last]
  | succ k ih =>
    intro t hm
    have ht : t.val + 1 < T := by omega
    let tNext : Fin T := ⟨t.val + 1, ht⟩
    have hnext_eq : tNext.castSucc = t.succ := by
      ext
      simp [tNext]
    have hstep := hstate t
    rw [gradMap_trajectoryLagrangian_stateSucc f r rT x u lam t ht (hf_x _ _) (hr_x _ _),
      sub_eq_zero] at hstep
    have hih : lam tNext = exactCostate (x 0) f r rT u tNext.succ := by
      apply ih tNext
      simp [tNext]
      omega
    dsimp only [tNext] at hih hnext_eq
    have hx_succ : x t.succ = rollout (x 0) f u tNext.castSucc := by
      rw [hnext_eq]
      exact hx_at t.succ
    have hcostate := exactCostate_castSucc (x 0) f r rT u tNext
    dsimp only [tNext] at hcostate
    rw [← hstep, hih, hx_succ]
    exact hcostate.symm

/-- Stationarity of the trajectory Lagrangian with respect to states $x_{1:T}$ and multipliers
$\lambda_{1:T}$ holds if and only if $x_{0:T}$ is the forward rollout from $x_0$ under $f$ and
$\lambda_{1:T}$ are the exact Pontryagin costates, in which case the Lagrangian action gradient
equals the Pontryagin action gradient. -/
theorem lagrangian_stationarity_iff_pontryagin {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : StateTraj T D) (u : ActionTraj T K)
    (lam : Fin T → EuclideanSpace ℝ (Fin D))
    (hf_x : ∀ z v, DifferentiableAt ℝ (fun y ↦ f y v) z)
    (hr_x : ∀ z v, DifferentiableAt ℝ (fun y ↦ r y v) z)
    (hrT : ∀ z, DifferentiableAt ℝ rT z) :
    ((∀ t : Fin T,
        gradMap (fun μ ↦ trajectoryLagrangian f r rT x u (Function.update lam t μ)) (lam t) = 0) ∧
      (∀ t : Fin T,
        gradMap (fun z ↦ trajectoryLagrangian f r rT (Function.update x t.succ z) u lam)
          (x t.succ) = 0)) ↔
    (x = rollout (x 0) f u ∧
      ∀ t : Fin T, lam t = exactCostate (x 0) f r rT u t.succ) := by
  have hmult_iff :
      (∀ t : Fin T,
        gradMap (fun μ ↦ trajectoryLagrangian f r rT x u (Function.update lam t μ)) (lam t) = 0) ↔
      x = rollout (x 0) f u := by
    simp_rw [gradMap_trajectoryLagrangian_multiplier]
    exact traj_eq_rollout_iff f x u
  constructor
  · rintro ⟨hmult, hstate⟩
    have hx : x = rollout (x 0) f u := hmult_iff.mp hmult
    exact ⟨hx, fun t ↦ lagrangian_costate_of_stationarity f r rT x u lam hf_x hr_x hrT hx hstate
      (T - 1 - t.val) t rfl⟩
  · rintro ⟨hx, hlam⟩
    have hx_at := congr_fun hx
    refine ⟨hmult_iff.mpr hx, fun t ↦ ?_⟩
    by_cases ht : t.val + 1 < T
    · let tNext : Fin T := ⟨t.val + 1, ht⟩
      have hnext_eq : tNext.castSucc = t.succ := by
        ext
        simp [tNext]
      rw [gradMap_trajectoryLagrangian_stateSucc f r rT x u lam t ht (hf_x _ _) (hr_x _ _)]
      dsimp only [tNext] at hnext_eq
      rw [hlam t, hlam ⟨t.val + 1, ht⟩, hx_at t.succ, ← hnext_eq, exactCostate_castSucc, sub_self]
    · have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
      have ht_eq : t = ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩ := by
        ext
        simp
        omega
      subst ht_eq
      have hsucc_last : (⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩ : Fin T).succ = Fin.last T := by
        ext
        simp
        omega
      rw [hsucc_last, gradMap_trajectoryLagrangian_stateLast hT f r rT x u lam (hrT _)]
      rw [hlam ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩, hsucc_last, hx_at (Fin.last T),
        exactCostate_last, sub_self]

/-- At any stationary point $(x_{0:T}, \lambda_{1:T})$ of the trajectory Lagrangian, the
partial gradient of the Lagrangian with respect to $u_t$ coincides with the Pontryagin action
gradient. -/
theorem lagrangian_stationarity_actionGrad {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : StateTraj T D) (u : ActionTraj T K)
    (lam : Fin T → EuclideanSpace ℝ (Fin D)) (t : Fin T)
    (hx : x = rollout (x 0) f u)
    (hlam : ∀ s : Fin T, lam s = exactCostate (x 0) f r rT u s.succ)
    (hf_u : DifferentiableAt ℝ (fun v ↦ f (x t.castSucc) v) (u t))
    (hr_u : DifferentiableAt ℝ (fun v ↦ r (x t.castSucc) v) (u t)) :
    gradMap (fun v ↦ trajectoryLagrangian f r rT x (Function.update u t v) lam) (u t) =
      pontryaginActionGrad (x 0) f r rT u t := by
  have hx_at := congr_fun hx
  rw [gradMap_trajectoryLagrangian_action f r rT x u lam t hf_u hr_u, hx_at t.castSucc, hlam t,
    pontryaginActionGrad_def]

/-! ### Backpropagation / Chain Rule and Model-Based Planning Equivalence -/

/-- Matrix chain rule for Jacobian transposes:
$\nabla (h \circ g)(x) = \nabla g(x) \, \nabla h(g(x))$. -/
theorem jacobianTranspose_comp {n k m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (g x)) :
    jacobianTranspose (h ∘ g) x = jacobianTranspose g x * jacobianTranspose h (g x) := by
  ext i j
  rw [jacobianTranspose_apply, fderiv_comp x hh hg, ContinuousLinearMap.comp_apply,
    Matrix.mul_apply]
  set v : EuclideanSpace ℝ (Fin k) := (fderiv ℝ g x) (EuclideanSpace.single i 1)
  have hv : v = ∑ l : Fin k, v.ofLp l • EuclideanSpace.single l (1 : ℝ) := by
    ext r
    simp [EuclideanSpace.single, Pi.single_apply]
  have hmap :
      (fderiv ℝ h (g x)) v =
        ∑ l : Fin k, v.ofLp l • (fderiv ℝ h (g x)) (EuclideanSpace.single l (1 : ℝ)) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul]
  rw [hmap]
  simp [v, jacobianTranspose_apply]

/-- Gradient chain rule: $\nabla (\varphi \circ g)(x) = \nabla g(x) \, \nabla \varphi(g(x))$. -/
theorem gradMap_comp {n k : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) (hφ : DifferentiableAt ℝ φ (g x)) :
    gradMap (φ ∘ g) x = (jacobianTranspose g x).toEuclideanLin (gradMap φ (g x)) := by
  have hcomp : DifferentiableAt ℝ (φ ∘ g) x := hφ.comp x hg
  have hinner : DifferentiableAt ℝ (fun z ↦ ⟪gradMap φ (g x), g z⟫_ℝ) x :=
    ((innerSL ℝ (gradMap φ (g x))).differentiableAt).comp x hg
  have hf_eq :
      fderiv ℝ (φ ∘ g) x = fderiv ℝ (fun z ↦ ⟪gradMap φ (g x), g z⟫_ℝ) x := by
    have hd1 : HasFDerivAt (φ ∘ g) ((innerSL ℝ (gradMap φ (g x))).comp (fderiv ℝ g x)) x := by
      have hφ' : HasFDerivAt φ (innerSL ℝ (gradMap φ (g x))) (g x) := by
        rw [← fderiv_eq_innerSL_gradMap hφ]
        exact hφ.hasFDerivAt
      exact hφ'.comp x hg.hasFDerivAt
    have hd2 :
        HasFDerivAt (fun z ↦ ⟪gradMap φ (g x), g z⟫_ℝ)
          ((innerSL ℝ (gradMap φ (g x))).comp (fderiv ℝ g x)) x :=
      ((innerSL ℝ (gradMap φ (g x))).hasFDerivAt).comp x hg.hasFDerivAt
    rw [hd1.fderiv, hd2.fderiv]
  have hgrad_eq : gradMap (φ ∘ g) x = gradMap (fun z ↦ ⟪gradMap φ (g x), g z⟫_ℝ) x := by
    ext i
    rw [gradMap_apply_coord hcomp i, gradMap_apply_coord hinner i, hf_eq]
  rw [hgrad_eq, gradMap_inner_const_comp hg (gradMap φ (g x))]

private def tailRolloutAux {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (u : ActionTraj T K) (s : ℕ) (y : EuclideanSpace ℝ (Fin D)) : ℕ → EuclideanSpace ℝ (Fin D)
  | 0 => y
  | m + 1 =>
    if h : s + m < T then
      f (tailRolloutAux f u s y m) (u ⟨s + m, h⟩)
    else y

private lemma tailRolloutAux_step {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (u : ActionTraj T K) (s : ℕ) (y : EuclideanSpace ℝ (Fin D)) (m : ℕ)
    (hm : s + (m + 1) ≤ T) :
    tailRolloutAux f u s y (m + 1) =
      tailRolloutAux f u (s + 1) (f y (u ⟨s, by omega⟩)) m := by
  induction m with
  | zero =>
    simp [tailRolloutAux, show s < T by omega]
  | succ k ih =>
    have h1 : s + (k + 1) < T := by omega
    have h2 : (s + 1) + k < T := by omega
    have hidx : s + (k + 1) = (s + 1) + k := by omega
    have hfin : (⟨s + (k + 1), h1⟩ : Fin T) = ⟨(s + 1) + k, h2⟩ := Fin.ext hidx
    calc
      tailRolloutAux f u s y ((k + 1) + 1)
        = f (tailRolloutAux f u s y (k + 1)) (u ⟨s + (k + 1), h1⟩) := by
          simp [tailRolloutAux, h1]
      _ = f (tailRolloutAux f u (s + 1) (f y (u ⟨s, by omega⟩)) k) (u ⟨(s + 1) + k, h2⟩) := by
          rw [ih (by omega), hfin]
      _ = tailRolloutAux f u (s + 1) (f y (u ⟨s, by omega⟩)) (k + 1) := by
          simp [tailRolloutAux, h2]

private lemma rollout_update_of_le {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (u : ActionTraj T K) (t : Fin T) (v : EuclideanSpace ℝ (Fin K))
    (s : Fin (T + 1)) (hs : s.val ≤ t.val) :
    rollout x₀ f (Function.update u t v) s = rollout x₀ f u s := by
  induction s using Fin.induction with
  | zero =>
    simp [rollout_zero]
  | succ k ih =>
    have hk_le : k.castSucc.val ≤ t.val := by
      simp at hs ⊢
      omega
    have hk_ne : k ≠ t := by
      intro heq
      subst heq
      simp at hs
    rw [rollout_succ, rollout_succ, ih hk_le, Function.update_of_ne hk_ne]

private lemma rollout_update_of_ge_aux {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (u : ActionTraj T K) (t : Fin T) (v : EuclideanSpace ℝ (Fin K)) (m : ℕ) :
    ∀ (s : Fin (T + 1)), t.succ.val ≤ s.val → s.val - t.succ.val = m →
      rollout x₀ f (Function.update u t v) s =
        tailRolloutAux f u t.succ.val (f (rollout x₀ f u t.castSucc) v) m := by
  induction m with
  | zero =>
    intro s hs hm
    have hs_eq : s = t.succ := by
      ext
      simp at hs hm ⊢
      omega
    subst hs_eq
    rw [rollout_succ, rollout_update_of_le x₀ f u t v t.castSucc (by simp),
      Function.update_self]
    simp [tailRolloutAux]
  | succ k ih =>
    intro s hs hm
    have hk_lt : t.succ.val + k < T := by
      have := s.isLt
      simp at hs hm ⊢
      omega
    let sPrevT : Fin T := ⟨t.succ.val + k, hk_lt⟩
    have hs_eq : s = sPrevT.succ := by
      ext
      simp [sPrevT] at hm ⊢
      omega
    subst hs_eq
    have hsPrevT_ne : sPrevT ≠ t := by
      intro heq
      have := congr_arg Fin.val heq
      simp [sPrevT] at this
      omega
    rw [rollout_succ, Function.update_of_ne hsPrevT_ne]
    unfold tailRolloutAux
    split_ifs
    congr 1
    apply ih sPrevT.castSucc
    · simp [sPrevT]
    · simp [sPrevT]

private lemma rollout_update_of_ge {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (u : ActionTraj T K) (t : Fin T) (v : EuclideanSpace ℝ (Fin K))
    (s : Fin (T + 1)) (hs : t.succ.val ≤ s.val) :
    rollout x₀ f (Function.update u t v) s =
      tailRolloutAux f u t.succ.val (f (rollout x₀ f u t.castSucc) v) (s.val - t.succ.val) :=
  rollout_update_of_ge_aux x₀ f u t v (s.val - t.succ.val) s hs rfl

private noncomputable def tailValue {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (s : Fin (T + 1)) (y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ s.val ≤ τ.val),
    r (tailRolloutAux f u s.val y (τ.val - s.val)) (u τ)) +
    rT (tailRolloutAux f u s.val y (T - s.val))

private lemma tailRolloutAux_differentiableAt {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (u : ActionTraj T K) (s m : ℕ) (y : EuclideanSpace ℝ (Fin D))
    (hf_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ f w v) z) :
    DifferentiableAt ℝ (fun w ↦ tailRolloutAux f u s w m) y := by
  induction m with
  | zero =>
    simp [tailRolloutAux]
  | succ k ih =>
    simp only [tailRolloutAux]
    split_ifs with h
    · exact (hf_x _ _).comp y ih
    · exact differentiableAt_id

private lemma tailValue_differentiableAt {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (s : Fin (T + 1)) (y : EuclideanSpace ℝ (Fin D))
    (hf_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ f w v) z)
    (hr_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ r w v) z)
    (hrT : ∀ z, DifferentiableAt ℝ rT z) :
    DifferentiableAt ℝ (tailValue f r rT u s) y := by
  unfold tailValue
  refine DifferentiableAt.add ?_
    ((hrT _).comp y (tailRolloutAux_differentiableAt f u s.val _ y hf_x))
  refine DifferentiableAt.fun_sum fun τ _ ↦ ?_
  exact (hr_x _ _).comp y (tailRolloutAux_differentiableAt f u s.val _ y hf_x)

private lemma tailValue_castSucc {T D K : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (t : Fin T) (y : EuclideanSpace ℝ (Fin D)) :
    tailValue f r rT u t.castSucc y =
      r y (u t) + tailValue f r rT u t.succ (f y (u t)) := by
  have hnotmem : t ∉ Finset.univ.filter (fun τ : Fin T ↦ t.succ.val ≤ τ.val) := by
    simp
  unfold tailValue
  rw [filter_castSucc_eq_insert t, Finset.sum_insert hnotmem]
  have hzero : tailRolloutAux f u t.castSucc.val y (t.val - t.castSucc.val) = y := by
    simp [tailRolloutAux]
  rw [hzero]
  have hsum :
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t.succ.val ≤ τ.val),
        r (tailRolloutAux f u t.castSucc.val y (τ.val - t.castSucc.val)) (u τ) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t.succ.val ≤ τ.val),
        r (tailRolloutAux f u t.succ.val (f y (u t)) (τ.val - t.succ.val)) (u τ) := by
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hle : t.succ.val ≤ τ.val := (Finset.mem_filter.mp hτ).2
    have hsub : τ.val - t.castSucc.val = (τ.val - t.succ.val) + 1 := by
      simp at hle ⊢
      omega
    have hm_le : t.castSucc.val + ((τ.val - t.succ.val) + 1) ≤ T := by
      have := τ.isLt
      simp at hle ⊢
      omega
    rw [hsub, tailRolloutAux_step f u t.castSucc.val y _ hm_le]
    rfl
  have hT_sub : T - t.castSucc.val = (T - t.succ.val) + 1 := by
    simp
    omega
  have hm_T : t.castSucc.val + ((T - t.succ.val) + 1) ≤ T := by
    simp
    omega
  rw [hsum, hT_sub, tailRolloutAux_step f u t.castSucc.val y _ hm_T, add_assoc]
  rfl

private lemma gradMap_tailValue_eq_exactCostate_aux {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K)
    (hf_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ f w v) z)
    (hr_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ r w v) z)
    (hrT : ∀ z, DifferentiableAt ℝ rT z) (m : ℕ) :
    ∀ (s : Fin (T + 1)), T - s.val = m →
      gradMap (tailValue f r rT u s) (rollout x₀ f u s) = exactCostate x₀ f r rT u s := by
  induction m with
  | zero =>
    intro s hm
    have hs_eq : s = Fin.last T := by
      ext
      have := s.isLt
      simp at hm ⊢
      omega
    subst hs_eq
    have hempty : Finset.univ.filter (fun τ : Fin T ↦ T ≤ τ.val) = ∅ := by
      ext τ
      simp [Nat.not_le.mpr τ.isLt]
    have hfn : tailValue f r rT u (Fin.last T) = rT := by
      ext y
      simp [tailValue, hempty, tailRolloutAux]
    rw [hfn, exactCostate_last]
  | succ k ih =>
    intro s hm
    have hs_lt : s.val < T := by omega
    let t : Fin T := ⟨s.val, hs_lt⟩
    have hs_eq : s = t.castSucc := by
      ext
      simp [t]
    rw [hs_eq]
    have hfn :
        tailValue f r rT u t.castSucc =
          (fun y ↦ r y (u t) + (tailValue f r rT u t.succ ∘ fun y ↦ f y (u t)) y) := by
      ext y
      exact tailValue_castSucc f r rT u t y
    rw [hfn, gradMap_add (hr_x _ _)
      ((tailValue_differentiableAt f r rT u t.succ _ hf_x hr_x hrT).comp _ (hf_x _ _))]
    rw [gradMap_comp (hf_x _ _) (tailValue_differentiableAt f r rT u t.succ _ hf_x hr_x hrT)]
    rw [← rollout_succ x₀ f u t, ih t.succ (by simp [t]; omega), exactCostate_castSucc]

private lemma gradMap_tailValue_eq_exactCostate {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (s : Fin (T + 1))
    (hf_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ f w v) z)
    (hr_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ r w v) z)
    (hrT : ∀ z, DifferentiableAt ℝ rT z) :
    gradMap (tailValue f r rT u s) (rollout x₀ f u s) = exactCostate x₀ f r rT u s :=
  gradMap_tailValue_eq_exactCostate_aux x₀ f r rT u hf_x hr_x hrT (T - s.val) s rfl

/-- Backpropagation / chain-rule derivation of Pontryagin's principle: the Euclidean gradient of
the total return $J(u_{0:T-1})$ with respect to action $u_t$ equals
$\nabla_u r(x_t, u_t) + \nabla_u f(x_t, u_t) \lambda_{t+1}$. -/
theorem gradMap_totalReturn_update {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (t : Fin T)
    (hf_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ f w v) z)
    (hf_u : ∀ z v, DifferentiableAt ℝ (fun w ↦ f z w) v)
    (hr_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ r w v) z)
    (hr_u : ∀ z v, DifferentiableAt ℝ (fun w ↦ r z w) v)
    (hrT : ∀ z, DifferentiableAt ℝ rT z) :
    gradMap (fun v ↦ totalReturn x₀ f r rT (Function.update u t v)) (u t) =
      pontryaginActionGrad x₀ f r rT u t := by
  have hdecomp :
      (fun v ↦ totalReturn x₀ f r rT (Function.update u t v)) =
        (fun v ↦
          (∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val < t.val),
            r (rollout x₀ f u τ.castSucc) (u τ)) +
          (r (rollout x₀ f u t.castSucc) v +
            (tailValue f r rT u t.succ ∘ fun v ↦ f (rollout x₀ f u t.castSucc) v) v)) := by
    ext v
    rw [totalReturn_def]
    have hsplit :
        (∑ τ : Fin T, r (rollout x₀ f (Function.update u t v) τ.castSucc)
          (Function.update u t v τ)) =
        (∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val < t.val),
          r (rollout x₀ f (Function.update u t v) τ.castSucc) (Function.update u t v τ)) +
        (∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t.castSucc.val ≤ τ.val),
          r (rollout x₀ f (Function.update u t v) τ.castSucc) (Function.update u t v τ)) := by
      symm
      simpa [Fin.val_castSucc, not_lt] using
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : Fin T ↦ τ.val < t.val)
          (fun τ ↦ r (rollout x₀ f (Function.update u t v) τ.castSucc) (Function.update u t v τ))
    have hpref :
        (∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val < t.val),
          r (rollout x₀ f (Function.update u t v) τ.castSucc) (Function.update u t v τ)) =
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val < t.val),
          r (rollout x₀ f u τ.castSucc) (u τ) := by
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hlt : τ.val < t.val := (Finset.mem_filter.mp hτ).2
      have hne : τ ≠ t := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
      rw [rollout_update_of_le x₀ f u t v τ.castSucc (Nat.le_of_lt hlt),
        Function.update_of_ne hne]
    have hnotmem : t ∉ Finset.univ.filter (fun τ : Fin T ↦ t.succ.val ≤ τ.val) := by
      simp
    have hsuff :
        (∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t.succ.val ≤ τ.val),
          r (rollout x₀ f (Function.update u t v) τ.castSucc) (Function.update u t v τ)) =
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t.succ.val ≤ τ.val),
          r (tailRolloutAux f u t.succ.val (f (rollout x₀ f u t.castSucc) v)
            (τ.val - t.succ.val)) (u τ) := by
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hle : t.succ.val ≤ τ.val := (Finset.mem_filter.mp hτ).2
      have hne : τ ≠ t := by
        intro heq
        subst heq
        simp at hle
      rw [rollout_update_of_ge x₀ f u t v τ.castSucc hle, Function.update_of_ne hne,
        Fin.val_castSucc]
    have hlast :
        rollout x₀ f (Function.update u t v) (Fin.last T) =
          tailRolloutAux f u t.succ.val (f (rollout x₀ f u t.castSucc) v)
            (T - t.succ.val) := by
      have hle : t.succ.val ≤ (Fin.last T).val := by
        simp
      simp [rollout_update_of_ge x₀ f u t v (Fin.last T) hle]
    rw [hsplit, hpref, filter_castSucc_eq_insert t, Finset.sum_insert hnotmem,
      rollout_update_of_le x₀ f u t v t.castSucc (by simp), Function.update_self, hsuff, hlast]
    simp only [Function.comp_apply, tailValue]
    ring
  have htail_diff :
      DifferentiableAt ℝ
        (tailValue f r rT u t.succ ∘ fun v ↦ f (rollout x₀ f u t.castSucc) v) (u t) :=
    (tailValue_differentiableAt f r rT u t.succ _ hf_x hr_x hrT).comp (u t) (hf_u _ _)
  let c : ℝ :=
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ.val < t.val),
      r (rollout x₀ f u τ.castSucc) (u τ)
  have hsum := gradMap_add (hr_u (rollout x₀ f u t.castSucc) (u t)) htail_diff
  rw [gradMap_comp (hf_u (rollout x₀ f u t.castSucc) (u t))
    (tailValue_differentiableAt f r rT u t.succ _ hf_x hr_x hrT)] at hsum
  have hf_val : f (rollout x₀ f u t.castSucc) (u t) = rollout x₀ f u t.succ :=
    (rollout_succ x₀ f u t).symm
  rw [hf_val, gradMap_tailValue_eq_exactCostate x₀ f r rT u t.succ hf_x hr_x hrT] at hsum
  rw [hdecomp]
  exact (gradMap_add (differentiableAt_const c)
    ((hr_u (rollout x₀ f u t.castSucc) (u t)).fun_add htail_diff)).trans
    (by rw [gradMap_const, zero_add, hsum, pontryaginActionGrad_def])

private lemma exactCostate_eq_approxCostate_model_aux {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (ftilde : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (m : ℕ) :
    ∀ (s : Fin (T + 1)), T - s.val = m →
      exactCostate x₀ ftilde r rT u s =
        approxCostate x₀ ftilde r rT
          (fun τ ↦ jacobianTranspose (fun z ↦ ftilde z (u τ)) (rollout x₀ ftilde u τ.castSucc))
          u s := by
  induction m with
  | zero =>
    intro s hm
    have hs_eq : s = Fin.last T := by
      ext
      have := s.isLt
      simp at hm ⊢
      omega
    subst hs_eq
    rw [exactCostate_last, approxCostate_last]
  | succ k ih =>
    intro s hm
    have hs_lt : s.val < T := by omega
    let t : Fin T := ⟨s.val, hs_lt⟩
    have hs_eq : s = t.castSucc := by
      ext
      simp [t]
    rw [hs_eq]
    rw [exactCostate_castSucc, approxCostate_castSucc, ih t.succ (by simp [t]; omega)]

private lemma exactCostate_eq_approxCostate_model {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (ftilde : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (s : Fin (T + 1)) :
    exactCostate x₀ ftilde r rT u s =
      approxCostate x₀ ftilde r rT
        (fun τ ↦ jacobianTranspose (fun z ↦ ftilde z (u τ)) (rollout x₀ ftilde u τ.castSucc))
        u s :=
  exactCostate_eq_approxCostate_model_aux x₀ ftilde r rT u (T - s.val) s rfl

/-- Model-based planning equivalence: differentiating the total return
under an approximate dynamics model $\tilde f$ via backpropagation equals `approxGrad` along the
imagined rollout $\tilde x_{0:T}$ with model Jacobians
$A_t = \nabla_x \tilde f(\tilde x_t, u_t)$ and $B_t = \nabla_u \tilde f(\tilde x_t, u_t)$. -/
theorem gradMap_totalReturn_model_eq_approxGrad {T D K : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (ftilde : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin D))
    (r : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin K) → ℝ)
    (rT : EuclideanSpace ℝ (Fin D) → ℝ)
    (u : ActionTraj T K) (t : Fin T)
    (hft_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ ftilde w v) z)
    (hft_u : ∀ z v, DifferentiableAt ℝ (fun w ↦ ftilde z w) v)
    (hr_x : ∀ z v, DifferentiableAt ℝ (fun w ↦ r w v) z)
    (hr_u : ∀ z v, DifferentiableAt ℝ (fun w ↦ r z w) v)
    (hrT : ∀ z, DifferentiableAt ℝ rT z) :
    gradMap (fun v ↦ totalReturn x₀ ftilde r rT (Function.update u t v)) (u t) =
      approxGrad x₀ ftilde r rT
        (fun τ ↦ jacobianTranspose (fun z ↦ ftilde z (u τ)) (rollout x₀ ftilde u τ.castSucc))
        (fun τ ↦ jacobianTranspose (fun v ↦ ftilde (rollout x₀ ftilde u τ.castSucc) v) (u τ))
        u t := by
  rw [gradMap_totalReturn_update x₀ ftilde r rT u t hft_x hft_u hr_x hr_u hrT,
    pontryaginActionGrad_def, approxGrad_def, exactCostate_eq_approxCostate_model]

/-! ### Recursive Least Squares (RLS) Precision Matrix Closed Forms and Invertibility -/

/-- Unregularized Recursive Least Squares precision matrix recursion with forgetting factor
$\alpha \in \mathbb R$: $Q_0 = q_0 I$ and
$Q_{k+1} = \alpha Q_k + z_k z_k^\top$. -/
@[expose]
def rlsPrecisionUnreg {M : ℕ} (q₀ α : ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin M)) : ℕ → Matrix (Fin M) (Fin M) ℝ
  | 0 => q₀ • (1 : Matrix (Fin M) (Fin M) ℝ)
  | k + 1 => α • rlsPrecisionUnreg q₀ α z k + Matrix.vecMulVec (z k).ofLp (z k).ofLp

@[simp]
theorem rlsPrecisionUnreg_zero {M : ℕ} (q₀ α : ℝ) (z : ℕ → EuclideanSpace ℝ (Fin M)) :
    rlsPrecisionUnreg q₀ α z 0 = q₀ • (1 : Matrix (Fin M) (Fin M) ℝ) := rfl

@[simp]
theorem rlsPrecisionUnreg_succ {M : ℕ} (q₀ α : ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin M)) (k : ℕ) :
    rlsPrecisionUnreg q₀ α z (k + 1) =
      α • rlsPrecisionUnreg q₀ α z k + Matrix.vecMulVec (z k).ofLp (z k).ofLp := rfl

/-- Augmented Recursive Least Squares precision matrix recursion:
$Q_0 = q_0 I$ and $Q_{k+1} = \alpha Q_k + (1 - \alpha) q_0 I + z_k z_k^\top$. -/
@[expose]
def rlsPrecisionAug {M : ℕ} (q₀ α : ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin M)) : ℕ → Matrix (Fin M) (Fin M) ℝ
  | 0 => q₀ • (1 : Matrix (Fin M) (Fin M) ℝ)
  | k + 1 =>
    α • rlsPrecisionAug q₀ α z k + ((1 - α) * q₀) • (1 : Matrix (Fin M) (Fin M) ℝ) +
      Matrix.vecMulVec (z k).ofLp (z k).ofLp

@[simp]
theorem rlsPrecisionAug_zero {M : ℕ} (q₀ α : ℝ) (z : ℕ → EuclideanSpace ℝ (Fin M)) :
    rlsPrecisionAug q₀ α z 0 = q₀ • (1 : Matrix (Fin M) (Fin M) ℝ) := rfl

@[simp]
theorem rlsPrecisionAug_succ {M : ℕ} (q₀ α : ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin M)) (k : ℕ) :
    rlsPrecisionAug q₀ α z (k + 1) =
      α • rlsPrecisionAug q₀ α z k + ((1 - α) * q₀) • (1 : Matrix (Fin M) (Fin M) ℝ) +
        Matrix.vecMulVec (z k).ofLp (z k).ofLp := rfl

/-- Exact closed form for the unregularized RLS precision matrix:
$Q_k = \alpha^k q_0 I + \sum_{i=0}^{k-1} \alpha^{k-1-i} z_i z_i^\top$. -/
theorem rlsPrecisionUnreg_eq_sum {M : ℕ} (q₀ α : ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin M)) (k : ℕ) :
    rlsPrecisionUnreg q₀ α z k =
      (α ^ k * q₀) • (1 : Matrix (Fin M) (Fin M) ℝ) +
        ∑ i ∈ Finset.range k, α ^ (k - 1 - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [rlsPrecisionUnreg_succ, ih, smul_add, smul_smul, Finset.smul_sum,
      Finset.sum_range_succ]
    have hpow : α * (α ^ m * q₀) = α ^ (m + 1) * q₀ := by
      rw [pow_succ']
      ring
    have hsum :
        ∑ i ∈ Finset.range m, α • (α ^ (m - 1 - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp) =
          ∑ i ∈ Finset.range m, α ^ (m - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < m := Finset.mem_range.mp hi
      have hexp : (m - 1 - i) + 1 = m - i := by omega
      rw [smul_smul, ← pow_succ', hexp]
    rw [hpow, hsum]
    simp [add_assoc]

/-- Exact closed form for the augmented RLS precision matrix:
$Q_k = q_0 I + \sum_{i=0}^{k-1} \alpha^{k-1-i} z_i z_i^\top$, eliminating the $\alpha^k$ decay on
the prior $q_0 I$. -/
theorem rlsPrecisionAug_eq_sum {M : ℕ} (q₀ α : ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin M)) (k : ℕ) :
    rlsPrecisionAug q₀ α z k =
      q₀ • (1 : Matrix (Fin M) (Fin M) ℝ) +
        ∑ i ∈ Finset.range k, α ^ (k - 1 - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [rlsPrecisionAug_succ, ih, smul_add, smul_smul, Finset.smul_sum, Finset.sum_range_succ]
    have hprior :
        (α * q₀) • (1 : Matrix (Fin M) (Fin M) ℝ) +
          ((1 - α) * q₀) • (1 : Matrix (Fin M) (Fin M) ℝ) =
        q₀ • (1 : Matrix (Fin M) (Fin M) ℝ) := by
      rw [← add_smul]
      congr 1
      ring
    have hsum :
        ∑ i ∈ Finset.range m, α • (α ^ (m - 1 - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp) =
          ∑ i ∈ Finset.range m, α ^ (m - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < m := Finset.mem_range.mp hi
      have hexp : (m - 1 - i) + 1 = m - i := by omega
      rw [smul_smul, ← pow_succ', hexp]
    rw [hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
    calc
      (α * q₀) • (1 : Matrix (Fin M) (Fin M) ℝ) +
          ∑ i ∈ Finset.range m, α ^ (m - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp +
          ((1 - α) * q₀) • (1 : Matrix (Fin M) (Fin M) ℝ) +
          Matrix.vecMulVec (z m).ofLp (z m).ofLp
        = ((α * q₀) • (1 : Matrix (Fin M) (Fin M) ℝ) +
            ((1 - α) * q₀) • (1 : Matrix (Fin M) (Fin M) ℝ)) +
            (∑ i ∈ Finset.range m, α ^ (m - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp +
              Matrix.vecMulVec (z m).ofLp (z m).ofLp) := by
          abel
      _ = q₀ • (1 : Matrix (Fin M) (Fin M) ℝ) +
            (∑ i ∈ Finset.range m, α ^ (m - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp +
              Matrix.vecMulVec (z m).ofLp (z m).ofLp) := by
          rw [hprior]

private lemma posSemidef_sum_rankOne {M : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (z : ℕ → EuclideanSpace ℝ (Fin M)) (k : ℕ) :
    (∑ i ∈ Finset.range k,
      α ^ (k - 1 - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp).PosSemidef := by
  induction k with
  | zero =>
    simpa using Matrix.PosSemidef.zero
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsum :
        (∑ i ∈ Finset.range m, α ^ (m - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp) =
          α • ∑ i ∈ Finset.range m,
            α ^ (m - 1 - i) • Matrix.vecMulVec (z i).ofLp (z i).ofLp := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < m := Finset.mem_range.mp hi
      have hexp : (m - 1 - i) + 1 = m - i := by omega
      rw [smul_smul, ← pow_succ', hexp]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
    rw [hsum]
    refine (ih.smul hα).add ?_
    simpa using Matrix.posSemidef_vecMulVec_self_star (z m).ofLp

/-- For any $q_0 > 0$ and $\alpha \ge 0$, every augmented RLS precision matrix $Q_k$ is
symmetric positive definite ($Q_k \succeq q_0 I \succ 0$). -/
theorem rlsPrecisionAug_posDef {M : ℕ} {q₀ α : ℝ} (hq₀ : 0 < q₀) (hα : 0 ≤ α)
    (z : ℕ → EuclideanSpace ℝ (Fin M)) (k : ℕ) :
    (rlsPrecisionAug q₀ α z k).PosDef := by
  rw [rlsPrecisionAug_eq_sum]
  exact (Matrix.PosDef.one.smul hq₀).add_posSemidef (posSemidef_sum_rankOne hα z k)

/-- Consequently, every augmented RLS precision matrix $Q_k$ is invertible (`IsUnit`) for all
$q_0 > 0$ and $\alpha \ge 0$. -/
theorem rlsPrecisionAug_isUnit {M : ℕ} {q₀ α : ℝ} (hq₀ : 0 < q₀) (hα : 0 ≤ α)
    (z : ℕ → EuclideanSpace ℝ (Fin M)) (k : ℕ) :
    IsUnit (rlsPrecisionAug q₀ α z k) :=
  (rlsPrecisionAug_posDef hq₀ hα z k).isUnit

end Papers.arxiv_2405_18100
