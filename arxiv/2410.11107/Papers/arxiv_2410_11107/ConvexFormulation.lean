module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob W. Knaup, Panagiotis Tsiotras,
   "Recursively Feasible Stochastic Model Predictive Control for Time-Varying Linear Systems
   Subject to Unbounded Disturbances", arXiv:2410.11107, https://arxiv.org/abs/2410.11107.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11107.Defs
public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Convex Reformulation of Covariance Steering SMPC

Formalization of Section 3.2 (`Convex Formulation`, Theorem 4) of Knaup and Tsiotras
(`arXiv:2410.11107`) under standard Lean axioms:

1. Uncontrolled error dynamics `y_0 = x_0 - μ_0`, `y_{s+1} = A_{k+s} y_s + D_{k+s} w_s`
   (`uncontrolledError`).
2. Causal affine disturbance-feedback parameterization `u_s = V_s + ∑_{i=0}^s K_{s,i} y_i`
   (`DisturbanceFeedbackPolicy` and `DisturbanceFeedbackPolicy.eval`).
3. Exact trajectory representation of every affine state-feedback policy plan by a causal
   affine disturbance-feedback policy (`stateFeedback_represented_by_disturbanceFeedback`).
4. Lifted convex program (`ConvexSMPCCost`, `ConvexSMPCFeasibleSet`) with affine mean map
   `liftedMean`, lifted sensitivity maps `stateSensitivityMatrix` (`I + B̄ K`) and
   `controlSensitivityMatrix` (`K`), second-order cone (SOC) chance constraints, terminal mean
   constraint, and terminal covariance LMI (with Schur-complement equivalence `terminalCovLMI_iff`
   via `Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂`).
5. Convexity of the lifted objective (`convexSMPCCost_convexOn`) and feasible set
   (`convexSMPCFeasibleSet_convex`) under `Q_t ⪰ 0`, `R_t ⪰ 0`, `0 < p ≤ 1 / 2`, and convex `Xf`.

## Main declarations

- `uncontrolledError`: Uncontrolled error trajectory `y_{k+s|k}`.
- `DisturbanceFeedbackPolicy`, `DisturbanceFeedbackPolicy.eval`: Causal affine disturbance-error
  feedback parameterization.
- `controlledStateTrajectory`, `stateFeedbackStateTrajectory`, `stateFeedbackControlTrajectory`:
  Closed-loop state and control trajectories.
- `stateFeedback_represented_by_disturbanceFeedback`: Equivalence of affine state-feedback and
  causal affine disturbance-feedback control parameterizations (Theorem 4, part 1).
- `liftedMean`, `stateSensitivityMatrix`, `controlSensitivityMatrix`: Lifted affine mean and
  error-to-state / error-to-control sensitivity maps.
- `ConvexSMPCCost`, `ConvexSMPCFeasibleSet`, `terminalCovLMI_iff`: Lifted convex CS-SMPC program
  and Schur-complement terminal covariance equivalence.
- `convexSMPCCost_convexOn`, `convexSMPCFeasibleSet_convex`: Convexity of the lifted objective
  and feasible set (Theorem 4, part 2).

## Source correspondence

- `main.tex` (Section 3.2):
  - `eq:aux_var_parameterization`, `eq:change_of_variables`: `uncontrolledError`,
    `DisturbanceFeedbackPolicy`, `DisturbanceFeedbackPolicy.eval`.
  - `thm:equivalant_control` (part 1): `stateFeedback_represented_by_disturbanceFeedback`.
  - `thm:equivalant_control` (part 2): `ConvexSMPCCost`, `ConvexSMPCFeasibleSet`,
    `terminalCovLMI_iff`, `convexSMPCCost_convexOn`, `convexSMPCFeasibleSet_convex`.

## Formalization Notes

In `eq:aux_var_parameterization`, the summand is written with `y_{t|k}` rather than `y_{i|k}`;
`eq:change_of_variables` gives the intended sum `∑_{i=k}^t K_{t,i|k} y_{i|k}` formalized in
`DisturbanceFeedbackPolicy.eval`.
-/

namespace Papers.arxiv_2410_11107

open scoped Matrix
open MeasureTheory ProbabilityTheory

public section

/-! ### 1. Uncontrolled error dynamics and disturbance-feedback parameterization -/

/-- Uncontrolled error trajectory `y_{k+s|k}` (`eq:aux_var_parameterization`) initialized at
`y_0 = x₀ - μ₀` and evolving via `y_{s+1} = A_{k+s} y_s + D_{k+s} w_s`. -/
def uncontrolledError {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw)) :
    Fin (H + 1) → EuclideanSpace ℝ (Fin nx) :=
  Fin.induction (x₀ - μ₀) fun s ys ↦
    let S := seq (k + s)
    toEucl (S.1 *ᵥ ys.ofLp + S.2.2.1 *ᵥ (w s).ofLp)

theorem uncontrolledError_def {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw)) :
    uncontrolledError seq k x₀ μ₀ w =
      Fin.induction (x₀ - μ₀) fun s ys ↦
        let S := seq (k + s)
        toEucl (S.1 *ᵥ ys.ofLp + S.2.2.1 *ᵥ (w s).ofLp) := by rfl

@[simp]
theorem uncontrolledError_zero {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw)) :
    uncontrolledError seq k x₀ μ₀ w 0 = x₀ - μ₀ := by rfl

@[simp]
theorem uncontrolledError_succ {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw)) (s : Fin H) :
    uncontrolledError seq k x₀ μ₀ w s.succ =
      let S := seq (k + s)
      toEucl (S.1 *ᵥ (uncontrolledError seq k x₀ μ₀ w s.castSucc).ofLp +
        S.2.2.1 *ᵥ (w s).ofLp) := by rfl

/-- Causal affine disturbance-feedback parameterization `(V, K)` (`eq:aux_var_parameterization`,
`eq:change_of_variables`) with feed-forward actions `V_s` and lower-block-triangular feedback
gains `K_{s,i}` (`K_{s,i} = 0` for `s < i`). -/
@[ext]
structure DisturbanceFeedbackPolicy (nx nu H : ℕ) where
  /-- Feed-forward nominal control sequence `V = (v_0, ..., v_{H-1})`. -/
  V : Fin H → EuclideanSpace ℝ (Fin nu)
  /-- Causal disturbance-error feedback gain blocks `K_{s, i}` (`0` for `s < i`). -/
  K : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ
  /-- Strict causality condition: `K_{s, i} = 0` whenever `s.val < i.val`. -/
  causal : ∀ (s : Fin H) (i : Fin (H + 1)), s.val < i.val → K s i = 0

instance instAddCommGroupDisturbanceFeedbackPolicy (nx nu H : ℕ) :
    AddCommGroup (DisturbanceFeedbackPolicy nx nu H) where
  zero := ⟨0, 0, fun _ _ _ ↦ rfl⟩
  add p q := ⟨p.V + q.V, p.K + q.K, fun s i h ↦ by simp [p.causal s i h, q.causal s i h]⟩
  neg p := ⟨-p.V, -p.K, fun s i h ↦ by simp [p.causal s i h]⟩
  sub p q := ⟨p.V - q.V, p.K - q.K, fun s i h ↦ by simp [p.causal s i h, q.causal s i h]⟩
  nsmul n p := ⟨n • p.V, n • p.K, fun s i h ↦ by simp [p.causal s i h]⟩
  zsmul z p := ⟨z • p.V, z • p.K, fun s i h ↦ by simp [p.causal s i h]⟩
  add_assoc p q r := DisturbanceFeedbackPolicy.ext (add_assoc p.V q.V r.V)
    (add_assoc p.K q.K r.K)
  zero_add p := DisturbanceFeedbackPolicy.ext (zero_add p.V) (zero_add p.K)
  add_zero p := DisturbanceFeedbackPolicy.ext (add_zero p.V) (add_zero p.K)
  nsmul_zero p := DisturbanceFeedbackPolicy.ext (zero_nsmul p.V) (zero_nsmul p.K)
  nsmul_succ n p := DisturbanceFeedbackPolicy.ext (succ_nsmul p.V n) (succ_nsmul p.K n)
  zsmul_zero' p := DisturbanceFeedbackPolicy.ext (zero_zsmul p.V) (zero_zsmul p.K)
  zsmul_succ' n p := DisturbanceFeedbackPolicy.ext (SubNegMonoid.zsmul_succ' n p.V)
    (SubNegMonoid.zsmul_succ' n p.K)
  zsmul_neg' n p := DisturbanceFeedbackPolicy.ext (SubNegMonoid.zsmul_neg' n p.V)
    (SubNegMonoid.zsmul_neg' n p.K)
  neg_add_cancel p := DisturbanceFeedbackPolicy.ext (neg_add_cancel p.V) (neg_add_cancel p.K)
  add_comm p q := DisturbanceFeedbackPolicy.ext (add_comm p.V q.V) (add_comm p.K q.K)
  sub_eq_add_neg p q := DisturbanceFeedbackPolicy.ext (sub_eq_add_neg p.V q.V)
    (sub_eq_add_neg p.K q.K)

instance instModuleDisturbanceFeedbackPolicy (nx nu H : ℕ) :
    Module ℝ (DisturbanceFeedbackPolicy nx nu H) where
  smul c p := ⟨c • p.V, c • p.K, fun s i h ↦ by simp [p.causal s i h]⟩
  one_smul p := DisturbanceFeedbackPolicy.ext (one_smul ℝ p.V) (one_smul ℝ p.K)
  mul_smul a b p := DisturbanceFeedbackPolicy.ext (mul_smul a b p.V) (mul_smul a b p.K)
  smul_zero a := DisturbanceFeedbackPolicy.ext (smul_zero a) (smul_zero a)
  smul_add a p q := DisturbanceFeedbackPolicy.ext (smul_add a p.V q.V) (smul_add a p.K q.K)
  add_smul a b p := DisturbanceFeedbackPolicy.ext (add_smul a b p.V) (add_smul a b p.K)
  zero_smul p := DisturbanceFeedbackPolicy.ext (zero_smul ℝ p.V) (zero_smul ℝ p.K)

@[simp]
theorem DisturbanceFeedbackPolicy.zero_V {nx nu H : ℕ} :
    (0 : DisturbanceFeedbackPolicy nx nu H).V = 0 := by rfl

@[simp]
theorem DisturbanceFeedbackPolicy.zero_K {nx nu H : ℕ} :
    (0 : DisturbanceFeedbackPolicy nx nu H).K = 0 := by rfl

@[simp]
theorem DisturbanceFeedbackPolicy.add_V {nx nu H : ℕ}
    (p q : DisturbanceFeedbackPolicy nx nu H) : (p + q).V = p.V + q.V := by rfl

@[simp]
theorem DisturbanceFeedbackPolicy.add_K {nx nu H : ℕ}
    (p q : DisturbanceFeedbackPolicy nx nu H) : (p + q).K = p.K + q.K := by rfl

@[simp]
theorem DisturbanceFeedbackPolicy.smul_V {nx nu H : ℕ} (c : ℝ)
    (p : DisturbanceFeedbackPolicy nx nu H) : (c • p).V = c • p.V := by rfl

@[simp]
theorem DisturbanceFeedbackPolicy.smul_K {nx nu H : ℕ} (c : ℝ)
    (p : DisturbanceFeedbackPolicy nx nu H) : (c • p).K = c • p.K := by rfl

/-- Evaluate a causal affine disturbance-feedback policy on an uncontrolled error trajectory `y`
at step `s`: `u_s = V_s + ∑_{i=0}^H K_{s,i} y_i` (with `K_{s,i} = 0` for `s < i`). -/
def DisturbanceFeedbackPolicy.eval {nx nu H : ℕ} (dfp : DisturbanceFeedbackPolicy nx nu H)
    (y : Fin (H + 1) → EuclideanSpace ℝ (Fin nx)) (s : Fin H) :
    EuclideanSpace ℝ (Fin nu) :=
  dfp.V s + ∑ i : Fin (H + 1), toEucl (dfp.K s i *ᵥ (y i).ofLp)

theorem DisturbanceFeedbackPolicy.eval_def {nx nu H : ℕ}
    (dfp : DisturbanceFeedbackPolicy nx nu H)
    (y : Fin (H + 1) → EuclideanSpace ℝ (Fin nx)) :
    dfp.eval y = fun s ↦ dfp.V s + ∑ i : Fin (H + 1), toEucl (dfp.K s i *ᵥ (y i).ofLp) := by rfl

@[simp]
theorem DisturbanceFeedbackPolicy.eval_apply {nx nu H : ℕ}
    (dfp : DisturbanceFeedbackPolicy nx nu H)
    (y : Fin (H + 1) → EuclideanSpace ℝ (Fin nx)) (s : Fin H) :
    dfp.eval y s = dfp.V s + ∑ i : Fin (H + 1), toEucl (dfp.K s i *ᵥ (y i).ofLp) := by rfl

/-! ### 2. Closed-loop trajectories and policy equivalence (Theorem 4, part 1) -/

/-- State trajectory `x_{k+s|k}` generated from initial state `x₀`, disturbance sequence `w`, and
control sequence `u` via `x_{s+1} = A_{k+s} x_s + B_{k+s} u_s + D_{k+s} w_s + r_{k+s}`. -/
def controlledStateTrajectory {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (u : Fin H → EuclideanSpace ℝ (Fin nu)) :
    Fin (H + 1) → EuclideanSpace ℝ (Fin nx) :=
  Fin.induction x₀ fun s xs ↦
    let S := seq (k + s)
    nextMean S xs (u s) + toEucl (S.2.2.1 *ᵥ (w s).ofLp)

theorem controlledStateTrajectory_def {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (u : Fin H → EuclideanSpace ℝ (Fin nu)) :
    controlledStateTrajectory seq k x₀ w u =
      Fin.induction x₀ fun s xs ↦
        let S := seq (k + s)
        nextMean S xs (u s) + toEucl (S.2.2.1 *ᵥ (w s).ofLp) := by rfl

@[simp]
theorem controlledStateTrajectory_zero {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (u : Fin H → EuclideanSpace ℝ (Fin nu)) :
    controlledStateTrajectory seq k x₀ w u 0 = x₀ := by rfl

@[simp]
theorem controlledStateTrajectory_succ {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (u : Fin H → EuclideanSpace ℝ (Fin nu)) (s : Fin H) :
    controlledStateTrajectory seq k x₀ w u s.succ =
      let S := seq (k + s)
      nextMean S (controlledStateTrajectory seq k x₀ w u s.castSucc) (u s) +
        toEucl (S.2.2.1 *ᵥ (w s).ofLp) := by rfl

/-- Closed-loop state trajectory generated by an affine state-feedback plan
`u_s = (plan s).eval (predMean seq k μ₀ plan s.castSucc) x_s`. -/
def stateFeedbackStateTrajectory {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (plan : Fin H → AffinePolicy nx nu) :
    Fin (H + 1) → EuclideanSpace ℝ (Fin nx) :=
  Fin.induction x₀ fun s xs ↦
    let S := seq (k + s)
    nextMean S xs ((plan s).eval (predMean seq k μ₀ plan s.castSucc) xs) +
      toEucl (S.2.2.1 *ᵥ (w s).ofLp)

theorem stateFeedbackStateTrajectory_def {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (k : ℕ) (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (plan : Fin H → AffinePolicy nx nu) :
    stateFeedbackStateTrajectory seq k x₀ μ₀ w plan =
      Fin.induction x₀ fun s xs ↦
        let S := seq (k + s)
        nextMean S xs ((plan s).eval (predMean seq k μ₀ plan s.castSucc) xs) +
          toEucl (S.2.2.1 *ᵥ (w s).ofLp) := by rfl

@[simp]
theorem stateFeedbackStateTrajectory_zero {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (k : ℕ) (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (plan : Fin H → AffinePolicy nx nu) :
    stateFeedbackStateTrajectory seq k x₀ μ₀ w plan 0 = x₀ := by rfl

@[simp]
theorem stateFeedbackStateTrajectory_succ {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (k : ℕ) (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (plan : Fin H → AffinePolicy nx nu) (s : Fin H) :
    stateFeedbackStateTrajectory seq k x₀ μ₀ w plan s.succ =
      let S := seq (k + s)
      let xs := stateFeedbackStateTrajectory seq k x₀ μ₀ w plan s.castSucc
      nextMean S xs ((plan s).eval (predMean seq k μ₀ plan s.castSucc) xs) +
        toEucl (S.2.2.1 *ᵥ (w s).ofLp) := by rfl

/-- Closed-loop control sequence generated by an affine state-feedback plan:
`u_s = (plan s).eval (predMean seq k μ₀ plan s.castSucc) x_s`. -/
def stateFeedbackControlTrajectory {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (plan : Fin H → AffinePolicy nx nu) (s : Fin H) :
    EuclideanSpace ℝ (Fin nu) :=
  (plan s).eval (predMean seq k μ₀ plan s.castSucc)
    (stateFeedbackStateTrajectory seq k x₀ μ₀ w plan s.castSucc)

theorem stateFeedbackControlTrajectory_def {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (k : ℕ) (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (plan : Fin H → AffinePolicy nx nu) :
    stateFeedbackControlTrajectory seq k x₀ μ₀ w plan = fun s ↦
      (plan s).eval (predMean seq k μ₀ plan s.castSucc)
        (stateFeedbackStateTrajectory seq k x₀ μ₀ w plan s.castSucc) := by rfl

@[simp]
theorem stateFeedbackControlTrajectory_apply {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (k : ℕ) (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (plan : Fin H → AffinePolicy nx nu) (s : Fin H) :
    stateFeedbackControlTrajectory seq k x₀ μ₀ w plan s =
      (plan s).eval (predMean seq k μ₀ plan s.castSucc)
        (stateFeedbackStateTrajectory seq k x₀ μ₀ w plan s.castSucc) := by rfl

private def stateErrorBlock {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (plan : Fin H → AffinePolicy nx nu) :
    Fin (H + 1) → Fin (H + 1) → Matrix (Fin nx) (Fin nx) ℝ :=
  Fin.induction
    (fun i ↦ if i = 0 then 1 else 0)
    (fun s Ps i ↦
      let S := seq (k + s)
      (S.1 + S.2.1 * (plan s).L) * Ps i +
        (if i = s.succ then 1 else 0) - (if i = s.castSucc then S.1 else 0))

@[simp]
private lemma stateErrorBlock_zero {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (plan : Fin H → AffinePolicy nx nu) (i : Fin (H + 1)) :
    stateErrorBlock seq k plan 0 i = if i = 0 then 1 else 0 := by rfl

@[simp]
private lemma stateErrorBlock_succ {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (plan : Fin H → AffinePolicy nx nu) (s : Fin H) (i : Fin (H + 1)) :
    stateErrorBlock seq k plan s.succ i =
      let S := seq (k + s)
      (S.1 + S.2.1 * (plan s).L) * stateErrorBlock seq k plan s.castSucc i +
        (if i = s.succ then 1 else 0) - (if i = s.castSucc then S.1 else 0) := by rfl

private lemma stateErrorBlock_causal {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (plan : Fin H → AffinePolicy nx nu) (s i : Fin (H + 1)) (h : s.val < i.val) :
    stateErrorBlock seq k plan s i = 0 := by
  induction s using Fin.induction with
  | zero =>
    have hi : i ≠ 0 := by
      intro h0
      subst h0
      simp at h
    simp [hi]
  | succ s ih =>
    have hsi : s.castSucc.val < i.val := Nat.lt_of_succ_lt h
    have hi1 : i ≠ s.succ := by
      intro h1
      subst h1
      simp at h
    have hi2 : i ≠ s.castSucc := by
      intro h2
      subst h2
      simp at hsi
    simp [ih hsi, hi1, hi2]

private lemma stateFeedback_error_expansion {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (k : ℕ) (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw))
    (plan : Fin H → AffinePolicy nx nu) (s : Fin (H + 1)) :
    stateFeedbackStateTrajectory seq k x₀ μ₀ w plan s - predMean seq k μ₀ plan s =
      ∑ i : Fin (H + 1),
        toEucl (stateErrorBlock seq k plan s i *ᵥ (uncontrolledError seq k x₀ μ₀ w i).ofLp) := by
  induction s using Fin.induction with
  | zero =>
    rw [stateFeedbackStateTrajectory_zero, predMean_zero]
    rw [Finset.sum_eq_single 0]
    · ext a
      simp
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  | succ s ih =>
    set S := seq (k + s)
    set xs := stateFeedbackStateTrajectory seq k x₀ μ₀ w plan s.castSucc
    set μs := predMean seq k μ₀ plan s.castSucc
    set ys := uncontrolledError seq k x₀ μ₀ w s.castSucc
    have hstep :
        stateFeedbackStateTrajectory seq k x₀ μ₀ w plan s.succ -
          predMean seq k μ₀ plan s.succ =
          toEucl ((S.1 + S.2.1 * (plan s).L) *ᵥ (xs - μs).ofLp) +
            uncontrolledError seq k x₀ μ₀ w s.succ - toEucl (S.1 *ᵥ ys.ofLp) := by
      rw [stateFeedbackStateTrajectory_succ, predMean_succ]
      ext a
      simp [S, xs, μs, ys, nextMean_def, AffinePolicy.eval_def, Matrix.add_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub]
      ring
    rw [hstep, ih]
    ext a
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_sum, ofLp_toEucl, Pi.add_apply,
      Pi.sub_apply, Finset.sum_apply, stateErrorBlock_succ, Matrix.sub_mulVec,
      Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sum]
    have hsum1 :
        (∑ i : Fin (H + 1),
          ((if i = s.succ then (1 : Matrix (Fin nx) (Fin nx) ℝ) else 0) *ᵥ
            (uncontrolledError seq k x₀ μ₀ w i).ofLp) a) =
        (uncontrolledError seq k x₀ μ₀ w s.succ).ofLp a := by
      rw [Finset.sum_eq_single s.succ]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hsum2 :
        (∑ i : Fin (H + 1),
          ((if i = s.castSucc then S.1 else 0) *ᵥ
            (uncontrolledError seq k x₀ μ₀ w i).ofLp) a) =
        (S.1 *ᵥ ys.ofLp) a := by
      rw [Finset.sum_eq_single s.castSucc]
      · simp [ys]
      · intro i _ hi
        simp [hi]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hsplit :
        (∑ i : Fin (H + 1),
          ((((S.1 + S.2.1 * (plan s).L) * stateErrorBlock seq k plan s.castSucc i) *ᵥ
              (uncontrolledError seq k x₀ μ₀ w i).ofLp) a +
            ((if i = s.succ then (1 : Matrix (Fin nx) (Fin nx) ℝ) else 0) *ᵥ
              (uncontrolledError seq k x₀ μ₀ w i).ofLp) a -
            ((if i = s.castSucc then S.1 else 0) *ᵥ
              (uncontrolledError seq k x₀ μ₀ w i).ofLp) a)) =
        (∑ i : Fin (H + 1),
          (((S.1 + S.2.1 * (plan s).L) * stateErrorBlock seq k plan s.castSucc i) *ᵥ
            (uncontrolledError seq k x₀ μ₀ w i).ofLp) a) +
        (∑ i : Fin (H + 1),
          ((if i = s.succ then (1 : Matrix (Fin nx) (Fin nx) ℝ) else 0) *ᵥ
            (uncontrolledError seq k x₀ μ₀ w i).ofLp) a) -
        (∑ i : Fin (H + 1),
          ((if i = s.castSucc then S.1 else 0) *ᵥ
            (uncontrolledError seq k x₀ μ₀ w i).ofLp) a) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, hsum1, hsum2]

/-- **Theorem 4 (part 1) (`thm:equivalant_control`)**: every affine state-feedback policy plan
`plan : Fin H → AffinePolicy nx nu` is represented identically across all initial states `x₀`,
initial means `μ₀`, and disturbance realizations `w` by a causal affine disturbance-feedback
policy `dfp : DisturbanceFeedbackPolicy nx nu H` with `dfp.V s = (plan s).v`. -/
theorem stateFeedback_represented_by_disturbanceFeedback {nx nu nw H : ℕ}
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ) (plan : Fin H → AffinePolicy nx nu) :
    ∃ dfp : DisturbanceFeedbackPolicy nx nu H,
      (∀ s : Fin H, dfp.V s = (plan s).v) ∧
      ∀ (x₀ μ₀ : EuclideanSpace ℝ (Fin nx)) (w : Fin H → EuclideanSpace ℝ (Fin nw)),
        (∀ s : Fin H,
          stateFeedbackControlTrajectory seq k x₀ μ₀ w plan s =
            dfp.eval (uncontrolledError seq k x₀ μ₀ w) s) ∧
        controlledStateTrajectory seq k x₀ w (dfp.eval (uncontrolledError seq k x₀ μ₀ w)) =
          stateFeedbackStateTrajectory seq k x₀ μ₀ w plan := by
  let dfp : DisturbanceFeedbackPolicy nx nu H :=
    { V := fun s ↦ (plan s).v
      K := fun s i ↦ (plan s).L * stateErrorBlock seq k plan s.castSucc i
      causal := fun s i h ↦ by
        rw [stateErrorBlock_causal seq k plan s.castSucc i h, Matrix.mul_zero] }
  refine ⟨dfp, fun _ ↦ rfl, fun x₀ μ₀ w ↦ ?_⟩
  have hu : ∀ s : Fin H,
      stateFeedbackControlTrajectory seq k x₀ μ₀ w plan s =
        dfp.eval (uncontrolledError seq k x₀ μ₀ w) s := by
    intro s
    rw [stateFeedbackControlTrajectory_apply, AffinePolicy.eval_def,
      stateFeedback_error_expansion, DisturbanceFeedbackPolicy.eval_apply]
    congr 1
    ext a
    simp [dfp, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  refine ⟨hu, ?_⟩
  funext s
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    rw [controlledStateTrajectory_succ, stateFeedbackStateTrajectory_succ, ih, ← hu s,
      stateFeedbackControlTrajectory_apply]

/-! ### 3. Lifted convex program and terminal Schur-complement LMI -/

/-- Lifted affine mean map `μ_{k+s|k}(V)` as a function of the nominal control sequence `V`. -/
def liftedMean {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (V : Fin H → EuclideanSpace ℝ (Fin nu)) :
    Fin (H + 1) → EuclideanSpace ℝ (Fin nx) :=
  Fin.induction μ₀ fun s μs ↦ nextMean (seq (k + s)) μs (V s)

theorem liftedMean_def {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (V : Fin H → EuclideanSpace ℝ (Fin nu)) :
    liftedMean seq k μ₀ V =
      Fin.induction μ₀ fun s μs ↦ nextMean (seq (k + s)) μs (V s) := by rfl

@[simp]
theorem liftedMean_zero {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (V : Fin H → EuclideanSpace ℝ (Fin nu)) :
    liftedMean seq k μ₀ V 0 = μ₀ := by rfl

@[simp]
theorem liftedMean_succ {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (V : Fin H → EuclideanSpace ℝ (Fin nu)) (s : Fin H) :
    liftedMean seq k μ₀ V s.succ =
      nextMean (seq (k + s)) (liftedMean seq k μ₀ V s.castSucc) (V s) := by rfl

theorem liftedMean_eq_predMean {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (plan : Fin H → AffinePolicy nx nu) :
    liftedMean seq k μ₀ (fun s ↦ (plan s).v) = predMean seq k μ₀ plan := by
  funext s
  induction s using Fin.induction with
  | zero => rw [liftedMean_zero, predMean_zero]
  | succ s ih => rw [liftedMean_succ, predMean_succ, ih]

/-- Block `(s, i)` of the lifted error-to-state sensitivity map `M_{x,s}(K) = (I + B̄ K)_s`,
defined recursively by `M_{x,0,i}(K) = δ_{0,i} I` and
`M_{x,s+1,i}(K) = A_{k+s} M_{x,s,i}(K) + B_{k+s} K_{s,i} + δ_{s+1,i} I - δ_{s,i} A_{k+s}`. -/
def stateSensitivityBlock {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (K : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ) :
    Fin (H + 1) → Fin (H + 1) → Matrix (Fin nx) (Fin nx) ℝ :=
  Fin.induction
    (fun i ↦ if i = 0 then 1 else 0)
    (fun s Ms i ↦
      let S := seq (k + s)
      S.1 * Ms i + S.2.1 * K s i +
        (if i = s.succ then 1 else 0) - (if i = s.castSucc then S.1 else 0))

@[simp]
theorem stateSensitivityBlock_zero {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (K : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ) (i : Fin (H + 1)) :
    stateSensitivityBlock seq k K 0 i = if i = 0 then 1 else 0 := by rfl

@[simp]
theorem stateSensitivityBlock_succ {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (K : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ) (s : Fin H) (i : Fin (H + 1)) :
    stateSensitivityBlock seq k K s.succ i =
      let S := seq (k + s)
      S.1 * stateSensitivityBlock seq k K s.castSucc i + S.2.1 * K s i +
        (if i = s.succ then 1 else 0) - (if i = s.castSucc then S.1 else 0) := by rfl

/-- Lifted error-to-state sensitivity matrix `M_{x,s}(K) ∈ ℝ^{n_x × (H+1)n_x}` (`I + B̄ K`). -/
def stateSensitivityMatrix {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (K : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ) (s : Fin (H + 1)) :
    Matrix (Fin nx) (Fin (H + 1) × Fin nx) ℝ :=
  Matrix.of fun a ib ↦ stateSensitivityBlock seq k K s ib.1 a ib.2

theorem stateSensitivityMatrix_def {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (K : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ) (s : Fin (H + 1)) :
    stateSensitivityMatrix seq k K s =
      Matrix.of fun a ib ↦ stateSensitivityBlock seq k K s ib.1 a ib.2 := by rfl

/-- Lifted error-to-control sensitivity matrix `M_{u,s}(K) ∈ ℝ^{n_u × (H+1)n_x}` (`K`). -/
def controlSensitivityMatrix {nx nu H : ℕ}
    (K : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ) (s : Fin H) :
    Matrix (Fin nu) (Fin (H + 1) × Fin nx) ℝ :=
  Matrix.of fun a ib ↦ K s ib.1 a ib.2

theorem controlSensitivityMatrix_def {nx nu H : ℕ}
    (K : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ) (s : Fin H) :
    controlSensitivityMatrix K s = Matrix.of fun a ib ↦ K s ib.1 a ib.2 := by rfl

/-- Lifted finite-horizon expected quadratic cost `J_N(μ₀, R_Y; V, K)` in the causal affine
disturbance-feedback parameterization `(V, K)`. -/
def ConvexSMPCCost {nx nu nw Np Nx Nu : ℕ} {m : Type*} [Fintype m]
    (setup : SMPCSetup nx nu nw Np Nx Nu) (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx))
    (RY : Matrix (Fin (setup.horizon + 1) × Fin nx) m ℝ)
    (dfp : DisturbanceFeedbackPolicy nx nu setup.horizon) : ℝ :=
  ∑ s : Fin setup.horizon,
    (setup.cost.stageCost (k + s) (liftedMean seq k μ₀ dfp.V s.castSucc) (dfp.V s) +
      (setup.cost.Q (k + s) *
        (stateSensitivityMatrix seq k dfp.K s.castSucc * (RY * RYᵀ) *
          (stateSensitivityMatrix seq k dfp.K s.castSucc)ᵀ)).trace +
      (setup.cost.R (k + s) *
        (controlSensitivityMatrix dfp.K s * (RY * RYᵀ) *
          (controlSensitivityMatrix dfp.K s)ᵀ)).trace)

theorem convexSMPCCost_def {nx nu nw Np Nx Nu : ℕ} {m : Type*} [Fintype m]
    (setup : SMPCSetup nx nu nw Np Nx Nu) (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx))
    (RY : Matrix (Fin (setup.horizon + 1) × Fin nx) m ℝ)
    (dfp : DisturbanceFeedbackPolicy nx nu setup.horizon) :
    ConvexSMPCCost setup seq k μ₀ RY dfp =
      ∑ s : Fin setup.horizon,
        (setup.cost.stageCost (k + s) (liftedMean seq k μ₀ dfp.V s.castSucc) (dfp.V s) +
          (setup.cost.Q (k + s) *
            (stateSensitivityMatrix seq k dfp.K s.castSucc * (RY * RYᵀ) *
              (stateSensitivityMatrix seq k dfp.K s.castSucc)ᵀ)).trace +
          (setup.cost.R (k + s) *
            (controlSensitivityMatrix dfp.K s * (RY * RYᵀ) *
              (controlSensitivityMatrix dfp.K s)ᵀ)).trace) := by rfl

/-- Lifted convex feasible set of causal disturbance-feedback policies `(V, K)` with SOC
state/control chance constraints, terminal mean constraint `μ_H(V) ∈ Xf`, and terminal
covariance LMI `[[Σf, M_{x,H}(K) R_Y], [R_Yᵀ M_{x,H}(K)ᵀ, I]] ⪰ 0`. -/
noncomputable def ConvexSMPCFeasibleSet {nx nu nw Np Nx Nu : ℕ} {m : Type*}
    [Fintype m] [DecidableEq m]
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx))
    (RY : Matrix (Fin (setup.horizon + 1) × Fin nx) m ℝ) :
    Set (DisturbanceFeedbackPolicy nx nu setup.horizon) :=
  {dfp |
    (∀ (s : Fin setup.horizon) (i : Fin Nx),
      (setup.statePoly.α i).ofLp ⬝ᵥ (liftedMean seq k μ₀ dfp.V s.castSucc).ofLp +
        stdNormalQuantile (1 - setup.statePoly.p i) *
          ‖WithLp.toLp 2 (RYᵀ *ᵥ ((stateSensitivityMatrix seq k dfp.K s.castSucc)ᵀ *ᵥ
            (setup.statePoly.α i).ofLp))‖ ≤
        setup.statePoly.β i) ∧
    (∀ (s : Fin setup.horizon) (j : Fin Nu),
      (setup.controlPoly.α j).ofLp ⬝ᵥ (dfp.V s).ofLp +
        stdNormalQuantile (1 - setup.controlPoly.p j) *
          ‖WithLp.toLp 2 (RYᵀ *ᵥ ((controlSensitivityMatrix dfp.K s)ᵀ *ᵥ
            (setup.controlPoly.α j).ofLp))‖ ≤
        setup.controlPoly.β j) ∧
    liftedMean seq k μ₀ dfp.V (Fin.last setup.horizon) ∈ Xf ∧
    (Matrix.fromBlocks covf
      (stateSensitivityMatrix seq k dfp.K (Fin.last setup.horizon) * RY)
      (RYᵀ * (stateSensitivityMatrix seq k dfp.K (Fin.last setup.horizon))ᵀ)
      (1 : Matrix m m ℝ)).PosSemidef}

theorem mem_convexSMPCFeasibleSet_iff {nx nu nw Np Nx Nu : ℕ} {m : Type*}
    [Fintype m] [DecidableEq m]
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx))
    (RY : Matrix (Fin (setup.horizon + 1) × Fin nx) m ℝ)
    (dfp : DisturbanceFeedbackPolicy nx nu setup.horizon) :
    dfp ∈ ConvexSMPCFeasibleSet setup Xf covf seq k μ₀ RY ↔
      (∀ (s : Fin setup.horizon) (i : Fin Nx),
        (setup.statePoly.α i).ofLp ⬝ᵥ (liftedMean seq k μ₀ dfp.V s.castSucc).ofLp +
          stdNormalQuantile (1 - setup.statePoly.p i) *
            ‖WithLp.toLp 2 (RYᵀ *ᵥ ((stateSensitivityMatrix seq k dfp.K s.castSucc)ᵀ *ᵥ
              (setup.statePoly.α i).ofLp))‖ ≤
          setup.statePoly.β i) ∧
      (∀ (s : Fin setup.horizon) (j : Fin Nu),
        (setup.controlPoly.α j).ofLp ⬝ᵥ (dfp.V s).ofLp +
          stdNormalQuantile (1 - setup.controlPoly.p j) *
            ‖WithLp.toLp 2 (RYᵀ *ᵥ ((controlSensitivityMatrix dfp.K s)ᵀ *ᵥ
              (setup.controlPoly.α j).ofLp))‖ ≤
          setup.controlPoly.β j) ∧
      liftedMean seq k μ₀ dfp.V (Fin.last setup.horizon) ∈ Xf ∧
      (Matrix.fromBlocks covf
        (stateSensitivityMatrix seq k dfp.K (Fin.last setup.horizon) * RY)
        (RYᵀ * (stateSensitivityMatrix seq k dfp.K (Fin.last setup.horizon))ᵀ)
        (1 : Matrix m m ℝ)).PosSemidef := by rfl

/-- Schur-complement equivalence (`Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂`) between the
terminal covariance LMI `[[Σf, M_{x,H}(K) R_Y], [R_Yᵀ M_{x,H}(K)ᵀ, I]] ⪰ 0` and the covariance
upper bound `M_{x,H}(K) (R_Y R_Yᵀ) M_{x,H}(K)ᵀ ⪯ Σf` for `Σf ≻ 0`. -/
theorem terminalCovLMI_iff {nx nu nw H : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (covf : Matrix (Fin nx) (Fin nx) ℝ) (hcovf : covf.PosDef)
    (RY : Matrix (Fin (H + 1) × Fin nx) m ℝ)
    (K : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ) :
    let MxH := stateSensitivityMatrix seq k K (Fin.last H)
    (Matrix.fromBlocks covf (MxH * RY) (RYᵀ * MxHᵀ) (1 : Matrix m m ℝ)).PosSemidef ↔
      (covf - MxH * (RY * RYᵀ) * MxHᵀ).PosSemidef := by
  dsimp only
  have h1 : (1 : Matrix m m ℝ).PosDef := Matrix.PosDef.one
  have hschur := Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ covfᴴ
    (stateSensitivityMatrix seq k K (Fin.last H) * RY) h1
  rw [hcovf.isHermitian.eq] at hschur
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.mul_assoc] using hschur

/-! ### 4. Convexity of the lifted objective and feasible set (Theorem 4, part 2) -/

private lemma liftedMean_affine {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (V₁ V₂ : Fin H → EuclideanSpace ℝ (Fin nu))
    {a b : ℝ} (hab : a + b = 1) (s : Fin (H + 1)) :
    liftedMean seq k μ₀ (a • V₁ + b • V₂) s =
      a • liftedMean seq k μ₀ V₁ s + b • liftedMean seq k μ₀ V₂ s := by
  induction s using Fin.induction with
  | zero =>
    simp [← add_smul, hab]
  | succ s ih =>
    rw [liftedMean_succ, liftedMean_succ, liftedMean_succ, ih]
    ext idx
    simp only [nextMean_def, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      ofLp_toEucl, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    calc
      a * ((seq (k + s)).1 *ᵥ (liftedMean seq k μ₀ V₁ s.castSucc).ofLp) idx +
        b * ((seq (k + s)).1 *ᵥ (liftedMean seq k μ₀ V₂ s.castSucc).ofLp) idx +
        (a * ((seq (k + s)).2.1 *ᵥ (V₁ s).ofLp) idx +
          b * ((seq (k + s)).2.1 *ᵥ (V₂ s).ofLp) idx) +
        (seq (k + s)).2.2.2.ofLp idx =
        a * (((seq (k + s)).1 *ᵥ (liftedMean seq k μ₀ V₁ s.castSucc).ofLp) idx +
          ((seq (k + s)).2.1 *ᵥ (V₁ s).ofLp) idx + (seq (k + s)).2.2.2.ofLp idx) +
        b * (((seq (k + s)).1 *ᵥ (liftedMean seq k μ₀ V₂ s.castSucc).ofLp) idx +
          ((seq (k + s)).2.1 *ᵥ (V₂ s).ofLp) idx + (seq (k + s)).2.2.2.ofLp idx) := by
          nth_rw 1 [← one_mul ((seq (k + s)).2.2.2.ofLp idx), ← hab]
          ring

private lemma stateSensitivityBlock_affine {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (k : ℕ) (K₁ K₂ : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ)
    {a b : ℝ} (hab : a + b = 1) (s i : Fin (H + 1)) :
    stateSensitivityBlock seq k (a • K₁ + b • K₂) s i =
      a • stateSensitivityBlock seq k K₁ s i + b • stateSensitivityBlock seq k K₂ s i := by
  induction s using Fin.induction with
  | zero =>
    rw [stateSensitivityBlock_zero, stateSensitivityBlock_zero, stateSensitivityBlock_zero]
    by_cases hi : i = 0
    · subst hi
      simp [← add_smul, hab]
    · simp [hi]
  | succ s ih =>
    rw [stateSensitivityBlock_succ, stateSensitivityBlock_succ, stateSensitivityBlock_succ, ih]
    ext r c
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      a * ((seq (k + s)).1 * stateSensitivityBlock seq k K₁ s.castSucc i) r c +
        b * ((seq (k + s)).1 * stateSensitivityBlock seq k K₂ s.castSucc i) r c +
        (a * ((seq (k + s)).2.1 * K₁ s i) r c + b * ((seq (k + s)).2.1 * K₂ s i) r c) +
        (if i = s.succ then (1 : Matrix (Fin nx) (Fin nx) ℝ) else 0) r c -
        (if i = s.castSucc then (seq (k + s)).1 else 0) r c =
        a * (((seq (k + s)).1 * stateSensitivityBlock seq k K₁ s.castSucc i) r c +
          ((seq (k + s)).2.1 * K₁ s i) r c +
          (if i = s.succ then (1 : Matrix (Fin nx) (Fin nx) ℝ) else 0) r c -
          (if i = s.castSucc then (seq (k + s)).1 else 0) r c) +
        b * (((seq (k + s)).1 * stateSensitivityBlock seq k K₂ s.castSucc i) r c +
          ((seq (k + s)).2.1 * K₂ s i) r c +
          (if i = s.succ then (1 : Matrix (Fin nx) (Fin nx) ℝ) else 0) r c -
          (if i = s.castSucc then (seq (k + s)).1 else 0) r c) := by
          nth_rw 1 [← one_mul ((if i = s.succ then (1 : Matrix (Fin nx) (Fin nx) ℝ) else 0) r c)]
          nth_rw 1 [← one_mul ((if i = s.castSucc then (seq (k + s)).1 else 0) r c)]
          rw [← hab]
          ring

private lemma stateSensitivityMatrix_affine {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (k : ℕ) (K₁ K₂ : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ)
    {a b : ℝ} (hab : a + b = 1) (s : Fin (H + 1)) :
    stateSensitivityMatrix seq k (a • K₁ + b • K₂) s =
      a • stateSensitivityMatrix seq k K₁ s + b • stateSensitivityMatrix seq k K₂ s := by
  ext r ib
  simp [stateSensitivityMatrix, stateSensitivityBlock_affine seq k K₁ K₂ hab]

private lemma controlSensitivityMatrix_affine {nx nu H : ℕ}
    (K₁ K₂ : Fin H → Fin (H + 1) → Matrix (Fin nu) (Fin nx) ℝ) (a b : ℝ) (s : Fin H) :
    controlSensitivityMatrix (a • K₁ + b • K₂) s =
      a • controlSensitivityMatrix K₁ s + b • controlSensitivityMatrix K₂ s := by
  ext r ib
  simp [controlSensitivityMatrix]

private lemma convexOn_quadForm {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (f : E → Fin n → ℝ)
    (hf : ∀ x y (a b : ℝ), a + b = 1 → f (a • x + b • y) = a • f x + b • f y) :
    ConvexOn ℝ Set.univ fun x ↦ f x ⬝ᵥ (P *ᵥ f x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [hf x y a b hab]
  have hsym : f x ⬝ᵥ (P *ᵥ f y) = f y ⬝ᵥ (P *ᵥ f x) := by
    rw [Matrix.dotProduct_mulVec, ← dotProduct_comm, ← Matrix.mulVec_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hP.isHermitian.eq]
  have hnonneg : 0 ≤ a * b * ((f x - f y) ⬝ᵥ (P *ᵥ (f x - f y))) :=
    mul_nonneg (mul_nonneg ha hb) (hP.dotProduct_mulVec_nonneg (f x - f y))
  have hexpand :
      a * (f x ⬝ᵥ (P *ᵥ f x)) + b * (f y ⬝ᵥ (P *ᵥ f y)) -
        ((a • f x + b • f y) ⬝ᵥ (P *ᵥ (a • f x + b • f y))) =
        a * b * ((f x - f y) ⬝ᵥ (P *ᵥ (f x - f y))) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hsym]
    have ha' : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha']
    ring
  simp only [smul_eq_mul]
  linarith

private lemma trace_mul_mul_transpose_eq_sum {n : ℕ} {m : Type*} [Fintype m]
    (P : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin n) m ℝ) :
    (P * (W * Wᵀ)).trace = ∑ l : m, (fun i ↦ W i l) ⬝ᵥ (P *ᵥ fun j ↦ W j l) := by
  change ∑ i : Fin n, (P * (W * Wᵀ)) i i =
    ∑ l : m, ∑ i : Fin n, W i l * ∑ j : Fin n, P i j * W j l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ l : m, P i j * (W j l * W i l)
      = ∑ i : Fin n, ∑ l : m, ∑ j : Fin n, P i j * (W j l * W i l) :=
        Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ l : m, ∑ i : Fin n, ∑ j : Fin n, P i j * (W j l * W i l) := Finset.sum_comm
    _ = ∑ l : m, ∑ i : Fin n, ∑ j : Fin n, W i l * (P i j * W j l) :=
        Finset.sum_congr (M := ℝ) rfl fun l _ ↦
          Finset.sum_congr (M := ℝ) rfl fun i _ ↦
            Finset.sum_congr (M := ℝ) rfl fun j _ ↦ by ring

private lemma stdNormalQuantile_one_sub_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    0 ≤ stdNormalQuantile (1 - p) := by
  refine le_of_forall_lt fun x hx ↦ ?_
  rw [stdNormalQuantile_def,
    Measure.lt_quantile_iff (gaussianReal 0 1) (by linarith) (by linarith)]
  calc cdf (gaussianReal 0 1) x
      < cdf (gaussianReal 0 1) 0 :=
        TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hx
    _ = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    _ ≤ 1 - p := by linarith

private lemma convexOn_socConstraint {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m : Type*} [Fintype m]
    (lin : E → ℝ) (hlin : ∀ x y (a b : ℝ), a + b = 1 → lin (a • x + b • y) = a * lin x + b * lin y)
    (vec : E → EuclideanSpace ℝ m)
    (hvec : ∀ x y (a b : ℝ), a + b = 1 → vec (a • x + b • y) = a • vec x + b • vec y)
    {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ fun x ↦ lin x + c * ‖vec x‖ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [hlin x y a b hab, hvec x y a b hab]
  have hnorm : ‖a • vec x + b • vec y‖ ≤ a * ‖vec x‖ + b * ‖vec y‖ := by
    calc ‖a • vec x + b • vec y‖
        ≤ ‖a • vec x‖ + ‖b • vec y‖ := norm_add_le _ _
      _ = a * ‖vec x‖ + b * ‖vec y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  simp only [smul_eq_mul]
  nlinarith

private lemma quadForm_convex_ineq {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (f : E → Fin n → ℝ)
    (hf : ∀ x y (a b : ℝ), a + b = 1 → f (a • x + b • y) = a • f x + b • f y)
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ⬝ᵥ (P *ᵥ f (a • x + b • y)) ≤
      a * (f x ⬝ᵥ (P *ᵥ f x)) + b * (f y ⬝ᵥ (P *ᵥ f y)) := by
  have h := (convexOn_quadForm hP f hf).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simpa only [smul_eq_mul] using h

private lemma trace_quadForm_convex_ineq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {n : ℕ} {ι m : Type*} [Fintype ι] [Fintype m]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (RY : Matrix ι m ℝ)
    (Z : E → Matrix (Fin n) ι ℝ)
    (hZ : ∀ x y (a b : ℝ), a + b = 1 → Z (a • x + b • y) = a • Z x + b • Z y)
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (P * (Z (a • x + b • y) * (RY * RYᵀ) * (Z (a • x + b • y))ᵀ)).trace ≤
      a * (P * (Z x * (RY * RYᵀ) * (Z x)ᵀ)).trace +
        b * (P * (Z y * (RY * RYᵀ) * (Z y)ᵀ)).trace := by
  have hassoc : ∀ e : E,
      (P * (Z e * (RY * RYᵀ) * (Z e)ᵀ)).trace =
        ∑ l : m, (fun i ↦ (Z e * RY) i l) ⬝ᵥ (P *ᵥ fun j ↦ (Z e * RY) j l) := by
    intro e
    have hmul : Z e * (RY * RYᵀ) * (Z e)ᵀ = (Z e * RY) * (Z e * RY)ᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul, trace_mul_mul_transpose_eq_sum]
  rw [hassoc, hassoc, hassoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  refine quadForm_convex_ineq hP (fun e i ↦ (Z e * RY) i l) (fun e₁ e₂ c₁ c₂ hc ↦ ?_)
    x y ha hb hab
  ext idx
  simp [hZ e₁ e₂ c₁ c₂ hc, Matrix.add_mul, Matrix.smul_mul]

/-- **Theorem 4 (part 2, objective convexity) (`thm:equivalant_control`)**: when `Q_t ⪰ 0` and
`R_t ⪰ 0` for all `t`, the lifted finite-horizon expected cost `ConvexSMPCCost` is convex on the
space of causal disturbance-feedback policies `(V, K)`. -/
theorem convexSMPCCost_convexOn {nx nu nw Np Nx Nu : ℕ} {m : Type*} [Fintype m]
    (setup : SMPCSetup nx nu nw Np Nx Nu) (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx))
    (RY : Matrix (Fin (setup.horizon + 1) × Fin nx) m ℝ)
    (hQ : ∀ t, (setup.cost.Q t).PosSemidef)
    (hR : ∀ t, (setup.cost.R t).PosSemidef) :
    ConvexOn ℝ Set.univ (ConvexSMPCCost setup seq k μ₀ RY) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb hab ↦ ?_⟩
  simp only [convexSMPCCost_def, QuadraticCost.stageCost_def, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hq1 := quadForm_convex_ineq (hQ (k + (s : ℕ)))
    (fun dfp : DisturbanceFeedbackPolicy nx nu setup.horizon ↦
      (liftedMean seq k μ₀ dfp.V s.castSucc - setup.cost.xg (k + (s : ℕ))).ofLp)
    (fun e₁ e₂ c₁ c₂ hc ↦ by
      rw [DisturbanceFeedbackPolicy.add_V, DisturbanceFeedbackPolicy.smul_V,
        DisturbanceFeedbackPolicy.smul_V, liftedMean_affine seq k μ₀ e₁.V e₂.V hc]
      ext idx
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_add,
        WithLp.ofLp_smul, smul_eq_mul]
      calc
        c₁ * (liftedMean seq k μ₀ e₁.V s.castSucc).ofLp idx +
          c₂ * (liftedMean seq k μ₀ e₂.V s.castSucc).ofLp idx -
          (setup.cost.xg (k + (s : ℕ))).ofLp idx =
          c₁ * ((liftedMean seq k μ₀ e₁.V s.castSucc).ofLp idx -
            (setup.cost.xg (k + (s : ℕ))).ofLp idx) +
          c₂ * ((liftedMean seq k μ₀ e₂.V s.castSucc).ofLp idx -
            (setup.cost.xg (k + (s : ℕ))).ofLp idx) := by
            nth_rw 1 [← one_mul ((setup.cost.xg (k + (s : ℕ))).ofLp idx), ← hc]
            ring)
    d₁ d₂ ha hb hab
  have hq2 := quadForm_convex_ineq (hR (k + (s : ℕ)))
    (fun dfp : DisturbanceFeedbackPolicy nx nu setup.horizon ↦ (dfp.V s).ofLp)
    (fun e₁ e₂ c₁ c₂ _ ↦ by
      ext idx
      simp)
    d₁ d₂ ha hb hab
  have hq3 := trace_quadForm_convex_ineq (hQ (k + (s : ℕ))) RY
    (fun dfp : DisturbanceFeedbackPolicy nx nu setup.horizon ↦
      stateSensitivityMatrix seq k dfp.K s.castSucc)
    (fun e₁ e₂ c₁ c₂ hc ↦ stateSensitivityMatrix_affine seq k e₁.K e₂.K hc s.castSucc)
    d₁ d₂ ha hb hab
  have hq4 := trace_quadForm_convex_ineq (hR (k + (s : ℕ))) RY
    (fun dfp : DisturbanceFeedbackPolicy nx nu setup.horizon ↦
      controlSensitivityMatrix dfp.K s)
    (fun e₁ e₂ c₁ c₂ _ ↦ controlSensitivityMatrix_affine e₁.K e₂.K c₁ c₂ s)
    d₁ d₂ ha hb hab
  linarith

/-- **Theorem 4 (part 2, feasible-set convexity) (`thm:equivalant_control`)**: when the state
and control chance tolerances satisfy `0 < p ≤ 1 / 2` and the terminal mean set `Xf` is convex,
`ConvexSMPCFeasibleSet` is a convex subset of `DisturbanceFeedbackPolicy nx nu setup.horizon`. -/
theorem convexSMPCFeasibleSet_convex {nx nu nw Np Nx Nu : ℕ} {m : Type*}
    [Fintype m] [DecidableEq m]
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx))
    (RY : Matrix (Fin (setup.horizon + 1) × Fin nx) m ℝ)
    (hX : setup.statePoly.IsWellPosed)
    (hU : setup.controlPoly.IsWellPosed)
    (hXf : Convex ℝ Xf) :
    Convex ℝ (ConvexSMPCFeasibleSet setup Xf covf seq k μ₀ RY) := by
  rw [PolytopeConstraints.isWellPosed_iff] at hX hU
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab
  rw [mem_convexSMPCFeasibleSet_iff] at hd₁ hd₂ ⊢
  rcases hd₁ with ⟨hX₁, hU₁, hXf₁, hLMI₁⟩
  rcases hd₂ with ⟨hX₂, hU₂, hXf₂, hLMI₂⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s i
    have hp := hX i
    have hsoc := convexOn_socConstraint
      (fun dfp : DisturbanceFeedbackPolicy nx nu setup.horizon ↦
        (setup.statePoly.α i).ofLp ⬝ᵥ (liftedMean seq k μ₀ dfp.V s.castSucc).ofLp)
      (fun e₁ e₂ c₁ c₂ hc ↦ by
        simp [liftedMean_affine seq k μ₀ e₁.V e₂.V hc, dotProduct_add, dotProduct_smul,
          smul_eq_mul])
      (fun dfp : DisturbanceFeedbackPolicy nx nu setup.horizon ↦
        WithLp.toLp 2 (RYᵀ *ᵥ ((stateSensitivityMatrix seq k dfp.K s.castSucc)ᵀ *ᵥ
          (setup.statePoly.α i).ofLp)))
      (fun e₁ e₂ c₁ c₂ hc ↦ by
        ext l
        simp [stateSensitivityMatrix_affine seq k e₁.K e₂.K hc, Matrix.transpose_add,
          Matrix.transpose_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_smul])
      (stdNormalQuantile_one_sub_nonneg hp.1 hp.2)
    have hle := hsoc.2 (Set.mem_univ d₁) (Set.mem_univ d₂) ha hb hab
    simp only [smul_eq_mul] at hle
    have h1 := mul_le_mul_of_nonneg_left (hX₁ s i) ha
    have h2 := mul_le_mul_of_nonneg_left (hX₂ s i) hb
    have hβ : a * setup.statePoly.β i + b * setup.statePoly.β i = setup.statePoly.β i := by
      rw [← add_mul, hab, one_mul]
    linarith
  · intro s j
    have hp := hU j
    have hsoc := convexOn_socConstraint
      (fun dfp : DisturbanceFeedbackPolicy nx nu setup.horizon ↦
        (setup.controlPoly.α j).ofLp ⬝ᵥ (dfp.V s).ofLp)
      (fun e₁ e₂ c₁ c₂ _ ↦ by
        simp [dotProduct_add, dotProduct_smul, smul_eq_mul])
      (fun dfp : DisturbanceFeedbackPolicy nx nu setup.horizon ↦
        WithLp.toLp 2 (RYᵀ *ᵥ ((controlSensitivityMatrix dfp.K s)ᵀ *ᵥ
          (setup.controlPoly.α j).ofLp)))
      (fun e₁ e₂ c₁ c₂ _ ↦ by
        ext l
        simp [controlSensitivityMatrix_affine, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul])
      (stdNormalQuantile_one_sub_nonneg hp.1 hp.2)
    have hle := hsoc.2 (Set.mem_univ d₁) (Set.mem_univ d₂) ha hb hab
    simp only [smul_eq_mul] at hle
    have h1 := mul_le_mul_of_nonneg_left (hU₁ s j) ha
    have h2 := mul_le_mul_of_nonneg_left (hU₂ s j) hb
    have hβ : a * setup.controlPoly.β j + b * setup.controlPoly.β j = setup.controlPoly.β j := by
      rw [← add_mul, hab, one_mul]
    linarith
  · rw [DisturbanceFeedbackPolicy.add_V, DisturbanceFeedbackPolicy.smul_V,
      DisturbanceFeedbackPolicy.smul_V, liftedMean_affine seq k μ₀ d₁.V d₂.V hab]
    exact hXf hXf₁ hXf₂ ha hb hab
  · have hblk :
        Matrix.fromBlocks covf
          (stateSensitivityMatrix seq k (a • d₁ + b • d₂).K (Fin.last setup.horizon) * RY)
          (RYᵀ * (stateSensitivityMatrix seq k (a • d₁ + b • d₂).K (Fin.last setup.horizon))ᵀ)
          (1 : Matrix m m ℝ) =
        a • Matrix.fromBlocks covf
              (stateSensitivityMatrix seq k d₁.K (Fin.last setup.horizon) * RY)
              (RYᵀ * (stateSensitivityMatrix seq k d₁.K (Fin.last setup.horizon))ᵀ)
              (1 : Matrix m m ℝ) +
          b • Matrix.fromBlocks covf
              (stateSensitivityMatrix seq k d₂.K (Fin.last setup.horizon) * RY)
              (RYᵀ * (stateSensitivityMatrix seq k d₂.K (Fin.last setup.horizon))ᵀ)
              (1 : Matrix m m ℝ) := by
      ext (r | r) (c | c)
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        calc covf r c = covf r c * 1 := (mul_one _).symm
          _ = covf r c * (a + b) := by rw [hab]
          _ = a * covf r c + b * covf r c := by ring
      · simp [stateSensitivityMatrix_affine seq k d₁.K d₂.K hab, Matrix.add_mul, Matrix.smul_mul]
      · simp [stateSensitivityMatrix_affine seq k d₁.K d₂.K hab, Matrix.transpose_add,
          Matrix.transpose_smul, Matrix.mul_add, Matrix.mul_smul]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        calc (1 : Matrix m m ℝ) r c = (1 : Matrix m m ℝ) r c * 1 := (mul_one _).symm
          _ = (1 : Matrix m m ℝ) r c * (a + b) := by rw [hab]
          _ = a * (1 : Matrix m m ℝ) r c + b * (1 : Matrix m m ℝ) r c := by ring
    rw [hblk]
    exact (hLMI₁.smul ha).add (hLMI₂.smul hb)

end

end Papers.arxiv_2410_11107
