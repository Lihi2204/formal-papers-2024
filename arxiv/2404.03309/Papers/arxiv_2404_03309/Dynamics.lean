module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naram Mhaisen and George Iosifidis, "Optimistic Online Non-stochastic Control via FTRL",
arXiv:2404.03309 (v2), https://arxiv.org/abs/2404.03309. Original paper copyright (c) 2024
Naram Mhaisen and George Iosifidis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2404_03309/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2404_03309.Equivalence
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Linear Time-Invariant Dynamics, Disturbance Action Control, and Gradient Bounds

This module formalizes the Linear Time-Invariant (LTI) control dynamics, Disturbance Action
Controller (DAC) parameterization, state unrolling and `d`-step counterfactual state truncation
(Lemma 1), exact separable stage gradients `G_t^{(i)}` and their Frobenius norm bounds, and the
hybrid hint matrix `H_t` with its partial prediction-error decomposition. See `README.md` for
formalization notes on the disturbance index in `nscStageGrad`.

## Main declarations

* `Papers.arxiv_2404_03309.l2OpNorm`, `Papers.arxiv_2404_03309.l2OpNorm_def`,
  `Papers.arxiv_2404_03309.l2OpNorm_nonneg`, `Papers.arxiv_2404_03309.l2OpNorm_mulVec_le`,
  `Papers.arxiv_2404_03309.l2OpNorm_mul_le`, `Papers.arxiv_2404_03309.l2OpNorm_one_le`,
  `Papers.arxiv_2404_03309.l2OpNorm_pow_le`, `Papers.arxiv_2404_03309.l2OpNorm_transpose`,
  `Papers.arxiv_2404_03309.l2OpNorm_le_frobeniusNorm`: Euclidean `ℓ²` operator norm API avoiding
  instance ambiguity with `Matrix.Norms.Frobenius`.
* `Papers.arxiv_2404_03309.stackedDisturbance`,
  `Papers.arxiv_2404_03309.norm_stackedDisturbance_le`,
  `Papers.arxiv_2404_03309.blockDacMatrix`, `Papers.arxiv_2404_03309.splitDacMatrix`,
  `Papers.arxiv_2404_03309.dacAction`, `Papers.arxiv_2404_03309.dacAction_eq_sum_slices`:
  stacked disturbance vectors and DAC policy matrices.
* `Papers.arxiv_2404_03309.ltiState`, `Papers.arxiv_2404_03309.dacLtiState`,
  `Papers.arxiv_2404_03309.dacLtiState_eq_sum`, `Papers.arxiv_2404_03309.truncatedDacState`,
  `Papers.arxiv_2404_03309.norm_dacLtiState_sub_truncatedDacState_le`:
  LTI state recursion, unrolled DAC representation, and exponential truncation error bound.
* `Papers.arxiv_2404_03309.nscLinearCost`, `Papers.arxiv_2404_03309.nscStateTrans`,
  `Papers.arxiv_2404_03309.nscActionTrans`, `Papers.arxiv_2404_03309.nscStageCost`,
  `Papers.arxiv_2404_03309.approx_cost_sum_le`,
  `Papers.arxiv_2404_03309.approx_cost_sum_le_of_lipschitzWith`: separable cost decomposition and
  Lemma 1 (`d`-step OCO-M approximation of LTI control costs).
* `Papers.arxiv_2404_03309.nscStageGrad`,
  `Papers.arxiv_2404_03309.nscStageCost_sub_eq_inner_grad`,
  `Papers.arxiv_2404_03309.norm_nscStageGrad_zero_le`,
  `Papers.arxiv_2404_03309.norm_nscStageGrad_succ_le`:
  exact rank-one matrix gradients of `nscStageCost` and their Frobenius norm upper bounds.
* `Papers.arxiv_2404_03309.nscForwardGrad`, `Papers.arxiv_2404_03309.nscHintMatrix`,
  `Papers.arxiv_2404_03309.norm_sum_forwardGrad_sub_hintMatrix_le`: forward OCO-D gradient, hybrid
  hint matrix combining observed partial gradients with oracle predictions, and partial
  prediction-error bound.

## Source correspondence

* `arXiv:2404.03309v2`:
  - LTI dynamics (Section I), DAC action and unrolled state (Section III):
    `Papers.arxiv_2404_03309.ltiState`, `Papers.arxiv_2404_03309.dacAction`,
    `Papers.arxiv_2404_03309.dacAction_eq_sum_slices`, `Papers.arxiv_2404_03309.dacLtiState`,
    `Papers.arxiv_2404_03309.dacLtiState_eq_sum`.
  - Separable stage costs and state/action transition maps (Section IV):
    `Papers.arxiv_2404_03309.nscStageCost`, `Papers.arxiv_2404_03309.nscStateTrans`,
    `Papers.arxiv_2404_03309.nscActionTrans`.
  - Stage gradients and Frobenius norm bounds (Section IV): `Papers.arxiv_2404_03309.nscStageGrad`,
    `Papers.arxiv_2404_03309.nscStageCost_sub_eq_inner_grad`,
    `Papers.arxiv_2404_03309.norm_nscStageGrad_zero_le`,
    `Papers.arxiv_2404_03309.norm_nscStageGrad_succ_le`.
  - Hybrid hint matrix and partial prediction-error expansion (Section IV):
    `Papers.arxiv_2404_03309.nscHintMatrix`,
    `Papers.arxiv_2404_03309.norm_sum_forwardGrad_sub_hintMatrix_le`.
  - Lemma 1 and counterfactual state truncation (Section IV-A):
    `Papers.arxiv_2404_03309.truncatedDacState`,
    `Papers.arxiv_2404_03309.norm_dacLtiState_sub_truncatedDacState_le`,
    `Papers.arxiv_2404_03309.approx_cost_sum_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03309

open scoped InnerProductSpace Matrix

/-! ### 1. Euclidean Operator Norm Helper API -/

section L2OpNormAPI

open scoped Matrix.Norms.L2Operator

/-- Euclidean `ℓ²` operator norm on real matrices, packaged as a function so it coexists without
typeclass ambiguity alongside `Matrix.Norms.Frobenius`. -/
def l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) : ℝ := ‖A‖

/-- Definitional unfolding of `l2OpNorm`. -/
lemma l2OpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    l2OpNorm A = ‖A‖ := rfl

/-- The Euclidean operator norm is nonnegative. -/
@[simp]
lemma l2OpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    0 ≤ l2OpNorm A := norm_nonneg A

/-- Action of a matrix on a Euclidean vector is bounded by `l2OpNorm A * ‖x‖`. -/
theorem l2OpNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(WithLp.equiv 2 (m → ℝ)).symm (A *ᵥ x.ofLp)‖ ≤ l2OpNorm A * ‖x‖ :=
  A.l2_opNorm_mulVec x

/-- Submultiplicativity of `l2OpNorm`. -/
theorem l2OpNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B :=
  Matrix.l2_opNorm_mul A B

/-- The identity matrix has `l2OpNorm` at most `1` (including in dimension `0`). -/
theorem l2OpNorm_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    l2OpNorm (1 : Matrix n n ℝ) ≤ 1 :=
  Matrix.l2_opNorm_one_le

/-- Power bound for `l2OpNorm`: `l2OpNorm (A ^ k) ≤ (l2OpNorm A) ^ k`. -/
theorem l2OpNorm_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) :
    l2OpNorm (A ^ k) ≤ (l2OpNorm A) ^ k := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero]
      exact l2OpNorm_one_le
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (l2OpNorm_mul_le (A ^ k) A).trans
        (mul_le_mul_of_nonneg_right ih (l2OpNorm_nonneg A))

/-- Transposition preserves `l2OpNorm` for real matrices. -/
@[simp]
theorem l2OpNorm_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : l2OpNorm Aᵀ = l2OpNorm A := by
  simpa only [l2OpNorm_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose A

end L2OpNormAPI

section L2OpFrobenius

open scoped Matrix.Norms.Frobenius

/-- The Euclidean operator norm is bounded above by the Frobenius norm. -/
theorem l2OpNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : l2OpNorm A ≤ ‖A‖ := by
  classical
  have hfrob_nonneg : 0 ≤ ‖A‖ := norm_nonneg A
  rw [l2OpNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hfrob_nonneg fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfrob_nonneg (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let row : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ A i j)
  have hinner :
      (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x).ofLp i =
        ⟪row, x⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp [row, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
  rw [hinner]
  have hcs := abs_real_inner_le_norm row x
  have hsq : |⟪row, x⟫_ℝ| ^ 2 ≤ (‖row‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  simpa only [row, sq] using hsq

end L2OpFrobenius

/-! ### 2. Stacked Disturbances and Disturbance Action Control (DAC) -/

section DacPolicy

open scoped Matrix.Norms.Frobenius

/-- Stacked disturbance vector `\overline{\vec{w}}_s = (\vec{w}_s, \vec{w}_{s-1}, \dots,
\vec{w}_{s-p+1})` in `EuclideanSpace ℝ (Fin p × Fin d_x)`. -/
def stackedDisturbance {d_x : ℕ} (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (p : ℕ) (s : ℤ) :
    EuclideanSpace ℝ (Fin p × Fin d_x) :=
  WithLp.toLp 2 fun jk : Fin p × Fin d_x ↦ w (s - (jk.1.val : ℤ)) jk.2

/-- Definitional unfolding of `stackedDisturbance`. -/
lemma stackedDisturbance_def {d_x : ℕ} (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (p : ℕ) (s : ℤ) :
    stackedDisturbance w p s =
      WithLp.toLp 2 fun jk : Fin p × Fin d_x ↦ w (s - (jk.1.val : ℤ)) jk.2 := rfl

/-- Pointwise evaluation of `stackedDisturbance`. -/
@[simp, grind =]
lemma stackedDisturbance_apply {d_x : ℕ} (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (p : ℕ) (s : ℤ)
    (jk : Fin p × Fin d_x) :
    stackedDisturbance w p s jk = w (s - (jk.1.val : ℤ)) jk.2 := rfl

/-- When disturbances vanish before time `1`, `stackedDisturbance w p s = 0` for all `s < 1`. -/
lemma stackedDisturbance_eq_zero_of_lt {d_x : ℕ} {w : ℤ → EuclideanSpace ℝ (Fin d_x)}
    (hw : ∀ τ : ℤ, τ < 1 → w τ = 0) (p : ℕ) {s : ℤ} (hs : s < 1) :
    stackedDisturbance w p s = 0 := by
  ext jk
  have hlt : s - (jk.1.val : ℤ) < 1 := by omega
  simp [hw _ hlt]

/-- Euclidean `ℓ²` norm of `stackedDisturbance w p s` is at most `√p * w_bound`. -/
theorem norm_stackedDisturbance_le_sqrt_mul {d_x : ℕ} {w : ℤ → EuclideanSpace ℝ (Fin d_x)}
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound) (p : ℕ) (s : ℤ) :
    ‖stackedDisturbance w p s‖ ≤ Real.sqrt (p : ℝ) * w_bound := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hw_nonneg)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type]
  calc
    ∑ j : Fin p, ∑ k : Fin d_x, (stackedDisturbance w p s (j, k)) ^ 2
        = ∑ j : Fin p, ‖w (s - (j.val : ℤ))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [EuclideanSpace.real_norm_sq_eq]
          rfl
    _ ≤ ∑ _j : Fin p, w_bound ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw _) 2
    _ = (p : ℝ) * w_bound ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Euclidean `ℓ²` norm of `stackedDisturbance w p s` is at most `p * w_bound`. -/
theorem norm_stackedDisturbance_le {d_x : ℕ} {w : ℤ → EuclideanSpace ℝ (Fin d_x)}
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound) (p : ℕ) (s : ℤ) :
    ‖stackedDisturbance w p s‖ ≤ (p : ℝ) * w_bound := by
  refine (norm_stackedDisturbance_le_sqrt_mul hw_nonneg hw p s).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hw_nonneg
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hsq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg p))

/-- Concatenation `[M^[1] | ... | M^[p]]` of `p` slice matrices `Fin p → Matrix (Fin d_u)
(Fin d_x) ℝ` into a single `Matrix (Fin d_u) (Fin p × Fin d_x) ℝ`. -/
def blockDacMatrix {d_u d_x p : ℕ} (M : Fin p → Matrix (Fin d_u) (Fin d_x) ℝ) :
    Matrix (Fin d_u) (Fin p × Fin d_x) ℝ :=
  Matrix.of fun i jk ↦ M jk.1 i jk.2

/-- Definitional unfolding of `blockDacMatrix`. -/
lemma blockDacMatrix_def {d_u d_x p : ℕ} (M : Fin p → Matrix (Fin d_u) (Fin d_x) ℝ) :
    blockDacMatrix M = Matrix.of fun i jk ↦ M jk.1 i jk.2 := rfl

/-- Entrywise evaluation of `blockDacMatrix`. -/
@[simp, grind =]
lemma blockDacMatrix_apply {d_u d_x p : ℕ} (M : Fin p → Matrix (Fin d_u) (Fin d_x) ℝ)
    (i : Fin d_u) (jk : Fin p × Fin d_x) :
    blockDacMatrix M i jk = M jk.1 i jk.2 := rfl

/-- Extraction of the `p` individual `d_u × d_x` slice matrices from a block DAC matrix. -/
def splitDacMatrix {d_u d_x p : ℕ} (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    Fin p → Matrix (Fin d_u) (Fin d_x) ℝ :=
  fun j ↦ Matrix.of fun i k ↦ M i (j, k)

/-- Definitional unfolding of `splitDacMatrix`. -/
lemma splitDacMatrix_def {d_u d_x p : ℕ} (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    splitDacMatrix M = fun j ↦ Matrix.of fun i k ↦ M i (j, k) := rfl

/-- Entrywise evaluation of `splitDacMatrix`. -/
@[simp, grind =]
lemma splitDacMatrix_apply {d_u d_x p : ℕ} (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ)
    (j : Fin p) (i : Fin d_u) (k : Fin d_x) :
    splitDacMatrix M j i k = M i (j, k) := rfl

/-- Re-concatenating `splitDacMatrix M` recovers `M`. -/
@[simp]
lemma blockDacMatrix_splitDacMatrix {d_u d_x p : ℕ} (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    blockDacMatrix (splitDacMatrix M) = M := by
  ext i ⟨j, k⟩
  rfl

/-- Splitting `blockDacMatrix M` recovers the original slice family `M`. -/
@[simp]
lemma splitDacMatrix_blockDacMatrix {d_u d_x p : ℕ}
    (M : Fin p → Matrix (Fin d_u) (Fin d_x) ℝ) :
    splitDacMatrix (blockDacMatrix M) = M := by
  ext j i k
  rfl

/-- Disturbance Action Controller (DAC) action `\vec{u}_t = M \overline{\vec{w}}_{t-1}`
(with zero linear state feedback `K = 0`). -/
def dacAction {d_u d_x p : ℕ} (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (t : ℤ) : EuclideanSpace ℝ (Fin d_u) :=
  (WithLp.equiv 2 (Fin d_u → ℝ)).symm (M *ᵥ (stackedDisturbance w p (t - 1)).ofLp)

/-- Definitional unfolding of `dacAction`. -/
lemma dacAction_def {d_u d_x p : ℕ} (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (t : ℤ) :
    dacAction M w t =
      (WithLp.equiv 2 (Fin d_u → ℝ)).symm (M *ᵥ (stackedDisturbance w p (t - 1)).ofLp) := rfl

/-- `dacAction` on a block-concatenated policy `blockDacMatrix M` equals the slicewise sum
`∑ j : Fin p, M j \vec{w}_{t - 1 - j}`. -/
theorem dacAction_eq_sum_slices {d_u d_x p : ℕ}
    (M : Fin p → Matrix (Fin d_u) (Fin d_x) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (t : ℤ) :
    dacAction (blockDacMatrix M) w t =
      ∑ j : Fin p,
        (WithLp.equiv 2 (Fin d_u → ℝ)).symm
          (M j *ᵥ (w (t - 1 - (j.val : ℤ))).ofLp) := by
  ext i
  have hsum :
      (∑ j : Fin p,
        (WithLp.equiv 2 (Fin d_u → ℝ)).symm
          (M j *ᵥ (w (t - 1 - (j.val : ℤ))).ofLp)).ofLp i =
      ∑ j : Fin p,
        ((WithLp.equiv 2 (Fin d_u → ℝ)).symm
          (M j *ᵥ (w (t - 1 - (j.val : ℤ))).ofLp)).ofLp i := by
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg (((WithLp.equiv 2 (Fin d_u → ℝ)).symm
          (M a *ᵥ (w (t - 1 - (a.val : ℤ))).ofLp)).ofLp i + ·) ih
  rw [hsum, dacAction_def, WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  rfl

end DacPolicy

/-! ### 3. LTI State Evolution, Unrolling, and Counterfactual Truncation -/

section LtiDynamics

open scoped Matrix.Norms.Frobenius

private lemma withLp_symm_add {n : Type*} (u v : n → ℝ) :
    (WithLp.equiv 2 (n → ℝ)).symm (u + v) =
      (WithLp.equiv 2 (n → ℝ)).symm u + (WithLp.equiv 2 (n → ℝ)).symm v := rfl

private lemma withLp_ofLp_symm {n : Type*} (u : n → ℝ) :
    ((WithLp.equiv 2 (n → ℝ)).symm u).ofLp = u := rfl

/-- LTI state trajectory `\vec{x}_{t+1} = A \vec{x}_t + B \vec{u}_t + \vec{w}_t` initialized at
`\vec{x}_0 = \vec{0}` (so `\vec{x}_1 = \vec{0}` whenever `\vec{w}_0 = \vec{0}` and
`\vec{u}_0 = \vec{0}`). -/
def ltiState {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (u : ℕ → EuclideanSpace ℝ (Fin d_u)) : ℕ → EuclideanSpace ℝ (Fin d_x)
  | 0 => 0
  | t + 1 =>
      (WithLp.equiv 2 (Fin d_x → ℝ)).symm (A *ᵥ (ltiState A B w u t).ofLp) +
        (WithLp.equiv 2 (Fin d_x → ℝ)).symm (B *ᵥ (u t).ofLp) +
        w (t : ℤ)

/-- Base value `ltiState A B w u 0 = 0`. -/
@[simp]
lemma ltiState_zero {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (u : ℕ → EuclideanSpace ℝ (Fin d_u)) :
    ltiState A B w u 0 = 0 := rfl

/-- One-step LTI state transition `\vec{x}_{t+1} = A \vec{x}_t + B \vec{u}_t + \vec{w}_t`. -/
@[simp]
lemma ltiState_succ {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (u : ℕ → EuclideanSpace ℝ (Fin d_u)) (t : ℕ) :
    ltiState A B w u (t + 1) =
      (WithLp.equiv 2 (Fin d_x → ℝ)).symm (A *ᵥ (ltiState A B w u t).ofLp) +
        (WithLp.equiv 2 (Fin d_x → ℝ)).symm (B *ᵥ (u t).ofLp) +
        w (t : ℤ) := rfl

/-- State trajectory generated by time-varying DAC policies `M : ℤ → Matrix (Fin d_u)
(Fin p × Fin d_x) ℝ`. -/
def dacLtiState {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (p : ℕ)
    (M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) : ℕ → EuclideanSpace ℝ (Fin d_x) :=
  ltiState A B w (fun t ↦ dacAction (M (t : ℤ)) w (t : ℤ))

/-- Definitional unfolding of `dacLtiState`. -/
lemma dacLtiState_def {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (p : ℕ)
    (M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    dacLtiState A B w p M =
      ltiState A B w (fun t ↦ dacAction (M (t : ℤ)) w (t : ℤ)) := rfl

/-- Under zero initial disturbances (`\vec{w}_\tau = \vec{0}` for `\tau < 1`), the initial
state at time `t = 1` is `\vec{x}_1 = \vec{0}`. -/
@[simp]
theorem dacLtiState_one_eq_zero {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw : ∀ τ : ℤ, τ < 1 → w τ = 0) (p : ℕ)
    (M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    dacLtiState A B w p M 1 = 0 := by
  rw [dacLtiState_def, ltiState_succ, ltiState_zero, dacAction_def,
    stackedDisturbance_eq_zero_of_lt hw p (by norm_num)]
  simp [hw 0 (by norm_num)]

private lemma withLp_symm_mulVec_add {n : Type*} (u v : EuclideanSpace ℝ n) :
    (u + v).ofLp = u.ofLp + v.ofLp := rfl

private lemma withLp_symm_sum {m ι : Type*} (s : Finset ι) (f : ι → m → ℝ) :
    (WithLp.equiv 2 (m → ℝ)).symm (∑ i ∈ s, f i) =
      ∑ i ∈ s, (WithLp.equiv 2 (m → ℝ)).symm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl

private lemma ofLp_sum {m ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ m) :
    (∑ i ∈ s, f i).ofLp = ∑ i ∈ s, (f i).ofLp := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl

/-- Closed-form unrolling of `dacLtiState` at `t + 1` in terms of `M_{t-i}` and past
disturbances. -/
theorem dacLtiState_eq_sum {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw : ∀ τ : ℤ, τ < 1 → w τ = 0) (p : ℕ)
    (M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) (t : ℕ) :
    dacLtiState A B w p M (t + 1) =
      ∑ i ∈ Finset.range (t + 1),
        ((WithLp.equiv 2 (Fin d_x → ℝ)).symm
          ((A ^ i * B) *ᵥ
            (M ((t : ℤ) - (i : ℤ)) *ᵥ
              (stackedDisturbance w p ((t : ℤ) - (i : ℤ) - 1)).ofLp)) +
          (WithLp.equiv 2 (Fin d_x → ℝ)).symm
            (A ^ i *ᵥ (w ((t : ℤ) - (i : ℤ))).ofLp)) := by
  induction t with
  | zero =>
      rw [dacLtiState_one_eq_zero A B hw p M, Finset.sum_range_one]
      simp only [Nat.cast_zero, sub_zero, zero_sub, pow_zero, Matrix.one_mul]
      rw [stackedDisturbance_eq_zero_of_lt hw p (by norm_num), hw 0 (by norm_num)]
      simp
  | succ t ih =>
      rw [dacLtiState_def, ltiState_succ, ← dacLtiState_def, ih]
      conv_rhs => rw [Finset.sum_range_succ']
      have hA_sum :
          (WithLp.equiv 2 (Fin d_x → ℝ)).symm
            (A *ᵥ
              (∑ i ∈ Finset.range (t + 1),
                ((WithLp.equiv 2 (Fin d_x → ℝ)).symm
                  ((A ^ i * B) *ᵥ
                    (M ((t : ℤ) - (i : ℤ)) *ᵥ
                      (stackedDisturbance w p ((t : ℤ) - (i : ℤ) - 1)).ofLp)) +
                  (WithLp.equiv 2 (Fin d_x → ℝ)).symm
                    (A ^ i *ᵥ (w ((t : ℤ) - (i : ℤ))).ofLp))).ofLp) =
          ∑ i ∈ Finset.range (t + 1),
            ((WithLp.equiv 2 (Fin d_x → ℝ)).symm
              ((A ^ (i + 1) * B) *ᵥ
                (M (((t + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) *ᵥ
                  (stackedDisturbance w p (((t + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) - 1)).ofLp)) +
              (WithLp.equiv 2 (Fin d_x → ℝ)).symm
                (A ^ (i + 1) *ᵥ (w (((t + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ))).ofLp)) := by
        rw [ofLp_sum, Matrix.mulVec_sum, withLp_symm_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx1 : ((t + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = (t : ℤ) - (i : ℤ) := by omega
        rw [hidx1, withLp_symm_mulVec_add, Matrix.mulVec_add, withLp_symm_add,
          withLp_ofLp_symm, withLp_ofLp_symm]
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      rw [hA_sum, add_assoc]
      congr 1
      simp only [Nat.cast_zero, sub_zero, pow_zero, Matrix.one_mul, Matrix.one_mulVec,
        dacAction_def, withLp_ofLp_symm]
      abel

/-- Counterfactual `d`-step truncated state `\hat{\vec{x}}_t` reached from `\vec{0}` over the
most recent `d` DAC policies `M_{t-d}, \dots, M_{t-1}`. -/
def truncatedDacState {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (p : ℕ)
    (M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ)
    (d t : ℕ) : EuclideanSpace ℝ (Fin d_x) :=
  ∑ i ∈ Finset.range d,
    ((WithLp.equiv 2 (Fin d_x → ℝ)).symm
      ((A ^ i * B) *ᵥ
        (M ((t : ℤ) - (i : ℤ) - 1) *ᵥ
          (stackedDisturbance w p ((t : ℤ) - (i : ℤ) - 2)).ofLp)) +
      (WithLp.equiv 2 (Fin d_x → ℝ)).symm
        (A ^ i *ᵥ (w ((t : ℤ) - (i : ℤ) - 1)).ofLp))

/-- Definitional unfolding of `truncatedDacState`. -/
lemma truncatedDacState_def {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (p : ℕ)
    (M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ)
    (d t : ℕ) :
    truncatedDacState A B w p M d t =
      ∑ i ∈ Finset.range d,
        ((WithLp.equiv 2 (Fin d_x → ℝ)).symm
          ((A ^ i * B) *ᵥ
            (M ((t : ℤ) - (i : ℤ) - 1) *ᵥ
              (stackedDisturbance w p ((t : ℤ) - (i : ℤ) - 2)).ofLp)) +
          (WithLp.equiv 2 (Fin d_x → ℝ)).symm
            (A ^ i *ᵥ (w ((t : ℤ) - (i : ℤ) - 1)).ofLp)) := rfl

/-- Exact tail difference between the true DAC state `dacLtiState` and the `d`-step truncated
state `truncatedDacState` for all `t ≥ 1`. -/
theorem dacLtiState_sub_truncatedDacState {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw : ∀ τ : ℤ, τ < 1 → w τ = 0) (p : ℕ)
    (M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    dacLtiState A B w p M t - truncatedDacState A B w p M d t =
      ∑ i ∈ Finset.Ico d t,
        ((WithLp.equiv 2 (Fin d_x → ℝ)).symm
          ((A ^ i * B) *ᵥ
            (M ((t : ℤ) - (i : ℤ) - 1) *ᵥ
              (stackedDisturbance w p ((t : ℤ) - (i : ℤ) - 2)).ofLp)) +
          (WithLp.equiv 2 (Fin d_x → ℝ)).symm
            (A ^ i *ᵥ (w ((t : ℤ) - (i : ℤ) - 1)).ofLp)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, by omega⟩
  rw [dacLtiState_eq_sum A B hw p M k, truncatedDacState_def]
  have hcast1 : ∀ i : ℕ, ((k + 1 : ℕ) : ℤ) - (i : ℤ) - 1 = (k : ℤ) - (i : ℤ) := by
    intro i; omega
  have hcast2 : ∀ i : ℕ, ((k + 1 : ℕ) : ℤ) - (i : ℤ) - 2 = (k : ℤ) - (i : ℤ) - 1 := by
    intro i; omega
  simp_rw [hcast1, hcast2]
  by_cases hdk : d ≤ k + 1
  · have hsplit :
        Finset.range (k + 1) = Finset.range d ∪ Finset.Ico d (k + 1) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range d) (Finset.Ico d (k + 1)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_range] at hi1
      rw [Finset.mem_Ico] at hi2
      omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  · push Not at hdk
    have hico : Finset.Ico d (k + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hico, Finset.sum_empty, sub_eq_zero]
    have hsplit : Finset.range d = Finset.range (k + 1) ∪ Finset.Ico (k + 1) d := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) d) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_range] at hi1
      rw [Finset.mem_Ico] at hi2
      omega
    rw [hsplit, Finset.sum_union hdisj, eq_comm, add_eq_left]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [stackedDisturbance_eq_zero_of_lt hw p (by omega), hw _ (by omega)]
    simp

/-- Exponentially decaying upper bound on `‖\vec{x}_t - \hat{\vec{x}}_t‖` when
`l2OpNorm A ≤ 1 - δ` (`0 < δ ≤ 1`), `‖B‖ ≤ κ_B`, `‖M_s‖ ≤ κ_M`, and `‖w_τ‖ ≤ w_bound`. -/
theorem norm_dacLtiState_sub_truncatedDacState_le_pow {d_x d_u : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    (p : ℕ) {M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ}
    {κ_B κ_M δ : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hκM_nonneg : 0 ≤ κ_M) (hM : ∀ s : ℤ, ‖M s‖ ≤ κ_M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ‖dacLtiState A B w p M t - truncatedDacState A B w p M d t‖ ≤
      w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (1 - δ) ^ d / δ := by
  rw [dacLtiState_sub_truncatedDacState A B hw_init p M d ht]
  have h1δ_nonneg : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
  have hB_op : l2OpNorm B ≤ κ_B := (l2OpNorm_le_frobeniusNorm B).trans hB
  have hterm : ∀ i : ℕ,
      ‖(WithLp.equiv 2 (Fin d_x → ℝ)).symm
          ((A ^ i * B) *ᵥ
            (M ((t : ℤ) - (i : ℤ) - 1) *ᵥ
              (stackedDisturbance w p ((t : ℤ) - (i : ℤ) - 2)).ofLp)) +
        (WithLp.equiv 2 (Fin d_x → ℝ)).symm
          (A ^ i *ᵥ (w ((t : ℤ) - (i : ℤ) - 1)).ofLp)‖ ≤
      w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (1 - δ) ^ i := by
    intro i
    have hA_pow : l2OpNorm (A ^ i) ≤ (1 - δ) ^ i :=
      (l2OpNorm_pow_le A i).trans (pow_le_pow_left₀ (l2OpNorm_nonneg A) hA i)
    have hM_op : l2OpNorm (M ((t : ℤ) - (i : ℤ) - 1)) ≤ κ_M :=
      (l2OpNorm_le_frobeniusNorm _).trans (hM _)
    have hw_stack : ‖stackedDisturbance w p ((t : ℤ) - (i : ℤ) - 2)‖ ≤ (p : ℝ) * w_bound :=
      norm_stackedDisturbance_le hw_nonneg hw p _
    let v_u : EuclideanSpace ℝ (Fin d_u) :=
      (WithLp.equiv 2 (Fin d_u → ℝ)).symm
        (M ((t : ℤ) - (i : ℤ) - 1) *ᵥ (stackedDisturbance w p ((t : ℤ) - (i : ℤ) - 2)).ofLp)
    have hv_u : ‖v_u‖ ≤ κ_M * ((p : ℝ) * w_bound) :=
      (l2OpNorm_mulVec_le _ _).trans (mul_le_mul hM_op hw_stack (norm_nonneg _) hκM_nonneg)
    have hpart1 :
        ‖(WithLp.equiv 2 (Fin d_x → ℝ)).symm
          ((A ^ i * B) *ᵥ
            (M ((t : ℤ) - (i : ℤ) - 1) *ᵥ
              (stackedDisturbance w p ((t : ℤ) - (i : ℤ) - 2)).ofLp))‖ ≤
        (1 - δ) ^ i * κ_B * (κ_M * ((p : ℝ) * w_bound)) := by
      have heq :
          (A ^ i * B) *ᵥ
            (M ((t : ℤ) - (i : ℤ) - 1) *ᵥ
              (stackedDisturbance w p ((t : ℤ) - (i : ℤ) - 2)).ofLp) =
          (A ^ i * B) *ᵥ v_u.ofLp := rfl
      rw [heq]
      refine (l2OpNorm_mulVec_le (A ^ i * B) v_u).trans ?_
      have hAB : l2OpNorm (A ^ i * B) ≤ (1 - δ) ^ i * κ_B :=
        (l2OpNorm_mul_le (A ^ i) B).trans
          (mul_le_mul hA_pow hB_op (l2OpNorm_nonneg B) (pow_nonneg h1δ_nonneg i))
      exact mul_le_mul hAB hv_u (norm_nonneg v_u) (mul_nonneg (pow_nonneg h1δ_nonneg i) hκB_nonneg)
    have hpart2 :
        ‖(WithLp.equiv 2 (Fin d_x → ℝ)).symm
          (A ^ i *ᵥ (w ((t : ℤ) - (i : ℤ) - 1)).ofLp)‖ ≤
        (1 - δ) ^ i * w_bound :=
      (l2OpNorm_mulVec_le (A ^ i) _).trans
        (mul_le_mul hA_pow (hw _) (norm_nonneg _) (pow_nonneg h1δ_nonneg i))
    refine (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq ?_)
    ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
  by_cases hdt : d ≤ t
  · have hbij :
        ∑ i ∈ Finset.Ico d t, w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (1 - δ) ^ i =
          (w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (1 - δ) ^ d) *
            ∑ k ∈ Finset.range (t - d), (1 - δ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i hi ↦ i - d) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        rw [Finset.mem_Ico] at hi₁ hi₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨d + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_Ico] at hi
        have hid : d + (i - d) = i := by omega
        calc
          w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (1 - δ) ^ i
              = w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (1 - δ) ^ (d + (i - d)) := by rw [hid]
          _ = w_bound * (κ_B * κ_M * (p : ℝ) + 1) * ((1 - δ) ^ d * (1 - δ) ^ (i - d)) := by
                rw [pow_add]
          _ = w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (1 - δ) ^ d * (1 - δ) ^ (i - d) := by ring
    rw [hbij, mul_div_assoc]
    have hcoeff_nonneg : 0 ≤ w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (1 - δ) ^ d := by
      positivity
    rw [div_eq_mul_one_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_one_sub_pow_le hδ₀ hδ₁ (t - d)) hcoeff_nonneg
  · push Not at hdt
    rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    positivity

/-- Logarithm-threshold state-truncation bound: for `d ≥ (1 / δ) * Real.log (z * T / (δ * ε))`
with `z = w * (κ_B * κ_M * p + 1)`, `‖\vec{x}_t - \hat{\vec{x}}_t‖ ≤ ε / T` for all
`t ∈ Finset.Icc 1 T`. -/
theorem norm_dacLtiState_sub_truncatedDacState_le {d_x d_u : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    (p : ℕ) {M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ}
    {κ_B κ_M δ ε : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hκM_nonneg : 0 ≤ κ_M) (hM : ∀ s : ℤ, ‖M s‖ ≤ κ_M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (hε : 0 < ε) (T d : ℕ)
    (hd : (1 / δ) * Real.log (w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (T : ℝ) / (δ * ε)) ≤
      (d : ℝ))
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ‖dacLtiState A B w p M t - truncatedDacState A B w p M d t‖ ≤ ε / (T : ℝ) := by
  rw [Finset.mem_Icc] at ht
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  rcases eq_or_lt_of_le hw_nonneg with rfl | hw_pos
  · have hle := norm_dacLtiState_sub_truncatedDacState_le_pow hw_init le_rfl hw p
      hκB_nonneg hB hκM_nonneg hM hδ₀ hδ₁ hA d ht.1
    simp only [zero_mul, zero_div] at hle
    exact hle.trans (div_nonneg hε.le hT_pos.le)
  · set z : ℝ := w_bound * (κ_B * κ_M * (p : ℝ) + 1)
    have hz_pos : 0 < z := by positivity
    have hpow : (1 - δ) ^ d ≤ Real.exp (-(d : ℝ) * δ) := by
      have h1 : 1 - δ ≤ Real.exp (-δ) := by
        linarith [Real.add_one_le_exp (-δ)]
      calc
        (1 - δ) ^ d ≤ (Real.exp (-δ)) ^ d := pow_le_pow_left₀ (sub_nonneg.mpr hδ₁) h1 d
        _ = Real.exp ((d : ℝ) * (-δ)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(d : ℝ) * δ) := by ring_nf
    have hlog_le : Real.log (z * (T : ℝ) / (δ * ε)) ≤ (d : ℝ) * δ := by
      have hmul := mul_le_mul_of_nonneg_right hd hδ₀.le
      have hcancel : (1 / δ) * Real.log (z * (T : ℝ) / (δ * ε)) * δ =
          Real.log (z * (T : ℝ) / (δ * ε)) := by
        field_simp [hδ₀.ne']
      linarith
    have hexp_le : Real.exp (-(d : ℝ) * δ) ≤ δ * ε / (z * (T : ℝ)) := by
      have harg_pos : 0 < z * (T : ℝ) / (δ * ε) := by positivity
      calc
        Real.exp (-(d : ℝ) * δ)
            ≤ Real.exp (-Real.log (z * (T : ℝ) / (δ * ε))) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (z * (T : ℝ) / (δ * ε))))⁻¹ := Real.exp_neg _
        _ = (z * (T : ℝ) / (δ * ε))⁻¹ := by rw [Real.exp_log harg_pos]
        _ = δ * ε / (z * (T : ℝ)) := inv_div _ _
    have hbase := norm_dacLtiState_sub_truncatedDacState_le_pow hw_init hw_pos.le hw p
      hκB_nonneg hB hκM_nonneg hM hδ₀ hδ₁ hA d ht.1
    refine hbase.trans ?_
    calc
      z * (1 - δ) ^ d / δ
          ≤ z * Real.exp (-(d : ℝ) * δ) / δ := by
            gcongr
      _ ≤ z * (δ * ε / (z * (T : ℝ))) / δ := by
            gcongr
      _ = ε / (T : ℝ) := by
            field_simp [hz_pos.ne', hδ₀.ne', hT_pos.ne']

end LtiDynamics

/-! ### 4. Separable Stage Costs and Lemma 1 Cost Approximation -/

section StageCosts

open scoped Matrix.Norms.Frobenius

/-- Linear stage cost `c_t(\vec{x}, \vec{u}) = \langle \vec{\alpha}_t, \vec{x} \rangle +
\langle \vec{\beta}_t, \vec{u} \rangle`. -/
def nscLinearCost {d_x d_u : ℕ} (α_t : EuclideanSpace ℝ (Fin d_x))
    (β_t : EuclideanSpace ℝ (Fin d_u))
    (x : EuclideanSpace ℝ (Fin d_x)) (u : EuclideanSpace ℝ (Fin d_u)) : ℝ :=
  ⟪α_t, x⟫_ℝ + ⟪β_t, u⟫_ℝ

/-- Definitional unfolding of `nscLinearCost`. -/
lemma nscLinearCost_def {d_x d_u : ℕ} (α_t : EuclideanSpace ℝ (Fin d_x))
    (β_t : EuclideanSpace ℝ (Fin d_u))
    (x : EuclideanSpace ℝ (Fin d_x)) (u : EuclideanSpace ℝ (Fin d_u)) :
    nscLinearCost α_t β_t x u = ⟪α_t, x⟫_ℝ + ⟪β_t, u⟫_ℝ := rfl

/-- If `nscLinearCost α_t β_t` is `l`-Lipschitz on the product space, then `‖α_t‖ ≤ l` and
`‖β_t‖ ≤ l`. -/
theorem norm_le_of_lipschitzWith_nscLinearCost {d_x d_u : ℕ}
    {α_t : EuclideanSpace ℝ (Fin d_x)} {β_t : EuclideanSpace ℝ (Fin d_u)} {l : NNReal}
    (hlip : LipschitzWith l
      (fun p : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_u) ↦
        nscLinearCost α_t β_t p.1 p.2)) :
    ‖α_t‖ ≤ (l : ℝ) ∧ ‖β_t‖ ≤ (l : ℝ) := by
  constructor
  · have h := hlip.dist_le_mul (α_t, (0 : EuclideanSpace ℝ (Fin d_u))) (0, 0)
    have hdist : dist (α_t, (0 : EuclideanSpace ℝ (Fin d_u))) (0, 0) = ‖α_t‖ := by
      simp [Prod.dist_eq, dist_zero_right]
    have hval :
        dist (nscLinearCost α_t β_t α_t 0) (nscLinearCost α_t β_t 0 0) = ‖α_t‖ ^ 2 := by
      rw [Real.dist_eq, nscLinearCost_def, nscLinearCost_def, inner_zero_right, inner_zero_right,
        add_zero, add_zero, sub_zero, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖α_t‖)]
    rw [hdist, hval] at h
    rcases eq_or_lt_of_le (norm_nonneg α_t) with h0 | hpos
    · rw [← h0]; exact NNReal.coe_nonneg l
    · nlinarith
  · have h := hlip.dist_le_mul ((0 : EuclideanSpace ℝ (Fin d_x)), β_t) (0, 0)
    have hdist : dist ((0 : EuclideanSpace ℝ (Fin d_x)), β_t) (0, 0) = ‖β_t‖ := by
      simp [Prod.dist_eq, dist_zero_right]
    have hval :
        dist (nscLinearCost α_t β_t 0 β_t) (nscLinearCost α_t β_t 0 0) = ‖β_t‖ ^ 2 := by
      rw [Real.dist_eq, nscLinearCost_def, nscLinearCost_def, inner_zero_right, inner_zero_right,
        zero_add, zero_add, sub_zero, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖β_t‖)]
    rw [hdist, hval] at h
    rcases eq_or_lt_of_le (norm_nonneg β_t) with h0 | hpos
    · rw [← h0]; exact NNReal.coe_nonneg l
    · nlinarith

/-- State contribution map `\vec{\psi}_t^i(M) = A^i (B M \overline{\vec{w}}_{t-i-2} +
\vec{w}_{t-i-1})` indexed at time `t`. -/
def nscStateTrans {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (p : ℕ) (i : ℕ) (t : ℤ)
    (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) : EuclideanSpace ℝ (Fin d_x) :=
  (WithLp.equiv 2 (Fin d_x → ℝ)).symm
    ((A ^ i * B) *ᵥ (M *ᵥ (stackedDisturbance w p (t - (i : ℤ) - 2)).ofLp)) +
    (WithLp.equiv 2 (Fin d_x → ℝ)).symm (A ^ i *ᵥ (w (t - (i : ℤ) - 1)).ofLp)

/-- Definitional unfolding of `nscStateTrans`. -/
lemma nscStateTrans_def {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (p : ℕ) (i : ℕ) (t : ℤ)
    (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    nscStateTrans A B w p i t M =
      (WithLp.equiv 2 (Fin d_x → ℝ)).symm
        ((A ^ i * B) *ᵥ (M *ᵥ (stackedDisturbance w p (t - (i : ℤ) - 2)).ofLp)) +
        (WithLp.equiv 2 (Fin d_x → ℝ)).symm (A ^ i *ᵥ (w (t - (i : ℤ) - 1)).ofLp) := rfl

/-- Action contribution map `\vec{\psi}_t(M) = M \overline{\vec{w}}_{t-1}`. -/
def nscActionTrans {d_x d_u p : ℕ} (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (t : ℤ)
    (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) : EuclideanSpace ℝ (Fin d_u) :=
  dacAction M w t

/-- Definitional unfolding of `nscActionTrans`. -/
lemma nscActionTrans_def {d_x d_u p : ℕ} (w : ℤ → EuclideanSpace ℝ (Fin d_x)) (t : ℤ)
    (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    nscActionTrans w t M = dacAction M w t := rfl

/-- Separable stage cost component `f_t^{(i)}(M)`. -/
def nscStageCost {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (t : ℤ) (i : ℕ)
    (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) : ℝ :=
  match i with
  | 0 => ⟪β t, nscActionTrans w t M⟫_ℝ
  | i' + 1 => ⟪α t, nscStateTrans A B w p i' t M⟫_ℝ

/-- Definitional unfolding of `nscStageCost` at `i = 0`. -/
@[simp]
lemma nscStageCost_zero {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (t : ℤ) (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    nscStageCost A B w α β p t 0 M = ⟪β t, nscActionTrans w t M⟫_ℝ := rfl

/-- Definitional unfolding of `nscStageCost` at `i + 1`. -/
@[simp]
lemma nscStageCost_succ {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (t : ℤ) (i : ℕ) (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    nscStageCost A B w α β p t (i + 1) M = ⟪α t, nscStateTrans A B w p i t M⟫_ℝ := rfl

/-- Under zero initial disturbances (`\vec{w}_\tau = \vec{0}` for `\tau < 1`), `f_t^{(i)}(M) = 0`
for all `t ≤ i` and any matrix `M` (including stationary benchmark policies). -/
theorem nscStageCost_eq_zero_of_le {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw : ∀ τ : ℤ, τ < 1 → w τ = 0)
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) {t : ℤ} {i : ℕ} (hti : t ≤ (i : ℤ))
    (M : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    nscStageCost A B w α β p t i M = 0 := by
  cases i with
  | zero =>
      rw [nscStageCost_zero, nscActionTrans_def, dacAction_def,
        stackedDisturbance_eq_zero_of_lt hw p (by omega)]
      simp
  | succ i' =>
      rw [nscStageCost_succ, nscStateTrans_def,
        stackedDisturbance_eq_zero_of_lt hw p (by omega), hw _ (by omega)]
      simp

/-- Exact decomposition of the counterfactual truncated cost `c_t(\hat{\vec{x}}_t, \vec{u}_t)`
into the separable OCO-M sum `∑_{i=0}^d f_t^{(i)}(M_{t-i})`. -/
theorem truncatedCost_eq_sum_nscStageCost {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) (d t : ℕ) :
    nscLinearCost (α (t : ℤ)) (β (t : ℤ))
      (truncatedDacState A B w p M d t) (dacAction (M (t : ℤ)) w (t : ℤ)) =
      ∑ i ∈ Finset.range (d + 1),
        nscStageCost A B w α β p (t : ℤ) i (M ((t : ℤ) - (i : ℤ))) := by
  rw [nscLinearCost_def, truncatedDacState_def, inner_sum, Finset.sum_range_succ']
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nscStageCost_succ, nscStateTrans_def]
  have hidx1 : (t : ℤ) - ((i + 1 : ℕ) : ℤ) = (t : ℤ) - (i : ℤ) - 1 := by omega
  rw [hidx1]

/-- Accumulated LTI control cost approximation bound: for
`d ≥ (1 / δ) * Real.log (z * T / (δ * ε))` with `z = w * (κ_B * κ_M * p + 1)`, the accumulated
linear stage cost differs from `∑_{t=1}^T ∑_{i=0}^d f_t^{(i)}(M_{t-i})` by at most `l * ε`. -/
theorem approx_cost_sum_le {d_x d_u : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    (p : ℕ) {M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ}
    {α : ℤ → EuclideanSpace ℝ (Fin d_x)} (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    {κ_B κ_M δ ε l : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hκM_nonneg : 0 ≤ κ_M) (hM : ∀ s : ℤ, ‖M s‖ ≤ κ_M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (hε : 0 < ε) (hl : 0 ≤ l) (T d : ℕ)
    (hα : ∀ t ∈ Finset.Icc 1 T, ‖α (t : ℤ)‖ ≤ l)
    (hd : (1 / δ) * Real.log (w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (T : ℝ) / (δ * ε)) ≤
      (d : ℝ)) :
    ∑ t ∈ Finset.Icc 1 T,
      |nscLinearCost (α (t : ℤ)) (β (t : ℤ))
          (dacLtiState A B w p M t) (dacAction (M (t : ℤ)) w (t : ℤ)) -
        ∑ i ∈ Finset.range (d + 1),
          nscStageCost A B w α β p (t : ℤ) i (M ((t : ℤ) - (i : ℤ)))| ≤ l * ε := by
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · simp [mul_nonneg hl hε.le]
  · have hT_real : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        |nscLinearCost (α (t : ℤ)) (β (t : ℤ))
            (dacLtiState A B w p M t) (dacAction (M (t : ℤ)) w (t : ℤ)) -
          ∑ i ∈ Finset.range (d + 1),
            nscStageCost A B w α β p (t : ℤ) i (M ((t : ℤ) - (i : ℤ)))| ≤
        l * (ε / (T : ℝ)) := by
      intro t ht
      rw [← truncatedCost_eq_sum_nscStageCost A B w α β p M d t, nscLinearCost_def,
        nscLinearCost_def]
      have hdiff :
          (⟪α (t : ℤ), dacLtiState A B w p M t⟫_ℝ +
              ⟪β (t : ℤ), dacAction (M (t : ℤ)) w (t : ℤ)⟫_ℝ) -
            (⟪α (t : ℤ), truncatedDacState A B w p M d t⟫_ℝ +
              ⟪β (t : ℤ), dacAction (M (t : ℤ)) w (t : ℤ)⟫_ℝ) =
          ⟪α (t : ℤ), dacLtiState A B w p M t - truncatedDacState A B w p M d t⟫_ℝ := by
        rw [inner_sub_right]
        ring
      rw [hdiff]
      have hcs :
          |⟪α (t : ℤ), dacLtiState A B w p M t - truncatedDacState A B w p M d t⟫_ℝ| ≤
            ‖α (t : ℤ)‖ * ‖dacLtiState A B w p M t - truncatedDacState A B w p M d t‖ :=
        abs_real_inner_le_norm _ _
      have hx := norm_dacLtiState_sub_truncatedDacState_le hw_init hw_nonneg hw p
        hκB_nonneg hB hκM_nonneg hM hδ₀ hδ₁ hA hε T d hd ht
      exact hcs.trans (mul_le_mul (hα t ht) hx (norm_nonneg _) hl)
    calc
      ∑ t ∈ Finset.Icc 1 T,
        |nscLinearCost (α (t : ℤ)) (β (t : ℤ))
            (dacLtiState A B w p M t) (dacAction (M (t : ℤ)) w (t : ℤ)) -
          ∑ i ∈ Finset.range (d + 1),
            nscStageCost A B w α β p (t : ℤ) i (M ((t : ℤ) - (i : ℤ)))|
          ≤ ∑ _t ∈ Finset.Icc 1 T, l * (ε / (T : ℝ)) := Finset.sum_le_sum hterm
      _ = (T : ℝ) * (l * (ε / (T : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = l * ε := by
            field_simp [hT_real.ne']

/-- Corollary of `approx_cost_sum_le` taking `LipschitzWith l` directly on each linear cost
function `c_t : \mathbb{R}^{d_x} \times \mathbb{R}^{d_u} \to \mathbb{R}`. -/
theorem approx_cost_sum_le_of_lipschitzWith {d_x d_u : ℕ}
    {A : Matrix (Fin d_x) (Fin d_x) ℝ} {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw_init : ∀ τ : ℤ, τ < 1 → w τ = 0)
    {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound) (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    (p : ℕ) {M : ℤ → Matrix (Fin d_u) (Fin p × Fin d_x) ℝ}
    {α : ℤ → EuclideanSpace ℝ (Fin d_x)} (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    {κ_B κ_M δ ε : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hκM_nonneg : 0 ≤ κ_M) (hM : ∀ s : ℤ, ‖M s‖ ≤ κ_M)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (hε : 0 < ε) {l : NNReal} (T d : ℕ)
    (hlip : ∀ t ∈ Finset.Icc 1 T,
      LipschitzWith l
        (fun q : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_u) ↦
          nscLinearCost (α (t : ℤ)) (β (t : ℤ)) q.1 q.2))
    (hd : (1 / δ) * Real.log (w_bound * (κ_B * κ_M * (p : ℝ) + 1) * (T : ℝ) / (δ * ε)) ≤
      (d : ℝ)) :
    ∑ t ∈ Finset.Icc 1 T,
      |nscLinearCost (α (t : ℤ)) (β (t : ℤ))
          (dacLtiState A B w p M t) (dacAction (M (t : ℤ)) w (t : ℤ)) -
        ∑ i ∈ Finset.range (d + 1),
          nscStageCost A B w α β p (t : ℤ) i (M ((t : ℤ) - (i : ℤ)))| ≤ (l : ℝ) * ε :=
  approx_cost_sum_le hw_init hw_nonneg hw p β hκB_nonneg hB hκM_nonneg hM hδ₀ hδ₁ hA hε
    (NNReal.coe_nonneg l) T d (fun t ht ↦ (norm_le_of_lipschitzWith_nscLinearCost (hlip t ht)).1)
    hd

end StageCosts

/-! ### 5. Exact Stage Gradients, Frobenius Bounds, and Hybrid Hint Matrix -/

section GradientsAndHints

open scoped Matrix.Norms.Frobenius

/-- Exact matrix gradient `G_t^{(i)} = \nabla_M f_t^{(i)}(M)` with disturbance index
`t - i - 1` for `i ≥ 1` and `t - 1` for `i = 0`. -/
def nscStageGrad {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (t : ℤ) (i : ℕ) : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ :=
  match i with
  | 0 => outerProdMatrix (β t) (stackedDisturbance w p (t - 1))
  | i' + 1 =>
      outerProdMatrix
        ((WithLp.equiv 2 (Fin d_u → ℝ)).symm ((Bᵀ * (A ^ i')ᵀ) *ᵥ (α t).ofLp))
        (stackedDisturbance w p (t - (i' : ℤ) - 2))

/-- Definitional unfolding of `nscStageGrad` at `i = 0`. -/
@[simp]
lemma nscStageGrad_zero {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (t : ℤ) :
    nscStageGrad A B w α β p t 0 =
      outerProdMatrix (β t) (stackedDisturbance w p (t - 1)) := rfl

/-- Definitional unfolding of `nscStageGrad` at `i + 1`. -/
@[simp]
lemma nscStageGrad_succ {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (t : ℤ) (i : ℕ) :
    nscStageGrad A B w α β p t (i + 1) =
      outerProdMatrix
        ((WithLp.equiv 2 (Fin d_u → ℝ)).symm ((Bᵀ * (A ^ i)ᵀ) *ᵥ (α t).ofLp))
        (stackedDisturbance w p (t - (i : ℤ) - 2)) := rfl

private lemma inner_withLp_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (u : EuclideanSpace ℝ m) (C : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    ⟪u, (WithLp.equiv 2 (m → ℝ)).symm (C *ᵥ v.ofLp)⟫_ℝ =
      ⟪(WithLp.equiv 2 (n → ℝ)).symm (Cᵀ *ᵥ u.ofLp), v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', RCLike.conj_to_real, WithLp.equiv_symm_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact affine difference identity `f_t^{(i)}(M) - f_t^{(i)}(M') = \langle G_t^{(i)},
M - M' \rangle_F`, confirming that `nscStageGrad` is the exact gradient of `nscStageCost`. -/
theorem nscStageCost_sub_eq_inner_grad {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) (t : ℤ) (i : ℕ)
    (M M' : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    nscStageCost A B w α β p t i M - nscStageCost A B w α β p t i M' =
      ⟪nscStageGrad A B w α β p t i, M - M'⟫_ℝ := by
  cases i with
  | zero =>
      rw [nscStageCost_zero, nscStageCost_zero, nscStageGrad_zero,
        frobenius_inner_outerProdMatrix, ← inner_sub_right]
      congr 1
      ext r
      simp [nscActionTrans_def, dacAction_def, Matrix.sub_mulVec]
  | succ i' =>
      rw [nscStageCost_succ, nscStageCost_succ, nscStageGrad_succ, ← inner_sub_right]
      have hstate :
          nscStateTrans A B w p i' t M - nscStateTrans A B w p i' t M' =
            (WithLp.equiv 2 (Fin d_x → ℝ)).symm
              ((A ^ i' * B) *ᵥ
                ((WithLp.equiv 2 (Fin d_u → ℝ)).symm
                  ((M - M') *ᵥ (stackedDisturbance w p (t - (i' : ℤ) - 2)).ofLp)).ofLp) := by
        ext r
        simp [nscStateTrans_def, Matrix.sub_mulVec, Matrix.mulVec_sub]
      rw [hstate, inner_withLp_mulVec, Matrix.transpose_mul, frobenius_inner_outerProdMatrix]

/-- Under zero initial disturbances (`\vec{w}_\tau = \vec{0}` for `\tau < 1`), `G_t^{(i)} = 0`
whenever `t ≤ i`. -/
theorem nscStageGrad_eq_zero_of_le {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw : ∀ τ : ℤ, τ < 1 → w τ = 0)
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p : ℕ) {t : ℤ} {i : ℕ} (hti : t ≤ (i : ℤ)) :
    nscStageGrad A B w α β p t i = 0 := by
  cases i with
  | zero =>
      rw [nscStageGrad_zero, stackedDisturbance_eq_zero_of_lt hw p (by omega)]
      ext r jk
      simp
  | succ i' =>
      rw [nscStageGrad_succ, stackedDisturbance_eq_zero_of_lt hw p (by omega)]
      ext r jk
      simp

/-- Frobenius norm bound `‖G_t^{(0)}‖ ≤ β * p * w` on the `i = 0` stage gradient. -/
theorem norm_nscStageGrad_zero_le {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound)
    (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    {β : ℤ → EuclideanSpace ℝ (Fin d_u)} {β_bound : ℝ} (hβ_nonneg : 0 ≤ β_bound)
    (p : ℕ) (t : ℤ) (hβ : ‖β t‖ ≤ β_bound) :
    ‖nscStageGrad A B w α β p t 0‖ ≤ β_bound * (p : ℝ) * w_bound := by
  rw [nscStageGrad_zero, frobenius_norm_outerProdMatrix, mul_assoc]
  exact mul_le_mul hβ (norm_stackedDisturbance_le hw_nonneg hw p (t - 1))
    (norm_nonneg _) hβ_nonneg

/-- Frobenius norm bound `‖G_t^{(i+1)}‖ ≤ α * κ_B * p * w * (1 - δ) ^ i` on the `i + 1` stage
gradient. -/
theorem norm_nscStageGrad_succ_le {d_x d_u : ℕ} {A : Matrix (Fin d_x) (Fin d_x) ℝ}
    {B : Matrix (Fin d_x) (Fin d_u) ℝ}
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} {w_bound : ℝ} (hw_nonneg : 0 ≤ w_bound)
    (hw : ∀ τ : ℤ, ‖w τ‖ ≤ w_bound)
    {α : ℤ → EuclideanSpace ℝ (Fin d_x)} {α_bound : ℝ} (hα_nonneg : 0 ≤ α_bound)
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    {κ_B δ : ℝ} (hκB_nonneg : 0 ≤ κ_B) (hB : ‖B‖ ≤ κ_B)
    (hδ₁ : δ ≤ 1) (hA : l2OpNorm A ≤ 1 - δ)
    (p : ℕ) (t : ℤ) (hα : ‖α t‖ ≤ α_bound) (i : ℕ) :
    ‖nscStageGrad A B w α β p t (i + 1)‖ ≤
      α_bound * κ_B * (p : ℝ) * w_bound * (1 - δ) ^ i := by
  rw [nscStageGrad_succ, frobenius_norm_outerProdMatrix]
  have h1δ_nonneg : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
  have hB_op : l2OpNorm Bᵀ ≤ κ_B := by
    rw [l2OpNorm_transpose]
    exact (l2OpNorm_le_frobeniusNorm B).trans hB
  have hA_op : l2OpNorm (A ^ i)ᵀ ≤ (1 - δ) ^ i := by
    rw [l2OpNorm_transpose]
    exact (l2OpNorm_pow_le A i).trans (pow_le_pow_left₀ (l2OpNorm_nonneg A) hA i)
  have hleft :
      ‖(WithLp.equiv 2 (Fin d_u → ℝ)).symm ((Bᵀ * (A ^ i)ᵀ) *ᵥ (α t).ofLp)‖ ≤
        κ_B * (1 - δ) ^ i * α_bound := by
    refine (l2OpNorm_mulVec_le (Bᵀ * (A ^ i)ᵀ) (α t)).trans ?_
    have hmul : l2OpNorm (Bᵀ * (A ^ i)ᵀ) ≤ κ_B * (1 - δ) ^ i :=
      (l2OpNorm_mul_le Bᵀ (A ^ i)ᵀ).trans
        (mul_le_mul hB_op hA_op (l2OpNorm_nonneg _) hκB_nonneg)
    exact mul_le_mul hmul hα (norm_nonneg _) (mul_nonneg hκB_nonneg (pow_nonneg h1δ_nonneg i))
  have hright : ‖stackedDisturbance w p (t - (i : ℤ) - 2)‖ ≤ (p : ℝ) * w_bound :=
    norm_stackedDisturbance_le hw_nonneg hw p _
  refine (mul_le_mul hleft hright (norm_nonneg _)
    (mul_nonneg (mul_nonneg hκB_nonneg (pow_nonneg h1δ_nonneg i)) hα_nonneg)).trans_eq ?_
  ring

/-- Gradient `G_t = \nabla_M F_t(M) = \sum_{i=0}^d G_{t+i}^{(i)}` of the forward OCO-D cost
function `F_t`. -/
def nscForwardGrad {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p d : ℕ) (t : ℤ) : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ :=
  ∑ i ∈ Finset.range (d + 1), nscStageGrad A B w α β p (t + (i : ℤ)) i

/-- Definitional unfolding of `nscForwardGrad`. -/
lemma nscForwardGrad_def {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p d : ℕ) (t : ℤ) :
    nscForwardGrad A B w α β p d t =
      ∑ i ∈ Finset.range (d + 1), nscStageGrad A B w α β p (t + (i : ℤ)) i := rfl

/-- Exact affine difference identity `F_t(M) - F_t(M') = \langle G_t, M - M' \rangle_F`. -/
theorem forwardOcoCost_nscStageCost_sub_eq_inner {d_x d_u : ℕ}
    (A : Matrix (Fin d_x) (Fin d_x) ℝ) (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p d : ℕ) (t : ℤ) (M M' : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ) :
    forwardOcoCost (nscStageCost A B w α β p) d t M -
      forwardOcoCost (nscStageCost A B w α β p) d t M' =
      ⟪nscForwardGrad A B w α β p d t, M - M'⟫_ℝ := by
  rw [forwardOcoCost_apply, forwardOcoCost_apply, nscForwardGrad_def, ← Finset.sum_sub_distrib,
    sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦
    nscStageCost_sub_eq_inner_grad A B w α β p (t + (i : ℤ)) i M M'

/-- Under zero initial disturbances (`\vec{w}_\tau = \vec{0}` for `\tau < 1`), `G_t = 0` for
all `t ≤ 0`. -/
theorem nscForwardGrad_eq_zero_of_nonpos {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw : ∀ τ : ℤ, τ < 1 → w τ = 0)
    (α : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p d : ℕ) {t : ℤ} (ht : t ≤ 0) :
    nscForwardGrad A B w α β p d t = 0 := by
  rw [nscForwardGrad_def]
  exact Finset.sum_eq_zero fun i _ ↦
    nscStageGrad_eq_zero_of_le A B hw α β p (by omega)

/-- Hybrid hint matrix `H_t` combining already-observed partial gradients with oracle predictions
for future cost components. -/
def nscHintMatrix {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p d : ℕ) (t : ℤ) : Matrix (Fin d_u) (Fin p × Fin d_x) ℝ :=
  (if 1 ≤ d then
    ∑ i ∈ Finset.range d,
      ((∑ j ∈ Finset.range (d - i),
          nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j) +
        (∑ j ∈ Finset.Icc (d - i) d,
          nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j))
  else 0) + nscForwardGrad A B w α_tilde β_tilde p d t

/-- Definitional unfolding of `nscHintMatrix`. -/
lemma nscHintMatrix_def {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p d : ℕ) (t : ℤ) :
    nscHintMatrix A B w α α_tilde β β_tilde p d t =
      (if 1 ≤ d then
        ∑ i ∈ Finset.range d,
          ((∑ j ∈ Finset.range (d - i),
              nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j) +
            (∑ j ∈ Finset.Icc (d - i) d,
              nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j))
      else 0) + nscForwardGrad A B w α_tilde β_tilde p d t := rfl

/-- Under zero initial disturbances (`\vec{w}_\tau = \vec{0}` for `\tau < 1`), `H_t = 0` for
all `t ≤ 0`. -/
theorem nscHintMatrix_eq_zero_of_nonpos {d_x d_u : ℕ} (A : Matrix (Fin d_x) (Fin d_x) ℝ)
    (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    {w : ℤ → EuclideanSpace ℝ (Fin d_x)} (hw : ∀ τ : ℤ, τ < 1 → w τ = 0)
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p d : ℕ) {t : ℤ} (ht : t ≤ 0) :
    nscHintMatrix A B w α α_tilde β β_tilde p d t = 0 := by
  rw [nscHintMatrix_def, nscForwardGrad_eq_zero_of_nonpos A B hw α_tilde β_tilde p d ht, add_zero]
  split_ifs with hd
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Finset.sum_eq_zero (fun j _ ↦ nscStageGrad_eq_zero_of_le A B hw α β p (by omega)),
      Finset.sum_eq_zero (fun j _ ↦ nscStageGrad_eq_zero_of_le A B hw α_tilde β_tilde p (by omega)),
      add_zero]
  · rfl

private lemma sum_Icc_sub_add_eq {α : Type*} [AddCommMonoid α] (d i : ℕ)
    (g : ℕ → α) :
    ∑ j ∈ Finset.Icc i d, g (d - j + i) = ∑ k ∈ Finset.Icc i d, g k := by
  refine Finset.sum_bij (fun j _ ↦ d - j + i) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨d - k + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

/-- Partial prediction-error decomposition for `‖G_{t-d:t} - H_t‖`: observed partial gradients
cancel identically, leaving only the unobserved future components
`∑_{i=0}^d ∑_{j=i}^d \Delta_{t+i}^{(d-j+i)}`. -/
theorem norm_sum_forwardGrad_sub_hintMatrix_le {d_x d_u : ℕ}
    (A : Matrix (Fin d_x) (Fin d_x) ℝ) (B : Matrix (Fin d_x) (Fin d_u) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin d_x))
    (α α_tilde : ℤ → EuclideanSpace ℝ (Fin d_x))
    (β β_tilde : ℤ → EuclideanSpace ℝ (Fin d_u))
    (p d : ℕ) (t : ℤ) :
    ‖(∑ s ∈ Finset.Icc (t - (d : ℤ)) t, nscForwardGrad A B w α β p d s) -
        nscHintMatrix A B w α α_tilde β β_tilde p d t‖ ≤
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.Icc i d,
        ‖nscStageGrad A B w α β p (t + (i : ℤ)) (d - j + i) -
          nscStageGrad A B w α_tilde β_tilde p (t + (i : ℤ)) (d - j + i)‖ := by
  have hsum_Icc :
      ∑ s ∈ Finset.Icc (t - (d : ℤ)) t, nscForwardGrad A B w α β p d s =
        ∑ i ∈ Finset.range (d + 1), nscForwardGrad A B w α β p d (t - (d : ℤ) + (i : ℤ)) := by
    refine Finset.sum_bij (fun s hs ↦ (s - (t - (d : ℤ))).toNat) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      rw [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨t - (d : ℤ) + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      rw [Finset.mem_Icc] at hs
      congr 1
      omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [hsum_Icc, nscHintMatrix_def]
    simp only [Nat.cast_zero, sub_zero, add_zero, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte,
      zero_add, Finset.range_one, Finset.sum_singleton, Finset.Icc_self, Nat.sub_self,
      nscForwardGrad_def]
    exact le_rfl
  · have hhint :
        nscHintMatrix A B w α α_tilde β β_tilde p d t =
          (∑ i ∈ Finset.range d,
            ((∑ j ∈ Finset.range (d - i),
                nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j) +
              (∑ j ∈ Finset.Icc (d - i) d,
                nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j))) +
            nscForwardGrad A B w α_tilde β_tilde p d t := by
      rw [nscHintMatrix_def]
      split_ifs
      · rfl
      · omega
    rw [hsum_Icc, hhint,
      Finset.sum_range_succ (fun i ↦ nscForwardGrad A B w α β p d (t - (d : ℤ) + (i : ℤ))) d]
    have hsplit :
        ∀ i ∈ Finset.range d,
          nscForwardGrad A B w α β p d (t - (d : ℤ) + (i : ℤ)) =
            (∑ j ∈ Finset.range (d - i),
              nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j) +
            (∑ j ∈ Finset.Icc (d - i) d,
              nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [nscForwardGrad_def]
      have hrange : Finset.range (d + 1) = Finset.range (d - i) ∪ Finset.Icc (d - i) d := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.range (d - i)) (Finset.Icc (d - i) d) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1
        rw [Finset.mem_Icc] at hj2
        omega
      rw [hrange, Finset.sum_union hdisj]
    have hfirst :
        ∑ i ∈ Finset.range d, nscForwardGrad A B w α β p d (t - (d : ℤ) + (i : ℤ)) =
          ∑ i ∈ Finset.range d,
            ((∑ j ∈ Finset.range (d - i),
                nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j) +
              (∑ j ∈ Finset.Icc (d - i) d,
                nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j)) :=
      Finset.sum_congr rfl hsplit
    rw [hfirst]
    have hlast_idx : t - (d : ℤ) + (d : ℤ) = t := by omega
    rw [hlast_idx]
    have hcancel :
        ((∑ i ∈ Finset.range d,
            ((∑ j ∈ Finset.range (d - i),
                nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j) +
              (∑ j ∈ Finset.Icc (d - i) d,
                nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j))) +
          nscForwardGrad A B w α β p d t) -
        ((∑ i ∈ Finset.range d,
            ((∑ j ∈ Finset.range (d - i),
                nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j) +
              (∑ j ∈ Finset.Icc (d - i) d,
                nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j))) +
          nscForwardGrad A B w α_tilde β_tilde p d t) =
        (∑ i ∈ Finset.range d,
          ∑ j ∈ Finset.Icc (d - i) d,
            (nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j -
              nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j)) +
        ∑ j ∈ Finset.range (d + 1),
          (nscStageGrad A B w α β p (t + (j : ℤ)) j -
            nscStageGrad A B w α_tilde β_tilde p (t + (j : ℤ)) j) := by
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, nscForwardGrad_def, nscForwardGrad_def,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [hcancel]
    have hcombine :
        (∑ i ∈ Finset.range d,
          ∑ j ∈ Finset.Icc (d - i) d,
            (nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j -
              nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j)) +
        ∑ j ∈ Finset.range (d + 1),
          (nscStageGrad A B w α β p (t + (j : ℤ)) j -
            nscStageGrad A B w α_tilde β_tilde p (t + (j : ℤ)) j) =
        ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.Icc (d - i) d,
            (nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j -
              nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j) := by
      rw [Finset.sum_range_succ
        (fun i ↦ ∑ j ∈ Finset.Icc (d - i) d,
          (nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j -
            nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j)) d]
      congr 1
      have hrange_eq : Finset.range (d + 1) = Finset.Icc (d - d) d := by
        ext j
        simp only [Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hrange_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : t + (j : ℤ) = t - (d : ℤ) + (d : ℤ) + (j : ℤ) := by omega
      rw [hidx]
    rw [hcombine]
    have htri :
        ‖∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.Icc (d - i) d,
            (nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j -
              nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j)‖ ≤
        ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.Icc (d - i) d,
            ‖nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j -
              nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    refine htri.trans_eq ?_
    have hprod_lhs :
        ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.Icc (d - i) d,
            ‖nscStageGrad A B w α β p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j -
              nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (i : ℤ) + (j : ℤ)) j‖ =
        ∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun x ↦ d - x.1 ≤ x.2),
          ‖nscStageGrad A B w α β p (t - (d : ℤ) + (x.1 : ℤ) + (x.2 : ℤ)) x.2 -
            nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (x.1 : ℤ) + (x.2 : ℤ)) x.2‖ := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    have hprod_rhs :
        ∑ k ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.Icc k d,
            ‖nscStageGrad A B w α β p (t + (k : ℤ)) j -
              nscStageGrad A B w α_tilde β_tilde p (t + (k : ℤ)) j‖ =
        ∑ y ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun y ↦ y.1 ≤ y.2),
          ‖nscStageGrad A B w α β p (t + (y.1 : ℤ)) y.2 -
            nscStageGrad A B w α_tilde β_tilde p (t + (y.1 : ℤ)) y.2‖ := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hprod_lhs]
    have hbij :
        ∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun x ↦ d - x.1 ≤ x.2),
          ‖nscStageGrad A B w α β p (t - (d : ℤ) + (x.1 : ℤ) + (x.2 : ℤ)) x.2 -
            nscStageGrad A B w α_tilde β_tilde p (t - (d : ℤ) + (x.1 : ℤ) + (x.2 : ℤ)) x.2‖ =
        ∑ y ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun y ↦ y.1 ≤ y.2),
          ‖nscStageGrad A B w α β p (t + (y.1 : ℤ)) y.2 -
            nscStageGrad A B w α_tilde β_tilde p (t + (y.1 : ℤ)) y.2‖ := by
      refine Finset.sum_bij (fun x _ ↦ (x.1 + x.2 - d, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx ⊢
        dsimp
        omega
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (by omega) h2
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hy
        refine ⟨(d - y.2 + y.1, y.2), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          dsimp
          omega
        · exact Prod.ext (by dsimp; omega) rfl
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
        dsimp
        have hidx : t - (d : ℤ) + (x.1 : ℤ) + (x.2 : ℤ) = t + ((x.1 + x.2 - d : ℕ) : ℤ) := by
          omega
        rw [hidx]
    rw [hbij, ← hprod_rhs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (sum_Icc_sub_add_eq d k
      (fun r ↦ ‖nscStageGrad A B w α β p (t + (k : ℤ)) r -
        nscStageGrad A B w α_tilde β_tilde p (t + (k : ℤ)) r‖)).symm

end GradientsAndHints

end Papers.arxiv_2404_03309
