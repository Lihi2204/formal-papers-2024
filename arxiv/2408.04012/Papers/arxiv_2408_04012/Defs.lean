module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Laurent Bako, Necmiye Ozay,
   "Minimal L2-Consistent Data-Transmission", arXiv:2408.04012 (v1),
   https://arxiv.org/abs/2408.04012v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.QParameterization
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Tactic.Linarith

/-!
# Core Definitions, Encoder-Decoder Controllers, and Operator-Norm Helpers

This module defines the finite-horizon discrete-time linear control setting, encoder-decoder
controllers with causal sensor-to-actuator transmissions, finite-horizon $\ell_2$-gain bounds,
minimal transmission-count optimality, $\ell_2$-consistency with respect to periodic transmission
schedules, causal and $\epsilon$-causal matrix factorizations, and Euclidean operator-norm
identities and bounds for block-structured matrices.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsStateTrajectory`: finite-horizon discrete-time linear state evolution
  $x_{t+1} = A x_t + B u_t + D w_t$.
- `EncoderDecoderController`: finite-horizon linear encoder-decoder controller with monotone
  transmission times $t_1 \le \dots \le t_r$, encoder weights `enc`, and decoder weights `dec`,
  together with `EncoderDecoderController.message`, `EncoderDecoderController.control`,
  `EncoderDecoderController.decMatrix`, `EncoderDecoderController.encMatrix`,
  `EncoderDecoderController.gainMatrix`, and `EncoderDecoderController.stackVec_control_eq`.
- `quadForm`, `HasL2GainBound`, `HasLiteralPaperL2GainBound`: quadratic forms and finite-horizon
  $\ell_2$-gain performance specifications.
- `IsFeasibleTransmissionCount`, `IsOptimalTransmissionCount`, `IsL2ConsistentForPeriod`, and
  `remark1_l2_consistent_of_optimal`: minimal transmission count problem and $\ell_2$-consistency
  comparison against periodic sampling.
- `CausalConstraint`, `IsCausalFactorization`, `IsEpsCausalFactorization`,
  `isEpsCausalFactorization_zero_iff`, `causalConstraint_mul_isBlockLowerTriangular`,
  `EncoderDecoderController.causalConstraint`, and `EncoderDecoderController.ofCausalConstraint`.
- `l2_opNorm_le_iff_mulVec`, `l2_opNorm_mulVec_sq_le`, `l2_opNorm_fromRows_zero_bottom`,
  `l2_opNorm_fromRows_zero_top`, `l2_opNorm_fromCols_zero_right`, `l2_opNorm_fromCols_zero_left`,
  `l2_opNorm_fromBlocks_diag`, `l2_opNorm_fromBlocks_diag_eq`, `l2_opNorm_subRows_le`,
  `l2_opNorm_subCols_le`, `sum_sq_sqrt_mulVec`, and `sum_sq_perfLiftMatrix_sqrt_mulVec`.
-/

public section

namespace Papers.arxiv_2408_04012

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Finite-Horizon Discrete-Time Linear System Dynamics -/

section Dynamics

/-- A state trajectory `x`, control input `u`, and process disturbance `w` satisfy the
finite-horizon discrete-time linear system dynamics `x (t + 1) = A x t + B u t + D w t`. -/
@[expose]
def IsStateTrajectory {T : ℕ} {n_x n_u n_w : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (x : Fin (T + 1) → n_x → ℝ) (u : Fin (T + 1) → n_u → ℝ) (w : Fin T → n_w → ℝ) : Prop :=
  ∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t.castSucc + D *ᵥ w t

/-- Definitional unfolding of `IsStateTrajectory`. -/
lemma isStateTrajectory_def {T : ℕ} {n_x n_u n_w : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (x : Fin (T + 1) → n_x → ℝ) (u : Fin (T + 1) → n_u → ℝ) (w : Fin T → n_w → ℝ) :
    IsStateTrajectory A B D x u w =
      ∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t.castSucc + D *ᵥ w t :=
  rfl

/-- Characterization of `IsStateTrajectory`. -/
@[simp]
lemma isStateTrajectory_iff {T : ℕ} {n_x n_u n_w : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {x : Fin (T + 1) → n_x → ℝ} {u : Fin (T + 1) → n_u → ℝ} {w : Fin T → n_w → ℝ} :
    IsStateTrajectory A B D x u w ↔
      ∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t.castSucc + D *ᵥ w t :=
  Iff.rfl

/-- One-step state transition along a valid trajectory. -/
lemma IsStateTrajectory.step {T : ℕ} {n_x n_u n_w : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {x : Fin (T + 1) → n_x → ℝ} {u : Fin (T + 1) → n_u → ℝ} {w : Fin T → n_w → ℝ}
    (h : IsStateTrajectory A B D x u w) (t : Fin T) :
    x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t.castSucc + D *ᵥ w t :=
  h t

end Dynamics

/-! ### 2. Linear Encoder-Decoder Controllers -/

section Controller

/-- A finite-horizon linear encoder-decoder controller transmitting `r` scalar messages at
monotone transmission times `txTime 0 ≤ ... ≤ txTime (r - 1)` in `Fin (T + 1)`. -/
@[ext]
structure EncoderDecoderController (T : ℕ) (n_x n_u : Type*) (r : ℕ) where
  /-- Sensor-to-actuator transmission times. -/
  txTime : Fin r → Fin (T + 1)
  /-- Nondecreasing ordering of transmission times. -/
  mono_txTime : Monotone txTime
  /-- Encoder weights `enc k τ` applied to state `x τ` for message `k` when `τ ≤ txTime k`. -/
  enc : Fin r → Fin (T + 1) → n_x → ℝ
  /-- Decoder weights `dec t k` applied to message `k` at time `t` when `txTime k ≤ t`. -/
  dec : Fin (T + 1) → Fin r → n_u → ℝ

namespace EncoderDecoderController

/-- Scalar message `k` computed by the encoder from states observed up to `ctrl.txTime k`. -/
@[expose]
def message {T : ℕ} {n_x n_u : Type*} {r : ℕ} [Fintype n_x]
    (ctrl : EncoderDecoderController T n_x n_u r) (x : Fin (T + 1) → n_x → ℝ) (k : Fin r) : ℝ :=
  ∑ τ : Fin (T + 1), if τ ≤ ctrl.txTime k then dotProduct (ctrl.enc k τ) (x τ) else 0

/-- Definitional unfolding of `EncoderDecoderController.message`. -/
lemma message_def {T : ℕ} {n_x n_u : Type*} {r : ℕ} [Fintype n_x]
    (ctrl : EncoderDecoderController T n_x n_u r) (x : Fin (T + 1) → n_x → ℝ) :
    ctrl.message x = fun k : Fin r ↦
      ∑ τ : Fin (T + 1), if τ ≤ ctrl.txTime k then dotProduct (ctrl.enc k τ) (x τ) else 0 :=
  rfl

/-- Evaluation of `EncoderDecoderController.message` on a single message index. -/
@[simp]
lemma message_apply {T : ℕ} {n_x n_u : Type*} {r : ℕ} [Fintype n_x]
    (ctrl : EncoderDecoderController T n_x n_u r) (x : Fin (T + 1) → n_x → ℝ) (k : Fin r) :
    ctrl.message x k =
      ∑ τ : Fin (T + 1), if τ ≤ ctrl.txTime k then dotProduct (ctrl.enc k τ) (x τ) else 0 :=
  rfl

/-- Control input computed by the decoder at time `t` from all messages transmitted by `t`. -/
@[expose]
def control {T : ℕ} {n_x n_u : Type*} {r : ℕ} [Fintype n_x]
    (ctrl : EncoderDecoderController T n_x n_u r) (x : Fin (T + 1) → n_x → ℝ)
    (t : Fin (T + 1)) : n_u → ℝ :=
  ∑ k : Fin r, if ctrl.txTime k ≤ t then ctrl.message x k • ctrl.dec t k else 0

/-- Definitional unfolding of `EncoderDecoderController.control`. -/
lemma control_def {T : ℕ} {n_x n_u : Type*} {r : ℕ} [Fintype n_x]
    (ctrl : EncoderDecoderController T n_x n_u r) (x : Fin (T + 1) → n_x → ℝ) :
    ctrl.control x = fun t : Fin (T + 1) ↦
      ∑ k : Fin r, if ctrl.txTime k ≤ t then ctrl.message x k • ctrl.dec t k else 0 :=
  rfl

/-- Evaluation of `EncoderDecoderController.control` at time `t`. -/
@[simp]
lemma control_apply {T : ℕ} {n_x n_u : Type*} {r : ℕ} [Fintype n_x]
    (ctrl : EncoderDecoderController T n_x n_u r) (x : Fin (T + 1) → n_x → ℝ)
    (t : Fin (T + 1)) :
    ctrl.control x t =
      ∑ k : Fin r, if ctrl.txTime k ≤ t then ctrl.message x k • ctrl.dec t k else 0 :=
  rfl

/-- The decoder matrix `D ∈ ℝ^{((T + 1) × n_u) × r}` mapping stacked messages to stacked inputs. -/
@[expose]
def decMatrix {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) :
    Matrix (Fin (T + 1) × n_u) (Fin r) ℝ :=
  Matrix.of fun ⟨t, i⟩ k ↦ if ctrl.txTime k ≤ t then ctrl.dec t k i else 0

/-- Definitional unfolding of `EncoderDecoderController.decMatrix`. -/
lemma decMatrix_def {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) :
    ctrl.decMatrix =
      Matrix.of fun ⟨t, i⟩ k ↦ if ctrl.txTime k ≤ t then ctrl.dec t k i else 0 :=
  rfl

/-- Entry evaluation of `EncoderDecoderController.decMatrix`. -/
@[simp]
lemma decMatrix_apply {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) (p : Fin (T + 1) × n_u) (k : Fin r) :
    ctrl.decMatrix p k = if ctrl.txTime k ≤ p.1 then ctrl.dec p.1 k p.2 else 0 :=
  rfl

/-- The encoder matrix `E ∈ ℝ^{r × ((T + 1) × n_x)}` mapping stacked states to stacked messages. -/
@[expose]
def encMatrix {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) :
    Matrix (Fin r) (Fin (T + 1) × n_x) ℝ :=
  Matrix.of fun k ⟨τ, j⟩ ↦ if τ ≤ ctrl.txTime k then ctrl.enc k τ j else 0

/-- Definitional unfolding of `EncoderDecoderController.encMatrix`. -/
lemma encMatrix_def {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) :
    ctrl.encMatrix =
      Matrix.of fun k ⟨τ, j⟩ ↦ if τ ≤ ctrl.txTime k then ctrl.enc k τ j else 0 :=
  rfl

/-- Entry evaluation of `EncoderDecoderController.encMatrix`. -/
@[simp]
lemma encMatrix_apply {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) (k : Fin r) (q : Fin (T + 1) × n_x) :
    ctrl.encMatrix k q = if q.1 ≤ ctrl.txTime k then ctrl.enc k q.1 q.2 else 0 :=
  rfl

/-- Closed-loop state-feedback gain matrix `K = D * E` induced by `ctrl`. -/
@[expose]
def gainMatrix {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) :
    Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ :=
  ctrl.decMatrix * ctrl.encMatrix

/-- Definitional unfolding of `EncoderDecoderController.gainMatrix`. -/
lemma gainMatrix_def {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) :
    ctrl.gainMatrix = ctrl.decMatrix * ctrl.encMatrix :=
  rfl

/-- Entry evaluation of `EncoderDecoderController.gainMatrix`. -/
@[simp]
lemma gainMatrix_apply {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r)
    (p : Fin (T + 1) × n_u) (q : Fin (T + 1) × n_x) :
    ctrl.gainMatrix p q = (ctrl.decMatrix * ctrl.encMatrix) p q :=
  rfl

/-- Matrix-vector representation `m = E *ᵥ stackVec x` of the encoded message vector. -/
theorem encMatrix_mulVec_stackVec {T : ℕ} {n_x n_u : Type*} {r : ℕ} [Fintype n_x]
    (ctrl : EncoderDecoderController T n_x n_u r) (x : Fin (T + 1) → n_x → ℝ) :
    ctrl.encMatrix *ᵥ Matrix.stackVec x = ctrl.message x := by
  ext k
  simp only [Matrix.mulVec, dotProduct, encMatrix_apply, Matrix.stackVec_apply,
    Fintype.sum_prod_type, message_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : τ ≤ ctrl.txTime k <;> simp [hτ]

/-- Matrix-vector representation `stackVec u = D *ᵥ m` of the decoded control trajectory. -/
theorem decMatrix_mulVec_message {T : ℕ} {n_x n_u : Type*} {r : ℕ} [Fintype n_x]
    (ctrl : EncoderDecoderController T n_x n_u r) (x : Fin (T + 1) → n_x → ℝ) :
    ctrl.decMatrix *ᵥ ctrl.message x = Matrix.stackVec (ctrl.control x) := by
  ext ⟨t, i⟩
  simp only [Matrix.mulVec, dotProduct, decMatrix_apply, Matrix.stackVec_apply, control_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : ctrl.txTime k ≤ t <;> simp [hk, mul_comm]

/-- Stacked state-feedback representation `stackVec (ctrl.control x) =
ctrl.gainMatrix *ᵥ stackVec x`. -/
theorem stackVec_control_eq {T : ℕ} {n_x n_u : Type*} {r : ℕ} [Fintype n_x]
    (ctrl : EncoderDecoderController T n_x n_u r) (x : Fin (T + 1) → n_x → ℝ) :
    Matrix.stackVec (ctrl.control x) = ctrl.gainMatrix *ᵥ Matrix.stackVec x := by
  rw [gainMatrix_def, ← Matrix.mulVec_mulVec, encMatrix_mulVec_stackVec, decMatrix_mulVec_message]

end EncoderDecoderController

end Controller

/-! ### 3. Finite-Horizon $\ell_2$-Gain Bounds -/

section L2Gain

/-- Real quadratic form `vᵀ Q v = dotProduct v (Q *ᵥ v)`. -/
@[expose]
def quadForm {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  dotProduct v (Q *ᵥ v)

/-- Definitional unfolding of `quadForm`. -/
lemma quadForm_def {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (v : n → ℝ) :
    quadForm Q v = dotProduct v (Q *ᵥ v) :=
  rfl

/-- Evaluation of `quadForm`. -/
@[simp]
lemma quadForm_apply {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (v : n → ℝ) :
    quadForm Q v = dotProduct v (Q *ᵥ v) :=
  rfl

/-- Quadratic form evaluated at the zero vector vanishes. -/
lemma quadForm_zero {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    quadForm Q 0 = 0 := by
  simp [quadForm]

/-- Quadratic form scales quadratically under scalar multiplication. -/
lemma quadForm_smul {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (c : ℝ) (v : n → ℝ) :
    quadForm Q (c • v) = c ^ 2 * quadForm Q v := by
  simp only [quadForm_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- A positive semidefinite matrix induces a nonnegative quadratic form. -/
lemma Matrix.PosSemidef.quadForm_nonneg {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (v : n → ℝ) :
    0 ≤ quadForm Q v := by
  have h := hQ.2 (Finsupp.equivFunOnFinite.symm v)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h
  have h' : 0 ≤ ∑ i : n, ∑ j : n, v i * (Q i j * v j) := by
    refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp [mul_assoc]
  simpa [quadForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h'

/-- Finite-horizon $\ell_2$-gain bound `≤ γ` for a state-feedback control law `uMap`, including the
initial-state energy `x 0 ⬝ᵥ x 0` on the right-hand side. -/
@[expose]
def HasL2GainBound {T : ℕ} {n_x n_u n_w : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (uMap : (Fin (T + 1) → n_x → ℝ) → Fin (T + 1) → n_u → ℝ) : Prop :=
  ∀ (x : Fin (T + 1) → n_x → ℝ) (w : Fin T → n_w → ℝ),
    IsStateTrajectory A B D x (uMap x) w →
    ∑ t : Fin (T + 1), (quadForm Q (x t) + quadForm R (uMap x t)) ≤
      γ ^ 2 * (dotProduct (x 0) (x 0) + ∑ t : Fin T, dotProduct (w t) (w t))

/-- Definitional unfolding of `HasL2GainBound`. -/
lemma hasL2GainBound_def {T : ℕ} {n_x n_u n_w : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (uMap : (Fin (T + 1) → n_x → ℝ) → Fin (T + 1) → n_u → ℝ) :
    HasL2GainBound A B D Q R γ uMap =
      ∀ (x : Fin (T + 1) → n_x → ℝ) (w : Fin T → n_w → ℝ),
        IsStateTrajectory A B D x (uMap x) w →
        ∑ t : Fin (T + 1), (quadForm Q (x t) + quadForm R (uMap x t)) ≤
          γ ^ 2 * (dotProduct (x 0) (x 0) + ∑ t : Fin T, dotProduct (w t) (w t)) :=
  rfl

/-- Characterization of `HasL2GainBound`. -/
@[simp]
lemma hasL2GainBound_iff {T : ℕ} {n_x n_u n_w : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ}
    {uMap : (Fin (T + 1) → n_x → ℝ) → Fin (T + 1) → n_u → ℝ} :
    HasL2GainBound A B D Q R γ uMap ↔
      ∀ (x : Fin (T + 1) → n_x → ℝ) (w : Fin T → n_w → ℝ),
        IsStateTrajectory A B D x (uMap x) w →
        ∑ t : Fin (T + 1), (quadForm Q (x t) + quadForm R (uMap x t)) ≤
          γ ^ 2 * (dotProduct (x 0) (x 0) + ∑ t : Fin T, dotProduct (w t) (w t)) :=
  Iff.rfl

/-- Monotonicity of `HasL2GainBound` in the gain bound `γ ≥ 0`. -/
theorem HasL2GainBound.mono {T : ℕ} {n_x n_u n_w : Type*} [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ₁ γ₂ : ℝ}
    {uMap : (Fin (T + 1) → n_x → ℝ) → Fin (T + 1) → n_u → ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (h : HasL2GainBound A B D Q R γ₁ uMap) :
    HasL2GainBound A B D Q R γ₂ uMap := by
  intro x w htraj
  have hrhs : 0 ≤ dotProduct (x 0) (x 0) + ∑ t : Fin T, dotProduct (w t) (w t) := by
    refine add_nonneg ?_ (Finset.sum_nonneg fun t _ ↦ ?_)
    · simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    · simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hsq : γ₁ ^ 2 ≤ γ₂ ^ 2 := by nlinarith
  exact (h x w htraj).trans (mul_le_mul_of_nonneg_right hsq hrhs)

/-- Literal formula without initial-state energy `x 0 ⬝ᵥ x 0` on the right-hand side. -/
@[expose]
def HasLiteralPaperL2GainBound {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (uMap : (Fin (T + 1) → n_x → ℝ) → Fin (T + 1) → n_u → ℝ) : Prop :=
  ∀ (x : Fin (T + 1) → n_x → ℝ) (w : Fin T → n_w → ℝ),
    IsStateTrajectory A B D x (uMap x) w →
    ∑ t : Fin (T + 1), (quadForm Q (x t) + quadForm R (uMap x t)) ≤
      γ ^ 2 * ∑ t : Fin T, dotProduct (w t) (w t)

/-- Definitional unfolding of `HasLiteralPaperL2GainBound`. -/
lemma hasLiteralPaperL2GainBound_def {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (uMap : (Fin (T + 1) → n_x → ℝ) → Fin (T + 1) → n_u → ℝ) :
    HasLiteralPaperL2GainBound A B D Q R γ uMap =
      ∀ (x : Fin (T + 1) → n_x → ℝ) (w : Fin T → n_w → ℝ),
        IsStateTrajectory A B D x (uMap x) w →
        ∑ t : Fin (T + 1), (quadForm Q (x t) + quadForm R (uMap x t)) ≤
          γ ^ 2 * ∑ t : Fin T, dotProduct (w t) (w t) :=
  rfl

/-- Characterization of `HasLiteralPaperL2GainBound`. -/
@[simp]
lemma hasLiteralPaperL2GainBound_iff {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ}
    {uMap : (Fin (T + 1) → n_x → ℝ) → Fin (T + 1) → n_u → ℝ} :
    HasLiteralPaperL2GainBound A B D Q R γ uMap ↔
      ∀ (x : Fin (T + 1) → n_x → ℝ) (w : Fin T → n_w → ℝ),
        IsStateTrajectory A B D x (uMap x) w →
        ∑ t : Fin (T + 1), (quadForm Q (x t) + quadForm R (uMap x t)) ≤
          γ ^ 2 * ∑ t : Fin T, dotProduct (w t) (w t) :=
  Iff.rfl

/-- Any controller satisfying the zero-initial-state literal bound also satisfies
`HasL2GainBound`. -/
theorem HasLiteralPaperL2GainBound.hasL2GainBound {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ}
    {uMap : (Fin (T + 1) → n_x → ℝ) → Fin (T + 1) → n_u → ℝ}
    (h : HasLiteralPaperL2GainBound A B D Q R γ uMap) :
    HasL2GainBound A B D Q R γ uMap := by
  intro x w htraj
  have hx0 : 0 ≤ γ ^ 2 * dotProduct (x 0) (x 0) := by
    refine mul_nonneg (sq_nonneg γ) ?_
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hmul :
      γ ^ 2 * (dotProduct (x 0) (x 0) + ∑ t : Fin T, dotProduct (w t) (w t)) =
        γ ^ 2 * dotProduct (x 0) (x 0) + γ ^ 2 * ∑ t : Fin T, dotProduct (w t) (w t) :=
    mul_add _ _ _
  calc ∑ t : Fin (T + 1), (quadForm Q (x t) + quadForm R (uMap x t))
      ≤ γ ^ 2 * ∑ t : Fin T, dotProduct (w t) (w t) := h x w htraj
    _ ≤ γ ^ 2 * (dotProduct (x 0) (x 0) + ∑ t : Fin T, dotProduct (w t) (w t)) := by
      linarith

end L2Gain

/-! ### 4. Minimal Transmission Count Problem and $\ell_2$-Consistency -/

section TransmissionProblem

/-- A transmission count `r` is feasible over horizon `T` for $\ell_2$-gain bound `γ` if there
exists an `r`-message encoder-decoder controller achieving `HasL2GainBound A B D Q R γ`. -/
@[expose]
def IsFeasibleTransmissionCount (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ) (r : ℕ) : Prop :=
  ∃ ctrl : EncoderDecoderController T n_x n_u r, HasL2GainBound A B D Q R γ ctrl.control

/-- Definitional unfolding of `IsFeasibleTransmissionCount`. -/
lemma isFeasibleTransmissionCount_def (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ) (r : ℕ) :
    IsFeasibleTransmissionCount T A B D Q R γ r =
      ∃ ctrl : EncoderDecoderController T n_x n_u r, HasL2GainBound A B D Q R γ ctrl.control :=
  rfl

/-- Characterization of `IsFeasibleTransmissionCount`. -/
@[simp]
lemma isFeasibleTransmissionCount_iff (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ} {r : ℕ} :
    IsFeasibleTransmissionCount T A B D Q R γ r ↔
      ∃ ctrl : EncoderDecoderController T n_x n_u r, HasL2GainBound A B D Q R γ ctrl.control :=
  Iff.rfl

/-- A transmission count `r` is optimal over horizon `T` if it is feasible and no strictly smaller
count is feasible. -/
@[expose]
def IsOptimalTransmissionCount (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ) (r : ℕ) : Prop :=
  IsFeasibleTransmissionCount T A B D Q R γ r ∧
    ∀ r' : ℕ, IsFeasibleTransmissionCount T A B D Q R γ r' → r ≤ r'

/-- Definitional unfolding of `IsOptimalTransmissionCount`. -/
lemma isOptimalTransmissionCount_def (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ) (r : ℕ) :
    IsOptimalTransmissionCount T A B D Q R γ r =
      (IsFeasibleTransmissionCount T A B D Q R γ r ∧
        ∀ r' : ℕ, IsFeasibleTransmissionCount T A B D Q R γ r' → r ≤ r') :=
  rfl

/-- Characterization of `IsOptimalTransmissionCount`. -/
@[simp]
lemma isOptimalTransmissionCount_iff (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ} {r : ℕ} :
    IsOptimalTransmissionCount T A B D Q R γ r ↔
      (IsFeasibleTransmissionCount T A B D Q R γ r ∧
        ∀ r' : ℕ, IsFeasibleTransmissionCount T A B D Q R γ r' → r ≤ r') :=
  Iff.rfl

/-- An `r`-message controller over horizon `T` is $\ell_2$-consistent for period `p` with periodic
$\ell_2$-gain bound `γ_p` if it achieves $\ell_2$-gain `≤ γ_p` using at most `card n_x` scalar
transmissions per multiple of `p` over `0, ..., T`. -/
@[expose]
def IsL2ConsistentForPeriod (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (p : ℕ) (γ_p : ℝ) (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (r : ℕ) : Prop :=
  IsFeasibleTransmissionCount T A B D Q R γ_p r ∧
    r ≤ Fintype.card n_x * (Finset.univ.filter fun t : Fin (T + 1) ↦ p ∣ t.val).card

/-- Definitional unfolding of `IsL2ConsistentForPeriod`. -/
lemma isL2ConsistentForPeriod_def (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (p : ℕ) (γ_p : ℝ) (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (r : ℕ) :
    IsL2ConsistentForPeriod T p γ_p A B D Q R r =
      (IsFeasibleTransmissionCount T A B D Q R γ_p r ∧
        r ≤ Fintype.card n_x * (Finset.univ.filter fun t : Fin (T + 1) ↦ p ∣ t.val).card) :=
  rfl

/-- Characterization of `IsL2ConsistentForPeriod`. -/
@[simp]
lemma isL2ConsistentForPeriod_iff (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {p : ℕ} {γ_p : ℝ} {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {r : ℕ} :
    IsL2ConsistentForPeriod T p γ_p A B D Q R r ↔
      (IsFeasibleTransmissionCount T A B D Q R γ_p r ∧
        r ≤ Fintype.card n_x * (Finset.univ.filter fun t : Fin (T + 1) ↦ p ∣ t.val).card) :=
  Iff.rfl

/-- An optimal transmission count for gain bound `γ_p` is $\ell_2$-consistent for period `p`
whenever the `p`-periodic full-state transmission schedule achieves gain bound `γ_p`. -/
theorem remark1_l2_consistent_of_optimal {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {p : ℕ} {γ_p : ℝ} {r : ℕ}
    (hopt : IsOptimalTransmissionCount T A B D Q R γ_p r)
    (hper : IsFeasibleTransmissionCount T A B D Q R γ_p
      (Fintype.card n_x * (Finset.univ.filter fun t : Fin (T + 1) ↦ p ∣ t.val).card)) :
    IsL2ConsistentForPeriod T p γ_p A B D Q R r :=
  ⟨hopt.1, hopt.2 _ hper⟩

end TransmissionProblem

/-! ### 5. Causality Constraint and (Approximate) Causal Factorization -/

section CausalFactorization

/-- A matrix pair `(D_mat, E_mat)` satisfies the causality constraint if there exists a monotone
schedule `t : Fin r → Fin (T + 1)` such that column `k` of `D_mat` vanishes strictly before `t k`
and row `k` of `E_mat` vanishes strictly after `t k`. -/
@[expose]
def CausalConstraint {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ)
    (E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ) : Prop :=
  ∃ t : Fin r → Fin (T + 1), Monotone t ∧
    (∀ (k : Fin r) (s : Fin (T + 1)) (i : n_u), s < t k → D_mat (s, i) k = 0) ∧
    (∀ (k : Fin r) (τ : Fin (T + 1)) (j : n_x), t k < τ → E_mat k (τ, j) = 0)

/-- Definitional unfolding of `CausalConstraint`. -/
lemma causalConstraint_def {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ)
    (E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ) :
    CausalConstraint D_mat E_mat =
      ∃ t : Fin r → Fin (T + 1), Monotone t ∧
        (∀ (k : Fin r) (s : Fin (T + 1)) (i : n_u), s < t k → D_mat (s, i) k = 0) ∧
        (∀ (k : Fin r) (τ : Fin (T + 1)) (j : n_x), t k < τ → E_mat k (τ, j) = 0) :=
  rfl

/-- Characterization of `CausalConstraint`. -/
@[simp]
lemma causalConstraint_iff {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ} :
    CausalConstraint D_mat E_mat ↔
      ∃ t : Fin r → Fin (T + 1), Monotone t ∧
        (∀ (k : Fin r) (s : Fin (T + 1)) (i : n_u), s < t k → D_mat (s, i) k = 0) ∧
        (∀ (k : Fin r) (τ : Fin (T + 1)) (j : n_x), t k < τ → E_mat k (τ, j) = 0) :=
  Iff.rfl

/-- Zero matrices trivially satisfy `CausalConstraint`. -/
lemma causalConstraint_zero {T : ℕ} {n_x n_u : Type*} {r : ℕ} :
    CausalConstraint
      (0 : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ)
      (0 : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ) :=
  ⟨fun _ ↦ 0, monotone_const, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Any `0`-band matrix pair trivially satisfies `CausalConstraint`. -/
lemma causalConstraint_zero_band {T : ℕ} {n_x n_u : Type*}
    (D_mat : Matrix (Fin (T + 1) × n_u) (Fin 0) ℝ)
    (E_mat : Matrix (Fin 0) (Fin (T + 1) × n_x) ℝ) :
    CausalConstraint D_mat E_mat :=
  ⟨Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩

/-- A pair `(D_mat, E_mat)` is an exact causal factorization of a block-lower-triangular matrix
`X` with band `r` if `X = D_mat * E_mat` and `CausalConstraint D_mat E_mat` holds. -/
@[expose]
def IsCausalFactorization {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    (D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ)
    (E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ) : Prop :=
  X.IsBlockLowerTriangular ∧ X = D_mat * E_mat ∧ CausalConstraint D_mat E_mat

/-- Definitional unfolding of `IsCausalFactorization`. -/
lemma isCausalFactorization_def {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    (D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ)
    (E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ) :
    IsCausalFactorization X D_mat E_mat =
      (X.IsBlockLowerTriangular ∧ X = D_mat * E_mat ∧ CausalConstraint D_mat E_mat) :=
  rfl

/-- Characterization of `IsCausalFactorization`. -/
@[simp]
lemma isCausalFactorization_iff {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ} :
    IsCausalFactorization X D_mat E_mat ↔
      (X.IsBlockLowerTriangular ∧ X = D_mat * E_mat ∧ CausalConstraint D_mat E_mat) :=
  Iff.rfl

/-- A pair `(D_mat, E_mat)` is an `ε`-causal factorization of a block-lower-triangular matrix `X`
with band `r` if `‖X - D_mat * E_mat‖ ≤ ε` in the induced Euclidean operator norm and
`CausalConstraint D_mat E_mat` holds. -/
@[expose]
def IsEpsCausalFactorization {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    (D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ)
    (E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ) : Prop :=
  X.IsBlockLowerTriangular ∧ ‖X - D_mat * E_mat‖ ≤ ε ∧ CausalConstraint D_mat E_mat

/-- Definitional unfolding of `IsEpsCausalFactorization`. -/
lemma isEpsCausalFactorization_def {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    (ε : ℝ) (X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    (D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ)
    (E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ) :
    IsEpsCausalFactorization ε X D_mat E_mat =
      (X.IsBlockLowerTriangular ∧ ‖X - D_mat * E_mat‖ ≤ ε ∧ CausalConstraint D_mat E_mat) :=
  rfl

/-- Characterization of `IsEpsCausalFactorization`. -/
@[simp]
lemma isEpsCausalFactorization_iff {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    {ε : ℝ} {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ} :
    IsEpsCausalFactorization ε X D_mat E_mat ↔
      (X.IsBlockLowerTriangular ∧ ‖X - D_mat * E_mat‖ ≤ ε ∧ CausalConstraint D_mat E_mat) :=
  Iff.rfl

/-- A `0`-causal factorization is equivalent to an exact causal factorization. -/
theorem isEpsCausalFactorization_zero_iff {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    {X : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ} :
    IsEpsCausalFactorization 0 X D_mat E_mat ↔ IsCausalFactorization X D_mat E_mat := by
  simp [IsEpsCausalFactorization, IsCausalFactorization, norm_le_zero_iff, sub_eq_zero]

/-- Any product `D_mat * E_mat` satisfying `CausalConstraint D_mat E_mat` is block lower
triangular. -/
theorem causalConstraint_mul_isBlockLowerTriangular {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    (h : CausalConstraint D_mat E_mat) :
    (D_mat * E_mat).IsBlockLowerTriangular := by
  rcases h with ⟨t, _, hD, hE⟩
  intro s τ i j hst
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hsk : s < t k
  · rw [hD k s i hsk, zero_mul]
  · have hkτ : t k < τ := lt_of_le_of_lt (not_lt.mp hsk) hst
    rw [hE k τ j hkτ, mul_zero]

/-- The decoder and encoder matrices of any `EncoderDecoderController` satisfy
`CausalConstraint`. -/
theorem EncoderDecoderController.causalConstraint {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) :
    CausalConstraint ctrl.decMatrix ctrl.encMatrix := by
  refine ⟨ctrl.txTime, ctrl.mono_txTime, fun k s i hst ↦ ?_, fun k τ j htτ ↦ ?_⟩
  · simp [not_le.mpr hst]
  · simp [not_le.mpr htτ]

/-- The gain matrix `ctrl.gainMatrix` of any `EncoderDecoderController` is block lower
triangular. -/
theorem EncoderDecoderController.isBlockLowerTriangular_gainMatrix {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) :
    ctrl.gainMatrix.IsBlockLowerTriangular :=
  causalConstraint_mul_isBlockLowerTriangular ctrl.causalConstraint

/-- `(ctrl.decMatrix, ctrl.encMatrix)` is an exact causal factorization of `ctrl.gainMatrix`. -/
theorem EncoderDecoderController.isCausalFactorization_gainMatrix {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    (ctrl : EncoderDecoderController T n_x n_u r) :
    IsCausalFactorization ctrl.gainMatrix ctrl.decMatrix ctrl.encMatrix :=
  ⟨ctrl.isBlockLowerTriangular_gainMatrix, rfl, ctrl.causalConstraint⟩

/-- Construct an `EncoderDecoderController` from any matrix pair `(D_mat, E_mat)` satisfying
`CausalConstraint D_mat E_mat`. -/
noncomputable def EncoderDecoderController.ofCausalConstraint {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    (h : CausalConstraint D_mat E_mat) :
    EncoderDecoderController T n_x n_u r where
  txTime := Classical.choose h
  mono_txTime := (Classical.choose_spec h).1
  enc k τ j := E_mat k (τ, j)
  dec t k i := D_mat (t, i) k

/-- The decoder matrix of `EncoderDecoderController.ofCausalConstraint h` recovers `D_mat`. -/
@[simp]
theorem EncoderDecoderController.decMatrix_ofCausalConstraint {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    (h : CausalConstraint D_mat E_mat) :
    (EncoderDecoderController.ofCausalConstraint h).decMatrix = D_mat := by
  ext ⟨t, i⟩ k
  simp only [decMatrix_apply, ofCausalConstraint]
  split_ifs with hle
  · rfl
  · exact ((Classical.choose_spec h).2.1 k t i (not_le.mp hle)).symm

/-- The encoder matrix of `EncoderDecoderController.ofCausalConstraint h` recovers `E_mat`. -/
@[simp]
theorem EncoderDecoderController.encMatrix_ofCausalConstraint {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    (h : CausalConstraint D_mat E_mat) :
    (EncoderDecoderController.ofCausalConstraint h).encMatrix = E_mat := by
  ext k ⟨τ, j⟩
  simp only [encMatrix_apply, ofCausalConstraint]
  split_ifs with hle
  · rfl
  · exact ((Classical.choose_spec h).2.2 k τ j (not_le.mp hle)).symm

/-- The gain matrix of `EncoderDecoderController.ofCausalConstraint h` equals `D_mat * E_mat`. -/
@[simp]
theorem EncoderDecoderController.gainMatrix_ofCausalConstraint {T : ℕ} {n_x n_u : Type*} {r : ℕ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    (h : CausalConstraint D_mat E_mat) :
    (EncoderDecoderController.ofCausalConstraint h).gainMatrix = D_mat * E_mat := by
  rw [gainMatrix_def, decMatrix_ofCausalConstraint, encMatrix_ofCausalConstraint]

end CausalFactorization

/-! ### 6. Operator-Norm Helpers for Block Matrices and Quadratic Forms -/

section OperatorNormHelpers

/-- Coordinate-sum characterization of the induced Euclidean operator norm bound `‖M‖ ≤ γ`
for `γ ≥ 0`. -/
theorem l2_opNorm_le_iff_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖M‖ ≤ γ ↔ ∀ v : n → ℝ, ∑ i : m, ((M *ᵥ v) i) ^ 2 ≤ γ ^ 2 * ∑ j : n, (v j) ^ 2 := by
  rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hγ]
  constructor
  · intro h v
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have hx := h x
    have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap M) x‖ ^ 2 ≤ (γ * ‖x‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _))).mpr hx
    simpa [x, EuclideanSpace.norm_sq_eq, mul_pow] using hsq
  · intro h x
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _))).mp ?_
    simpa [EuclideanSpace.norm_sq_eq, mul_pow] using h x.ofLp

/-- Squared Euclidean norm bound `∑ i, ((M *ᵥ v) i) ^ 2 ≤ ‖M‖ ^ 2 * ∑ j, (v j) ^ 2`. -/
theorem l2_opNorm_mulVec_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ∑ i : m, ((M *ᵥ v) i) ^ 2 ≤ ‖M‖ ^ 2 * ∑ j : n, (v j) ^ 2 :=
  (l2_opNorm_le_iff_mulVec M (norm_nonneg M)).mp le_rfl v

/-- Restriction of a matrix to an injective subset of rows does not increase its induced Euclidean
operator norm. -/
theorem l2_opNorm_subRows_le {m m' n : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {e : m' → m} (he : Function.Injective e) :
    ‖A.submatrix e id‖ ≤ ‖A‖ :=
  Matrix.l2_opNorm_submatrix_le A he Function.injective_id

/-- Restriction of a matrix to an injective subset of columns does not increase its induced
Euclidean operator norm. -/
theorem l2_opNorm_subCols_le {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    [DecidableEq n] [DecidableEq n'] (A : Matrix m n ℝ) {e : n' → n} (he : Function.Injective e) :
    ‖A.submatrix id e‖ ≤ ‖A‖ :=
  Matrix.l2_opNorm_submatrix_le A Function.injective_id he

/-- Appending a zero bottom block row preserves the induced Euclidean operator norm. -/
theorem l2_opNorm_fromRows_zero_bottom {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq n]
    (A : Matrix m₁ n ℝ) :
    ‖Matrix.fromRows A (0 : Matrix m₂ n ℝ)‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine (l2_opNorm_le_iff_mulVec _ (norm_nonneg A)).mpr fun v ↦ ?_
    rw [Fintype.sum_sum_type]
    have htop : ∀ i₁ : m₁, (Matrix.fromRows A (0 : Matrix m₂ n ℝ) *ᵥ v) (Sum.inl i₁) =
        (A *ᵥ v) i₁ := by
      intro i₁
      simp [Matrix.mulVec, dotProduct]
    have hbot : ∀ i₂ : m₂, (Matrix.fromRows A (0 : Matrix m₂ n ℝ) *ᵥ v) (Sum.inr i₂) = 0 := by
      intro i₂
      simp [Matrix.mulVec, dotProduct]
    simp only [htop, hbot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero]
    exact l2_opNorm_mulVec_sq_le A v
  · have hsub : A = (Matrix.fromRows A (0 : Matrix m₂ n ℝ)).submatrix Sum.inl id := by
      ext i j
      rfl
    calc ‖A‖ = ‖(Matrix.fromRows A (0 : Matrix m₂ n ℝ)).submatrix Sum.inl id‖ := by rw [← hsub]
      _ ≤ ‖Matrix.fromRows A (0 : Matrix m₂ n ℝ)‖ :=
        l2_opNorm_subRows_le _ Sum.inl_injective

/-- Prepending a zero top block row preserves the induced Euclidean operator norm. -/
theorem l2_opNorm_fromRows_zero_top {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq n]
    (B : Matrix m₂ n ℝ) :
    ‖Matrix.fromRows (0 : Matrix m₁ n ℝ) B‖ = ‖B‖ := by
  refine le_antisymm ?_ ?_
  · refine (l2_opNorm_le_iff_mulVec _ (norm_nonneg B)).mpr fun v ↦ ?_
    rw [Fintype.sum_sum_type]
    have htop : ∀ i₁ : m₁, (Matrix.fromRows (0 : Matrix m₁ n ℝ) B *ᵥ v) (Sum.inl i₁) = 0 := by
      intro i₁
      simp [Matrix.mulVec, dotProduct]
    have hbot : ∀ i₂ : m₂, (Matrix.fromRows (0 : Matrix m₁ n ℝ) B *ᵥ v) (Sum.inr i₂) =
        (B *ᵥ v) i₂ := by
      intro i₂
      simp [Matrix.mulVec, dotProduct]
    simp only [htop, hbot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add]
    exact l2_opNorm_mulVec_sq_le B v
  · have hsub : B = (Matrix.fromRows (0 : Matrix m₁ n ℝ) B).submatrix Sum.inr id := by
      ext i j
      rfl
    calc ‖B‖ = ‖(Matrix.fromRows (0 : Matrix m₁ n ℝ) B).submatrix Sum.inr id‖ := by rw [← hsub]
      _ ≤ ‖Matrix.fromRows (0 : Matrix m₁ n ℝ) B‖ :=
        l2_opNorm_subRows_le _ Sum.inr_injective

/-- Appending a zero right block column preserves the induced Euclidean operator norm. -/
theorem l2_opNorm_fromCols_zero_right {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m n₁ ℝ) :
    ‖Matrix.fromCols A (0 : Matrix m n₂ ℝ)‖ = ‖A‖ := by
  classical
  have htr : (Matrix.fromCols A (0 : Matrix m n₂ ℝ))ᴴ =
      Matrix.fromRows Aᴴ (0 : Matrix n₂ m ℝ) := by
    ext p j
    cases p <;> rfl
  rw [← Matrix.l2_opNorm_conjTranspose, htr, l2_opNorm_fromRows_zero_bottom,
    Matrix.l2_opNorm_conjTranspose]

/-- Prepending a zero left block column preserves the induced Euclidean operator norm. -/
theorem l2_opNorm_fromCols_zero_left {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (B : Matrix m n₂ ℝ) :
    ‖Matrix.fromCols (0 : Matrix m n₁ ℝ) B‖ = ‖B‖ := by
  classical
  have htr : (Matrix.fromCols (0 : Matrix m n₁ ℝ) B)ᴴ =
      Matrix.fromRows (0 : Matrix n₁ m ℝ) Bᴴ := by
    ext p j
    cases p <;> rfl
  rw [← Matrix.l2_opNorm_conjTranspose, htr, l2_opNorm_fromRows_zero_top,
    Matrix.l2_opNorm_conjTranspose]

/-- Block-diagonal operator norm bound `‖Matrix.fromBlocks A 0 0 D‖ ≤ max ‖A‖ ‖D‖`. -/
theorem l2_opNorm_fromBlocks_diag {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℝ) (D : Matrix m₂ n₂ ℝ) :
    ‖Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) D‖ ≤ max ‖A‖ ‖D‖ := by
  set c := max ‖A‖ ‖D‖
  have hc : 0 ≤ c := le_trans (norm_nonneg A) (le_max_left _ _)
  refine (l2_opNorm_le_iff_mulVec _ hc).mpr fun v ↦ ?_
  let v₁ : n₁ → ℝ := fun j₁ ↦ v (Sum.inl j₁)
  let v₂ : n₂ → ℝ := fun j₂ ↦ v (Sum.inr j₂)
  have htop : ∀ i₁ : m₁,
      (Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) D *ᵥ v) (Sum.inl i₁) =
        (A *ᵥ v₁) i₁ := by
    intro i₁
    simp [v₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hbot : ∀ i₂ : m₂,
      (Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) D *ᵥ v) (Sum.inr i₂) =
        (D *ᵥ v₂) i₂ := by
    intro i₂
    simp [v₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hA : ∑ i₁ : m₁, ((A *ᵥ v₁) i₁) ^ 2 ≤ c ^ 2 * ∑ j₁ : n₁, (v₁ j₁) ^ 2 := by
    refine (l2_opNorm_mulVec_sq_le A v₁).trans ?_
    have hsq : ‖A‖ ^ 2 ≤ c ^ 2 :=
      (sq_le_sq₀ (norm_nonneg A) hc).mpr (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hD : ∑ i₂ : m₂, ((D *ᵥ v₂) i₂) ^ 2 ≤ c ^ 2 * ∑ j₂ : n₂, (v₂ j₂) ^ 2 := by
    refine (l2_opNorm_mulVec_sq_le D v₂).trans ?_
    have hsq : ‖D‖ ^ 2 ≤ c ^ 2 :=
      (sq_le_sq₀ (norm_nonneg D) hc).mpr (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [htop, hbot]
  calc (∑ i₁ : m₁, ((A *ᵥ v₁) i₁) ^ 2) + ∑ i₂ : m₂, ((D *ᵥ v₂) i₂) ^ 2
      ≤ c ^ 2 * ∑ j₁ : n₁, (v₁ j₁) ^ 2 + c ^ 2 * ∑ j₂ : n₂, (v₂ j₂) ^ 2 := add_le_add hA hD
    _ = c ^ 2 * ((∑ j₁ : n₁, (v (Sum.inl j₁)) ^ 2) + ∑ j₂ : n₂, (v (Sum.inr j₂)) ^ 2) := by
      simp [v₁, v₂, mul_add]

/-- Exact block-diagonal operator norm equality `‖Matrix.fromBlocks A 0 0 D‖ = max ‖A‖ ‖D‖`. -/
theorem l2_opNorm_fromBlocks_diag_eq {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℝ) (D : Matrix m₂ n₂ ℝ) :
    ‖Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) D‖ = max ‖A‖ ‖D‖ := by
  refine le_antisymm (l2_opNorm_fromBlocks_diag A D) (max_le ?_ ?_)
  · have hsub : A =
        (Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) D).submatrix
          Sum.inl Sum.inl := by
      ext i j
      rfl
    calc ‖A‖ =
          ‖(Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) D).submatrix
            Sum.inl Sum.inl‖ := by rw [← hsub]
      _ ≤ ‖Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) D‖ :=
        Matrix.l2_opNorm_submatrix_le _ Sum.inl_injective Sum.inl_injective
  · have hsub : D =
        (Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) D).submatrix
          Sum.inr Sum.inr := by
      ext i j
      rfl
    calc ‖D‖ =
          ‖(Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) D).submatrix
            Sum.inr Sum.inr‖ := by rw [← hsub]
      _ ≤ ‖Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) D‖ :=
        Matrix.l2_opNorm_submatrix_le _ Sum.inr_injective Sum.inr_injective

/-- Euclidean norm squared of `CFC.sqrt Q *ᵥ v` equals `quadForm Q v` for positive semidefinite
`Q`. -/
theorem sum_sq_sqrt_mulVec {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (v : n → ℝ) :
    let _ := Classical.decEq n
    ∑ i : n, ((CFC.sqrt Q *ᵥ v) i) ^ 2 = quadForm Q v := by
  classical
  set S := CFC.sqrt Q
  have hST : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.eq
  calc ∑ i : n, ((S *ᵥ v) i) ^ 2
      = dotProduct (S *ᵥ v) (S *ᵥ v) := by simp [dotProduct, sq]
    _ = dotProduct (v ᵥ* Sᵀ) (S *ᵥ v) := by rw [← Matrix.vecMul_transpose]
    _ = dotProduct v (Sᵀ *ᵥ (S *ᵥ v)) := (Matrix.dotProduct_mulVec v Sᵀ (S *ᵥ v)).symm
    _ = dotProduct v ((Sᵀ * S) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct v ((S * S) *ᵥ v) := by rw [hST]
    _ = dotProduct v (Q *ᵥ v) := by rw [CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
    _ = quadForm Q v := rfl

/-- Sum of squared entries of `(I_{T + 1} ⊗ Q^{1/2}) *ᵥ stackVec x` equals the cumulative
quadratic state cost `∑ t, quadForm Q (x t)` for positive semidefinite `Q`. -/
theorem sum_sq_perfLiftMatrix_sqrt_mulVec {T : ℕ} {n_x : Type*} [Fintype n_x]
    {Q : Matrix n_x n_x ℝ} (hQ : Q.PosSemidef) (x : Fin (T + 1) → n_x → ℝ) :
    let _ := Classical.decEq n_x
    ∑ p : Fin (T + 1) × n_x,
      ((Matrix.perfLiftMatrix T (CFC.sqrt Q) *ᵥ Matrix.stackVec x) p) ^ 2 =
      ∑ t : Fin (T + 1), quadForm Q (x t) := by
  classical
  intro _
  rw [Matrix.perfLiftMatrix_mulVec_stackVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Matrix.stackVec_apply]
  exact sum_sq_sqrt_mulVec hQ (x t)

end OperatorNormHelpers

end Papers.arxiv_2408_04012
