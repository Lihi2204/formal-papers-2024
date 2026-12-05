module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Behavioral LTI System Theory, Fundamental Lemmas, and Data-Enabled LQ Control

This module formalizes in Lean with standard axioms the behavioral system theory foundations,
persistency-of-excitation criteria, Willems and generalized fundamental lemmas, offline data
matrix representations, and equivalence between model-based and data-enabled finite-horizon linear
quadratic (LQ) optimal control for discrete-time linear time-invariant (LTI) systems.

## Main declarations

- `Papers.arxiv_2409_10884.extendFinSeq`, `Papers.arxiv_2409_10884.ltiState`,
  `Papers.arxiv_2409_10884.ltiOutput`, `Papers.arxiv_2409_10884.IsMinimalRealization`:
  discrete-time LTI state-space rollout and minimal realization predicate.
- `Papers.arxiv_2409_10884.stackSeq`, `Papers.arxiv_2409_10884.unstackSeq`,
  `Papers.arxiv_2409_10884.stackIO`, `Papers.arxiv_2409_10884.unstackIOInput`,
  `Papers.arxiv_2409_10884.unstackIOOutput`, `Papers.arxiv_2409_10884.concatSeq`,
  `Papers.arxiv_2409_10884.prefixSeq`, `Papers.arxiv_2409_10884.suffixSeq`:
  stacked and concatenated finite-horizon trajectory combinators and state-shift identity.
- `Papers.arxiv_2409_10884.IsLTITrajectory`, `Papers.arxiv_2409_10884.ltiTrajMap`,
  `Papers.arxiv_2409_10884.ltiBehavior`: finite-horizon input-output behavior $\mathscr{B}|_L$.
- `Papers.arxiv_2409_10884.observabilityHorizonMatrix`,
  `Papers.arxiv_2409_10884.systemLag`, `Papers.arxiv_2409_10884.one_le_systemLag`,
  `Papers.arxiv_2409_10884.rank_observabilityHorizonMatrix_systemLag`,
  `Papers.arxiv_2409_10884.systemLag_le_dim`,
  `Papers.arxiv_2409_10884.finrank_ltiBehavior`: observability horizon matrix, system lag $l$,
  Cayley-Hamilton bound $l \le n$, and behavioral dimension $m L + n$.
- `Papers.arxiv_2409_10884.inputHankel`, `Papers.arxiv_2409_10884.outputHankel`,
  `Papers.arxiv_2409_10884.ioHankel`, `Papers.arxiv_2409_10884.IsPersistentlyExciting`:
  Hankel matrices and persistency of excitation.
- `Papers.arxiv_2409_10884.willems_fundamental_lemma`: Willems's Fundamental Lemma.
- `Papers.arxiv_2409_10884.generalized_fundamental_lemma`,
  `Papers.arxiv_2409_10884.generalized_fundamental_lemma_of_max_le`: Generalized Fundamental
  Lemma.
- `Papers.arxiv_2409_10884.existsUnique_initialState_of_prefix`,
  `Papers.arxiv_2409_10884.existsUnique_futureOutput_of_prefix`: uniqueness of initial state and
  future output trajectory given an observable prefix of length $T_{\mathrm{ini}} \ge l$.

## Source correspondence

Corresponds to `main.tex` (lines 175-295, 325-330):
- `\eqref{sys}`: `ltiState`, `ltiOutput`, `IsMinimalRealization`, `IsLTITrajectory`, `ltiBehavior`.
- Definition 1: `inputHankel`, `IsPersistentlyExciting`,
  `isPersistentlyExciting_iff_surjective`.
- Lemma 1: `willems_fundamental_lemma`.
- Lemma 2: `generalized_fundamental_lemma`,
  `generalized_fundamental_lemma_of_max_le`.
- `\eqref{wo_split}`: `concatSeq`, `prefixSeq`, `suffixSeq`.
- Lemma 3: `existsUnique_initialState_of_prefix`,
  `existsUnique_futureOutput_of_prefix`.
- Remark 1 (Cayley-Hamilton lag bound): `systemLag_le_dim`.

## Formalization Notes

None in the sections formalized here. Note that when $n = 0$, the strict positivity condition
$l > 0$ in the prose definition of system lag gives $l = 1 > 0 = n$, so the Cayley-Hamilton bound
$l \le n$ in Remark 1 holds for nontrivial state dimension $0 < n$ (`systemLag_le_dim`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2409_10884

/-! ### 1. Discrete-Time LTI State-Space Realization and Trajectory Combinators -/

/-- Zero-padded extension of a finite-horizon vector sequence `u : Fin L → Fin k → ℝ` to an
infinite sequence `ℕ → Fin k → ℝ`. -/
def extendFinSeq {L k : ℕ} (u : Fin L → Fin k → ℝ) : ℕ → Fin k → ℝ :=
  fun t ↦ if h : t < L then u ⟨t, h⟩ else 0

/-- Definitional unfolding of `extendFinSeq`. -/
theorem extendFinSeq_def {L k : ℕ} (u : Fin L → Fin k → ℝ) :
    extendFinSeq u = fun t ↦ if h : t < L then u ⟨t, h⟩ else 0 := rfl

/-- Evaluating `extendFinSeq u` at a bounded index `(t : Fin L)` recovers `u t`. -/
@[simp, grind =]
theorem extendFinSeq_coe {L k : ℕ} (u : Fin L → Fin k → ℝ) (t : Fin L) :
    extendFinSeq u t = u t := by
  simp [extendFinSeq, t.isLt]

/-- Evaluating `extendFinSeq u` strictly before the horizon `L`. -/
theorem extendFinSeq_of_lt {L k : ℕ} (u : Fin L → Fin k → ℝ) {t : ℕ} (ht : t < L) :
    extendFinSeq u t = u ⟨t, ht⟩ := by
  simp [extendFinSeq, ht]

/-- Evaluating `extendFinSeq u` at or beyond the horizon `L` yields `0`. -/
@[simp, grind =]
theorem extendFinSeq_of_le {L k : ℕ} (u : Fin L → Fin k → ℝ) {t : ℕ} (ht : L ≤ t) :
    extendFinSeq u t = 0 := by
  have hnot : ¬ t < L := Nat.not_lt.mpr ht
  simp [extendFinSeq, hnot]

/-- Extending the zero finite-horizon sequence produces the identically zero sequence. -/
@[simp, grind =]
theorem extendFinSeq_zero (L k : ℕ) : extendFinSeq (0 : Fin L → Fin k → ℝ) = 0 := by
  ext t i
  by_cases ht : t < L <;> simp [extendFinSeq, ht]

/-- Linearity of `extendFinSeq` with respect to addition. -/
theorem extendFinSeq_add {L k : ℕ} (u v : Fin L → Fin k → ℝ) :
    extendFinSeq (u + v) = extendFinSeq u + extendFinSeq v := by
  ext t i
  by_cases ht : t < L <;> simp [extendFinSeq, ht]

/-- Linearity of `extendFinSeq` with respect to scalar multiplication. -/
theorem extendFinSeq_smul {L k : ℕ} (c : ℝ) (u : Fin L → Fin k → ℝ) :
    extendFinSeq (c • u) = c • extendFinSeq u := by
  ext t i
  by_cases ht : t < L <;> simp [extendFinSeq, ht]

/-- Discrete-time LTI state rollout $x_k$ generated from initial state $x_0$ and input sequence
$u$ under $x_{k+1} = A x_k + B u_k$. -/
def ltiState {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) : Fin n → ℝ :=
  Matrix.controlTrajectory A B x₀ u k

/-- Definitional unfolding of `ltiState`. -/
theorem ltiState_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    ltiState A B x₀ u k = Matrix.controlTrajectory A B x₀ u k := rfl

/-- Initial condition of `ltiState` at $k = 0$. -/
@[simp, grind =]
theorem ltiState_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    ltiState A B x₀ u 0 = x₀ := rfl

/-- One-step state transition $x_{k+1} = A x_k + B u_k$ for `ltiState`. -/
@[simp, grind =]
theorem ltiState_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    ltiState A B x₀ u (k + 1) = A *ᵥ ltiState A B x₀ u k + B *ᵥ u k := rfl

/-- Discrete-time LTI output $y_k = C x_k + D u_k$ generated from initial state $x_0$ and input
sequence $u$. -/
def ltiOutput {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) : Fin p → ℝ :=
  C *ᵥ Matrix.controlTrajectory A B x₀ u k + D *ᵥ u k

/-- Definitional unfolding of `ltiOutput`. -/
theorem ltiOutput_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    ltiOutput A B C D x₀ u k = C *ᵥ Matrix.controlTrajectory A B x₀ u k + D *ᵥ u k := rfl

/-- Causality of `ltiOutput`: the output at step $k$ depends only on inputs $u_0, \dots, u_k$. -/
theorem ltiOutput_congr {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {D : Matrix (Fin p) (Fin m) ℝ} {x₀ : Fin n → ℝ} {u v : ℕ → Fin m → ℝ} {k : ℕ}
    (huv : ∀ t ≤ k, u t = v t) :
    ltiOutput A B C D x₀ u k = ltiOutput A B C D x₀ v k := by
  rw [ltiOutput, ltiOutput, huv k le_rfl,
    Matrix.controlTrajectory_congr (fun t ht ↦ huv t (Nat.le_of_lt ht))]

/-- Agreement of `ltiOutput` with `extendFinSeq` on any finite horizon $L$. -/
theorem ltiOutput_extendFinSeq_eq {n m p L : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : Fin L) :
    ltiOutput A B C D x₀ (extendFinSeq (fun k : Fin L ↦ u k)) t = ltiOutput A B C D x₀ u t := by
  refine ltiOutput_congr fun k hk ↦ ?_
  have hkL : k < L := lt_of_le_of_lt hk t.isLt
  simp [extendFinSeq, hkL]

/-- Joint additivity of `ltiOutput` in `(x₀, u)`. -/
theorem ltiOutput_add {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (x₀ y₀ : Fin n → ℝ) (u v : ℕ → Fin m → ℝ) (k : ℕ) :
    ltiOutput A B C D (x₀ + y₀) (u + v) k =
      ltiOutput A B C D x₀ u k + ltiOutput A B C D y₀ v k := by
  simp only [ltiOutput, Matrix.controlTrajectory_add, Pi.add_apply, Matrix.mulVec_add]
  abel

/-- Joint scalar homogeneity of `ltiOutput` in `(x₀, u)`. -/
theorem ltiOutput_smul {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (c : ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    ltiOutput A B C D (c • x₀) (c • u) k = c • ltiOutput A B C D x₀ u k := by
  simp only [ltiOutput, Matrix.controlTrajectory_smul, Pi.smul_apply, Matrix.mulVec_smul, smul_add]

/-- Time-shift identity for `ltiOutput` at step $N + k$. -/
theorem ltiOutput_add_time {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N k : ℕ) :
    ltiOutput A B C D x₀ u (N + k) =
      ltiOutput A B C D (Matrix.controlTrajectory A B x₀ u N) (fun j ↦ u (N + j)) k := by
  simp [ltiOutput, Matrix.controlTrajectory_add_time]

/-- Minimal state-space realization predicate: $(A, B)$ is controllable and $(A, C)$ is
observable. -/
def IsMinimalRealization {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  Matrix.IsControllable A B ∧ Matrix.IsObservable A C

/-- Definitional unfolding of `IsMinimalRealization`. -/
theorem isMinimalRealization_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    IsMinimalRealization A B C = (Matrix.IsControllable A B ∧ Matrix.IsObservable A C) := rfl

/-- Characterization of `IsMinimalRealization`. -/
@[simp, grind =]
theorem isMinimalRealization_iff {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} :
    IsMinimalRealization A B C ↔ Matrix.IsControllable A B ∧ Matrix.IsObservable A C := Iff.rfl

/-- Column-stacking operator $\mathrm{col}(v_0, \dots, v_{L-1})$ flattening a finite-horizon vector
sequence `Fin L → Fin k → ℝ` to `Fin L × Fin k → ℝ`. -/
def stackSeq {L k : ℕ} (v : Fin L → Fin k → ℝ) : Fin L × Fin k → ℝ :=
  fun q ↦ v q.1 q.2

/-- Definitional unfolding of `stackSeq`. -/
theorem stackSeq_def {L k : ℕ} (v : Fin L → Fin k → ℝ) :
    stackSeq v = fun q ↦ v q.1 q.2 := rfl

/-- Pointwise evaluation of `stackSeq`. -/
@[simp, grind =]
theorem stackSeq_apply {L k : ℕ} (v : Fin L → Fin k → ℝ) (q : Fin L × Fin k) :
    stackSeq v q = v q.1 q.2 := rfl

/-- Inverse unstacking operator from `Fin L × Fin k → ℝ` to `Fin L → Fin k → ℝ`. -/
def unstackSeq {L k : ℕ} (w : Fin L × Fin k → ℝ) : Fin L → Fin k → ℝ :=
  fun t i ↦ w (t, i)

/-- Definitional unfolding of `unstackSeq`. -/
theorem unstackSeq_def {L k : ℕ} (w : Fin L × Fin k → ℝ) :
    unstackSeq w = fun t i ↦ w (t, i) := rfl

/-- Pointwise evaluation of `unstackSeq`. -/
@[simp, grind =]
theorem unstackSeq_apply {L k : ℕ} (w : Fin L × Fin k → ℝ) (t : Fin L) (i : Fin k) :
    unstackSeq w t i = w (t, i) := rfl

/-- Left inverse roundtrip for `unstackSeq` and `stackSeq`. -/
@[simp, grind =]
theorem unstackSeq_stackSeq {L k : ℕ} (v : Fin L → Fin k → ℝ) :
    unstackSeq (stackSeq v) = v := rfl

/-- Right inverse roundtrip for `stackSeq` and `unstackSeq`. -/
@[simp, grind =]
theorem stackSeq_unstackSeq {L k : ℕ} (w : Fin L × Fin k → ℝ) :
    stackSeq (unstackSeq w) = w := rfl

/-- Interleaved input-output trajectory stacking $\mathrm{col}((u_0, y_0), \dots, (u_{L-1},
y_{L-1}))$ indexed by `Fin L × (Fin m ⊕ Fin p)`. -/
def stackIO {L m p : ℕ} (u : Fin L → Fin m → ℝ) (y : Fin L → Fin p → ℝ) :
    Fin L × (Fin m ⊕ Fin p) → ℝ :=
  fun q ↦ Sum.elim (u q.1) (y q.1) q.2

/-- Definitional unfolding of `stackIO`. -/
theorem stackIO_def {L m p : ℕ} (u : Fin L → Fin m → ℝ) (y : Fin L → Fin p → ℝ) :
    stackIO u y = fun q ↦ Sum.elim (u q.1) (y q.1) q.2 := rfl

/-- Input-component evaluation of `stackIO`. -/
@[simp, grind =]
theorem stackIO_inl {L m p : ℕ} (u : Fin L → Fin m → ℝ) (y : Fin L → Fin p → ℝ)
    (t : Fin L) (i : Fin m) :
    stackIO u y (t, Sum.inl i) = u t i := rfl

/-- Output-component evaluation of `stackIO`. -/
@[simp, grind =]
theorem stackIO_inr {L m p : ℕ} (u : Fin L → Fin m → ℝ) (y : Fin L → Fin p → ℝ)
    (t : Fin L) (j : Fin p) :
    stackIO u y (t, Sum.inr j) = y t j := rfl

/-- Extraction of the input sequence `Fin L → Fin m → ℝ` from a stacked input-output vector. -/
def unstackIOInput {L m p : ℕ} (w : Fin L × (Fin m ⊕ Fin p) → ℝ) : Fin L → Fin m → ℝ :=
  fun t i ↦ w (t, Sum.inl i)

/-- Definitional unfolding of `unstackIOInput`. -/
theorem unstackIOInput_def {L m p : ℕ} (w : Fin L × (Fin m ⊕ Fin p) → ℝ) :
    unstackIOInput w = fun t i ↦ w (t, Sum.inl i) := rfl

/-- Pointwise evaluation of `unstackIOInput`. -/
@[simp, grind =]
theorem unstackIOInput_apply {L m p : ℕ} (w : Fin L × (Fin m ⊕ Fin p) → ℝ)
    (t : Fin L) (i : Fin m) :
    unstackIOInput w t i = w (t, Sum.inl i) := rfl

/-- Extraction of the output sequence `Fin L → Fin p → ℝ` from a stacked input-output vector. -/
def unstackIOOutput {L m p : ℕ} (w : Fin L × (Fin m ⊕ Fin p) → ℝ) : Fin L → Fin p → ℝ :=
  fun t j ↦ w (t, Sum.inr j)

/-- Definitional unfolding of `unstackIOOutput`. -/
theorem unstackIOOutput_def {L m p : ℕ} (w : Fin L × (Fin m ⊕ Fin p) → ℝ) :
    unstackIOOutput w = fun t j ↦ w (t, Sum.inr j) := rfl

/-- Pointwise evaluation of `unstackIOOutput`. -/
@[simp, grind =]
theorem unstackIOOutput_apply {L m p : ℕ} (w : Fin L × (Fin m ⊕ Fin p) → ℝ)
    (t : Fin L) (j : Fin p) :
    unstackIOOutput w t j = w (t, Sum.inr j) := rfl

/-- Input projection roundtrip on `stackIO`. -/
@[simp, grind =]
theorem unstackIOInput_stackIO {L m p : ℕ} (u : Fin L → Fin m → ℝ) (y : Fin L → Fin p → ℝ) :
    unstackIOInput (stackIO u y) = u := rfl

/-- Output projection roundtrip on `stackIO`. -/
@[simp, grind =]
theorem unstackIOOutput_stackIO {L m p : ℕ} (u : Fin L → Fin m → ℝ) (y : Fin L → Fin p → ℝ) :
    unstackIOOutput (stackIO u y) = y := rfl

/-- Reassembling `unstackIOInput w` and `unstackIOOutput w` via `stackIO` recovers `w`. -/
@[simp, grind =]
theorem stackIO_unstackIO {L m p : ℕ} (w : Fin L × (Fin m ⊕ Fin p) → ℝ) :
    stackIO (unstackIOInput w) (unstackIOOutput w) = w := by
  ext ⟨t, s⟩
  cases s <;> rfl

/-- Concatenation $w_1 \wedge w_2$ of two finite-horizon trajectories of lengths $L_1$ and $L_2$. -/
def concatSeq {α : Type*} {L₁ L₂ : ℕ} (w₁ : Fin L₁ → α) (w₂ : Fin L₂ → α) :
    Fin (L₁ + L₂) → α :=
  Fin.append w₁ w₂

/-- Definitional unfolding of `concatSeq`. -/
theorem concatSeq_def {α : Type*} {L₁ L₂ : ℕ} (w₁ : Fin L₁ → α) (w₂ : Fin L₂ → α) :
    concatSeq w₁ w₂ = Fin.append w₁ w₂ := rfl

/-- Prefix extraction of length $L_1$ from a trajectory of length $L_1 + L_2$. -/
def prefixSeq {α : Type*} {L₁ L₂ : ℕ} (w : Fin (L₁ + L₂) → α) : Fin L₁ → α :=
  fun t ↦ w (Fin.castAdd L₂ t)

/-- Definitional unfolding of `prefixSeq`. -/
theorem prefixSeq_def {α : Type*} {L₁ L₂ : ℕ} (w : Fin (L₁ + L₂) → α) :
    prefixSeq w = fun t ↦ w (Fin.castAdd L₂ t) := rfl

/-- Suffix extraction of length $L_2$ from a trajectory of length $L_1 + L_2$. -/
def suffixSeq {α : Type*} {L₁ L₂ : ℕ} (w : Fin (L₁ + L₂) → α) : Fin L₂ → α :=
  fun t ↦ w (Fin.natAdd L₁ t)

/-- Definitional unfolding of `suffixSeq`. -/
theorem suffixSeq_def {α : Type*} {L₁ L₂ : ℕ} (w : Fin (L₁ + L₂) → α) :
    suffixSeq w = fun t ↦ w (Fin.natAdd L₁ t) := rfl

/-- Evaluating `concatSeq w₁ w₂` on the prefix `Fin.castAdd L₂ t`. -/
@[simp, grind =]
theorem concatSeq_castAdd {α : Type*} {L₁ L₂ : ℕ} (w₁ : Fin L₁ → α) (w₂ : Fin L₂ → α)
    (t : Fin L₁) :
    concatSeq w₁ w₂ (Fin.castAdd L₂ t) = w₁ t :=
  Fin.append_left w₁ w₂ t

/-- Evaluating `concatSeq w₁ w₂` on the suffix `Fin.natAdd L₁ t`. -/
@[simp, grind =]
theorem concatSeq_natAdd {α : Type*} {L₁ L₂ : ℕ} (w₁ : Fin L₁ → α) (w₂ : Fin L₂ → α)
    (t : Fin L₂) :
    concatSeq w₁ w₂ (Fin.natAdd L₁ t) = w₂ t :=
  Fin.append_right w₁ w₂ t

/-- Prefix roundtrip on `concatSeq`. -/
@[simp, grind =]
theorem prefixSeq_concatSeq {α : Type*} {L₁ L₂ : ℕ} (w₁ : Fin L₁ → α) (w₂ : Fin L₂ → α) :
    prefixSeq (concatSeq w₁ w₂) = w₁ := by
  ext t
  simp [prefixSeq]

/-- Suffix roundtrip on `concatSeq`. -/
@[simp, grind =]
theorem suffixSeq_concatSeq {α : Type*} {L₁ L₂ : ℕ} (w₁ : Fin L₁ → α) (w₂ : Fin L₂ → α) :
    suffixSeq (concatSeq w₁ w₂) = w₂ := by
  ext t
  simp [suffixSeq]

/-- Concatenating `prefixSeq w` and `suffixSeq w` recovers `w`. -/
@[simp, grind =]
theorem concatSeq_prefixSeq_suffixSeq {α : Type*} {L₁ L₂ : ℕ} (w : Fin (L₁ + L₂) → α) :
    concatSeq (prefixSeq w) (suffixSeq w) = w := by
  ext t
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t <;> simp [prefixSeq, suffixSeq]

/-- Prefix agreement of `extendFinSeq (concatSeq u₁ u₂)` with `extendFinSeq u₁` for $t < L_1$. -/
theorem extendFinSeq_concatSeq_of_lt {L₁ L₂ k : ℕ} (u₁ : Fin L₁ → Fin k → ℝ)
    (u₂ : Fin L₂ → Fin k → ℝ) {t : ℕ} (ht : t < L₁) :
    extendFinSeq (concatSeq u₁ u₂) t = extendFinSeq u₁ t := by
  have ht' : t < L₁ + L₂ := by omega
  have heq : (⟨t, ht'⟩ : Fin (L₁ + L₂)) = Fin.castAdd L₂ ⟨t, ht⟩ := rfl
  rw [extendFinSeq_of_lt _ ht', extendFinSeq_of_lt _ ht, heq, concatSeq_castAdd]

/-- Shifted agreement of `extendFinSeq (concatSeq u₁ u₂)` at $L_1 + j$ with `extendFinSeq u₂ j`. -/
@[simp, grind =]
theorem extendFinSeq_concatSeq_add {L₁ L₂ k : ℕ} (u₁ : Fin L₁ → Fin k → ℝ)
    (u₂ : Fin L₂ → Fin k → ℝ) (j : ℕ) :
    extendFinSeq (concatSeq u₁ u₂) (L₁ + j) = extendFinSeq u₂ j := by
  by_cases hj : j < L₂
  · have hj' : L₁ + j < L₁ + L₂ := by omega
    have heq : (⟨L₁ + j, hj'⟩ : Fin (L₁ + L₂)) = Fin.natAdd L₁ ⟨j, hj⟩ := rfl
    rw [extendFinSeq_of_lt _ hj', extendFinSeq_of_lt _ hj, heq, concatSeq_natAdd]
  · have hge : L₂ ≤ j := Nat.not_lt.mp hj
    rw [extendFinSeq_of_le _ (by omega), extendFinSeq_of_le _ hge]

/-- Prefix causality of `Matrix.controlTrajectory` under `concatSeq` on $t \le T_{\mathrm{ini}}$. -/
theorem controlTrajectory_extendFinSeq_concatSeq_of_le {n m Tini N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u₁ : Fin Tini → Fin m → ℝ) (u₂ : Fin N → Fin m → ℝ)
    {t : ℕ} (ht : t ≤ Tini) :
    Matrix.controlTrajectory A B x₀ (extendFinSeq (concatSeq u₁ u₂)) t =
      Matrix.controlTrajectory A B x₀ (extendFinSeq u₁) t :=
  Matrix.controlTrajectory_congr fun _ hs ↦
    extendFinSeq_concatSeq_of_lt u₁ u₂ (lt_of_lt_of_le hs ht)

/-- State-shift identity for concatenated finite-horizon inputs: evolving under $u_1 \wedge u_2$
for $T_{\mathrm{ini}} + k$ steps equals evolving under $u_2$ for $k$ steps from the state reached at
$T_{\mathrm{ini}}$ under $u_1$. -/
theorem controlTrajectory_extendFinSeq_concatSeq_add {n m Tini N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u₁ : Fin Tini → Fin m → ℝ) (u₂ : Fin N → Fin m → ℝ) (k : ℕ) :
    Matrix.controlTrajectory A B x₀ (extendFinSeq (concatSeq u₁ u₂)) (Tini + k) =
      Matrix.controlTrajectory A B
        (Matrix.controlTrajectory A B x₀ (extendFinSeq u₁) Tini) (extendFinSeq u₂) k := by
  rw [Matrix.controlTrajectory_add_time,
    controlTrajectory_extendFinSeq_concatSeq_of_le A B x₀ u₁ u₂ le_rfl]
  exact Matrix.controlTrajectory_congr fun j _ ↦ extendFinSeq_concatSeq_add u₁ u₂ j

/-- Output-shift identity for concatenated finite-horizon inputs on $t : \mathrm{Fin}\,N$. -/
theorem ltiOutput_extendFinSeq_concatSeq_natAdd {n m p Tini N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u₁ : Fin Tini → Fin m → ℝ) (u₂ : Fin N → Fin m → ℝ) (t : Fin N) :
    ltiOutput A B C D x₀ (extendFinSeq (concatSeq u₁ u₂)) (Fin.natAdd Tini t) =
      ltiOutput A B C D (Matrix.controlTrajectory A B x₀ (extendFinSeq u₁) Tini)
        (extendFinSeq u₂) t := by
  simp only [ltiOutput, Fin.val_natAdd, controlTrajectory_extendFinSeq_concatSeq_add,
    extendFinSeq_concatSeq_add]

/-! ### 2. Finite-Horizon Behavioral Subspace $\mathscr{B}|_L$ -/

/-- Predicate asserting that `(u, y)` is a valid $L$-step input-output trajectory of the LTI
realization $(A, B, C, D)$ from some initial state $x_0 \in \mathbb{R}^n$. -/
def IsLTITrajectory {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (L : ℕ) (u : Fin L → Fin m → ℝ) (y : Fin L → Fin p → ℝ) : Prop :=
  ∃ x₀ : Fin n → ℝ, ∀ k : Fin L, y k = ltiOutput A B C D x₀ (extendFinSeq u) k

/-- Definitional unfolding of `IsLTITrajectory`. -/
theorem isLTITrajectory_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (L : ℕ) (u : Fin L → Fin m → ℝ) (y : Fin L → Fin p → ℝ) :
    IsLTITrajectory A B C D L u y =
      ∃ x₀ : Fin n → ℝ, ∀ k : Fin L, y k = ltiOutput A B C D x₀ (extendFinSeq u) k := rfl

/-- Characterization of `IsLTITrajectory`. -/
@[simp, grind =]
theorem isLTITrajectory_iff {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {L : ℕ} {u : Fin L → Fin m → ℝ} {y : Fin L → Fin p → ℝ} :
    IsLTITrajectory A B C D L u y ↔
      ∃ x₀ : Fin n → ℝ, ∀ k : Fin L, y k = ltiOutput A B C D x₀ (extendFinSeq u) k := Iff.rfl

/-- Linear trajectory generator mapping an initial state $x_0 \in \mathbb{R}^n$ and stacked input
$u \in \mathbb{R}^{L \times m}$ to the stacked input-output trajectory $w \in
\mathbb{R}^{L \times (m + p)}$. -/
def ltiTrajMap {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (L : ℕ) :
    ((Fin n → ℝ) × (Fin L × Fin m → ℝ)) →ₗ[ℝ] (Fin L × (Fin m ⊕ Fin p) → ℝ) where
  toFun xu := stackIO (unstackSeq xu.2)
    (fun k ↦ ltiOutput A B C D xu.1 (extendFinSeq (unstackSeq xu.2)) k)
  map_add' xu₁ xu₂ := by
    have hun : unstackSeq (xu₁.2 + xu₂.2) = unstackSeq xu₁.2 + unstackSeq xu₂.2 := rfl
    ext ⟨t, s⟩
    cases s with
    | inl i => rfl
    | inr j =>
      simp only [stackIO_inr, Pi.add_apply, Prod.fst_add, Prod.snd_add, hun, extendFinSeq_add,
        ltiOutput_add]
  map_smul' c xu := by
    have hun : unstackSeq (c • xu.2) = c • unstackSeq xu.2 := rfl
    ext ⟨t, s⟩
    cases s with
    | inl i => rfl
    | inr j =>
      simp only [stackIO_inr, RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, hun,
        extendFinSeq_smul, ltiOutput_smul]

/-- Definitional unfolding of `ltiTrajMap`. -/
theorem ltiTrajMap_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (L : ℕ)
    (xu : (Fin n → ℝ) × (Fin L × Fin m → ℝ)) :
    ltiTrajMap A B C D L xu = stackIO (unstackSeq xu.2)
      (fun k ↦ ltiOutput A B C D xu.1 (extendFinSeq (unstackSeq xu.2)) k) := rfl

/-- Input-component evaluation of `ltiTrajMap`. -/
@[simp, grind =]
theorem unstackIOInput_ltiTrajMap {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (L : ℕ) (xu : (Fin n → ℝ) × (Fin L × Fin m → ℝ)) :
    unstackIOInput (ltiTrajMap A B C D L xu) = unstackSeq xu.2 := rfl

/-- Output-component evaluation of `ltiTrajMap`. -/
@[simp, grind =]
theorem unstackIOOutput_ltiTrajMap {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (L : ℕ) (xu : (Fin n → ℝ) × (Fin L × Fin m → ℝ)) (k : Fin L) :
    unstackIOOutput (ltiTrajMap A B C D L xu) k =
      ltiOutput A B C D xu.1 (extendFinSeq (unstackSeq xu.2)) k := rfl

/-- Finite-horizon behavior $\mathscr{B}|_L$ of the LTI system $(A, B, C, D)$, defined as the
linear subspace of stacked length-$L$ input-output trajectories generated by `ltiTrajMap`. -/
def ltiBehavior {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (L : ℕ) :
    Submodule ℝ (Fin L × (Fin m ⊕ Fin p) → ℝ) :=
  LinearMap.range (ltiTrajMap A B C D L)

/-- Definitional unfolding of `ltiBehavior`. -/
theorem ltiBehavior_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (L : ℕ) :
    ltiBehavior A B C D L = LinearMap.range (ltiTrajMap A B C D L) := rfl

/-- Membership in `ltiBehavior` is equivalent to `IsLTITrajectory` on the unstacked input and
output sequences. -/
@[simp, grind =]
theorem mem_ltiBehavior_iff {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {L : ℕ} {w : Fin L × (Fin m ⊕ Fin p) → ℝ} :
    w ∈ ltiBehavior A B C D L ↔
      IsLTITrajectory A B C D L (unstackIOInput w) (unstackIOOutput w) := by
  rw [ltiBehavior, LinearMap.mem_range, isLTITrajectory_iff]
  constructor
  · rintro ⟨⟨x₀, u⟩, rfl⟩
    exact ⟨x₀, fun k ↦ rfl⟩
  · rintro ⟨x₀, hy⟩
    refine ⟨(x₀, stackSeq (unstackIOInput w)), ?_⟩
    ext ⟨k, s⟩
    cases s with
    | inl i => rfl
    | inr j =>
      change ltiOutput A B C D x₀ (extendFinSeq (unstackIOInput w)) k j = unstackIOOutput w k j
      rw [hy k]

/-- Membership of `stackIO u y` in `ltiBehavior` matches `IsLTITrajectory A B C D L u y`. -/
@[grind =]
theorem stackIO_mem_ltiBehavior_iff {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {L : ℕ} {u : Fin L → Fin m → ℝ} {y : Fin L → Fin p → ℝ} :
    stackIO u y ∈ ltiBehavior A B C D L ↔ IsLTITrajectory A B C D L u y := by
  rw [mem_ltiBehavior_iff, unstackIOInput_stackIO, unstackIOOutput_stackIO]

/-! ### 3. Observability Horizon Matrix, System Lag $l$, and Behavioral Dimension -/

/-- Extended observability matrix $\mathcal{O}_l = \mathrm{col}(C, C A, \dots, C A^{l-1})$ over an
arbitrary horizon $l \in \mathbb{N}$. -/
def observabilityHorizonMatrix {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (l : ℕ) : Matrix (Fin l × Fin p) (Fin n) ℝ :=
  Matrix.of fun q j ↦ (C * A ^ (q.1 : ℕ)) q.2 j

/-- Definitional unfolding of `observabilityHorizonMatrix`. -/
theorem observabilityHorizonMatrix_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (l : ℕ) :
    observabilityHorizonMatrix A C l = Matrix.of fun q j ↦ (C * A ^ (q.1 : ℕ)) q.2 j := rfl

/-- Entrywise evaluation of `observabilityHorizonMatrix`. -/
@[simp, grind =]
theorem observabilityHorizonMatrix_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (l : ℕ) (q : Fin l × Fin p) (j : Fin n) :
    observabilityHorizonMatrix A C l q j = (C * A ^ (q.1 : ℕ)) q.2 j := rfl

/-- Action of `observabilityHorizonMatrix` on a state vector $x \in \mathbb{R}^n$. -/
theorem observabilityHorizonMatrix_mulVec_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (l : ℕ) (x : Fin n → ℝ) (q : Fin l × Fin p) :
    (observabilityHorizonMatrix A C l *ᵥ x) q = ((C * A ^ (q.1 : ℕ)) *ᵥ x) q.2 := by
  simp [Matrix.mulVec, dotProduct]

/-- The kernel of `observabilityHorizonMatrix A C l` coincides with the $l$-step Kalman unobservable
submodule `Matrix.unobservableSubmoduleUpTo A C l`. -/
theorem ker_observabilityHorizonMatrix_eq_unobservableSubmoduleUpTo {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (l : ℕ) :
    LinearMap.ker (observabilityHorizonMatrix A C l).mulVecLin =
      Matrix.unobservableSubmoduleUpTo A C l := by
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mem_unobservableSubmoduleUpTo_iff]
  constructor
  · intro hx k hk
    ext j
    have hq := congrFun hx (⟨k, hk⟩, j)
    rwa [observabilityHorizonMatrix_mulVec_apply] at hq
  · intro hx
    ext ⟨k, j⟩
    rw [observabilityHorizonMatrix_mulVec_apply, hx k k.isLt]
    rfl

/-- Rank-nullity identity for `observabilityHorizonMatrix`. -/
theorem finrank_unobservableSubmoduleUpTo_add_rank_observabilityHorizonMatrix {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (l : ℕ) :
    Module.finrank ℝ (Matrix.unobservableSubmoduleUpTo A C l) +
      (observabilityHorizonMatrix A C l).rank = n := by
  rw [← ker_observabilityHorizonMatrix_eq_unobservableSubmoduleUpTo, Matrix.rank, add_comm]
  simpa [Module.finrank_fintype_fun_eq_card] using
    (observabilityHorizonMatrix A C l).mulVecLin.finrank_range_add_finrank_ker

/-- Upper bound `(observabilityHorizonMatrix A C l).rank ≤ n`. -/
theorem rank_observabilityHorizonMatrix_le {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (l : ℕ) :
    (observabilityHorizonMatrix A C l).rank ≤ n := by
  have h := finrank_unobservableSubmoduleUpTo_add_rank_observabilityHorizonMatrix A C l
  omega

/-- Monotonicity of `(observabilityHorizonMatrix A C l).rank` with respect to the horizon $l$. -/
theorem rank_observabilityHorizonMatrix_mono {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    (observabilityHorizonMatrix A C l₁).rank ≤ (observabilityHorizonMatrix A C l₂).rank := by
  have h1 := finrank_unobservableSubmoduleUpTo_add_rank_observabilityHorizonMatrix A C l₁
  have h2 := finrank_unobservableSubmoduleUpTo_add_rank_observabilityHorizonMatrix A C l₂
  have hle := Submodule.finrank_mono (Matrix.unobservableSubmoduleUpTo_anti A C hl)
  omega

/-- Full column rank $n$ of `observabilityHorizonMatrix A C l` is equivalent to injectivity of
multiplication by $\mathcal{O}_l$. -/
theorem rank_observabilityHorizonMatrix_eq_iff_mulVec_injective {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (l : ℕ) :
    (observabilityHorizonMatrix A C l).rank = n ↔
      Function.Injective (observabilityHorizonMatrix A C l).mulVec := by
  simpa using Matrix.rank_eq_card_iff_mulVec_injective (observabilityHorizonMatrix A C l)

/-- At any horizon $l \ge n$ under observability `Matrix.IsObservable A C`, the observability
horizon matrix has full rank $n$. -/
theorem rank_observabilityHorizonMatrix_eq_of_isObservable {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    (hObs : Matrix.IsObservable A C) {l : ℕ} (hl : n ≤ l) :
    (observabilityHorizonMatrix A C l).rank = n := by
  have h := finrank_unobservableSubmoduleUpTo_add_rank_observabilityHorizonMatrix A C l
  have hcard : Fintype.card (Fin n) ≤ l := by simpa using hl
  rw [Matrix.unobservableSubmoduleUpTo_eq_of_card_le hcard, hObs, finrank_bot, zero_add] at h
  exact h

/-- System lag $l$ of $(A, C)$, defined as the smallest positive integer $l > 0$ for which
$\mathrm{rank}(\mathcal{O}_l) = n$. -/
noncomputable def systemLag {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : ℕ :=
  sInf {l : ℕ | 0 < l ∧ (observabilityHorizonMatrix A C l).rank = n}

/-- Definitional unfolding of `systemLag`. -/
theorem systemLag_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    systemLag A C = sInf {l : ℕ | 0 < l ∧ (observabilityHorizonMatrix A C l).rank = n} := rfl

private theorem nonempty_systemLag_set {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} (hObs : Matrix.IsObservable A C) :
    {l : ℕ | 0 < l ∧ (observabilityHorizonMatrix A C l).rank = n}.Nonempty :=
  ⟨n + 1, Nat.succ_pos n, rank_observabilityHorizonMatrix_eq_of_isObservable hObs (by omega)⟩

/-- Under observability, the system lag satisfies $1 \le l$ (`0 < systemLag A C`). -/
theorem one_le_systemLag {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    (hObs : Matrix.IsObservable A C) :
    1 ≤ systemLag A C :=
  (Nat.sInf_mem (nonempty_systemLag_set hObs)).1

/-- Under observability, the observability matrix at horizon `systemLag A C` achieves rank $n$. -/
theorem rank_observabilityHorizonMatrix_systemLag {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} (hObs : Matrix.IsObservable A C) :
    (observabilityHorizonMatrix A C (systemLag A C)).rank = n :=
  (Nat.sInf_mem (nonempty_systemLag_set hObs)).2

/-- Minimality of `systemLag A C` among all positive horizons achieving rank $n$. -/
theorem systemLag_le_of_rank_eq {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {l : ℕ} (hl : 0 < l)
    (hrank : (observabilityHorizonMatrix A C l).rank = n) :
    systemLag A C ≤ l :=
  Nat.sInf_le ⟨hl, hrank⟩

/-- Cayley-Hamilton upper bound on the system lag: for $0 < n$ and observable $(A, C)$,
`systemLag A C ≤ n`. -/
theorem systemLag_le_dim {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    (hObs : Matrix.IsObservable A C) (hn : 0 < n) :
    systemLag A C ≤ n :=
  systemLag_le_of_rank_eq hn (rank_observabilityHorizonMatrix_eq_of_isObservable hObs le_rfl)

/-- For every horizon $L \ge l$ under observability, $\mathcal{O}_L$ has full rank $n$. -/
theorem rank_observabilityHorizonMatrix_eq_of_systemLag_le {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    (hObs : Matrix.IsObservable A C) {L : ℕ} (hL : systemLag A C ≤ L) :
    (observabilityHorizonMatrix A C L).rank = n := by
  have hle := rank_observabilityHorizonMatrix_le A C L
  have hge := rank_observabilityHorizonMatrix_mono A C hL
  have heq := rank_observabilityHorizonMatrix_systemLag hObs
  omega

/-- For every horizon $L \ge l$ under observability, multiplication by $\mathcal{O}_L$ is
injective. -/
theorem mulVec_observabilityHorizonMatrix_injective_of_systemLag_le {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    (hObs : Matrix.IsObservable A C) {L : ℕ} (hL : systemLag A C ≤ L) :
    Function.Injective (observabilityHorizonMatrix A C L).mulVec :=
  (rank_observabilityHorizonMatrix_eq_iff_mulVec_injective A C L).mp
    (rank_observabilityHorizonMatrix_eq_of_systemLag_le hObs hL)

/-- Unforced output identity linking `ltiOutput` at `0` input to `observabilityHorizonMatrix`. -/
theorem stackSeq_ltiOutput_zero_eq_observabilityHorizonMatrix_mulVec {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (L : ℕ) (x₀ : Fin n → ℝ) :
    stackSeq (fun k : Fin L ↦ ltiOutput A B C D x₀ 0 k) =
      observabilityHorizonMatrix A C L *ᵥ x₀ := by
  ext ⟨k, j⟩
  rw [stackSeq_apply, observabilityHorizonMatrix_mulVec_apply, ltiOutput,
    Matrix.mulVec_controlTrajectory_zero_control]
  simp

/-- Injectivity of `ltiTrajMap A B C D L` whenever $(A, C)$ is observable and $L \ge l$. -/
theorem injective_ltiTrajMap_of_systemLag_le {n m p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    (hObs : Matrix.IsObservable A C) {L : ℕ} (hL : systemLag A C ≤ L) :
    Function.Injective (ltiTrajMap A B C D L) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨x₀, u⟩ hxu
  rw [LinearMap.mem_ker] at hxu
  have hu_un : unstackSeq u = 0 := by
    ext t i
    exact congrFun hxu (t, Sum.inl i)
  have hu : u = 0 := by
    rw [← stackSeq_unstackSeq u, hu_un]
    rfl
  have hy0 : stackSeq (fun k : Fin L ↦ ltiOutput A B C D x₀ 0 k) = 0 := by
    ext ⟨k, j⟩
    have h2j := congrFun hxu (k, Sum.inr j)
    change ltiOutput A B C D x₀ (extendFinSeq (unstackSeq u)) k j = 0 at h2j
    rwa [hu_un, extendFinSeq_zero] at h2j
  rw [stackSeq_ltiOutput_zero_eq_observabilityHorizonMatrix_mulVec A B C D L x₀] at hy0
  have hx₀ : x₀ = 0 :=
    mulVec_observabilityHorizonMatrix_injective_of_systemLag_le hObs hL
      (hy0.trans (Matrix.mulVec_zero _).symm)
  exact Prod.ext hx₀ hu

/-- Dimension formula $\dim(\mathscr{B}|_L) = m L + n$ for an observable realization at horizon
$L \ge l$. -/
theorem finrank_ltiBehavior {n m p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    (hObs : Matrix.IsObservable A C) {L : ℕ} (hL : systemLag A C ≤ L) :
    Module.finrank ℝ (ltiBehavior A B C D L) = m * L + n := by
  rw [ltiBehavior, LinearMap.finrank_range_of_inj (injective_ltiTrajMap_of_systemLag_le hObs hL),
    Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Upper bound $\dim(\mathscr{B}|_L) \le m L + n$ without observability hypotheses. -/
theorem finrank_ltiBehavior_le {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (L : ℕ) :
    Module.finrank ℝ (ltiBehavior A B C D L) ≤ m * L + n := by
  have h := (ltiTrajMap A B C D L).finrank_range_le
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin] at h
  rw [← ltiBehavior_def, Nat.mul_comm L m, Nat.add_comm n (m * L)] at h
  exact h

/-! ### 4. Hankel Matrices, Persistency of Excitation, and Fundamental Lemmas -/

/-- Block Hankel matrix $\mathcal{H}_L(u^d) \in \mathbb{R}^{(L m) \times (T - L + 1)}$ of an input
signal $u^d$ of length $T \ge L$. -/
def inputHankel {m : ℕ} (L T : ℕ) (hLT : L ≤ T) (u_d : Fin T → Fin m → ℝ) :
    Matrix (Fin L × Fin m) (Fin (T - L + 1)) ℝ :=
  Matrix.of fun q j ↦ u_d ⟨q.1.1 + j.1, by omega⟩ q.2

/-- Definitional unfolding of `inputHankel`. -/
theorem inputHankel_def {m : ℕ} (L T : ℕ) (hLT : L ≤ T) (u_d : Fin T → Fin m → ℝ) :
    inputHankel L T hLT u_d = Matrix.of fun q j ↦ u_d ⟨q.1.1 + j.1, by omega⟩ q.2 := rfl

/-- Entrywise evaluation of `inputHankel`. -/
@[simp, grind =]
theorem inputHankel_apply {m : ℕ} (L T : ℕ) (hLT : L ≤ T) (u_d : Fin T → Fin m → ℝ)
    (q : Fin L × Fin m) (j : Fin (T - L + 1)) :
    inputHankel L T hLT u_d q j = u_d ⟨q.1.1 + j.1, by omega⟩ q.2 := rfl

/-- Block Hankel matrix $\mathcal{H}_L(y^d) \in \mathbb{R}^{(L p) \times (T - L + 1)}$ of an output
signal $y^d$ of length $T \ge L$. -/
def outputHankel {p : ℕ} (L T : ℕ) (hLT : L ≤ T) (y_d : Fin T → Fin p → ℝ) :
    Matrix (Fin L × Fin p) (Fin (T - L + 1)) ℝ :=
  Matrix.of fun q j ↦ y_d ⟨q.1.1 + j.1, by omega⟩ q.2

/-- Definitional unfolding of `outputHankel`. -/
theorem outputHankel_def {p : ℕ} (L T : ℕ) (hLT : L ≤ T) (y_d : Fin T → Fin p → ℝ) :
    outputHankel L T hLT y_d = Matrix.of fun q j ↦ y_d ⟨q.1.1 + j.1, by omega⟩ q.2 := rfl

/-- Entrywise evaluation of `outputHankel`. -/
@[simp, grind =]
theorem outputHankel_apply {p : ℕ} (L T : ℕ) (hLT : L ≤ T) (y_d : Fin T → Fin p → ℝ)
    (q : Fin L × Fin p) (j : Fin (T - L + 1)) :
    outputHankel L T hLT y_d q j = y_d ⟨q.1.1 + j.1, by omega⟩ q.2 := rfl

/-- Interleaved input-output block Hankel matrix $\mathcal{H}_L(w^d)$ with rows indexed by
`Fin L × (Fin m ⊕ Fin p)` and columns indexed by `Fin (T - L + 1)`. -/
def ioHankel {m p : ℕ} (L T : ℕ) (hLT : L ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) :
    Matrix (Fin L × (Fin m ⊕ Fin p)) (Fin (T - L + 1)) ℝ :=
  Matrix.of fun q j ↦
    Sum.elim (u_d ⟨q.1.1 + j.1, by omega⟩) (y_d ⟨q.1.1 + j.1, by omega⟩) q.2

/-- Definitional unfolding of `ioHankel`. -/
theorem ioHankel_def {m p : ℕ} (L T : ℕ) (hLT : L ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) :
    ioHankel L T hLT u_d y_d = Matrix.of fun q j ↦
      Sum.elim (u_d ⟨q.1.1 + j.1, by omega⟩) (y_d ⟨q.1.1 + j.1, by omega⟩) q.2 := rfl

/-- Input-row evaluation of `ioHankel`. -/
@[simp, grind =]
theorem ioHankel_inl {m p : ℕ} (L T : ℕ) (hLT : L ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) (t : Fin L) (i : Fin m) (j : Fin (T - L + 1)) :
    ioHankel L T hLT u_d y_d (t, Sum.inl i) j = u_d ⟨t.1 + j.1, by omega⟩ i := rfl

/-- Output-row evaluation of `ioHankel`. -/
@[simp, grind =]
theorem ioHankel_inr {m p : ℕ} (L T : ℕ) (hLT : L ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) (t : Fin L) (i : Fin p) (j : Fin (T - L + 1)) :
    ioHankel L T hLT u_d y_d (t, Sum.inr i) j = y_d ⟨t.1 + j.1, by omega⟩ i := rfl

/-- Persistency of excitation of order $L \ge 1$: the input Hankel matrix $\mathcal{H}_L(u^d)$ has
full row rank $m L$. -/
def IsPersistentlyExciting {m : ℕ} (L T : ℕ) (_hL : 1 ≤ L) (hLT : L ≤ T)
    (u_d : Fin T → Fin m → ℝ) : Prop :=
  (inputHankel L T hLT u_d).rank = m * L

/-- Definitional unfolding of `IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def {m : ℕ} (L T : ℕ) (hL : 1 ≤ L) (hLT : L ≤ T)
    (u_d : Fin T → Fin m → ℝ) :
    IsPersistentlyExciting L T hL hLT u_d = ((inputHankel L T hLT u_d).rank = m * L) := rfl

/-- Characterization of `IsPersistentlyExciting` by rank equality. -/
@[simp, grind =]
theorem isPersistentlyExciting_iff {m : ℕ} {L T : ℕ} {hL : 1 ≤ L} {hLT : L ≤ T}
    {u_d : Fin T → Fin m → ℝ} :
    IsPersistentlyExciting L T hL hLT u_d ↔ (inputHankel L T hLT u_d).rank = m * L := Iff.rfl

/-- `IsPersistentlyExciting` is equivalent to injectivity of `vecMul` on `inputHankel` (trivial
left kernel). -/
theorem isPersistentlyExciting_iff_vecMul_injective {m : ℕ} {L T : ℕ} {hL : 1 ≤ L}
    {hLT : L ≤ T} {u_d : Fin T → Fin m → ℝ} :
    IsPersistentlyExciting L T hL hLT u_d ↔
      Function.Injective (inputHankel L T hLT u_d).vecMul := by
  rw [isPersistentlyExciting_iff, show m * L = Fintype.card (Fin L × Fin m) by simp [mul_comm],
    Matrix.rank_eq_card_iff_vecMul_injective]

/-- `IsPersistentlyExciting` is equivalent to surjectivity of `mulVec` on `inputHankel`. -/
theorem isPersistentlyExciting_iff_surjective {m : ℕ} {L T : ℕ} {hL : 1 ≤ L}
    {hLT : L ≤ T} {u_d : Fin T → Fin m → ℝ} :
    IsPersistentlyExciting L T hL hLT u_d ↔
      Function.Surjective (inputHankel L T hLT u_d).mulVec := by
  have hsurj : Function.Surjective (inputHankel L T hLT u_d).mulVec ↔
      LinearMap.range (inputHankel L T hLT u_d).mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin]
  rw [isPersistentlyExciting_iff, Matrix.rank, hsurj]
  have hcard : Module.finrank ℝ (Fin L × Fin m → ℝ) = m * L := by
    simp [Module.finrank_fintype_fun_eq_card, mul_comm]
  constructor
  · intro hrank
    exact Submodule.eq_top_of_finrank_eq (hrank.trans hcard.symm)
  · intro htop
    rw [htop, finrank_top, hcard]

/-- Windowed state matrix $X_d = [x^d_0, \dots, x^d_{T - L}]$ associated with an initial state
$x_0$ and input signal $u^d$. -/
private def stateWindowMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (L T : ℕ) (_hLT : L ≤ T)
    (x₀ : Fin n → ℝ) (u_d : Fin T → Fin m → ℝ) :
    Matrix (Fin n) (Fin (T - L + 1)) ℝ :=
  Matrix.of fun i j ↦ Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) j.1 i

/-- Each column $j$ of `ioHankel L T hLT u_d y_d` along a valid length-$T$ trajectory is generated
by `ltiTrajMap` applied to the shifted state $x^d_j$ and column $j$ of `inputHankel`. -/
private theorem ioHankel_col_eq_ltiTrajMap {n m p L T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    (hLT : L ≤ T) {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    {x₀ : Fin n → ℝ} (hy : ∀ k : Fin T, y_d k = ltiOutput A B C D x₀ (extendFinSeq u_d) k)
    (j : Fin (T - L + 1)) :
    (fun q ↦ ioHankel L T hLT u_d y_d q j) =
      ltiTrajMap A B C D L
        (Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) j.1,
          fun r ↦ inputHankel L T hLT u_d r j) := by
  ext ⟨t, s⟩
  cases s with
  | inl i => rfl
  | inr i =>
    simp only [ioHankel_inr, ltiTrajMap_def, stackIO_inr]
    have htT : t.1 + j.1 < T := by omega
    rw [hy ⟨t.1 + j.1, htT⟩]
    change (ltiOutput A B C D x₀ (extendFinSeq u_d) (t.1 + j.1)) i = _
    rw [Nat.add_comm t.1 j.1, ltiOutput_add_time]
    have hcongr : ltiOutput A B C D (Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) j.1)
        (fun r ↦ extendFinSeq u_d (j.1 + r)) t =
      ltiOutput A B C D (Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) j.1)
        (extendFinSeq (unstackSeq fun r ↦ inputHankel L T hLT u_d r j)) t := by
      refine ltiOutput_congr fun r hr ↦ ?_
      have hrL : r < L := lt_of_le_of_lt hr t.isLt
      have hrT : j.1 + r < T := by omega
      rw [extendFinSeq_of_lt _ hrT, extendFinSeq_of_lt _ hrL]
      ext a
      simp [unstackSeq_apply, inputHankel_apply, Nat.add_comm j.1 r]
    rw [hcongr]

/-- Action of `ioHankel` on any weight vector $g$ equals `ltiTrajMap` applied to
$(X_d g, \mathcal{H}_L(u^d) g)$. -/
private theorem ioHankel_mulVec_eq_ltiTrajMap {n m p L T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    (hLT : L ≤ T) {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    {x₀ : Fin n → ℝ} (hy : ∀ k : Fin T, y_d k = ltiOutput A B C D x₀ (extendFinSeq u_d) k)
    (g : Fin (T - L + 1) → ℝ) :
    ioHankel L T hLT u_d y_d *ᵥ g =
      ltiTrajMap A B C D L
        (stateWindowMatrix A B L T hLT x₀ u_d *ᵥ g, inputHankel L T hLT u_d *ᵥ g) := by
  have hcol : ioHankel L T hLT u_d y_d *ᵥ g =
      ∑ j : Fin (T - L + 1), g j • (fun q ↦ ioHankel L T hLT u_d y_d q j) := by
    ext q
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hxcol : (stateWindowMatrix A B L T hLT x₀ u_d *ᵥ g, inputHankel L T hLT u_d *ᵥ g) =
      ∑ j : Fin (T - L + 1), g j •
        (Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) j.1,
          fun r ↦ inputHankel L T hLT u_d r j) := by
    ext i
    · simp [stateWindowMatrix, Matrix.mulVec, dotProduct, Prod.fst_sum, Finset.sum_apply, mul_comm]
    · simp [Matrix.mulVec, dotProduct, Prod.snd_sum, Finset.sum_apply, mul_comm]
  rw [hcol, hxcol, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ioHankel_col_eq_ltiTrajMap hLT hy j]

/-- For any length-$T$ trajectory $(u^d, y^d)$ of the LTI system and $L \le T$, every column
combination of $\mathcal{H}_L(w^d)$ belongs to $\mathscr{B}|_L$. -/
theorem range_ioHankel_le_ltiBehavior {n m p L T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hTraj : IsLTITrajectory A B C D T u_d y_d) (hLT : L ≤ T) :
    LinearMap.range (ioHankel L T hLT u_d y_d).mulVecLin ≤ ltiBehavior A B C D L := by
  obtain ⟨x₀, hy⟩ := hTraj
  rintro w ⟨g, rfl⟩
  rw [Matrix.mulVecLin_apply, ioHankel_mulVec_eq_ltiTrajMap hLT hy g]
  exact LinearMap.mem_range_self _ _

/-- Key rank lemma for Willems's Fundamental Lemma: under controllability of $(A, B)$ and
persistency of excitation of $u^d$ of order $L + n$, the stacked state-and-input matrix
$\mathrm{fromRows}(X_d, \mathcal{H}_L(u^d))$ has surjective `mulVec`. -/
private theorem surjective_fromRows_stateWindow_inputHankel {n m L T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hCtrl : Matrix.IsControllable A B) {L_pos : 1 ≤ L} (hLTn : L + n ≤ T)
    {u_d : Fin T → Fin m → ℝ} (x₀ : Fin n → ℝ)
    (hPE : IsPersistentlyExciting (L + n) T (by omega) hLTn u_d) :
    Function.Surjective
      (Matrix.fromRows (stateWindowMatrix A B L T (by omega) x₀ u_d)
        (inputHankel L T (by omega) u_d)).mulVec := by
  have hLT : L ≤ T := by omega
  let W := Matrix.fromRows (stateWindowMatrix A B L T hLT x₀ u_d) (inputHankel L T hLT u_d)
  suffices hinj : Function.Injective W.vecMul by
    have hrank : W.rank = Fintype.card (Fin n ⊕ Fin L × Fin m) :=
      (Matrix.rank_eq_card_iff_vecMul_injective W).mpr hinj
    rw [Matrix.rank] at hrank
    have htop : LinearMap.range W.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (hrank.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)
    rw [← Matrix.coe_mulVecLin]
    exact LinearMap.range_eq_top.mp htop
  have hker : ∀ v : Fin n ⊕ Fin L × Fin m → ℝ, W.vecMul v = 0 → v = 0 := by
    intro v hv
    let ξ : Fin n → ℝ := v ∘ Sum.inl
    let η : Fin L × Fin m → ℝ := v ∘ Sum.inr
    have hv_col : ∀ col : Fin (T - L + 1),
        dotProduct ξ (Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) col.1) +
          ∑ t : Fin L, dotProduct (fun a ↦ η (t, a))
            (u_d ⟨t.1 + col.1, by omega⟩) = 0 := by
      intro col
      have hc := congrFun hv col
      simp only [W, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, stateWindowMatrix, Matrix.of_apply,
        inputHankel_apply, Pi.zero_apply] at hc
      exact hc
    let c : ℕ → ℝ := fun k ↦ A.charpoly.coeff k
    have hc_lead : c n = 1 := by
      dsimp [c]
      have hd : A.charpoly.natDegree = n := by simp
      have hm := A.charpoly_monic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd] at hm
    have hCH : ∑ k ∈ Finset.range (n + 1), c k • A ^ k = 0 := by
      have heval := Matrix.aeval_self_charpoly A
      rw [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at heval
      exact heval
    let μ : Fin (L + n) × Fin m → ℝ := fun q ↦
      (∑ k ∈ Finset.range (n + 1),
        if q.1.1 + 1 ≤ k then c k * ((Bᵀ * (A ^ (k - 1 - q.1.1))ᵀ) *ᵥ ξ) q.2 else 0) +
      (∑ k ∈ Finset.range (n + 1),
        if hk : k ≤ q.1.1 ∧ q.1.1 - k < L then c k * η (⟨q.1.1 - k, hk.2⟩, q.2) else 0)
    have hμ_vecMul : (inputHankel (L + n) T hLTn u_d).vecMul μ = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, inputHankel_apply,
        Pi.zero_apply, μ, add_mul, Finset.sum_add_distrib]
      have hsum0 : ∑ k : Fin (n + 1), c k.1 *
          (dotProduct ξ (Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) (j.1 + k.1)) +
            ∑ t : Fin L, dotProduct (fun a ↦ η (t, a))
              (u_d ⟨t.1 + (j.1 + k.1), by omega⟩)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hcolk := hv_col ⟨j.1 + k.1, by omega⟩
        rw [hcolk, mul_zero]
      have hstate_cancel : ∑ k : Fin (n + 1),
          c k.1 * dotProduct ξ ((A ^ k.1) *ᵥ
            Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) j.1) = 0 := by
        have h1 : ∑ k : Fin (n + 1),
            c k.1 * dotProduct ξ
              ((A ^ k.1) *ᵥ Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) j.1) =
            dotProduct ξ (((∑ k ∈ Finset.range (n + 1), c k • A ^ k) *ᵥ
              Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) j.1)) := by
          rw [← Fin.sum_univ_eq_sum_range (fun k ↦ c k • A ^ k) (n + 1)]
          simp [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul]
        rw [h1, hCH, Matrix.zero_mulVec, dotProduct_zero]
      have hpart1 : (∑ s : Fin (L + n), ∑ a : Fin m,
          (∑ k ∈ Finset.range (n + 1),
            if s.1 + 1 ≤ k then c k * ((Bᵀ * (A ^ (k - 1 - s.1))ᵀ) *ᵥ ξ) a else 0) *
            u_d ⟨s.1 + j.1, by omega⟩ a) =
          ∑ k : Fin (n + 1), c k.1 *
            dotProduct ξ (Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) (j.1 + k.1)) := by
        have hswap1' : (∑ s : Fin (L + n), ∑ a : Fin m,
            (∑ k ∈ Finset.range (n + 1),
              if s.1 + 1 ≤ k then c k * ((Bᵀ * (A ^ (k - 1 - s.1))ᵀ) *ᵥ ξ) a else 0) *
              u_d ⟨s.1 + j.1, by omega⟩ a) =
            ∑ k : Fin (n + 1), ∑ s : Fin (L + n), ∑ a : Fin m,
              (if s.1 + 1 ≤ k.1 then c k.1 * ((Bᵀ * (A ^ (k.1 - 1 - s.1))ᵀ) *ᵥ ξ) a else 0) *
                u_d ⟨s.1 + j.1, by omega⟩ a := by
          trans ∑ s : Fin (L + n), ∑ k : Fin (n + 1), ∑ a : Fin m,
              (if s.1 + 1 ≤ k.1 then c k.1 * ((Bᵀ * (A ^ (k.1 - 1 - s.1))ᵀ) *ᵥ ξ) a else 0) *
                u_d ⟨s.1 + j.1, by omega⟩ a
          · refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp_rw [← Fin.sum_univ_eq_sum_range _ (n + 1), Finset.sum_mul]
            exact Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap1']
        have hexpand : ∑ k : Fin (n + 1), c k.1 *
            dotProduct ξ (Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) (j.1 + k.1)) =
            (∑ k : Fin (n + 1), c k.1 * dotProduct ξ ((A ^ k.1) *ᵥ
              Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) j.1)) +
            ∑ k : Fin (n + 1),
              ∑ s : Fin (L + n), ∑ a : Fin m,
                (if s.1 + 1 ≤ k.1 then c k.1 * ((Bᵀ * (A ^ (k.1 - 1 - s.1))ᵀ) *ᵥ ξ) a else 0) *
                  u_d ⟨s.1 + j.1, by omega⟩ a := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.controlTrajectory_add_time, Matrix.controlTrajectory_eq_pow_add_sum,
            dotProduct_add, mul_add]
          congr 1
          rw [dotProduct_sum, Finset.mul_sum]
          have hinner : ∀ s : Fin (L + n),
              (∑ a : Fin m,
                (if s.1 + 1 ≤ k.1 then c k.1 * ((Bᵀ * (A ^ (k.1 - 1 - s.1))ᵀ) *ᵥ ξ) a else 0) *
                u_d ⟨s.1 + j.1, by omega⟩ a) =
              if s.1 < k.1 then
                c k.1 * dotProduct ξ ((A ^ (k.1 - 1 - s.1) * B) *ᵥ extendFinSeq u_d (j.1 + s.1))
              else 0 := by
            intro s
            by_cases hsk : s.1 < k.1
            · have hsk' : s.1 + 1 ≤ k.1 := hsk
              have hsT : j.1 + s.1 < T := by omega
              have hdot : dotProduct ξ ((A ^ (k.1 - 1 - s.1) * B) *ᵥ
                  extendFinSeq u_d (j.1 + s.1)) =
                  dotProduct ((Bᵀ * (A ^ (k.1 - 1 - s.1))ᵀ) *ᵥ ξ) (u_d ⟨j.1 + s.1, hsT⟩) := by
                rw [extendFinSeq_of_lt _ hsT, Matrix.dotProduct_mulVec,
                  ← Matrix.mulVec_transpose, Matrix.transpose_mul]
              rw [hdot, ite_eq_left_iff.mpr (fun h ↦ (h hsk).elim)]
              simp only [hsk', ite_true, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hidx : (⟨j.1 + s.1, hsT⟩ : Fin T) = ⟨s.1 + j.1, by omega⟩ := by
                ext; exact Nat.add_comm j.1 s.1
              rw [hidx]
              ring
            · have hsk' : ¬ (s.1 + 1 ≤ k.1) := by omega
              simp [hsk, hsk']
          simp_rw [hinner, ← Finset.sum_filter]
          refine Finset.sum_bij (fun r hr ↦ (⟨r, by
            have := Finset.mem_range.mp hr; omega⟩ : Fin (L + n))) ?_ ?_ ?_ ?_
          · intro r hr
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩
          · intro r₁ _ r₂ _ h
            exact congrArg Fin.val h
          · intro s hs
            exact ⟨s.1, Finset.mem_range.mpr (Finset.mem_filter.mp hs).2, Fin.ext rfl⟩
          · intro r _
            rfl
        rw [hexpand, hstate_cancel, zero_add]
      have hpart2 : (∑ s : Fin (L + n), ∑ a : Fin m,
          (∑ k ∈ Finset.range (n + 1),
            if hk : k ≤ s.1 ∧ s.1 - k < L then c k * η (⟨s.1 - k, hk.2⟩, a) else 0) *
            u_d ⟨s.1 + j.1, by omega⟩ a) =
          ∑ k : Fin (n + 1), c k.1 *
            ∑ t : Fin L, dotProduct (fun a ↦ η (t, a))
              (u_d ⟨t.1 + (j.1 + k.1), by omega⟩) := by
        have hswap2 : (∑ s : Fin (L + n), ∑ a : Fin m,
            (∑ k ∈ Finset.range (n + 1),
              if hk : k ≤ s.1 ∧ s.1 - k < L then c k * η (⟨s.1 - k, hk.2⟩, a) else 0) *
              u_d ⟨s.1 + j.1, by omega⟩ a) =
            ∑ k : Fin (n + 1), ∑ s : Fin (L + n), ∑ a : Fin m,
              (if hk : k.1 ≤ s.1 ∧ s.1 - k.1 < L then
                c k.1 * η (⟨s.1 - k.1, hk.2⟩, a) else 0) * u_d ⟨s.1 + j.1, by omega⟩ a := by
          trans ∑ s : Fin (L + n), ∑ k : Fin (n + 1), ∑ a : Fin m,
              (if hk : k.1 ≤ s.1 ∧ s.1 - k.1 < L then
                c k.1 * η (⟨s.1 - k.1, hk.2⟩, a) else 0) * u_d ⟨s.1 + j.1, by omega⟩ a
          · refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp_rw [← Fin.sum_univ_eq_sum_range _ (n + 1), Finset.sum_mul]
            exact Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        have hinner : ∀ s : Fin (L + n),
            (∑ a : Fin m,
              (if hk' : k.1 ≤ s.1 ∧ s.1 - k.1 < L then c k.1 * η (⟨s.1 - k.1, hk'.2⟩, a) else 0) *
              u_d ⟨s.1 + j.1, by omega⟩ a) =
            if hk' : k.1 ≤ s.1 ∧ s.1 - k.1 < L then
              c k.1 * dotProduct (fun a ↦ η (⟨s.1 - k.1, hk'.2⟩, a))
                (u_d ⟨s.1 + j.1, by omega⟩) else 0 := by
          intro s
          by_cases hc' : k.1 ≤ s.1 ∧ s.1 - k.1 < L
          · simp [hc', dotProduct, Finset.mul_sum, mul_assoc]
          · simp [hc']
        simp_rw [hinner]
        have hfilt : (∑ s : Fin (L + n),
            if hk' : k.1 ≤ s.1 ∧ s.1 - k.1 < L then
              c k.1 * dotProduct (fun a ↦ η (⟨s.1 - k.1, hk'.2⟩, a))
                (u_d ⟨s.1 + j.1, by omega⟩) else 0) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin (L + n) ↦ k.1 ≤ s.1 ∧ s.1 - k.1 < L),
              if hk' : k.1 ≤ s.1 ∧ s.1 - k.1 < L then
                c k.1 * dotProduct (fun a ↦ η (⟨s.1 - k.1, hk'.2⟩, a))
                  (u_d ⟨s.1 + j.1, by omega⟩) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs <;> simp
        rw [hfilt]
        symm
        refine Finset.sum_bij (fun (t : Fin L) _ ↦ (⟨t.1 + k.1, by omega⟩ : Fin (L + n)))
          ?_ ?_ ?_ ?_
        · intro t _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Nat.le_add_left _ _, by
            dsimp; omega⟩⟩
        · intro t₁ _ t₂ _ h
          have hv' := congrArg Fin.val h
          exact Fin.ext (by dsimp at hv'; omega)
        · intro s hs
          have hcond := (Finset.mem_filter.mp hs).2
          refine ⟨⟨s.1 - k.1, hcond.2⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp; omega
        · intro t _
          have hc' : k.1 ≤ (⟨t.1 + k.1, by omega⟩ : Fin (L + n)).1 ∧
              (⟨t.1 + k.1, by omega⟩ : Fin (L + n)).1 - k.1 < L :=
            ⟨Nat.le_add_left _ _, by dsimp; omega⟩
          simp only [hc']
          congr 2
          · ext a
            have hfst : t = ⟨(⟨t.1 + k.1, by omega⟩ : Fin (L + n)).1 - k.1, hc'.2⟩ := by
              ext; dsimp; omega
            rw [← hfst]
          · ext a
            congr 1
            ext; dsimp; omega
      rw [hpart1, hpart2, ← Finset.sum_add_distrib]
      have hcomb : (∑ k : Fin (n + 1),
          (c k.1 * dotProduct ξ (Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) (j.1 + k.1)) +
            c k.1 * ∑ t : Fin L, dotProduct (fun a ↦ η (t, a))
              (u_d ⟨t.1 + (j.1 + k.1), by omega⟩))) =
          ∑ k : Fin (n + 1), c k.1 *
            (dotProduct ξ (Matrix.controlTrajectory A B x₀ (extendFinSeq u_d) (j.1 + k.1)) +
              ∑ t : Fin L, dotProduct (fun a ↦ η (t, a))
                (u_d ⟨t.1 + (j.1 + k.1), by omega⟩)) := by
        refine Finset.sum_congr rfl fun k _ ↦ (mul_add _ _ _).symm
      rw [hcomb, hsum0]
    have hμ0 : μ = 0 :=
      (isPersistentlyExciting_iff_vecMul_injective.mp hPE)
        (hμ_vecMul.trans (Matrix.zero_vecMul _).symm)
    have hη_zero : ∀ r : ℕ, ∀ (t : Fin L), L - 1 - t.1 = r → ∀ a : Fin m, η (t, a) = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro t ht a
        have hs_lt : t.1 + n < L + n := by omega
        have hμs : μ (⟨t.1 + n, hs_lt⟩, a) = 0 := congrFun hμ0 (⟨t.1 + n, hs_lt⟩, a)
        simp only [μ] at hμs
        have hp1 : (∑ k ∈ Finset.range (n + 1),
            if t.1 + n + 1 ≤ k then
              c k * ((Bᵀ * (A ^ (k - 1 - (t.1 + n)))ᵀ) *ᵥ ξ) a else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hnot : ¬ (t.1 + n + 1 ≤ k) := by omega
          simp [hnot]
        rw [hp1, zero_add, Finset.sum_range_succ] at hμs
        have hrest : (∑ k ∈ Finset.range n,
            if hk : k ≤ t.1 + n ∧ t.1 + n - k < L then
              c k * η (⟨t.1 + n - k, hk.2⟩, a) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkn : k < n := Finset.mem_range.mp hk
          split_ifs with hcond
          · have hprev := ih (L - 1 - (t.1 + n - k)) (by omega) ⟨t.1 + n - k, hcond.2⟩ rfl a
            rw [hprev, mul_zero]
          · rfl
        have htop_cond : n ≤ t.1 + n ∧ t.1 + n - n < L := ⟨by omega, by omega⟩
        rw [hrest, zero_add] at hμs
        simp only [htop_cond, and_self, dite_true, hc_lead, one_mul] at hμs
        have hidx : (⟨t.1 + n - n, htop_cond.2⟩ : Fin L) = t := by
          ext; dsimp; omega
        rwa [hidx] at hμs
    have hη : η = 0 := by
      ext ⟨t, a⟩
      exact hη_zero (L - 1 - t.1) t rfl a
    have hξ_ker : ∀ q : ℕ, q < n → (Bᵀ * (A ^ q)ᵀ) *ᵥ ξ = 0 := by
      intro q
      induction q using Nat.strong_induction_on with
      | ind q ih =>
        intro hqn
        ext a
        have hs_lt : n - 1 - q < L + n := by omega
        have hμs : μ (⟨n - 1 - q, hs_lt⟩, a) = 0 := congrFun hμ0 (⟨n - 1 - q, hs_lt⟩, a)
        simp only [μ, hη] at hμs
        have hp2 : (∑ k ∈ Finset.range (n + 1),
            if hk : k ≤ n - 1 - q ∧ n - 1 - q - k < L then
              c k * (0 : Fin L × Fin m → ℝ) (⟨n - 1 - q - k, hk.2⟩, a) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs <;> simp
        rw [hp2, add_zero, Finset.sum_range_succ] at hμs
        have hrest : (∑ k ∈ Finset.range n,
            if n - 1 - q + 1 ≤ k then
              c k * ((Bᵀ * (A ^ (k - 1 - (n - 1 - q)))ᵀ) *ᵥ ξ) a else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkn : k < n := Finset.mem_range.mp hk
          split_ifs with hcond
          · have hprev := congrFun (ih (k - 1 - (n - 1 - q)) (by omega) (by omega)) a
            rw [hprev, Pi.zero_apply, mul_zero]
          · rfl
        have htop_cond : n - 1 - q + 1 ≤ n := by omega
        have hexp : n - 1 - (n - 1 - q) = q := by omega
        rw [hrest, zero_add] at hμs
        simp only [htop_cond, ite_true, hc_lead, one_mul, hexp] at hμs
        exact hμs
    have hξ : ξ = 0 := by
      have htop : Matrix.reachableSubmoduleUpTo A B n = ⊤ := by
        simpa using Matrix.isControllable_iff_reachableSubmoduleUpTo_card.mp hCtrl
      have hξ_orth : ∀ y : Fin n → ℝ, dotProduct ξ y = 0 := by
        intro y
        have hy : y ∈ Matrix.reachableSubmoduleUpTo A B n := htop ▸ Submodule.mem_top
        rw [← Matrix.range_forcedResponseLinearMap] at hy
        obtain ⟨u, rfl⟩ := hy
        rw [Matrix.forcedResponseLinearMap_eq_sum, dotProduct_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
          hξ_ker (n - 1 - k) (by omega), zero_dotProduct]
      exact dotProduct_self_eq_zero.mp (hξ_orth ξ)
    ext x
    cases x with
    | inl i => exact congrFun hξ i
    | inr q => exact congrFun hη q
  intro v₁ v₂ hv12
  have hv12' : v₁ ᵥ* W = v₂ ᵥ* W := hv12
  have hsub : W.vecMul (v₁ - v₂) = 0 := by
    rw [Matrix.sub_vecMul, hv12', sub_self]
  exact sub_eq_zero.mp (hker (v₁ - v₂) hsub)

/-- **Willems's Fundamental Lemma** (noise-free behavioral input-output representation): if
$(A, B)$ is controllable, $(u^d, y^d)$ is a length-$T$ trajectory of $(A, B, C, D)$, $1 \le L$,
$L + n \le T$, and $u^d$ is persistently exciting of order $L + n$, then the column space of the
input-output Hankel matrix $\mathcal{H}_L(w^d)$ equals the finite-horizon behavior
$\mathscr{B}|_L$. -/
theorem willems_fundamental_lemma {n m p L T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hCtrl : Matrix.IsControllable A B)
    (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hL : 1 ≤ L) (hLTn : L + n ≤ T)
    (hPE : IsPersistentlyExciting (L + n) T (by omega) hLTn u_d) :
    LinearMap.range (ioHankel L T (by omega) u_d y_d).mulVecLin = ltiBehavior A B C D L := by
  have hLT : L ≤ T := by omega
  refine le_antisymm (range_ioHankel_le_ltiBehavior hTraj hLT) ?_
  obtain ⟨x₀, hy⟩ := hTraj
  rintro w ⟨⟨x_init, u_stack⟩, rfl⟩
  have hsurj := surjective_fromRows_stateWindow_inputHankel hCtrl (L_pos := hL) hLTn x₀ hPE
  obtain ⟨g, hg⟩ := hsurj (Sum.elim x_init u_stack)
  refine ⟨g, ?_⟩
  rw [Matrix.mulVecLin_apply, ioHankel_mulVec_eq_ltiTrajMap hLT hy g]
  congr 1
  ext x
  · have hi := congrFun hg (Sum.inl x)
    simpa [Matrix.fromRows_mulVec] using hi
  · have hq := congrFun hg (Sum.inr x)
    simpa [Matrix.fromRows_mulVec] using hq

/-- **Generalized Fundamental Lemma**: for an observable realization $(A, C)$, a length-$T$
trajectory $(u^d, y^d)$, and horizon $L$ with $\mathrm{systemLag}\,A\,C \le L \le T$, the column
space of $\mathcal{H}_L(w^d)$ equals $\mathscr{B}|_L$ if and only if
$\mathrm{rank}(\mathcal{H}_L(w^d)) = m L + n$. -/
theorem generalized_fundamental_lemma {n m p L T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C)
    (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hLag : systemLag A C ≤ L) (hLT : L ≤ T) :
    LinearMap.range (ioHankel L T hLT u_d y_d).mulVecLin = ltiBehavior A B C D L ↔
      (ioHankel L T hLT u_d y_d).rank = m * L + n := by
  have hdim := finrank_ltiBehavior (B := B) (D := D) hObs hLag
  have hle := range_ioHankel_le_ltiBehavior hTraj hLT
  rw [Matrix.rank]
  constructor
  · intro heq
    rw [heq, hdim]
  · intro hrank
    exact Submodule.eq_of_le_of_finrank_eq hle (hrank.trans hdim.symm)

/-- **Generalized Fundamental Lemma** under the horizon condition $\max(l, n) \le L \le T$. -/
theorem generalized_fundamental_lemma_of_max_le {n m p L T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C)
    (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hMax : max (systemLag A C) n ≤ L) (hLT : L ≤ T) :
    LinearMap.range (ioHankel L T hLT u_d y_d).mulVecLin = ltiBehavior A B C D L ↔
      (ioHankel L T hLT u_d y_d).rank = m * L + n :=
  generalized_fundamental_lemma hObs hTraj ((le_max_left _ _).trans hMax) hLT

/-! ### 5. Initial-State and Future-Output Uniqueness and Offline Data Matrix -/

/-- Helper lemma: if two initial states $x_1, x_0$ produce the same prefix output sequence on
$T_{\mathrm{ini}} \ge l$ under the same prefix input $u_{\mathrm{ini}}$, then $x_1 = x_0$. -/
private theorem eq_initialState_of_prefix_outputs {n m p Tini : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    (hObs : Matrix.IsObservable A C) (hLag : systemLag A C ≤ Tini)
    (u_ini : Fin Tini → Fin m → ℝ) (y_ini : Fin Tini → Fin p → ℝ)
    {x₀ x₁ : Fin n → ℝ}
    (hx₀ : ∀ t : Fin Tini, y_ini t = ltiOutput A B C D x₀ (extendFinSeq u_ini) t)
    (hx₁ : ∀ t : Fin Tini, y_ini t = ltiOutput A B C D x₁ (extendFinSeq u_ini) t) :
    x₁ = x₀ := by
  have hdiff : observabilityHorizonMatrix A C Tini *ᵥ x₁ =
      observabilityHorizonMatrix A C Tini *ᵥ x₀ := by
    rw [← stackSeq_ltiOutput_zero_eq_observabilityHorizonMatrix_mulVec A B C D Tini x₁,
      ← stackSeq_ltiOutput_zero_eq_observabilityHorizonMatrix_mulVec A B C D Tini x₀]
    ext ⟨t, j⟩
    have h1j := congrFun (hx₁ t) j
    have h0j := congrFun (hx₀ t) j
    rw [h0j] at h1j
    have hcon1 : ltiOutput A B C D x₁ (extendFinSeq u_ini) t =
        ltiOutput A B C D x₁ 0 t + ltiOutput A B C D 0 (extendFinSeq u_ini) t := by
      simpa using ltiOutput_add A B C D x₁ 0 0 (extendFinSeq u_ini) t.1
    have hcon0 : ltiOutput A B C D x₀ (extendFinSeq u_ini) t =
        ltiOutput A B C D x₀ 0 t + ltiOutput A B C D 0 (extendFinSeq u_ini) t := by
      simpa using ltiOutput_add A B C D x₀ 0 0 (extendFinSeq u_ini) t.1
    rw [hcon1, hcon0] at h1j
    exact add_right_cancel h1j.symm
  exact mulVec_observabilityHorizonMatrix_injective_of_systemLag_le hObs hLag hdiff

/-- **Initial-state and future-output uniqueness**: for an observable realization $(A, C)$, an
initial trajectory $(u_{\mathrm{ini}}, y_{\mathrm{ini}})$ of
length $T_{\mathrm{ini}} \ge l$, and any future input sequence $u$ of length $N$, there exists a
unique initial state $x_0^{\mathrm{ini}} \in \mathbb{R}^n$ generating an extension
$(u_{\mathrm{ini}} \wedge u, y_{\mathrm{ini}} \wedge y) \in \mathscr{B}|_{T_{\mathrm{ini}} + N}$
for some future output $y$. -/
theorem existsUnique_initialState_of_prefix {n m p Tini N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    (hObs : Matrix.IsObservable A C) (hLag : systemLag A C ≤ Tini)
    {u_ini : Fin Tini → Fin m → ℝ} {y_ini : Fin Tini → Fin p → ℝ}
    (hIni : IsLTITrajectory A B C D Tini u_ini y_ini)
    (u : Fin N → Fin m → ℝ) :
    ∃! x₀ : Fin n → ℝ, ∃ y : Fin N → Fin p → ℝ,
      ∀ k : Fin (Tini + N),
        concatSeq y_ini y k = ltiOutput A B C D x₀ (extendFinSeq (concatSeq u_ini u)) k := by
  obtain ⟨x₀, hx₀⟩ := hIni
  refine ⟨x₀, ⟨fun j ↦ ltiOutput A B C D x₀ (extendFinSeq (concatSeq u_ini u)) (Fin.natAdd Tini j),
    fun k ↦ ?_⟩, fun x₁ ⟨y₁, hy₁⟩ ↦ ?_⟩
  · refine Fin.addCases (fun t ↦ ?_) (fun j ↦ ?_) k
    · rw [concatSeq_castAdd, hx₀ t, Fin.val_castAdd]
      exact ltiOutput_congr fun s hs ↦
        (extendFinSeq_concatSeq_of_lt u_ini u (lt_of_le_of_lt hs t.isLt)).symm
    · simp only [concatSeq_natAdd]
  · refine eq_initialState_of_prefix_outputs hObs hLag u_ini y_ini hx₀ (fun t ↦ ?_)
    have h1 := hy₁ (Fin.castAdd N t)
    rw [concatSeq_castAdd, Fin.val_castAdd] at h1
    rw [h1]
    exact ltiOutput_congr fun s hs ↦
      extendFinSeq_concatSeq_of_lt u_ini u (lt_of_le_of_lt hs t.isLt)

/-- **Future-output uniqueness**: for an observable realization
$(A, C)$, an initial trajectory $(u_{\mathrm{ini}}, y_{\mathrm{ini}})$ of length
$T_{\mathrm{ini}} \ge l$, and any future input sequence $u$ of length $N$, there exists a unique
future output sequence $y$ such that $(u_{\mathrm{ini}} \wedge u, y_{\mathrm{ini}} \wedge y) \in
\mathscr{B}|_{T_{\mathrm{ini}} + N}$. -/
theorem existsUnique_futureOutput_of_prefix {n m p Tini N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    (hObs : Matrix.IsObservable A C) (hLag : systemLag A C ≤ Tini)
    {u_ini : Fin Tini → Fin m → ℝ} {y_ini : Fin Tini → Fin p → ℝ}
    (hIni : IsLTITrajectory A B C D Tini u_ini y_ini)
    (u : Fin N → Fin m → ℝ) :
    ∃! y : Fin N → Fin p → ℝ,
      IsLTITrajectory A B C D (Tini + N) (concatSeq u_ini u) (concatSeq y_ini y) := by
  obtain ⟨x₀, ⟨y₀, hy₀⟩, hx_uniq⟩ :=
    existsUnique_initialState_of_prefix hObs hLag hIni u
  refine ⟨y₀, ⟨x₀, hy₀⟩, ?_⟩
  rintro y₁ ⟨x₁, hy₁⟩
  have hx10 : x₁ = x₀ := hx_uniq x₁ ⟨y₁, hy₁⟩
  subst hx10
  ext t j
  have h1 := congrFun (hy₁ (Fin.natAdd Tini t)) j
  have h0 := congrFun (hy₀ (Fin.natAdd Tini t)) j
  rw [concatSeq_natAdd] at h1 h0
  exact h1.trans h0.symm

end Papers.arxiv_2409_10884

