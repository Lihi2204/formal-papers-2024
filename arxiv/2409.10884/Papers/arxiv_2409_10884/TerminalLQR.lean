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

public import Papers.arxiv_2409_10884.SimplifiedIOC

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# State-Feedback Finite-Horizon LQR Specialization with Terminal State Cost

This module formalizes under standard Lean axioms the specialization of direct data-driven inverse
optimal control (3DIOC) to discrete-time finite-horizon linear quadratic regulator (LQR) problems
with direct state observation ($C = I_n$, $D = 0$) and terminal state cost $y_{N'}^T H y_{N'}$
(`arXiv:2409.10884`):
1. State-observation realization ($C = 1$, $D = 0$), observability, and unit system lag.
2. Model-based finite-horizon LQR with stage weights $(Q, R)$, terminal state weight $H$,
   block-diagonal weighting $\mathrm{diag}(\mathcal{Q}, H)$, and existence/uniqueness of optimal
   trajectories.
3. Extended $(T + 1)$-length state/output Hankel partitioning $\mathrm{col}(Y_p, \bar{Y}_f) =
   \mathcal{H}_{T_{\mathrm{ini}} + 1 + N}(y^d)$, rank invariance with the $T$-step offline data
   matrix, and behavioral representation equivalence.
4. Data-enabled LQR optimality equivalence, Moore–Penrose terminal-state-output predictor,
   simplified model-free KKT conditions, Kronecker–duplication regressor `lqrPhiMatrix`, and
   positive-definite scaling identifiability of $(Q, H, R)$.

## Source correspondence

Corresponds to `main.tex` (Section 3.4, lines 644–661):
- State-feedback realization $C = I, D = 0$ (line 645): `ltiOutput_one_zero_eq_ltiState`,
  `isObservable_one`, `systemLag_one_eq_one`.
- Finite-horizon LQR forward problem with terminal weight $H$ (lines 646–651):
  `lqrBlockDiagWeight`, `forwardLQRCost`, `IsForwardLQROptimal`, `existsUnique_forwardLQROptimal`.
- Extended $(T + 1)$-length output Hankel data and rank invariance (lines 652–660):
  `IsLQRStateTrajectory`, `lqrHankelYp`, `lqrHankelYfBar`, `lqrOfflineDataMatrix`,
  `rank_lqrOfflineDataMatrix_eq_rank_offlineDataMatrix`, `lqrOfflineDataMatrix_representation_iff`.
- Data-enabled LQR, Moore–Penrose terminal predictor, simplified KKT, and $(Q, H, R)$ scaling
  identifiability (line 660): `dataEnabledLQRCost`, `IsDataEnabledLQROptimal`,
  `dataEnabledLQROptimal_of_forwardLQROptimal`, `eq_suffix_of_dataEnabledLQROptimal`,
  `lqrPredictorMatrix`, `lqrPredictorKp`, `lqrPredictorKf`,
  `lqrPredictedOutput_eq_ltiState_and_minNorm`, `simplifiedLQRHessian`, `simplifiedLQRResidual`,
  `simplifiedLQRResidual_eq_zero_of_forwardLQROptimal`, `lqrPhiMatrix`,
  `finrank_ker_lqrPhiMatrix_eq_one_iff_rank`, `lqr_identifiability`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2409_10884

/-! ### 1. State-Observation Realization ($C = 1$, $D = 0$) -/

/-- Under direct state observation ($C = I_n$, $D = 0$), `ltiOutput` equals `ltiState`. -/
@[simp, grind =] theorem ltiOutput_one_zero_eq_ltiState {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ) :
    ltiOutput A B (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) x₀ u t =
      ltiState A B x₀ u t := by
  rw [ltiOutput_def, ltiState_def, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

/-- Any state matrix $A$ paired with identity output matrix $C = I_n$ is observable. -/
theorem isObservable_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.IsObservable A (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.isObservable_iff_forall_eq_zero.mpr fun x hx ↦ by simpa using hx 0

/-- The system lag of $(A, I_n)$ equals $1$ for every state matrix $A$. -/
@[simp, grind =] theorem systemLag_one_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    systemLag A (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  refine le_antisymm (systemLag_le_of_rank_eq Nat.one_pos ?_)
    (one_le_systemLag (isObservable_one A))
  rw [rank_observabilityHorizonMatrix_eq_iff_mulVec_injective]; intro x₁ x₂ hx; ext i
  simpa [observabilityHorizonMatrix_mulVec_apply] using congrFun hx ((0 : Fin 1), i)

private theorem ltiState_add {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ y₀ : Fin n → ℝ) (u v : ℕ → Fin m → ℝ) (k : ℕ) :
    ltiState A B (x₀ + y₀) (u + v) k = ltiState A B x₀ u k + ltiState A B y₀ v k := by
  simp only [← ltiOutput_one_zero_eq_ltiState, ltiOutput_add]

private theorem ltiState_smul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (c : ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    ltiState A B (c • x₀) (c • u) k = c • ltiState A B x₀ u k := by
  simp only [← ltiOutput_one_zero_eq_ltiState, ltiOutput_smul]

/-- Predicate asserting that `y_d : Fin (T + 1) → Fin n → ℝ` is a $(T + 1)$-length state
trajectory generated by a $T$-length input signal `u_d : Fin T → Fin m → ℝ`. -/
def IsLQRStateTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℕ) (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) : Prop :=
  ∃ x₀ : Fin n → ℝ, ∀ k : Fin (T + 1), y_d k = ltiState A B x₀ (extendFinSeq u_d) k

theorem isLQRStateTrajectory_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin (T + 1) → Fin n → ℝ) : IsLQRStateTrajectory A B T u_d y_d =
      ∃ x₀ : Fin n → ℝ, ∀ k : Fin (T + 1), y_d k = ltiState A B x₀ (extendFinSeq u_d) k := by rfl

@[simp, grind =] theorem isLQRStateTrajectory_iff {n m T : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u_d : Fin T → Fin m → ℝ} {y_d : Fin (T + 1) → Fin n → ℝ} :
    IsLQRStateTrajectory A B T u_d y_d ↔
      ∃ x₀ : Fin n → ℝ, ∀ k : Fin (T + 1), y_d k = ltiState A B x₀ (extendFinSeq u_d) k := by rfl

/-- Restricting a $(T + 1)$-length LQR state trajectory to its first $T$ samples gives a valid
$T$-length trajectory of $(A, B, I_n, 0)$. -/
theorem isLTITrajectory_castSucc_of_isLQRStateTrajectory {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin (T + 1) → Fin n → ℝ}
    (hTraj : IsLQRStateTrajectory A B T u_d y_d) :
    IsLTITrajectory A B (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) T
      u_d (fun k : Fin T ↦ y_d (Fin.castSucc k)) := by
  obtain ⟨x₀, hx₀⟩ := isLQRStateTrajectory_iff.mp hTraj
  exact isLTITrajectory_iff.mpr ⟨x₀, fun k ↦ by
    rw [hx₀ (Fin.castSucc k), Fin.val_castSucc, ltiOutput_one_zero_eq_ltiState]⟩

/-! ### 2. Model-Based Finite-Horizon LQR with Terminal State Cost $H$ -/

private lemma dotProduct_mulVec_quad_lqr {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix β α ℝ) (M : Matrix β β ℝ) (B : Matrix β γ ℝ) (x : α → ℝ) (y : γ → ℝ) :
    dotProduct (A *ᵥ x) (M *ᵥ (B *ᵥ y)) = dotProduct x ((Aᵀ * M * B) *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]

/-- Extended block-diagonal weight $\mathrm{diag}(\mathcal{Q}, H)$ combining horizon-$N$ stage
weights $\mathcal{Q} = \mathrm{diag}(Q, \dots, Q)$ and terminal state weight $H$. -/
def lqrBlockDiagWeight (N : ℕ) {n : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix ((Fin N × Fin n) ⊕ Fin n) ((Fin N × Fin n) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (blockDiagWeight N Q) 0 0 H

theorem lqrBlockDiagWeight_def (N : ℕ) {n : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ) :
    lqrBlockDiagWeight N Q H = Matrix.fromBlocks (blockDiagWeight N Q) 0 0 H := by rfl

@[simp, grind =] theorem lqrBlockDiagWeight_apply (N : ℕ) {n : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (r c : (Fin N × Fin n) ⊕ Fin n) :
    lqrBlockDiagWeight N Q H r c = Matrix.fromBlocks (blockDiagWeight N Q) 0 0 H r c := by rfl

theorem dotProduct_lqrBlockDiagWeight_mulVec (N : ℕ) {n : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) :
    dotProduct y_bar (lqrBlockDiagWeight N Q H *ᵥ y_bar) =
      dotProduct (y_bar ∘ Sum.inl) (blockDiagWeight N Q *ᵥ (y_bar ∘ Sum.inl)) +
        dotProduct (y_bar ∘ Sum.inr) (H *ᵥ (y_bar ∘ Sum.inr)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

theorem isSymm_lqrBlockDiagWeight (N : ℕ) {n : ℕ} {Q H : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hH : H.IsSymm) : (lqrBlockDiagWeight N Q H).IsSymm := by
  rw [lqrBlockDiagWeight_def]; ext (r | r) (c | c)
  · exact (isSymm_blockDiagWeight N hQ).apply r c
  · rfl
  · rfl
  · exact hH.apply r c

theorem posSemidef_lqrBlockDiagWeight (N : ℕ) {n : ℕ} {Q H : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hH : H.PosSemidef) : (lqrBlockDiagWeight N Q H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_lqrBlockDiagWeight N
      (Matrix.isHermitian_iff_isSymm.mp hQ.1) (Matrix.isHermitian_iff_isSymm.mp hH.1))) fun v ↦ ?_
  simp only [star_trivial]; rw [dotProduct_lqrBlockDiagWeight_mulVec]
  have h1 := (posSemidef_blockDiagWeight N hQ).dotProduct_mulVec_nonneg (v ∘ Sum.inl)
  have h2 := hH.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
  simp only [star_trivial] at h1 h2; linarith

/-- Exact positive-definiteness characterization of `lqrBlockDiagWeight N Q H`. -/
theorem posDef_lqrBlockDiagWeight_iff (N : ℕ) {n : ℕ} {Q H : Matrix (Fin n) (Fin n) ℝ} :
    (lqrBlockDiagWeight N Q H).PosDef ↔ (0 < N → Q.PosDef) ∧ H.PosDef := by
  constructor
  · intro hPD
    have hSymm := Matrix.isHermitian_iff_isSymm.mp hPD.1
    have hH : H.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
        simpa [lqrBlockDiagWeight_def] using
          congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) hSymm.eq)) fun v hv ↦ by
      have hw : (Sum.elim 0 v : (Fin N × Fin n) ⊕ Fin n → ℝ) ≠ 0 :=
        fun h0 ↦ hv (funext fun i ↦ congrFun h0 (Sum.inr i))
      have hpos := hPD.dotProduct_mulVec_pos hw
      simpa [star_trivial, dotProduct_lqrBlockDiagWeight_mulVec] using hpos
    refine ⟨fun hN ↦ ?_, hH⟩
    let t₀ : Fin N := ⟨0, hN⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
        simpa [lqrBlockDiagWeight_def, blockDiagWeight_apply] using
          congrArg (fun M ↦ M (Sum.inl (t₀, i)) (Sum.inl (t₀, j))) hSymm.eq)) fun v hv ↦ ?_
    simp only [star_trivial]
    let u₀ : Fin N → Fin n → ℝ := fun t ↦ if t = t₀ then v else 0
    let w : (Fin N × Fin n) ⊕ Fin n → ℝ := Sum.elim (stackSeq u₀) 0
    have hw : w ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
      simpa [w, u₀, stackSeq_apply] using congrFun h0 (Sum.inl (t₀, i)))
    have hpos := hPD.dotProduct_mulVec_pos hw
    simp only [star_trivial] at hpos; rw [dotProduct_lqrBlockDiagWeight_mulVec] at hpos
    have hsum : dotProduct (w ∘ Sum.inl) (blockDiagWeight N Q *ᵥ (w ∘ Sum.inl)) =
        dotProduct v (Q *ᵥ v) := by
      change dotProduct (stackSeq u₀) (blockDiagWeight N Q *ᵥ stackSeq u₀) = _
      rw [dotProduct_blockDiagWeight_stackSeq, Finset.sum_eq_single t₀]
      · simp [u₀]
      · intro t _ ht; simp [u₀, ht]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ t₀))
    rwa [hsum, show w ∘ Sum.inr = 0 from rfl, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hpos
  · rintro ⟨hQ, hH⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext (r | r) (c | c)
      · exact (isSymm_blockDiagWeight N
          (Matrix.isHermitian_iff_isSymm.mp (hQ r.1.pos).1)).apply r c
      · rfl
      · rfl
      · exact (Matrix.isHermitian_iff_isSymm.mp hH.1).apply r c
    · simp only [star_trivial]; rw [dotProduct_lqrBlockDiagWeight_mulVec]
      by_cases hvl : v ∘ Sum.inl = 0
      · have hvr : v ∘ Sum.inr ≠ 0 := fun hvr ↦ hv (funext fun x ↦ by
          cases x with | inl a => exact congrFun hvl a | inr b => exact congrFun hvr b)
        have hpos := hH.dotProduct_mulVec_pos hvr; simp only [star_trivial] at hpos
        rwa [hvl, Matrix.mulVec_zero, dotProduct_zero, zero_add]
      · obtain ⟨q, hq⟩ := Function.ne_iff.mp hvl
        have h1 := (posDef_blockDiagWeight N (hQ q.1.pos)).dotProduct_mulVec_pos hvl
        have h2 := hH.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
        simp only [star_trivial] at h1 h2; linarith

theorem posDef_lqrBlockDiagWeight (N : ℕ) {n : ℕ} {Q H : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (hH : H.PosDef) : (lqrBlockDiagWeight N Q H).PosDef :=
  (posDef_lqrBlockDiagWeight_iff N).mpr ⟨fun _ ↦ hQ, hH⟩

theorem posDef_lqrBlockDiagWeight_iff_of_pos {N n : ℕ} (hN : 0 < N)
    {Q H : Matrix (Fin n) (Fin n) ℝ} :
    (lqrBlockDiagWeight N Q H).PosDef ↔ Q.PosDef ∧ H.PosDef := by
  rw [posDef_lqrBlockDiagWeight_iff]; exact ⟨fun h ↦ ⟨h.1 hN, h.2⟩, fun h ↦ ⟨fun _ ↦ h.1, h.2⟩⟩

/-- Stacking of an $(N + 1)$-step state trajectory into $\bar{y} = \mathrm{col}(y_{0:N-1}, y_N)$. -/
def lqrStackOutput {N n : ℕ} (y : Fin (N + 1) → Fin n → ℝ) : (Fin N × Fin n) ⊕ Fin n → ℝ :=
  Sum.elim (stackSeq fun k : Fin N ↦ y (Fin.castSucc k)) (y (Fin.last N))
theorem lqrStackOutput_def {N n : ℕ} (y : Fin (N + 1) → Fin n → ℝ) :
    lqrStackOutput y = Sum.elim (stackSeq fun k : Fin N ↦ y (Fin.castSucc k)) (y (Fin.last N)) := by
  rfl
@[simp, grind =] theorem lqrStackOutput_inl {N n : ℕ} (y : Fin (N + 1) → Fin n → ℝ)
    (q : Fin N × Fin n) : lqrStackOutput y (Sum.inl q) = y (Fin.castSucc q.1) q.2 := by rfl
@[simp, grind =] theorem lqrStackOutput_inr {N n : ℕ} (y : Fin (N + 1) → Fin n → ℝ) (i : Fin n) :
    lqrStackOutput y (Sum.inr i) = y (Fin.last N) i := by rfl

/-- Unstacking of $\bar{y} = \mathrm{col}(y, y_N)$ into an $(N + 1)$-step state trajectory. -/
def lqrUnstackOutput {N n : ℕ} (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) : Fin (N + 1) → Fin n → ℝ :=
  Fin.snoc (unstackSeq (y_bar ∘ Sum.inl)) (y_bar ∘ Sum.inr)
theorem lqrUnstackOutput_def {N n : ℕ} (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) :
    lqrUnstackOutput y_bar = Fin.snoc (unstackSeq (y_bar ∘ Sum.inl)) (y_bar ∘ Sum.inr) := by rfl
@[simp, grind =] theorem lqrUnstackOutput_castSucc {N n : ℕ} (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ)
    (k : Fin N) (i : Fin n) :
    lqrUnstackOutput y_bar (Fin.castSucc k) i = y_bar (Sum.inl (k, i)) := by
  simp [lqrUnstackOutput_def]
@[simp, grind =] theorem lqrUnstackOutput_last {N n : ℕ} (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ)
    (i : Fin n) : lqrUnstackOutput y_bar (Fin.last N) i = y_bar (Sum.inr i) := by
  simp [lqrUnstackOutput_def]
@[simp, grind =] theorem lqrUnstackOutput_lqrStackOutput {N n : ℕ} (y : Fin (N + 1) → Fin n → ℝ) :
    lqrUnstackOutput (lqrStackOutput y) = y := by
  ext k i; refine Fin.lastCases ?_ (fun s ↦ ?_) k <;> simp
@[simp, grind =] theorem lqrStackOutput_lqrUnstackOutput {N n : ℕ}
    (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) : lqrStackOutput (lqrUnstackOutput y_bar) = y_bar := by
  ext (⟨s, i⟩ | i) <;> simp

/-- Concatenation of a $T_{\mathrm{ini}}$-step state prefix and an $(N + 1)$-step state suffix. -/
def lqrConcatState {Tini N n : ℕ} (y₁ : Fin Tini → Fin n → ℝ) (y₂ : Fin (N + 1) → Fin n → ℝ) :
    Fin (Tini + N + 1) → Fin n → ℝ := @concatSeq (Fin n → ℝ) Tini (N + 1) y₁ y₂
theorem lqrConcatState_def {Tini N n : ℕ} (y₁ : Fin Tini → Fin n → ℝ)
    (y₂ : Fin (N + 1) → Fin n → ℝ) :
    lqrConcatState y₁ y₂ = @concatSeq (Fin n → ℝ) Tini (N + 1) y₁ y₂ := by rfl
@[simp, grind =] theorem lqrConcatState_castAdd {Tini N n : ℕ} (y₁ : Fin Tini → Fin n → ℝ)
    (y₂ : Fin (N + 1) → Fin n → ℝ) (t : Fin Tini) :
    lqrConcatState y₁ y₂ (Fin.castAdd (N + 1) t) = y₁ t := by
  rw [lqrConcatState_def, concatSeq_castAdd]
@[simp, grind =] theorem lqrConcatState_natAdd {Tini N n : ℕ} (y₁ : Fin Tini → Fin n → ℝ)
    (y₂ : Fin (N + 1) → Fin n → ℝ) (s : Fin (N + 1)) :
    lqrConcatState y₁ y₂ (Fin.natAdd Tini s) = y₂ s := by
  rw [lqrConcatState_def, concatSeq_natAdd]

/-- Initial $T_{\mathrm{ini}}$-step prefix of a $(T_{\mathrm{ini}} + N + 1)$-step state sequence. -/
def lqrPrefixState {Tini N n : ℕ} (y : Fin (Tini + N + 1) → Fin n → ℝ) : Fin Tini → Fin n → ℝ :=
  fun t ↦ y (Fin.castAdd (N + 1) t)
theorem lqrPrefixState_def {Tini N n : ℕ} (y : Fin (Tini + N + 1) → Fin n → ℝ) :
    lqrPrefixState y = fun t ↦ y (Fin.castAdd (N + 1) t) := by rfl
@[simp, grind =] theorem lqrPrefixState_apply {Tini N n : ℕ} (y : Fin (Tini + N + 1) → Fin n → ℝ)
    (t : Fin Tini) : lqrPrefixState y t = y (Fin.castAdd (N + 1) t) := by rfl

/-- Terminal $(N + 1)$-step suffix of a $(T_{\mathrm{ini}} + N + 1)$-step state sequence. -/
def lqrSuffixState {Tini N n : ℕ} (y : Fin (Tini + N + 1) → Fin n → ℝ) : Fin (N + 1) → Fin n → ℝ :=
  fun s ↦ y (Fin.natAdd Tini s)
theorem lqrSuffixState_def {Tini N n : ℕ} (y : Fin (Tini + N + 1) → Fin n → ℝ) :
    lqrSuffixState y = fun s ↦ y (Fin.natAdd Tini s) := by rfl
@[simp, grind =] theorem lqrSuffixState_apply {Tini N n : ℕ} (y : Fin (Tini + N + 1) → Fin n → ℝ)
    (s : Fin (N + 1)) : lqrSuffixState y s = y (Fin.natAdd Tini s) := by rfl

private theorem fin_add_one_cases {Tini N : ℕ} {P : Fin (Tini + N + 1) → Prop}
    (hleft : ∀ t : Fin Tini, P (Fin.castAdd (N + 1) t))
    (hright : ∀ s : Fin (N + 1), P (Fin.natAdd Tini s)) (k : Fin (Tini + N + 1)) : P k := by
  by_cases hk : k.1 < Tini
  · rw [show k = Fin.castAdd (N + 1) ⟨k.1, hk⟩ by ext; simp]; exact hleft _
  · have hk' : k.1 - Tini < N + 1 := by have := k.isLt; omega
    rw [show k = Fin.natAdd Tini ⟨k.1 - Tini, hk'⟩ by ext; simp; omega]; exact hright _

@[simp, grind =] theorem lqrConcatState_lqrPrefixState_lqrSuffixState {Tini N n : ℕ}
    (y : Fin (Tini + N + 1) → Fin n → ℝ) :
    lqrConcatState (lqrPrefixState y) (lqrSuffixState y) = y := by
  funext k
  refine fin_add_one_cases
    (P := fun j ↦ lqrConcatState (lqrPrefixState y) (lqrSuffixState y) j = y j)
    (fun t ↦ ?_) (fun s ↦ ?_) k <;> simp
@[simp, grind =] theorem lqrPrefixState_lqrConcatState {Tini N n : ℕ}
    (y₁ : Fin Tini → Fin n → ℝ) (y₂ : Fin (N + 1) → Fin n → ℝ) :
    lqrPrefixState (lqrConcatState y₁ y₂) = y₁ := by funext t; simp
@[simp, grind =] theorem lqrSuffixState_lqrConcatState {Tini N n : ℕ}
    (y₁ : Fin Tini → Fin n → ℝ) (y₂ : Fin (N + 1) → Fin n → ℝ) :
    lqrSuffixState (lqrConcatState y₁ y₂) = y₂ := by funext s; simp

/-- Model-based finite-horizon LQR cost $\sum_{k=0}^{N'-1} (y_k^T Q y_k + u_k^T R u_k) +
y_{N'}^T H y_{N'}$ with terminal state weight $H$. -/
def forwardLQRCost {n m N' : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin N' → Fin m → ℝ) (y : Fin (N' + 1) → Fin n → ℝ) : ℝ :=
  (∑ k : Fin N', (dotProduct (y (Fin.castSucc k)) (Q *ᵥ y (Fin.castSucc k)) +
    dotProduct (u k) (R *ᵥ u k))) + dotProduct (y (Fin.last N')) (H *ᵥ y (Fin.last N'))
theorem forwardLQRCost_def {n m N' : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin N' → Fin m → ℝ) (y : Fin (N' + 1) → Fin n → ℝ) :
    forwardLQRCost Q H R u y =
      (∑ k : Fin N', (dotProduct (y (Fin.castSucc k)) (Q *ᵥ y (Fin.castSucc k)) +
        dotProduct (u k) (R *ᵥ u k))) + dotProduct (y (Fin.last N')) (H *ᵥ y (Fin.last N')) := by
  rfl

theorem forwardLQRCost_lqrConcatState {Tini N n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u₁ : Fin Tini → Fin m → ℝ) (y₁ : Fin Tini → Fin n → ℝ)
    (u₂ : Fin N → Fin m → ℝ) (y₂ : Fin (N + 1) → Fin n → ℝ) :
    forwardLQRCost Q H R (concatSeq u₁ u₂) (lqrConcatState y₁ y₂) =
      forwardLQCost Q R u₁ y₁ + forwardLQRCost Q H R u₂ y₂ := by
  rw [forwardLQRCost_def, forwardLQCost_def, forwardLQRCost_def, Fin.sum_univ_add]
  have h1 : ∀ t : Fin Tini, lqrConcatState y₁ y₂ (Fin.castSucc (Fin.castAdd N t)) = y₁ t :=
    fun t ↦ by
      rw [show (Fin.castSucc (Fin.castAdd N t) : Fin (Tini + N + 1)) = Fin.castAdd (N + 1) t by
        ext; simp, lqrConcatState_castAdd]
  have h2 : ∀ s : Fin N,
      lqrConcatState y₁ y₂ (Fin.castSucc (Fin.natAdd Tini s)) = y₂ (Fin.castSucc s) := fun s ↦ by
    rw [show (Fin.castSucc (Fin.natAdd Tini s) : Fin (Tini + N + 1)) =
      Fin.natAdd Tini (Fin.castSucc s) by ext; simp, lqrConcatState_natAdd]
  have hlast : lqrConcatState y₁ y₂ (Fin.last (Tini + N)) = y₂ (Fin.last N) := by
    rw [show (Fin.last (Tini + N) : Fin (Tini + N + 1)) = Fin.natAdd Tini (Fin.last N) by
      ext; simp, lqrConcatState_natAdd]
  simp only [h1, h2, hlast, concatSeq_castAdd, concatSeq_natAdd]; ring

/-- Optimality predicate for model-based discrete-time finite-horizon LQR with terminal state cost
$H$ from fixed initial state $\bar{x} \in \mathbb{R}^n$. -/
def IsForwardLQROptimal {n m N' : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (x_bar : Fin n → ℝ)
    (u_o : Fin N' → Fin m → ℝ) (y_o : Fin (N' + 1) → Fin n → ℝ) : Prop :=
  (∀ k : Fin (N' + 1), y_o k = ltiState A B x_bar (extendFinSeq u_o) k) ∧
    ∀ u : Fin N' → Fin m → ℝ,
      forwardLQRCost Q H R u_o y_o ≤
        forwardLQRCost Q H R u (fun k ↦ ltiState A B x_bar (extendFinSeq u) k)
theorem isForwardLQROptimal_def {n m N' : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x_bar : Fin n → ℝ) (u_o : Fin N' → Fin m → ℝ) (y_o : Fin (N' + 1) → Fin n → ℝ) :
    IsForwardLQROptimal A B Q H R x_bar u_o y_o =
      ((∀ k : Fin (N' + 1), y_o k = ltiState A B x_bar (extendFinSeq u_o) k) ∧
        ∀ u : Fin N' → Fin m → ℝ, forwardLQRCost Q H R u_o y_o ≤
          forwardLQRCost Q H R u (fun k ↦ ltiState A B x_bar (extendFinSeq u) k)) := by rfl
@[simp, grind =] theorem isForwardLQROptimal_iff {n m N' : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {x_bar : Fin n → ℝ} {u_o : Fin N' → Fin m → ℝ} {y_o : Fin (N' + 1) → Fin n → ℝ} :
    IsForwardLQROptimal A B Q H R x_bar u_o y_o ↔
      (∀ k : Fin (N' + 1), y_o k = ltiState A B x_bar (extendFinSeq u_o) k) ∧
        ∀ u : Fin N' → Fin m → ℝ, forwardLQRCost Q H R u_o y_o ≤
          forwardLQRCost Q H R u (fun k ↦ ltiState A B x_bar (extendFinSeq u) k) := by rfl

private def zeroInitLQRMap {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N' : ℕ) :
    (Fin N' × Fin m → ℝ) →ₗ[ℝ] ((Fin N' × Fin n) ⊕ Fin n → ℝ) where
  toFun u := lqrStackOutput fun k ↦ ltiState A B 0 (extendFinSeq (unstackSeq u)) k
  map_add' u v := by
    have hun : unstackSeq (u + v) = unstackSeq u + unstackSeq v := rfl
    ext (⟨s, i⟩ | i)
    · simpa [lqrStackOutput_inl, hun, extendFinSeq_add] using
        congrFun (ltiState_add A B 0 0 (extendFinSeq (unstackSeq u))
          (extendFinSeq (unstackSeq v)) s.1) i
    · simpa [lqrStackOutput_inr, hun, extendFinSeq_add] using
        congrFun (ltiState_add A B 0 0 (extendFinSeq (unstackSeq u))
          (extendFinSeq (unstackSeq v)) N') i
  map_smul' c u := by
    have hun : unstackSeq (c • u) = c • unstackSeq u := rfl
    ext (⟨s, i⟩ | i)
    · simpa [lqrStackOutput_inl, hun, extendFinSeq_smul] using
        congrFun (ltiState_smul A B c 0 (extendFinSeq (unstackSeq u)) s.1) i
    · simpa [lqrStackOutput_inr, hun, extendFinSeq_smul] using
        congrFun (ltiState_smul A B c 0 (extendFinSeq (unstackSeq u)) N') i

/-- Existence and uniqueness of `(u_o, y_o)` solving `IsForwardLQROptimal` when $Q \succeq 0$,
$H \succeq 0$, and $R \succ 0$. -/
theorem existsUnique_forwardLQROptimal {n m N' : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Q H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hH : H.PosSemidef) (hR : R.PosDef) (x_bar : Fin n → ℝ) :
    ∃! uo_yo : (Fin N' → Fin m → ℝ) × (Fin (N' + 1) → Fin n → ℝ),
      IsForwardLQROptimal A B Q H R x_bar uo_yo.1 uo_yo.2 := by
  let Lmap := zeroInitLQRMap A B N'
  let M_L : Matrix ((Fin N' × Fin n) ⊕ Fin n) (Fin N' × Fin m) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) Lmap
  have hM_L : ∀ u : Fin N' × Fin m → ℝ, M_L *ᵥ u = Lmap u := fun u ↦ by
    have hrep := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin N' × Fin m))
      (Pi.basisFun ℝ ((Fin N' × Fin n) ⊕ Fin n)) Lmap u
    rwa [show ⇑((Pi.basisFun ℝ (Fin N' × Fin m)).repr u) = u by ext; simp [Pi.basisFun_repr],
      show ⇑((Pi.basisFun ℝ _).repr (Lmap u)) = Lmap u by ext; simp [Pi.basisFun_repr]] at hrep
  let y_free : (Fin N' × Fin n) ⊕ Fin n → ℝ := lqrStackOutput fun k ↦ ltiState A B x_bar 0 k
  let W_Q := lqrBlockDiagWeight N' Q H; let W_R := blockDiagWeight N' R
  let G : Matrix (Fin N' × Fin m) (Fin N' × Fin m) ℝ := M_Lᵀ * W_Q * M_L + W_R
  have hWQ_psd : W_Q.PosSemidef := posSemidef_lqrBlockDiagWeight N' hQ hH
  have hWQ_symm : W_Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hWQ_psd.1
  have hG_pd : G.PosDef := Matrix.PosDef.posSemidef_add
    (by simpa using hWQ_psd.conjTranspose_mul_mul_same M_L) (posDef_blockDiagWeight N' hR)
  have hG_symm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG_pd.1
  let _hInv : Invertible G := hG_pd.isUnit.invertible
  let b : Fin N' × Fin m → ℝ := M_Lᵀ *ᵥ (W_Q *ᵥ y_free)
  let u_vec : Fin N' × Fin m → ℝ := -(G⁻¹ *ᵥ b)
  let u_o : Fin N' → Fin m → ℝ := unstackSeq u_vec
  let y_o : Fin (N' + 1) → Fin n → ℝ := fun k ↦ ltiState A B x_bar (extendFinSeq u_o) k
  have hcost_eq : ∀ u : Fin N' → Fin m → ℝ,
      forwardLQRCost Q H R u (fun k ↦ ltiState A B x_bar (extendFinSeq u) k) =
        dotProduct (stackSeq u) (G *ᵥ stackSeq u) + 2 * dotProduct b (stackSeq u) +
          dotProduct y_free (W_Q *ᵥ y_free) := fun u ↦ by
    let yu : (Fin N' × Fin n) ⊕ Fin n → ℝ := M_L *ᵥ stackSeq u + y_free
    have hyu : lqrStackOutput (fun k ↦ ltiState A B x_bar (extendFinSeq u) k) = yu := by
      ext (⟨s, i⟩ | i)
      · simpa [yu, hM_L, Lmap, zeroInitLQRMap, y_free] using
          congrFun (ltiState_add A B 0 x_bar (extendFinSeq u) 0 s.1) i
      · simpa [yu, hM_L, Lmap, zeroInitLQRMap, y_free] using
          congrFun (ltiState_add A B 0 x_bar (extendFinSeq u) 0 N') i
    have hsplit : forwardLQRCost Q H R u (fun k ↦ ltiState A B x_bar (extendFinSeq u) k) =
        dotProduct yu (W_Q *ᵥ yu) + dotProduct (stackSeq u) (W_R *ᵥ stackSeq u) := by
      rw [← hyu, dotProduct_lqrBlockDiagWeight_mulVec]
      have hl : lqrStackOutput (fun k ↦ ltiState A B x_bar (extendFinSeq u) k) ∘ Sum.inl =
          stackSeq (fun k : Fin N' ↦ ltiState A B x_bar (extendFinSeq u) (Fin.castSucc k)) := rfl
      have hr : lqrStackOutput (fun k ↦ ltiState A B x_bar (extendFinSeq u) k) ∘ Sum.inr =
          ltiState A B x_bar (extendFinSeq u) (Fin.last N') := rfl
      rw [hl, hr, dotProduct_blockDiagWeight_stackSeq, dotProduct_blockDiagWeight_stackSeq,
        forwardLQRCost_def, Finset.sum_add_distrib]; ring
    rw [hsplit]; simp only [yu, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      dotProduct_mulVec_quad_lqr]
    have hcross1 : dotProduct (M_L *ᵥ stackSeq u) (W_Q *ᵥ y_free) = dotProduct b (stackSeq u) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hcross2 : dotProduct y_free (W_Q *ᵥ (M_L *ᵥ stackSeq u)) = dotProduct b (stackSeq u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWQ_symm.eq, dotProduct_comm,
        ← hcross1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hG_split : dotProduct (stackSeq u) (G *ᵥ stackSeq u) =
        dotProduct (stackSeq u) ((M_Lᵀ * W_Q * M_L) *ᵥ stackSeq u) +
          dotProduct (stackSeq u) (W_R *ᵥ stackSeq u) := by
      simp only [G, Matrix.add_mulVec, dotProduct_add]
    rw [hcross1, hcross2, hG_split]; ring
  have hdiff_sq : ∀ u : Fin N' → Fin m → ℝ,
      forwardLQRCost Q H R u (fun k ↦ ltiState A B x_bar (extendFinSeq u) k) -
        forwardLQRCost Q H R u_o y_o =
        dotProduct (stackSeq u - u_vec) (G *ᵥ (stackSeq u - u_vec)) := fun u ↦ by
    change _ - forwardLQRCost Q H R u_o (fun k ↦ ltiState A B x_bar (extendFinSeq u_o) k) = _
    rw [hcost_eq u, hcost_eq u_o, stackSeq_unstackSeq u_vec]
    have hGu : G *ᵥ u_vec = -b := by simp [u_vec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    have hGu2 : dotProduct u_vec (G *ᵥ stackSeq u) = -dotProduct b (stackSeq u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_symm.eq, hGu,
        neg_dotProduct, dotProduct_comm]
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hGu, dotProduct_neg, hGu2]
    rw [dotProduct_comm u_vec b, dotProduct_comm (stackSeq u) b]; ring
  have hopt : IsForwardLQROptimal A B Q H R x_bar u_o y_o :=
    isForwardLQROptimal_iff.mpr ⟨fun _ ↦ rfl, fun u ↦ by
      have hnn := hG_pd.posSemidef.dotProduct_mulVec_nonneg (stackSeq u - u_vec)
      simp only [star_trivial] at hnn; linarith [hdiff_sq u]⟩
  refine ⟨(u_o, y_o), hopt, fun ⟨u₁, y₁⟩ hopt₁ ↦ ?_⟩
  dsimp only at hopt₁; rw [isForwardLQROptimal_iff] at hopt₁
  have hy₁ : y₁ = fun k : Fin (N' + 1) ↦ ltiState A B x_bar (extendFinSeq u₁) k := funext hopt₁.1
  have hle₁ := hopt₁.2 u_o
  have hle₀ : forwardLQRCost Q H R u_o y_o ≤ forwardLQRCost Q H R u₁ y₁ := by
    rw [hy₁]; exact (isForwardLQROptimal_iff.mp hopt).2 u₁
  have heq0 : dotProduct (stackSeq u₁ - u_vec) (G *ᵥ (stackSeq u₁ - u_vec)) = 0 := by
    rw [← hdiff_sq u₁, ← hy₁]; linarith
  have hsub0 : stackSeq u₁ - u_vec = 0 := by
    by_contra hne; have hpos := hG_pd.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos; linarith
  have hu₁ : u₁ = u_o := by simpa [u_o] using congrArg unstackSeq (sub_eq_zero.mp hsub0)
  exact Prod.ext hu₁ (by rw [hy₁, hu₁])

/-! ### 3. Extended $(T + 1)$-Length Output Hankel Matrices and Rank Invariance -/

/-- Past state/output Hankel block $Y_p$ from rows $0, \dots, T_{\mathrm{ini}} - 1$ of
$\mathcal{H}_{T_{\mathrm{ini}} + 1 + N}(y^d)$. -/
def lqrHankelYp {n : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (y_d : Fin (T + 1) → Fin n → ℝ) :
    Matrix (Fin Tini × Fin n) (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.of fun q j ↦ outputHankel ((Tini + N) + 1) (T + 1) (Nat.succ_le_succ hLT) y_d
    (Fin.castAdd (N + 1) q.1, q.2) (Fin.cast (by omega) j)

theorem lqrHankelYp_def {n : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin (T + 1) → Fin n → ℝ) : lqrHankelYp Tini N T hLT y_d = Matrix.of fun q j ↦
      outputHankel ((Tini + N) + 1) (T + 1) (Nat.succ_le_succ hLT) y_d
        (Fin.castAdd (N + 1) q.1, q.2) (Fin.cast (by omega) j) := by rfl

@[simp, grind =] theorem lqrHankelYp_apply {n : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin (T + 1) → Fin n → ℝ) (q : Fin Tini × Fin n) (j : Fin (T - (Tini + N) + 1)) :
    lqrHankelYp Tini N T hLT y_d q j = y_d ⟨q.1.1 + j.1, by omega⟩ q.2 := by simp [lqrHankelYp_def]

@[simp, grind =] theorem lqrHankelYp_eq_hankelYp {n : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin (T + 1) → Fin n → ℝ) :
    lqrHankelYp Tini N T hLT y_d =
      hankelYp Tini N T hLT (fun k : Fin T ↦ y_d (Fin.castSucc k)) := by
  ext ⟨t, i⟩ j; simp [lqrHankelYp_apply, hankelYp_apply, Fin.castSucc]

/-- Extended future state/output Hankel block $\bar{Y}_f$ from rows $T_{\mathrm{ini}}, \dots,
T_{\mathrm{ini}} + N$ of $\mathcal{H}_{T_{\mathrm{ini}} + 1 + N}(y^d)$. -/
def lqrHankelYfBar {n : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T) (y_d : Fin (T + 1) → Fin n → ℝ) :
    Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.fromRows
    (Matrix.of fun q j ↦ outputHankel ((Tini + N) + 1) (T + 1) (Nat.succ_le_succ hLT) y_d
      (Fin.castSucc (Fin.natAdd Tini q.1), q.2) (Fin.cast (by omega) j))
    (Matrix.of fun i j ↦ outputHankel ((Tini + N) + 1) (T + 1) (Nat.succ_le_succ hLT) y_d
      (Fin.last (Tini + N), i) (Fin.cast (by omega) j))

theorem lqrHankelYfBar_def {n : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin (T + 1) → Fin n → ℝ) : lqrHankelYfBar Tini N T hLT y_d = Matrix.fromRows
      (Matrix.of fun q j ↦ outputHankel ((Tini + N) + 1) (T + 1) (Nat.succ_le_succ hLT) y_d
        (Fin.castSucc (Fin.natAdd Tini q.1), q.2) (Fin.cast (by omega) j))
      (Matrix.of fun i j ↦ outputHankel ((Tini + N) + 1) (T + 1) (Nat.succ_le_succ hLT) y_d
        (Fin.last (Tini + N), i) (Fin.cast (by omega) j)) := by rfl

@[simp, grind =] theorem lqrHankelYfBar_inl {n : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin (T + 1) → Fin n → ℝ) (q : Fin N × Fin n) (j : Fin (T - (Tini + N) + 1)) :
    lqrHankelYfBar Tini N T hLT y_d (Sum.inl q) j =
      y_d ⟨Tini + q.1.1 + j.1, by omega⟩ q.2 := by simp [lqrHankelYfBar_def]

@[simp, grind =] theorem lqrHankelYfBar_inr {n : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin (T + 1) → Fin n → ℝ) (i : Fin n) (j : Fin (T - (Tini + N) + 1)) :
    lqrHankelYfBar Tini N T hLT y_d (Sum.inr i) j = y_d ⟨Tini + N + j.1, by omega⟩ i := by
  simp [lqrHankelYfBar_def]

/-- Extended LQR offline data matrix $\mathrm{col}(U_p, Y_p, U_f, \bar{Y}_f)$. -/
def lqrOfflineDataMatrix {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) :
    Matrix ((((Fin Tini × Fin m) ⊕ (Fin Tini × Fin n)) ⊕ (Fin N × Fin m)) ⊕
      ((Fin N × Fin n) ⊕ Fin n)) (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.fromRows
    (Matrix.fromRows (Matrix.fromRows (hankelUp Tini N T hLT u_d) (lqrHankelYp Tini N T hLT y_d))
      (hankelUf Tini N T hLT u_d))
    (lqrHankelYfBar Tini N T hLT y_d)

theorem lqrOfflineDataMatrix_def {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) :
    lqrOfflineDataMatrix Tini N T hLT u_d y_d = Matrix.fromRows
      (Matrix.fromRows (Matrix.fromRows (hankelUp Tini N T hLT u_d) (lqrHankelYp Tini N T hLT y_d))
        (hankelUf Tini N T hLT u_d))
      (lqrHankelYfBar Tini N T hLT y_d) := by rfl

/-- Partitioned stacked vector $\mathrm{col}(u_{\mathrm{ini}}, y_{\mathrm{ini}}, u, \bar{y})$. -/
def lqrSplitStack {Tini N n m : ℕ} (u_ini : Fin Tini → Fin m → ℝ)
    (y_ini : Fin Tini → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) :
    ((((Fin Tini × Fin m) ⊕ (Fin Tini × Fin n)) ⊕ (Fin N × Fin m)) ⊕
      ((Fin N × Fin n) ⊕ Fin n)) → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (stackSeq u_ini) (stackSeq y_ini)) (stackSeq u)) y_bar

theorem lqrSplitStack_def {Tini N n m : ℕ} (u_ini : Fin Tini → Fin m → ℝ)
    (y_ini : Fin Tini → Fin n → ℝ) (u : Fin N → Fin m → ℝ)
    (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) : lqrSplitStack u_ini y_ini u y_bar =
      Sum.elim (Sum.elim (Sum.elim (stackSeq u_ini) (stackSeq y_ini)) (stackSeq u)) y_bar := by rfl

private theorem fromRows_lqrPastFuture_eq {n m Tini N T : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) :
    Matrix.fromRows (Matrix.fromRows (hankelUp Tini N T hLT u_d) (lqrHankelYp Tini N T hLT y_d))
      (hankelUf Tini N T hLT u_d) =
      hankelPastFutureInput Tini N T hLT u_d (fun k : Fin T ↦ y_d (Fin.castSucc k)) := by
  rw [hankelPastFutureInput_def, hankelWp_def, lqrHankelYp_eq_hankelYp]

private theorem lqrOfflineDataMatrix_mulVec_iff {n m Tini N T : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ)
    (u_ini : Fin Tini → Fin m → ℝ) (y_ini : Fin Tini → Fin n → ℝ)
    (u : Fin N → Fin m → ℝ) (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ)
    (g : Fin (T - (Tini + N) + 1) → ℝ) :
    lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g = lqrSplitStack u_ini y_ini u y_bar ↔
      offlineDataMatrix Tini N T hLT u_d (fun k : Fin T ↦ y_d (Fin.castSucc k)) *ᵥ g =
        splitStack u_ini y_ini u (unstackSeq (y_bar ∘ Sum.inl)) ∧
        (fun i ↦ (lqrHankelYfBar Tini N T hLT y_d *ᵥ g) (Sum.inr i)) = y_bar ∘ Sum.inr := by
  have hinl : ∀ q : Fin N × Fin n,
      (lqrHankelYfBar Tini N T hLT y_d *ᵥ g) (Sum.inl q) =
        (hankelYf Tini N T hLT (fun k : Fin T ↦ y_d (Fin.castSucc k)) *ᵥ g) q := fun q ↦ by
    simp [Matrix.mulVec, dotProduct, lqrHankelYfBar_inl, hankelYf_apply, Fin.castSucc]
  rw [lqrOfflineDataMatrix_def, fromRows_lqrPastFuture_eq, lqrSplitStack_def,
    offlineDataMatrix_def, splitStack_def, stackSeq_unstackSeq]
  constructor
  · intro hg; refine ⟨?_, funext fun i ↦ ?_⟩
    · ext (r | q)
      · exact congrFun hg (Sum.inl r)
      · simpa [Matrix.fromRows_mulVec, hinl] using congrFun hg (Sum.inr (Sum.inl q))
    · simpa [Matrix.fromRows_mulVec] using congrFun hg (Sum.inr (Sum.inr i))
  · rintro ⟨hoff, hterm⟩; ext (r | (q | i))
    · exact congrFun hoff (Sum.inl r)
    · simpa [Matrix.fromRows_mulVec, hinl] using congrFun hoff (Sum.inr q)
    · simpa [Matrix.fromRows_mulVec] using congrFun hterm i

private theorem lqrHankelYfBar_inr_mulVec_eq {n m Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin (T + 1) → Fin n → ℝ}
    (hTraj : IsLQRStateTrajectory A B T u_d y_d)
    (hPos : 1 ≤ Tini + N) (hLT : Tini + N ≤ T) (g : Fin (T - (Tini + N) + 1) → ℝ) :
    let s₀ : Fin (Tini + N) := ⟨Tini + N - 1, by omega⟩
    let y_init : Fin T → Fin n → ℝ := fun k ↦ y_d (Fin.castSucc k)
    (fun i ↦ (lqrHankelYfBar Tini N T hLT y_d *ᵥ g) (Sum.inr i)) =
      A *ᵥ (fun i ↦ (ioHankel (Tini + N) T hLT u_d y_init *ᵥ g) (s₀, Sum.inr i)) +
        B *ᵥ (fun a ↦ (ioHankel (Tini + N) T hLT u_d y_init *ᵥ g) (s₀, Sum.inl a)) := by
  intro s₀ y_init; obtain ⟨x₀, hx₀⟩ := isLQRStateTrajectory_iff.mp hTraj
  have hstep : ∀ j : Fin (T - (Tini + N) + 1), y_d ⟨Tini + N + j.1, by omega⟩ =
      A *ᵥ y_init ⟨s₀.1 + j.1, by omega⟩ + B *ᵥ u_d ⟨s₀.1 + j.1, by omega⟩ := fun j ↦ by
    have hidx : (Tini + N + j.1 : ℕ) = (s₀.1 + j.1) + 1 := by dsimp [s₀]; omega
    rw [hx₀ ⟨Tini + N + j.1, by omega⟩]
    change ltiState A B x₀ (extendFinSeq u_d) (Tini + N + j.1) = _
    rw [hidx, ltiState_succ, show y_init ⟨s₀.1 + j.1, by omega⟩ =
      ltiState A B x₀ (extendFinSeq u_d) (s₀.1 + j.1) from hx₀ ⟨s₀.1 + j.1, by omega⟩,
      extendFinSeq_of_lt u_d (by omega)]
  ext i; simp only [Matrix.mulVec, dotProduct, lqrHankelYfBar_inr, Pi.add_apply, ioHankel_inr,
    ioHankel_inl]
  have lhs_eq : (∑ j : Fin (T - (Tini + N) + 1), y_d ⟨Tini + N + j.1, by omega⟩ i * g j) =
      ∑ j : Fin (T - (Tini + N) + 1),
        ((A *ᵥ y_init ⟨s₀.1 + j.1, by omega⟩) i * g j +
          (B *ᵥ u_d ⟨s₀.1 + j.1, by omega⟩) i * g j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [congrFun (hstep j) i, Pi.add_apply, add_mul]
  rw [lhs_eq, Finset.sum_add_distrib]; congr 1 <;>
    (simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm];
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Rank invariance: along a $(T + 1)$-length state trajectory with $1 \le T_{\mathrm{ini}} + N$,
appending the terminal state row block in `lqrOfflineDataMatrix` preserves the rank of
`offlineDataMatrix`. -/
theorem rank_lqrOfflineDataMatrix_eq_rank_offlineDataMatrix {n m Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin (T + 1) → Fin n → ℝ}
    (hTraj : IsLQRStateTrajectory A B T u_d y_d) (hPos : 1 ≤ Tini + N) (hLT : Tini + N ≤ T) :
    (lqrOfflineDataMatrix Tini N T hLT u_d y_d).rank =
      (offlineDataMatrix Tini N T hLT u_d (fun k : Fin T ↦ y_d (Fin.castSucc k))).rank := by
  let y_init : Fin T → Fin n → ℝ := fun k ↦ y_d (Fin.castSucc k)
  have hker : LinearMap.ker (lqrOfflineDataMatrix Tini N T hLT u_d y_d).mulVecLin =
      LinearMap.ker (offlineDataMatrix Tini N T hLT u_d y_init).mulVecLin := by
    ext g; rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    have hsplit0 : splitStack (0 : Fin Tini → Fin m → ℝ) (0 : Fin Tini → Fin n → ℝ)
        (0 : Fin N → Fin m → ℝ) (0 : Fin N → Fin n → ℝ) = 0 := by
      ext (((q | q) | q) | q) <;> simp [splitStack_def, stackSeq_apply]
    have hlqr0 : lqrSplitStack (0 : Fin Tini → Fin m → ℝ) (0 : Fin Tini → Fin n → ℝ)
        (0 : Fin N → Fin m → ℝ) (0 : (Fin N × Fin n) ⊕ Fin n → ℝ) = 0 := by
      ext (((q | q) | q) | (q | i)) <;> simp [lqrSplitStack_def, stackSeq_apply]
    rw [← hlqr0, lqrOfflineDataMatrix_mulVec_iff,
      show unstackSeq ((0 : (Fin N × Fin n) ⊕ Fin n → ℝ) ∘ Sum.inl) = 0 from rfl, hsplit0]
    refine ⟨And.left, fun hg ↦ ⟨hg, ?_⟩⟩
    have hio0 : ioHankel (Tini + N) T hLT u_d y_init *ᵥ g = 0 := by
      refine ((offlineDataMatrix_mulVec_eq hLT u_d y_init 0 0 0 0 g).mp
        (hg.trans hsplit0.symm)).trans ?_
      ext ⟨t, s⟩; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) t <;> cases s <;> simp
    have hterm := lqrHankelYfBar_inr_mulVec_eq hTraj hPos hLT g; dsimp only at hterm
    rw [show (fun i ↦ (ioHankel (Tini + N) T hLT u_d y_init *ᵥ g)
        (⟨Tini + N - 1, by omega⟩, Sum.inr i)) = 0 by rw [hio0]; rfl,
      show (fun a ↦ (ioHankel (Tini + N) T hLT u_d y_init *ᵥ g)
        (⟨Tini + N - 1, by omega⟩, Sum.inl a)) = 0 by rw [hio0]; rfl,
      Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at hterm
    exact hterm
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker
    (lqrOfflineDataMatrix Tini N T hLT u_d y_d).mulVecLin
  have hrn₀ := LinearMap.finrank_range_add_finrank_ker
    (offlineDataMatrix Tini N T hLT u_d y_init).mulVecLin
  dsimp only [y_init] at hker hrn₀
  rw [← Matrix.rank] at hrn₁ hrn₀; rw [hker] at hrn₁; omega

/-- Behavioral representation equivalence for the extended LQR offline data matrix
$\mathrm{col}(U_p, Y_p, U_f, \bar{Y}_f)$ when $1 \le T_{\mathrm{ini}}$,
$T_{\mathrm{ini}} + N \le T$, and $\mathrm{rank} = m(T_{\mathrm{ini}} + N) + n$. -/
theorem lqrOfflineDataMatrix_representation_iff {n m Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin (T + 1) → Fin n → ℝ}
    (hTraj : IsLQRStateTrajectory A B T u_d y_d)
    (hTini : 1 ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (lqrOfflineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    (u_ini : Fin Tini → Fin m → ℝ) (y_ini : Fin Tini → Fin n → ℝ)
    (u : Fin N → Fin m → ℝ) (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) :
    (∃ g : Fin (T - (Tini + N) + 1) → ℝ,
        lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g = lqrSplitStack u_ini y_ini u y_bar) ↔
      IsLQRStateTrajectory A B (Tini + N) (concatSeq u_ini u)
        (lqrConcatState y_ini (lqrUnstackOutput y_bar)) := by
  have hPos : 1 ≤ Tini + N := by omega
  let y_init : Fin T → Fin n → ℝ := fun k ↦ y_d (Fin.castSucc k)
  let y_mid : Fin N → Fin n → ℝ := unstackSeq (y_bar ∘ Sum.inl)
  let s₀ : Fin (Tini + N) := ⟨Tini + N - 1, by omega⟩
  have hLag : systemLag A (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Tini + N := by
    rw [systemLag_one_eq_one]; exact hPos
  have hTraj_init := isLTITrajectory_castSucc_of_isLQRStateTrajectory hTraj
  have hPE_init : (offlineDataMatrix Tini N T hLT u_d y_init).rank = m * (Tini + N) + n := by
    rw [← rank_lqrOfflineDataMatrix_eq_rank_offlineDataMatrix hTraj hPos hLT]; exact hPE
  have hcast_eq : ∀ t : Fin (Tini + N),
      lqrConcatState y_ini (lqrUnstackOutput y_bar) (Fin.castSucc t) =
        concatSeq y_ini y_mid t := fun t ↦ by
    refine Fin.addCases (fun t₁ ↦ ?_) (fun t₂ ↦ ?_) t
    · rw [show (Fin.castSucc (Fin.castAdd N t₁) : Fin (Tini + N + 1)) = Fin.castAdd (N + 1) t₁ by
        ext; simp, lqrConcatState_castAdd, concatSeq_castAdd]
    · ext i
      rw [show (Fin.castSucc (Fin.natAdd Tini t₂) : Fin (Tini + N + 1)) =
        Fin.natAdd Tini (Fin.castSucc t₂) by ext; simp, lqrConcatState_natAdd, concatSeq_natAdd,
        lqrUnstackOutput_castSucc]; rfl
  have hlast_eq : lqrConcatState y_ini (lqrUnstackOutput y_bar) (Fin.last (Tini + N)) =
      y_bar ∘ Sum.inr := by
    ext i; rw [show (Fin.last (Tini + N) : Fin (Tini + N + 1)) = Fin.natAdd Tini (Fin.last N) by
      ext; simp, lqrConcatState_natAdd, lqrUnstackOutput_last]; rfl
  have hstep_s₀ : ∀ x_init : Fin n → ℝ,
      ltiState A B x_init (extendFinSeq (concatSeq u_ini u)) (Tini + N) =
        A *ᵥ ltiState A B x_init (extendFinSeq (concatSeq u_ini u)) s₀.1 +
          B *ᵥ extendFinSeq (concatSeq u_ini u) s₀.1 := fun x_init ↦
    (congrArg (ltiState A B x_init (extendFinSeq (concatSeq u_ini u)))
      (show Tini + N = s₀.1 + 1 by dsimp [s₀]; omega)).trans (ltiState_succ A B x_init _ s₀.1)
  have hterm_of_hoff : ∀ (g : Fin (T - (Tini + N) + 1) → ℝ) (x_init : Fin n → ℝ),
      offlineDataMatrix Tini N T hLT u_d y_init *ᵥ g = splitStack u_ini y_ini u y_mid →
      (∀ t : Fin (Tini + N),
        concatSeq y_ini y_mid t = ltiState A B x_init (extendFinSeq (concatSeq u_ini u)) t) →
      (fun i ↦ (lqrHankelYfBar Tini N T hLT y_d *ᵥ g) (Sum.inr i)) =
        ltiState A B x_init (extendFinSeq (concatSeq u_ini u)) (Tini + N) := by
    intro g x_init hoff hx_init
    have hio := (offlineDataMatrix_mulVec_eq hLT u_d y_init u_ini y_ini u y_mid g).mp hoff
    have hterm := lqrHankelYfBar_inr_mulVec_eq hTraj hPos hLT g
    dsimp only at hterm; rw [hio] at hterm
    rw [hterm, show (fun i ↦ stackIO (concatSeq u_ini u) (concatSeq y_ini y_mid) (s₀, Sum.inr i)) =
      ltiState A B x_init (extendFinSeq (concatSeq u_ini u)) s₀.1 from hx_init s₀,
      show (fun a ↦ stackIO (concatSeq u_ini u) (concatSeq y_ini y_mid) (s₀, Sum.inl a)) =
      extendFinSeq (concatSeq u_ini u) s₀.1 from (extendFinSeq_coe (concatSeq u_ini u) s₀).symm,
      ← hstep_s₀ x_init]
  simp_rw [lqrOfflineDataMatrix_mulVec_iff]; constructor
  · rintro ⟨g, hoff, hbar⟩
    obtain ⟨x_init, hx_out⟩ := isLTITrajectory_iff.mp
      ((offlineDataMatrix_representation_iff (isObservable_one A) hTraj_init hLag hLT hPE_init
        u_ini y_ini u y_mid).mp ⟨g, hoff⟩)
    have hx_init : ∀ t : Fin (Tini + N),
        concatSeq y_ini y_mid t = ltiState A B x_init (extendFinSeq (concatSeq u_ini u)) t :=
      fun t ↦ (hx_out t).trans (ltiOutput_one_zero_eq_ltiState _ _ _ _ _)
    refine isLQRStateTrajectory_iff.mpr ⟨x_init, fun k ↦ Fin.lastCases ?_ (fun t ↦ ?_) k⟩
    · rw [hlast_eq, ← hbar, Fin.val_last, hterm_of_hoff g x_init hoff hx_init]
    · rw [hcast_eq t, hx_init t, Fin.val_castSucc]
  · intro hBeh; obtain ⟨x_init, hx_full⟩ := isLQRStateTrajectory_iff.mp hBeh
    have hx_init : ∀ t : Fin (Tini + N),
        concatSeq y_ini y_mid t = ltiState A B x_init (extendFinSeq (concatSeq u_ini u)) t :=
      fun t ↦ by rw [← hcast_eq t, hx_full (Fin.castSucc t), Fin.val_castSucc]
    obtain ⟨g, hoff⟩ := (offlineDataMatrix_representation_iff (isObservable_one A) hTraj_init
      hLag hLT hPE_init u_ini y_ini u y_mid).mpr (isLTITrajectory_iff.mpr ⟨x_init, fun t ↦ by
        rw [ltiOutput_one_zero_eq_ltiState, hx_init t]⟩)
    refine ⟨g, hoff, (hterm_of_hoff g x_init hoff hx_init).trans ?_⟩
    have hlast := hx_full (Fin.last (Tini + N)); rwa [hlast_eq, Fin.val_last, eq_comm] at hlast

/-! ### 4. Data-Enabled LQR, Moore–Penrose Terminal Predictor, and Simplified KKT -/

/-- Data-enabled finite-horizon LQR cost $\bar{y}^T \mathrm{diag}(\mathcal{Q}, H) \bar{y} +
u^T \mathcal{R} u$. -/
def dataEnabledLQRCost {N n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin N × Fin m → ℝ)
    (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) : ℝ :=
  dotProduct y_bar (lqrBlockDiagWeight N Q H *ᵥ y_bar) + dotProduct u (blockDiagWeight N R *ᵥ u)

theorem dataEnabledLQRCost_def {N n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin N × Fin m → ℝ)
    (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) :
    dataEnabledLQRCost Q H R u y_bar = dotProduct y_bar (lqrBlockDiagWeight N Q H *ᵥ y_bar) +
      dotProduct u (blockDiagWeight N R *ᵥ u) := by rfl

theorem dataEnabledLQRCost_lqrStackOutput {N n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin N → Fin m → ℝ) (y : Fin (N + 1) → Fin n → ℝ) :
    dataEnabledLQRCost Q H R (stackSeq u) (lqrStackOutput y) = forwardLQRCost Q H R u y := by
  rw [dataEnabledLQRCost_def, dotProduct_lqrBlockDiagWeight_mulVec]
  have hl : lqrStackOutput y ∘ Sum.inl = stackSeq (fun k : Fin N ↦ y (Fin.castSucc k)) := rfl
  have hr : lqrStackOutput y ∘ Sum.inr = y (Fin.last N) := rfl
  rw [hl, hr, dotProduct_blockDiagWeight_stackSeq, dotProduct_blockDiagWeight_stackSeq,
    forwardLQRCost_def, Finset.sum_add_distrib]; ring

theorem dataEnabledLQRCost_eq_forwardLQRCost {N n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin N × Fin m → ℝ)
    (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) :
    dataEnabledLQRCost Q H R u y_bar =
      forwardLQRCost Q H R (unstackSeq u) (lqrUnstackOutput y_bar) := by
  rw [← dataEnabledLQRCost_lqrStackOutput, stackSeq_unstackSeq, lqrStackOutput_lqrUnstackOutput]

/-- Optimality predicate for the data-enabled finite-horizon LQR problem with terminal state weight
$H$ using `lqrOfflineDataMatrix`. -/
def IsDataEnabledLQROptimal {Tini N T n m : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ)
    (Q H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u_ini : Fin Tini × Fin m → ℝ) (y_ini : Fin Tini × Fin n → ℝ)
    (g : Fin (T - (Tini + N) + 1) → ℝ)
    (u : Fin N × Fin m → ℝ) (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) : Prop :=
  lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g =
      lqrSplitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) y_bar ∧
    ∀ (g' : Fin (T - (Tini + N) + 1) → ℝ) (u' : Fin N × Fin m → ℝ)
      (y_bar' : (Fin N × Fin n) ⊕ Fin n → ℝ),
      lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g' =
          lqrSplitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u') y_bar' →
        dataEnabledLQRCost Q H R u y_bar ≤ dataEnabledLQRCost Q H R u' y_bar'

theorem isDataEnabledLQROptimal_def {Tini N T n m : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ)
    (Q H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u_ini : Fin Tini × Fin m → ℝ) (y_ini : Fin Tini × Fin n → ℝ)
    (g : Fin (T - (Tini + N) + 1) → ℝ)
    (u : Fin N × Fin m → ℝ) (y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ) :
    IsDataEnabledLQROptimal hLT u_d y_d Q H R u_ini y_ini g u y_bar =
      (lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g =
          lqrSplitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) y_bar ∧
        ∀ (g' : Fin (T - (Tini + N) + 1) → ℝ) (u' : Fin N × Fin m → ℝ)
          (y_bar' : (Fin N × Fin n) ⊕ Fin n → ℝ),
          lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g' =
              lqrSplitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u') y_bar' →
            dataEnabledLQRCost Q H R u y_bar ≤ dataEnabledLQRCost Q H R u' y_bar') := by rfl

@[simp, grind =] theorem isDataEnabledLQROptimal_iff {Tini N T n m : ℕ} {hLT : Tini + N ≤ T}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin (T + 1) → Fin n → ℝ}
    {Q H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {u_ini : Fin Tini × Fin m → ℝ} {y_ini : Fin Tini × Fin n → ℝ}
    {g : Fin (T - (Tini + N) + 1) → ℝ}
    {u : Fin N × Fin m → ℝ} {y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ} :
    IsDataEnabledLQROptimal hLT u_d y_d Q H R u_ini y_ini g u y_bar ↔
      lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g =
          lqrSplitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) y_bar ∧
        ∀ (g' : Fin (T - (Tini + N) + 1) → ℝ) (u' : Fin N × Fin m → ℝ)
          (y_bar' : (Fin N × Fin n) ⊕ Fin n → ℝ),
          lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g' =
              lqrSplitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u') y_bar' →
            dataEnabledLQRCost Q H R u y_bar ≤ dataEnabledLQRCost Q H R u' y_bar' := by rfl

private theorem eq_initialState_of_lqrPrefix {n m Tini N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hTini : 1 ≤ Tini) {x_bar x_init : Fin n → ℝ}
    {u_o : Fin (Tini + N) → Fin m → ℝ} {y_o : Fin (Tini + N + 1) → Fin n → ℝ}
    (hy_o : ∀ k : Fin (Tini + N + 1), y_o k = ltiState A B x_bar (extendFinSeq u_o) k)
    {u' : Fin N → Fin m → ℝ} {y' : Fin (N + 1) → Fin n → ℝ}
    (hy_init : ∀ k : Fin (Tini + N + 1),
      lqrConcatState (lqrPrefixState y_o) y' k =
        ltiState A B x_init (extendFinSeq (concatSeq (prefixSeq u_o) u')) k) :
    x_init = x_bar := by
  let t₀ : Fin Tini := ⟨0, hTini⟩
  have h1 := hy_init (Fin.castAdd (N + 1) t₀); have h0 := hy_o (Fin.castAdd (N + 1) t₀)
  rw [lqrConcatState_castAdd, lqrPrefixState_apply, Fin.val_castAdd] at h1
  rw [Fin.val_castAdd] at h0
  change _ = ltiState A B x_init _ 0 at h1; change _ = ltiState A B x_bar _ 0 at h0
  rw [ltiState_zero] at h1 h0; exact h1.symm.trans h0

/-- Optimality transfer from model-based forward LQR to data-enabled LQR. -/
theorem dataEnabledLQROptimal_of_forwardLQROptimal {n m Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin (T + 1) → Fin n → ℝ}
    (hTraj : IsLQRStateTrajectory A B T u_d y_d)
    (hTini : 1 ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (lqrOfflineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {Q H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {x_bar : Fin n → ℝ}
    {u_o : Fin (Tini + N) → Fin m → ℝ} {y_o : Fin (Tini + N + 1) → Fin n → ℝ}
    (hOpt : IsForwardLQROptimal A B Q H R x_bar u_o y_o) :
    ∃ g_star : Fin (T - (Tini + N) + 1) → ℝ,
      IsDataEnabledLQROptimal hLT u_d y_d Q H R
        (stackSeq (prefixSeq u_o)) (stackSeq (lqrPrefixState y_o)) g_star
        (stackSeq (suffixSeq u_o)) (lqrStackOutput (lqrSuffixState y_o)) := by
  rw [isForwardLQROptimal_iff] at hOpt
  have hTraj_o : IsLQRStateTrajectory A B (Tini + N)
      (concatSeq (prefixSeq u_o) (suffixSeq u_o))
      (lqrConcatState (lqrPrefixState y_o)
        (lqrUnstackOutput (lqrStackOutput (lqrSuffixState y_o)))) := by
    rw [concatSeq_prefixSeq_suffixSeq, lqrUnstackOutput_lqrStackOutput,
      lqrConcatState_lqrPrefixState_lqrSuffixState]
    exact isLQRStateTrajectory_iff.mpr ⟨x_bar, hOpt.1⟩
  obtain ⟨g_star, hg_star⟩ := (lqrOfflineDataMatrix_representation_iff hTraj hTini hLT hPE
    (prefixSeq u_o) (lqrPrefixState y_o) (suffixSeq u_o)
    (lqrStackOutput (lqrSuffixState y_o))).mpr hTraj_o
  refine ⟨g_star, isDataEnabledLQROptimal_iff.mpr ⟨by simpa [unstackSeq_stackSeq] using hg_star,
    fun g' u' y_bar' hg' ↦ ?_⟩⟩
  obtain ⟨x_init, hy_init⟩ := isLQRStateTrajectory_iff.mp
    ((lqrOfflineDataMatrix_representation_iff hTraj hTini hLT hPE
      (prefixSeq u_o) (lqrPrefixState y_o) (unstackSeq u') y_bar').mp
      ⟨g', by simpa [unstackSeq_stackSeq] using hg'⟩)
  have hx_eq : x_init = x_bar := eq_initialState_of_lqrPrefix hTini hOpt.1 hy_init
  subst hx_eq
  have hbound := hOpt.2 (concatSeq (prefixSeq u_o) (unstackSeq u'))
  rw [← funext hy_init, forwardLQRCost_lqrConcatState] at hbound
  conv_lhs at hbound =>
    rw [← concatSeq_prefixSeq_suffixSeq u_o, ← lqrConcatState_lqrPrefixState_lqrSuffixState y_o,
      forwardLQRCost_lqrConcatState]
  rw [dataEnabledLQRCost_lqrStackOutput, dataEnabledLQRCost_eq_forwardLQRCost]; linarith

/-- Uniqueness of the optimal suffix `(u, y_bar)` in data-enabled LQR when $Q \succeq 0$,
$H \succeq 0$, and $R \succ 0$. -/
theorem eq_suffix_of_dataEnabledLQROptimal {n m Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin (T + 1) → Fin n → ℝ}
    (hTraj : IsLQRStateTrajectory A B T u_d y_d)
    (hTini : 1 ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (lqrOfflineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {Q H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hH : H.PosSemidef) (hR : R.PosDef) {x_bar : Fin n → ℝ}
    {u_o : Fin (Tini + N) → Fin m → ℝ} {y_o : Fin (Tini + N + 1) → Fin n → ℝ}
    (hOpt : IsForwardLQROptimal A B Q H R x_bar u_o y_o)
    {g : Fin (T - (Tini + N) + 1) → ℝ}
    {u : Fin N × Fin m → ℝ} {y_bar : (Fin N × Fin n) ⊕ Fin n → ℝ}
    (hOpt1 : IsDataEnabledLQROptimal hLT u_d y_d Q H R
      (stackSeq (prefixSeq u_o)) (stackSeq (lqrPrefixState y_o)) g u y_bar) :
    u = stackSeq (suffixSeq u_o) ∧ y_bar = lqrStackOutput (lqrSuffixState y_o) := by
  obtain ⟨g_star, hg_star⟩ := dataEnabledLQROptimal_of_forwardLQROptimal hTraj hTini hLT hPE hOpt
  rw [isDataEnabledLQROptimal_iff] at hOpt1 hg_star
  have hOpt' := isForwardLQROptimal_iff.mp hOpt
  obtain ⟨x_init, hy_init⟩ := isLQRStateTrajectory_iff.mp
    ((lqrOfflineDataMatrix_representation_iff hTraj hTini hLT hPE
      (prefixSeq u_o) (lqrPrefixState y_o) (unstackSeq u) y_bar).mp
      ⟨g, by simpa [unstackSeq_stackSeq] using hOpt1.1⟩)
  have hx_eq : x_init = x_bar := eq_initialState_of_lqrPrefix hTini hOpt'.1 hy_init
  subst hx_eq
  have heq_de : dataEnabledLQRCost Q H R u y_bar =
      dataEnabledLQRCost Q H R (stackSeq (suffixSeq u_o)) (lqrStackOutput (lqrSuffixState y_o)) :=
    le_antisymm (hOpt1.2 g_star _ _ (by simpa [unstackSeq_stackSeq] using hg_star.1))
      (hg_star.2 g u y_bar (by simpa [unstackSeq_stackSeq] using hOpt1.1))
  rw [dataEnabledLQRCost_eq_forwardLQRCost, dataEnabledLQRCost_lqrStackOutput] at heq_de
  have hcand_opt : IsForwardLQROptimal A B Q H R x_init
      (concatSeq (prefixSeq u_o) (unstackSeq u))
      (lqrConcatState (lqrPrefixState y_o) (lqrUnstackOutput y_bar)) :=
    isForwardLQROptimal_iff.mpr ⟨hy_init, fun u' ↦ by
      rw [forwardLQRCost_lqrConcatState, heq_de, ← forwardLQRCost_lqrConcatState,
        concatSeq_prefixSeq_suffixSeq, lqrConcatState_lqrPrefixState_lqrSuffixState]
      exact hOpt'.2 u'⟩
  obtain ⟨_, _, hp_uniq⟩ := existsUnique_forwardLQROptimal A B hQ hH hR x_init
  have hpair_eq := (hp_uniq (concatSeq (prefixSeq u_o) (unstackSeq u),
      lqrConcatState (lqrPrefixState y_o) (lqrUnstackOutput y_bar)) hcand_opt).trans
    (hp_uniq (u_o, y_o) hOpt).symm
  have hu := congrArg suffixSeq (congrArg Prod.fst hpair_eq)
  have hy := congrArg lqrSuffixState (congrArg Prod.snd hpair_eq)
  rw [suffixSeq_concatSeq] at hu; rw [lqrSuffixState_lqrConcatState] at hy
  exact ⟨by rw [← stackSeq_unstackSeq u, hu], by rw [← lqrStackOutput_lqrUnstackOutput y_bar, hy]⟩

/-- Full Moore–Penrose terminal-state-output predictor matrix
$\bar{K} = \bar{Y}_f \mathrm{col}(U_p, Y_p, U_f)^{\dagger}$. -/
noncomputable def lqrPredictorMatrix {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) :
    Matrix ((Fin N × Fin n) ⊕ Fin n)
      (((Fin Tini × Fin m) ⊕ (Fin Tini × Fin n)) ⊕ (Fin N × Fin m)) ℝ :=
  lqrHankelYfBar Tini N T hLT y_d *
    matrixMoorePenrose
      (hankelPastFutureInput Tini N T hLT u_d (fun k : Fin T ↦ y_d (Fin.castSucc k)))
theorem lqrPredictorMatrix_def {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) :
    lqrPredictorMatrix Tini N T hLT u_d y_d = lqrHankelYfBar Tini N T hLT y_d *
      matrixMoorePenrose
        (hankelPastFutureInput Tini N T hLT u_d (fun k : Fin T ↦ y_d (Fin.castSucc k))) := by rfl
@[simp, grind =] theorem lqrPredictorMatrix_apply {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) (r : (Fin N × Fin n) ⊕ Fin n)
    (c : ((Fin Tini × Fin m) ⊕ (Fin Tini × Fin n)) ⊕ (Fin N × Fin m)) :
    lqrPredictorMatrix Tini N T hLT u_d y_d r c = (lqrHankelYfBar Tini N T hLT y_d *
      matrixMoorePenrose
        (hankelPastFutureInput Tini N T hLT u_d (fun k : Fin T ↦ y_d (Fin.castSucc k)))) r c := by
  rfl

/-- Past-trajectory block $\bar{K}_p$ of $\bar{K} = [\bar{K}_p \mid \bar{K}_f]$. -/
noncomputable def lqrPredictorKp {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) :
    Matrix ((Fin N × Fin n) ⊕ Fin n) ((Fin Tini × Fin m) ⊕ (Fin Tini × Fin n)) ℝ :=
  fun r c ↦ lqrPredictorMatrix Tini N T hLT u_d y_d r (Sum.inl c)
theorem lqrPredictorKp_def {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) :
    lqrPredictorKp Tini N T hLT u_d y_d =
      fun r c ↦ lqrPredictorMatrix Tini N T hLT u_d y_d r (Sum.inl c) := by rfl
@[simp, grind =] theorem lqrPredictorKp_apply {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ)
    (r : (Fin N × Fin n) ⊕ Fin n) (c : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin n)) :
    lqrPredictorKp Tini N T hLT u_d y_d r c =
      lqrPredictorMatrix Tini N T hLT u_d y_d r (Sum.inl c) := by rfl

/-- Future-input block $\bar{K}_f$ of $\bar{K} = [\bar{K}_p \mid \bar{K}_f]$. -/
noncomputable def lqrPredictorKf {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) :
    Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ :=
  fun r c ↦ lqrPredictorMatrix Tini N T hLT u_d y_d r (Sum.inr c)
theorem lqrPredictorKf_def {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ) :
    lqrPredictorKf Tini N T hLT u_d y_d =
      fun r c ↦ lqrPredictorMatrix Tini N T hLT u_d y_d r (Sum.inr c) := by rfl
@[simp, grind =] theorem lqrPredictorKf_apply {n m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ)
    (r : (Fin N × Fin n) ⊕ Fin n) (c : Fin N × Fin m) :
    lqrPredictorKf Tini N T hLT u_d y_d r c =
      lqrPredictorMatrix Tini N T hLT u_d y_d r (Sum.inr c) := by rfl

/-- Linear extended state/output predictor $\bar{y}^{\mathrm{es}} = \bar{K}_p z_{\mathrm{ini}} +
\bar{K}_f u$. -/
def lqrPredictedOutput {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : (Fin N × Fin n) ⊕ Fin n → ℝ :=
  K_p *ᵥ z_ini + K_f *ᵥ u
theorem lqrPredictedOutput_def {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    lqrPredictedOutput K_p K_f z_ini u = K_p *ᵥ z_ini + K_f *ᵥ u := by rfl
@[simp, grind =] theorem lqrPredictedOutput_apply {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) (r : (Fin N × Fin n) ⊕ Fin n) :
    lqrPredictedOutput K_p K_f z_ini u r = (K_p *ᵥ z_ini) r + (K_f *ᵥ u) r := by rfl
theorem lqrPredictorMatrix_mulVec_sumElim {n m Tini N T : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin (T + 1) → Fin n → ℝ)
    (z_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin n) → ℝ) (u : Fin N × Fin m → ℝ) :
    lqrPredictorMatrix Tini N T hLT u_d y_d *ᵥ Sum.elim z_ini u =
      lqrPredictedOutput (lqrPredictorKp Tini N T hLT u_d y_d)
        (lqrPredictorKf Tini N T hLT u_d y_d) z_ini u := by
  ext r; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Exact terminal-state-output prediction and minimum-norm property of the Moore–Penrose weight
vector on valid initial LQR state prefixes of length $T_{\mathrm{ini}} \ge 1$. -/
theorem lqrPredictedOutput_eq_ltiState_and_minNorm {n m Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin (T + 1) → Fin n → ℝ}
    (hTraj : IsLQRStateTrajectory A B T u_d y_d)
    (hTini : 1 ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (lqrOfflineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {x₀ : Fin n → ℝ} {u_ini : Fin Tini → Fin m → ℝ} {y_ini : Fin Tini → Fin n → ℝ}
    (hIni : ∀ t : Fin Tini, y_ini t = ltiState A B x₀ (extendFinSeq u_ini) t)
    (u : Fin N × Fin m → ℝ) :
    let g₀ := matrixMoorePenrose
      (hankelPastFutureInput Tini N T hLT u_d (fun k : Fin T ↦ y_d (Fin.castSucc k))) *ᵥ
        Sum.elim (stackInitIO u_ini y_ini) u
    let y_es := lqrPredictedOutput (lqrPredictorKp Tini N T hLT u_d y_d)
      (lqrPredictorKf Tini N T hLT u_d y_d) (stackInitIO u_ini y_ini) u
    lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g₀ =
        lqrSplitStack u_ini y_ini (unstackSeq u) y_es ∧
      (∀ k : Fin (N + 1),
        lqrUnstackOutput y_es k =
          ltiState A B x₀ (extendFinSeq (concatSeq u_ini (unstackSeq u))) (Fin.natAdd Tini k)) ∧
      ∀ (g : Fin (T - (Tini + N) + 1) → ℝ) (y_bar' : (Fin N × Fin n) ⊕ Fin n → ℝ),
        lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g =
            lqrSplitStack u_ini y_ini (unstackSeq u) y_bar' →
          y_bar' = y_es ∧ ‖WithLp.toLp 2 g₀‖ ≤ ‖WithLp.toLp 2 g‖ := by
  intro g₀ y_es
  let y_true : Fin (N + 1) → Fin n → ℝ := fun k ↦
    ltiState A B x₀ (extendFinSeq (concatSeq u_ini (unstackSeq u))) (Fin.natAdd Tini k)
  have hFull_true : ∀ k : Fin (Tini + N + 1),
      lqrConcatState y_ini y_true k =
        ltiState A B x₀ (extendFinSeq (concatSeq u_ini (unstackSeq u))) k :=
    fin_add_one_cases (fun t ↦ by
      rw [lqrConcatState_castAdd, hIni t, Fin.val_castAdd, ltiState_def, ltiState_def]
      exact Matrix.controlTrajectory_congr fun r hr ↦
        (extendFinSeq_concatSeq_of_lt u_ini (unstackSeq u) (lt_of_lt_of_le hr t.isLt.le)).symm)
      (fun s ↦ by simp [y_true])
  obtain ⟨g₁, hg₁⟩ := (lqrOfflineDataMatrix_representation_iff hTraj hTini hLT hPE
    u_ini y_ini (unstackSeq u) (lqrStackOutput y_true)).mpr
    (isLQRStateTrajectory_iff.mpr ⟨x₀, by rwa [lqrUnstackOutput_lqrStackOutput]⟩)
  let M_pf := hankelPastFutureInput Tini N T hLT u_d (fun k : Fin T ↦ y_d (Fin.castSucc k))
  let b := Sum.elim (stackInitIO u_ini y_ini) u
  have hb_of : ∀ (g : Fin (T - (Tini + N) + 1) → ℝ) (yb : (Fin N × Fin n) ⊕ Fin n → ℝ),
      lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g =
        lqrSplitStack u_ini y_ini (unstackSeq u) yb → M_pf *ᵥ g = b := fun g yb hg ↦ by
    ext r; have hr := congrFun hg (Sum.inl r)
    rw [lqrOfflineDataMatrix_def, fromRows_lqrPastFuture_eq, Matrix.fromRows_mulVec,
      Sum.elim_inl] at hr
    rw [hr, lqrSplitStack_def, Sum.elim_inl, stackSeq_unstackSeq, ← stackInitIO_def]
  have hb_g₀ : M_pf *ᵥ g₀ = b := mulVec_matrixMoorePenrose_of_mem_range ⟨g₁, hb_of g₁ _ hg₁⟩
  have hy_g₀ : lqrHankelYfBar Tini N T hLT y_d *ᵥ g₀ = y_es := by
    dsimp only [y_es, g₀, b, M_pf]
    rw [← lqrPredictorMatrix_mulVec_sumElim hLT u_d y_d _ u, lqrPredictorMatrix_def,
      Matrix.mulVec_mulVec]
  have hoff_g₀ : lqrOfflineDataMatrix Tini N T hLT u_d y_d *ᵥ g₀ =
      lqrSplitStack u_ini y_ini (unstackSeq u) y_es := by
    rw [lqrOfflineDataMatrix_def, fromRows_lqrPastFuture_eq, Matrix.fromRows_mulVec]
    change Sum.elim (M_pf *ᵥ g₀) (lqrHankelYfBar Tini N T hLT y_d *ᵥ g₀) = _
    rw [hb_g₀, hy_g₀, lqrSplitStack_def, stackSeq_unstackSeq, ← stackInitIO_def]
  have hUniq : ∀ yb : (Fin N × Fin n) ⊕ Fin n → ℝ,
      IsLQRStateTrajectory A B (Tini + N) (concatSeq u_ini (unstackSeq u))
        (lqrConcatState y_ini (lqrUnstackOutput yb)) → yb = lqrStackOutput y_true := by
    intro yb hTr; obtain ⟨x₁, hx₁⟩ := isLQRStateTrajectory_iff.mp hTr
    have hx10 : x₁ = x₀ := by
      let t₀ : Fin Tini := ⟨0, hTini⟩
      have h1 := hx₁ (Fin.castAdd (N + 1) t₀); have h0 := hIni t₀
      rw [lqrConcatState_castAdd, Fin.val_castAdd] at h1
      change y_ini t₀ = ltiState A B x₁ _ 0 at h1; change y_ini t₀ = ltiState A B x₀ _ 0 at h0
      rw [ltiState_zero] at h1 h0; exact h1.symm.trans h0
    subst hx10
    rw [← lqrStackOutput_lqrUnstackOutput yb,
      show lqrUnstackOutput yb = y_true by
        ext k i; simpa [y_true] using congrFun (hx₁ (Fin.natAdd Tini k)) i]
  have hy_es_eq := hUniq y_es ((lqrOfflineDataMatrix_representation_iff hTraj hTini hLT hPE
    u_ini y_ini (unstackSeq u) y_es).mp ⟨g₀, hoff_g₀⟩)
  refine ⟨hoff_g₀, fun k ↦ by rw [hy_es_eq, lqrUnstackOutput_lqrStackOutput], fun g yb hg ↦ ?_⟩
  exact ⟨(hUniq yb ((lqrOfflineDataMatrix_representation_iff hTraj hTini hLT hPE
      u_ini y_ini (unstackSeq u) yb).mp ⟨g, hg⟩)).trans hy_es_eq.symm,
    norm_toLp_matrixMoorePenrose_mulVec_le (hb_of g yb hg)⟩

/-- Reduced LQR Hessian $\bar{K}_f^T \mathrm{diag}(\mathcal{Q}, H) \bar{K}_f + \mathcal{R}$. -/
def simplifiedLQRHessian {N n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  K_fᵀ * lqrBlockDiagWeight N Q H * K_f + blockDiagWeight N R
theorem simplifiedLQRHessian_def {N n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ) :
    simplifiedLQRHessian Q H R K_f =
      K_fᵀ * lqrBlockDiagWeight N Q H * K_f + blockDiagWeight N R := by rfl
@[simp, grind =] theorem simplifiedLQRHessian_apply {N n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ) (r c : Fin N × Fin m) :
    simplifiedLQRHessian Q H R K_f r c =
      (K_fᵀ * lqrBlockDiagWeight N Q H * K_f + blockDiagWeight N R) r c := by rfl
theorem isSymm_simplifiedLQRHessian {N n m : ℕ} {Q H : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (hH : H.IsSymm) (hR : R.IsSymm)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ) :
    (simplifiedLQRHessian Q H R K_f).IsSymm := by
  rw [simplifiedLQRHessian_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_lqrBlockDiagWeight N hQ hH).eq,
    (isSymm_blockDiagWeight N hR).eq, Matrix.mul_assoc]
theorem posDef_simplifiedLQRHessian {N n m : ℕ} {Q H : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hH : H.PosSemidef) (hR : R.PosDef)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ) :
    (simplifiedLQRHessian Q H R K_f).PosDef :=
  Matrix.PosDef.posSemidef_add
    (by simpa using (posSemidef_lqrBlockDiagWeight N hQ hH).conjTranspose_mul_mul_same K_f)
    (posDef_blockDiagWeight N hR)

/-- Simplified model-free LQR KKT stationarity residual
$(\bar{K}_f^T \mathrm{diag}(\mathcal{Q}, H) \bar{K}_f + \mathcal{R}) u +
\bar{K}_f^T \mathrm{diag}(\mathcal{Q}, H)^T \bar{K}_p z_{\mathrm{ini}}$. -/
def simplifiedLQRResidual {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (Q H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : Fin N × Fin m → ℝ :=
  simplifiedLQRHessian Q H R K_f *ᵥ u + (K_fᵀ * (lqrBlockDiagWeight N Q H)ᵀ * K_p) *ᵥ z_ini
theorem simplifiedLQRResidual_def {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (Q H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    simplifiedLQRResidual Q H R K_p K_f z_ini u = simplifiedLQRHessian Q H R K_f *ᵥ u +
      (K_fᵀ * (lqrBlockDiagWeight N Q H)ᵀ * K_p) *ᵥ z_ini := by rfl
@[simp, grind =] theorem simplifiedLQRResidual_apply {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (Q H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) (q : Fin N × Fin m) :
    simplifiedLQRResidual Q H R K_p K_f z_ini u q = (simplifiedLQRHessian Q H R K_f *ᵥ u) q +
      ((K_fᵀ * (lqrBlockDiagWeight N Q H)ᵀ * K_p) *ᵥ z_ini) q := by rfl

theorem simplifiedLQRResidual_of_isSymm {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    {Q H : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hH : H.IsSymm) (R : Matrix (Fin m) (Fin m) ℝ)
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    simplifiedLQRResidual Q H R K_p K_f z_ini u = blockDiagWeight N R *ᵥ u +
      K_fᵀ *ᵥ (lqrBlockDiagWeight N Q H *ᵥ lqrPredictedOutput K_p K_f z_ini u) := by
  rw [simplifiedLQRResidual_def, simplifiedLQRHessian_def,
    (isSymm_lqrBlockDiagWeight N hQ hH).eq, lqrPredictedOutput_def, Matrix.add_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; abel

private theorem lqrCost_pred_sub {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    {Q H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hH : H.IsSymm) (hR : R.IsSymm)
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u δ : Fin N × Fin m → ℝ) :
    dataEnabledLQRCost Q H R (u + δ) (lqrPredictedOutput K_p K_f z_ini (u + δ)) -
      dataEnabledLQRCost Q H R u (lqrPredictedOutput K_p K_f z_ini u) =
      dotProduct ((2 : ℝ) • simplifiedLQRResidual Q H R K_p K_f z_ini u) δ +
        dotProduct δ (simplifiedLQRHessian Q H R K_f *ᵥ δ) := by
  have hExp : ∀ v : Fin N × Fin m → ℝ,
      dataEnabledLQRCost Q H R v (lqrPredictedOutput K_p K_f z_ini v) =
        dotProduct z_ini ((K_pᵀ * lqrBlockDiagWeight N Q H * K_p) *ᵥ z_ini) +
          2 * dotProduct z_ini ((K_pᵀ * lqrBlockDiagWeight N Q H * K_f) *ᵥ v) +
          dotProduct v (simplifiedLQRHessian Q H R K_f *ᵥ v) := fun v ↦ by
    rw [dataEnabledLQRCost_def, lqrPredictedOutput_def, simplifiedLQRHessian_def]
    simp only [Matrix.mulVec_add, Matrix.add_mulVec, dotProduct_add, add_dotProduct,
      dotProduct_mulVec_quad_lqr]
    have hvz : dotProduct v ((K_fᵀ * lqrBlockDiagWeight N Q H * K_p) *ᵥ z_ini) =
        dotProduct z_ini ((K_pᵀ * lqrBlockDiagWeight N Q H * K_f) *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_lqrBlockDiagWeight N hQ hH).eq, Matrix.mul_assoc, dotProduct_comm]
    rw [hvz]; ring
  rw [hExp (u + δ), hExp u]
  have hlin : dotProduct z_ini ((K_pᵀ * lqrBlockDiagWeight N Q H * K_f) *ᵥ δ) =
      dotProduct ((K_fᵀ * (lqrBlockDiagWeight N Q H)ᵀ * K_p) *ᵥ z_ini) δ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, dotProduct_comm]
  have hq2 : dotProduct u (simplifiedLQRHessian Q H R K_f *ᵥ δ) =
      dotProduct (simplifiedLQRHessian Q H R K_f *ᵥ u) δ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_simplifiedLQRHessian hQ hH hR K_f).eq]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, simplifiedLQRResidual_def,
    smul_add, smul_dotProduct, smul_eq_mul]
  rw [hlin, dotProduct_comm δ (simplifiedLQRHessian Q H R K_f *ᵥ u), hq2]; ring

/-- Any optimal trajectory $(u^o, y^o)$ of the model-based forward LQR problem split at
$T_{\mathrm{ini}} \ge 1$ under generalized PE offline data satisfies the simplified model-free
LQR KKT equation. -/
theorem simplifiedLQRResidual_eq_zero_of_forwardLQROptimal {n m Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin (T + 1) → Fin n → ℝ}
    (hTraj : IsLQRStateTrajectory A B T u_d y_d)
    (hTini : 1 ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (lqrOfflineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {Q H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hH : H.IsSymm) (hR : R.IsSymm) {x_bar : Fin n → ℝ}
    {u_o : Fin (Tini + N) → Fin m → ℝ} {y_o : Fin (Tini + N + 1) → Fin n → ℝ}
    (hOpt : IsForwardLQROptimal A B Q H R x_bar u_o y_o) :
    simplifiedLQRResidual Q H R (lqrPredictorKp Tini N T hLT u_d y_d)
      (lqrPredictorKf Tini N T hLT u_d y_d)
      (stackInitIO (prefixSeq u_o) (lqrPrefixState y_o))
      (stackSeq (suffixSeq u_o)) = 0 := by
  have hOpt' := isForwardLQROptimal_iff.mp hOpt
  have hIni : ∀ t : Fin Tini,
      lqrPrefixState y_o t = ltiState A B x_bar (extendFinSeq (prefixSeq u_o)) t := fun t ↦ by
    rw [lqrPrefixState_apply, hOpt'.1 (Fin.castAdd (N + 1) t), Fin.val_castAdd,
      ltiState_def, ltiState_def]
    refine Matrix.controlTrajectory_congr fun s hs ↦ ?_
    have hsT : s < Tini := lt_of_lt_of_le hs t.isLt.le
    rw [extendFinSeq_of_lt _ (by omega), extendFinSeq_of_lt _ hsT, prefixSeq_def]; rfl
  obtain ⟨g_star, hg_star⟩ := dataEnabledLQROptimal_of_forwardLQROptimal hTraj hTini hLT hPE hOpt
  rw [isDataEnabledLQROptimal_iff] at hg_star
  let K_p := lqrPredictorKp Tini N T hLT u_d y_d
  let K_f := lqrPredictorKf Tini N T hLT u_d y_d
  let z_ini := stackInitIO (prefixSeq u_o) (lqrPrefixState y_o)
  obtain ⟨_, _, huniq_star⟩ := lqrPredictedOutput_eq_ltiState_and_minNorm hTraj hTini hLT hPE hIni
    (stackSeq (suffixSeq u_o))
  have hy_star := (huniq_star g_star (lqrStackOutput (lqrSuffixState y_o))
    (by simpa [unstackSeq_stackSeq] using hg_star.1)).1
  have hmin : ∀ u : Fin N × Fin m → ℝ,
      dataEnabledLQRCost Q H R (stackSeq (suffixSeq u_o))
          (lqrPredictedOutput K_p K_f z_ini (stackSeq (suffixSeq u_o))) ≤
        dataEnabledLQRCost Q H R u (lqrPredictedOutput K_p K_f z_ini u) := fun u ↦ by
    obtain ⟨hoff_u, _, _⟩ :=
      lqrPredictedOutput_eq_ltiState_and_minNorm hTraj hTini hLT hPE hIni u
    have hle := hg_star.2
      (matrixMoorePenrose
        (hankelPastFutureInput Tini N T hLT u_d (fun k : Fin T ↦ y_d (Fin.castSucc k))) *ᵥ
          Sum.elim z_ini u)
      u (lqrPredictedOutput K_p K_f z_ini u) (by simpa [unstackSeq_stackSeq] using hoff_u)
    rwa [hy_star] at hle
  set r := simplifiedLQRResidual Q H R K_p K_f z_ini (stackSeq (suffixSeq u_o))
  set c := dotProduct r (simplifiedLQRHessian Q H R K_f *ᵥ r)
  have hineq : ∀ t : ℝ, 0 ≤ -2 * t * dotProduct r r + t ^ 2 * c := fun t ↦ by
    have h0 := sub_nonneg.mpr (hmin (stackSeq (suffixSeq u_o) + (-t) • r))
    rw [lqrCost_pred_sub hQ hH hR K_p K_f z_ini (stackSeq (suffixSeq u_o)) ((-t) • r)] at h0
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h0; nlinarith
  refine dotProduct_self_eq_zero.mp (by_contra fun hne ↦ ?_)
  have hpos : 0 < dotProduct r r :=
    lt_of_le_of_ne (Finset.sum_nonneg fun q _ ↦ mul_self_nonneg (r q)) (Ne.symm hne)
  let t₀ : ℝ := dotProduct r r / (|c| + 1)
  have ht₀ : 0 < t₀ := div_pos hpos (by positivity)
  nlinarith [hineq t₀, mul_le_mul_of_nonneg_left (le_abs_self c) ht₀.le,
    div_mul_cancel₀ (dotProduct r r) (show |c| + 1 ≠ 0 by positivity)]

/-! ### 5. Kronecker–Duplication Regressor `lqrPhiMatrix` and $(Q, H, R)$ Identifiability -/

/-- Stacked half-vectorization $\mathrm{col}(\mathrm{vech}(Q), \mathrm{vech}(H),
\mathrm{vech}(R))$. -/
def lqrWeightVech {n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    (TauCeti.upperTriangle n ⊕ TauCeti.upperTriangle n) ⊕ TauCeti.upperTriangle m → ℝ :=
  Sum.elim (Sum.elim (matVech Q) (matVech H)) (matVech R)

theorem lqrWeightVech_def {n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    lqrWeightVech Q H R = Sum.elim (Sum.elim (matVech Q) (matVech H)) (matVech R) := by rfl

@[simp, grind =] theorem lqrWeightVech_inl_inl {n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (ij : TauCeti.upperTriangle n) :
    lqrWeightVech Q H R (Sum.inl (Sum.inl ij)) = matVech Q ij := by rfl

@[simp, grind =] theorem lqrWeightVech_inl_inr {n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (ij : TauCeti.upperTriangle n) :
    lqrWeightVech Q H R (Sum.inl (Sum.inr ij)) = matVech H ij := by rfl

@[simp, grind =] theorem lqrWeightVech_inr {n m : ℕ} (Q H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (ij : TauCeti.upperTriangle m) :
    lqrWeightVech Q H R (Sum.inr ij) = matVech R ij := by rfl

/-- Stage-state Kronecker regressor block $\Phi_Q = \sum_{i=0}^{N-1} (\bar{y}^{\mathrm{es}}_i)^T
\otimes \bar{K}_{f, i}^T$. -/
def lqrPhiQ {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : Matrix (Fin N × Fin m) (Fin n × Fin n) ℝ :=
  ∑ i : Fin N, rowVecKronecker (fun a ↦ lqrPredictedOutput K_p K_f z_ini u (Sum.inl (i, a)))
    (Matrix.of fun r j ↦ K_f (Sum.inl (i, j)) r)

theorem lqrPhiQ_def {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : lqrPhiQ K_p K_f z_ini u = ∑ i : Fin N,
      rowVecKronecker (fun a ↦ lqrPredictedOutput K_p K_f z_ini u (Sum.inl (i, a)))
        (Matrix.of fun r j ↦ K_f (Sum.inl (i, j)) r) := by rfl

/-- Terminal-state Kronecker regressor block $\Phi_H = (\bar{y}^{\mathrm{es}}_N)^T \otimes
\bar{K}_{f, N}^T$. -/
def lqrPhiH {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : Matrix (Fin N × Fin m) (Fin n × Fin n) ℝ :=
  rowVecKronecker (fun a ↦ lqrPredictedOutput K_p K_f z_ini u (Sum.inr a))
    (Matrix.of fun r j ↦ K_f (Sum.inr j) r)

theorem lqrPhiH_def {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : lqrPhiH K_p K_f z_ini u =
      rowVecKronecker (fun a ↦ lqrPredictedOutput K_p K_f z_ini u (Sum.inr a))
        (Matrix.of fun r j ↦ K_f (Sum.inr j) r) := by rfl

/-- Kronecker–duplication regressor matrix $\tilde{\Phi}_{\mathrm{LQR}} =
[\Phi_Q D_n \mid \Phi_H D_n \mid \Phi_u D_m]$ for stacked symmetric weights
$\mathrm{col}(\mathrm{vech}(Q), \mathrm{vech}(H), \mathrm{vech}(R))$. -/
def lqrPhiMatrix {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    Matrix (Fin N × Fin m)
      ((TauCeti.upperTriangle n ⊕ TauCeti.upperTriangle n) ⊕ TauCeti.upperTriangle m) ℝ :=
  Matrix.fromCols
    (Matrix.fromCols (lqrPhiQ K_p K_f z_ini u * duplicationMatrix n)
      (lqrPhiH K_p K_f z_ini u * duplicationMatrix n))
    (simplifiedPhiU u * duplicationMatrix m)

theorem lqrPhiMatrix_def {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) : lqrPhiMatrix K_p K_f z_ini u = Matrix.fromCols
      (Matrix.fromCols (lqrPhiQ K_p K_f z_ini u * duplicationMatrix n)
        (lqrPhiH K_p K_f z_ini u * duplicationMatrix n))
      (simplifiedPhiU u * duplicationMatrix m) := by rfl

private theorem lqrPhiQH_mulVec_matVec {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) (Q H : Matrix (Fin n) (Fin n) ℝ) :
    lqrPhiQ K_p K_f z_ini u *ᵥ matVec Q + lqrPhiH K_p K_f z_ini u *ᵥ matVec H =
      K_fᵀ *ᵥ (lqrBlockDiagWeight N Q H *ᵥ lqrPredictedOutput K_p K_f z_ini u) := by
  rw [lqrPhiQ_def, sum_rowVecKronecker_mulVec_matVec, lqrPhiH_def, rowVecKronecker_mulVec_matVec]
  ext r; simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.transpose_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, lqrBlockDiagWeight_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, blockDiagWeight_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have hsum : ∀ x : Fin N, (∑ y : Fin n, (if i = x then Q j y else 0) *
      lqrPredictedOutput K_p K_f z_ini u (Sum.inl (x, y))) =
      if i = x then ∑ y : Fin n, Q j y *
        lqrPredictedOutput K_p K_f z_ini u (Sum.inl (x, y)) else 0 := fun x ↦ by split_ifs <;> simp
  simp_rw [hsum]; simp

private theorem lqrPhiU_mulVec_matVec {N m : ℕ} (u : Fin N × Fin m → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : simplifiedPhiU u *ᵥ matVec R = blockDiagWeight N R *ᵥ u := by
  ext ⟨t, k⟩; simp only [Matrix.mulVec, dotProduct, simplifiedPhiU_apply, matVec_apply,
    Fintype.sum_prod_type, blockDiagWeight_apply]
  have h1 : ∀ j₁ : Fin m, (∑ j₂ : Fin m, (if k = j₂ then u (t, j₁) else 0) * R j₂ j₁) =
      R k j₁ * u (t, j₁) := fun j₁ ↦ by
    rw [Finset.sum_eq_single k]; · simp [mul_comm]
    · intro j₂ _ hj₂; simp [Ne.symm hj₂]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ k))
  have h2 : ∀ x : Fin N, (∑ y : Fin m, (if t = x then R k y else 0) * u (x, y)) =
      if t = x then ∑ y : Fin m, R k y * u (x, y) else 0 := fun x ↦ by split_ifs <;> simp
  simp_rw [h1, h2]; simp

/-- Exact regressor contraction identity $\tilde{\Phi}_{\mathrm{LQR}} \theta =
\mathrm{simplifiedLQRResidual}(Q(\theta), H(\theta), R(\theta))$ for every parameter vector
$\theta$. -/
theorem lqrPhiMatrix_mulVec {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ)
    (θ : (TauCeti.upperTriangle n ⊕ TauCeti.upperTriangle n) ⊕ TauCeti.upperTriangle m → ℝ) :
    lqrPhiMatrix K_p K_f z_ini u *ᵥ θ =
      simplifiedLQRResidual (symmOfVech ((θ ∘ Sum.inl) ∘ Sum.inl))
        (symmOfVech ((θ ∘ Sum.inl) ∘ Sum.inr)) (symmOfVech (θ ∘ Sum.inr)) K_p K_f z_ini u := by
  have hθ : θ = Sum.elim (Sum.elim ((θ ∘ Sum.inl) ∘ Sum.inl) ((θ ∘ Sum.inl) ∘ Sum.inr))
      (θ ∘ Sum.inr) := by ext ((x | x) | x) <;> rfl
  conv_lhs => rw [hθ]
  rw [lqrPhiMatrix_def, Matrix.fromCols_mulVec, Matrix.fromCols_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, duplicationMatrix_mulVec_eq_matVec_symmOfVech,
    duplicationMatrix_mulVec_eq_matVec_symmOfVech, duplicationMatrix_mulVec_eq_matVec_symmOfVech,
    ← hθ, lqrPhiQH_mulVec_matVec, lqrPhiU_mulVec_matVec,
    simplifiedLQRResidual_of_isSymm (isSymm_symmOfVech _) (isSymm_symmOfVech _), add_comm]

/-- Contraction identity $\tilde{\Phi}_{\mathrm{LQR}}
\mathrm{col}(\mathrm{vech}(Q), \mathrm{vech}(H), \mathrm{vech}(R)) =
\mathrm{simplifiedLQRResidual}\,Q\,H\,R$ for symmetric weighting matrices $(Q, H, R)$. -/
theorem lqrPhiMatrix_mulVec_lqrWeightVech {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    {Q H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hH : H.IsSymm) (hR : R.IsSymm)
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    lqrPhiMatrix K_p K_f z_ini u *ᵥ lqrWeightVech Q H R =
      simplifiedLQRResidual Q H R K_p K_f z_ini u := by
  rw [lqrPhiMatrix_mulVec,
    show (lqrWeightVech Q H R ∘ Sum.inl) ∘ Sum.inl = matVech Q from rfl,
    show (lqrWeightVech Q H R ∘ Sum.inl) ∘ Sum.inr = matVech H from rfl,
    show lqrWeightVech Q H R ∘ Sum.inr = matVech R from rfl,
    symmOfVech_matVech hQ, symmOfVech_matVech hH, symmOfVech_matVech hR]

/-- Equivalence between $\dim \ker(\tilde{\Phi}_{\mathrm{LQR}}) = 1$ and
$\mathrm{rank}(\tilde{\Phi}_{\mathrm{LQR}}) = n(n+1) + \frac{m(m+1)}{2} - 1$ for $0 < n + m$. -/
theorem finrank_ker_lqrPhiMatrix_eq_one_iff_rank {ι_ini : Type*} [Fintype ι_ini]
    {N n m : ℕ} (hnm : 0 < n + m)
    (K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ)
    (K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ) :
    Module.finrank ℝ (LinearMap.ker (lqrPhiMatrix K_p K_f z_ini u).mulVecLin) = 1 ↔
      (lqrPhiMatrix K_p K_f z_ini u).rank = (n * (n + 1) + m * (m + 1) / 2) - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (lqrPhiMatrix K_p K_f z_ini u).mulVecLin
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_sum, Fintype.card_sum,
    card_upperTriangle_eq, card_upperTriangle_eq] at hrn
  have h2n := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  have hpos : 1 ≤ n * (n + 1) + m * (m + 1) / 2 := by
    by_cases hn : 0 < n
    · have : 2 ≤ n * (n + 1) := by nlinarith
      omega
    · have : 2 ≤ m * (m + 1) := by nlinarith [show 0 < m by omega]
      omega
  set dn := n * (n + 1) / 2; set dm := m * (m + 1) / 2; omega

/-- Positive-definite scaling identifiability of LQR stage and terminal weighting matrices
$(Q, H, R)$ from the simplified model-free LQR KKT equation when
$\dim \ker(\tilde{\Phi}_{\mathrm{LQR}}) = 1$. -/
theorem lqr_identifiability {ι_ini : Type*} [Fintype ι_ini] {N n m : ℕ}
    {K_p : Matrix ((Fin N × Fin n) ⊕ Fin n) ι_ini ℝ}
    {K_f : Matrix ((Fin N × Fin n) ⊕ Fin n) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q Q' H H' : Matrix (Fin n) (Fin n) ℝ} {R R' : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hH : H.PosDef) (hR : R.PosDef)
    (hQ' : Q'.PosDef) (hH' : H'.PosDef) (hR' : R'.PosDef)
    (hRes : simplifiedLQRResidual Q H R K_p K_f z_ini u_tilde = 0)
    (hRes' : simplifiedLQRResidual Q' H' R' K_p K_f z_ini u_tilde = 0)
    (hKer : Module.finrank ℝ
      (LinearMap.ker (lqrPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1) :
    ∃ α : ℝ, 0 < α ∧ Q = α • Q' ∧ H = α • H' ∧ R = α • R' := by
  by_cases hnm : n + m = 0
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := ⟨by omega, by omega⟩
    exact ⟨1, one_pos, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hdiag : ∀ {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}, M.PosDef → ∀ i : Fin k, 0 < M i i := by
    intro k M hM i; let e : Fin k → ℝ := fun j ↦ if j = i then 1 else 0
    have hne : e ≠ 0 := fun h ↦ by have h0 := congrFun h i; simp [e] at h0
    simpa [e, Matrix.mulVec, dotProduct] using hM.dotProduct_mulVec_pos hne
  have hQs := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have hHs := Matrix.isHermitian_iff_isSymm.mp hH.1
  have hRs := Matrix.isHermitian_iff_isSymm.mp hR.1
  have hQ's := Matrix.isHermitian_iff_isSymm.mp hQ'.1
  have hH's := Matrix.isHermitian_iff_isSymm.mp hH'.1
  have hR's := Matrix.isHermitian_iff_isSymm.mp hR'.1
  let K := LinearMap.ker (lqrPhiMatrix K_p K_f z_ini u_tilde).mulVecLin
  have hθ_mem : lqrWeightVech Q H R ∈ K := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      lqrPhiMatrix_mulVec_lqrWeightVech hQs hHs hRs]; exact hRes
  have hθ'_mem : lqrWeightVech Q' H' R' ∈ K := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      lqrPhiMatrix_mulVec_lqrWeightVech hQ's hH's hR's]; exact hRes'
  have hθ'_ne : (⟨lqrWeightVech Q' H' R', hθ'_mem⟩ : K) ≠ 0 := by
    intro hzero; have hval : lqrWeightVech Q' H' R' = 0 := congrArg Subtype.val hzero
    by_cases hn : 0 < n
    · let i₀ : Fin n := ⟨0, hn⟩
      have hz := congrFun hval (Sum.inl (Sum.inl ⟨(i₀, i₀), le_rfl⟩))
      simp only [lqrWeightVech_inl_inl, matVech_apply, Pi.zero_apply] at hz
      linarith [hdiag hQ' i₀]
    · let j₀ : Fin m := ⟨0, by omega⟩
      have hz := congrFun hval (Sum.inr ⟨(j₀, j₀), le_rfl⟩)
      simp only [lqrWeightVech_inr, matVech_apply, Pi.zero_apply] at hz
      linarith [hdiag hR' j₀]
  have hspan_top : Submodule.span ℝ ({(⟨lqrWeightVech Q' H' R', hθ'_mem⟩ : K)} : Set K) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hθ'_ne).trans hKer.symm)
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
    (hspan_top ▸ (Submodule.mem_top : (⟨lqrWeightVech Q H R, hθ_mem⟩ : K) ∈ ⊤))
  have hθ_eq : lqrWeightVech Q H R = α • lqrWeightVech Q' H' R' := (congrArg Subtype.val hα).symm
  have hQ_eq : Q = α • Q' := by
    rw [← symmOfVech_matVech hQs, show matVech Q = matVech (α • Q') by
      ext ij; simpa [matVech_apply] using congrFun hθ_eq (Sum.inl (Sum.inl ij)),
      symmOfVech_matVech (hQ's.smul α)]
  have hH_eq : H = α • H' := by
    rw [← symmOfVech_matVech hHs, show matVech H = matVech (α • H') by
      ext ij; simpa [matVech_apply] using congrFun hθ_eq (Sum.inl (Sum.inr ij)),
      symmOfVech_matVech (hH's.smul α)]
  have hR_eq : R = α • R' := by
    rw [← symmOfVech_matVech hRs, show matVech R = matVech (α • R') by
      ext ij; simpa [matVech_apply] using congrFun hθ_eq (Sum.inr ij),
      symmOfVech_matVech (hR's.smul α)]
  have hα_pos : 0 < α := by
    by_cases hn : 0 < n
    · let i₀ : Fin n := ⟨0, hn⟩
      have h3 : Q i₀ i₀ = α * Q' i₀ i₀ := by rw [hQ_eq, Matrix.smul_apply, smul_eq_mul]
      nlinarith [hdiag hQ i₀, hdiag hQ' i₀]
    · let j₀ : Fin m := ⟨0, by omega⟩
      have h3 : R j₀ j₀ = α * R' j₀ j₀ := by rw [hR_eq, Matrix.smul_apply, smul_eq_mul]
      nlinarith [hdiag hR j₀, hdiag hR' j₀]
  exact ⟨α, hα_pos, hQ_eq, hH_eq, hR_eq⟩

end Papers.arxiv_2409_10884
