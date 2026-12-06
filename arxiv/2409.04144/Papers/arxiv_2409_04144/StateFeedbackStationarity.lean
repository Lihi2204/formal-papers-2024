module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongdan Li, Yawen Sun, Huanshui Zhang, "A
   General Method for Optimal Decentralized Control with Current State/Output Feedback
   Strategy", arXiv:2409.04144 (arXiv:2409.04144v1), https://arxiv.org/abs/2409.04144v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2409_04144.StateFeedback

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward Riccati Evaluation and Coupled Decentralized Stationarity

This module formalizes the backward Lyapunov–Riccati cost-to-go recursion, single-step quadratic
cost variation, and coupled matrix maximum-principle stationarity equations from Section 3.1 of
Hongdan Li, Yawen Sun, and Huanshui Zhang, *A General Method for Optimal Decentralized Control with
Current State/Output Feedback Strategy* (`arXiv:2409.04144v1`), under standard Lean axioms on
canonical Mathlib and PaperLib matrix carriers over $\mathbb{R}$, building on
`Papers.arxiv_2409_04144.StateFeedback`.

## Main declarations

- **Backward Riccati recursion and block sensitivity matrices**:
  - `Papers.arxiv_2409_04144.backwardRiccati`, `Papers.arxiv_2409_04144.upsilonMat`,
    `Papers.arxiv_2409_04144.mMat`,
    `Papers.arxiv_2409_04144.decentralizedCost_eq_backwardRiccati`.
  - `Papers.arxiv_2409_04144.toBlocks₁₁_upsilonMat`,
    `Papers.arxiv_2409_04144.toBlocks₁₂_upsilonMat`,
    `Papers.arxiv_2409_04144.toBlocks₂₁_upsilonMat`,
    `Papers.arxiv_2409_04144.toBlocks₂₂_upsilonMat`,
    `Papers.arxiv_2409_04144.toBlocks₁₁_mMat`,
    `Papers.arxiv_2409_04144.toBlocks₁₂_mMat`,
    `Papers.arxiv_2409_04144.toBlocks₂₁_mMat`,
    `Papers.arxiv_2409_04144.toBlocks₂₂_mMat`.
- **Coupled decentralized stationarity and Theorem 1**:
  - `Papers.arxiv_2409_04144.decentralizedStationarity₁`,
    `Papers.arxiv_2409_04144.decentralizedStationarity₂`,
    `Papers.arxiv_2409_04144.decentralizedCost_update_sub`.
  - `Papers.arxiv_2409_04144.theorem1_necessary_of_isStepOptimal`,
    `Papers.arxiv_2409_04144.theorem1_necessary_of_isOptimal`,
    `Papers.arxiv_2409_04144.theorem1_step_sufficient`,
    `Papers.arxiv_2409_04144.isStepOptimalDecentralizedGain_iff_stationarity`,
    `Papers.arxiv_2409_04144.isOptimalDecentralizedGain_zero_iff`,
    `Papers.arxiv_2409_04144.exists_stationarity_not_isOptimalDecentralizedGain`.

## Source correspondence

Compiled source `arXivdecentralized08.tex` (`arXiv:2409.04144v1`):
- Section 3.1, Theorem 1 and Eq.–:
  `backwardRiccati`, `upsilonMat`, `mMat`, `decentralizedCost_eq_backwardRiccati`,
  `theorem1_necessary_of_isOptimal`, `theorem1_necessary_of_isStepOptimal`,
  `theorem1_step_sufficient`, `isOptimalDecentralizedGain_zero_iff`, and multi-step counterexample
  `exists_stationarity_not_isOptimalDecentralizedGain`.

## Formalization Notes

1. **Section 3.1, Theorem 1** (`arXiv:2409.04144v1`, pp. 3–4): under $Q, R, P_{N+1} \succeq 0$,
   Eqs. (`3.1`)–(`3.2`) are first-order stationarity conditions that are necessary for global
   optimality (`theorem1_necessary_of_isOptimal`), both necessary and sufficient for single-step
   coordinate optimality at each stage $k \le N$ (`theorem1_step_sufficient`), and both necessary
   and sufficient for Problem 1 at horizon $N = 0$ (`isOptimalDecentralizedGain_zero_iff`), whereas
   for $N \ge 1$ bilinear coupling across stages allows non-globally-optimal stationary trajectories
   (`exists_stationarity_not_isOptimalDecentralizedGain`). Intermediate expanded lines in the
   printed proof of Theorem 1 also write $P_{12}(k+1)$ and $R_{12}$ in several transposed slots
   before simplifying to the block formulas (`3.1`)–(`3.2`); the block formulas themselves use the
   exact transposes (`toBlocks₁₁_upsilonMat`–`toBlocks₂₂_mMat`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2409_04144

/-! ### Private matrix, quadratic-form, and trace helpers -/

section PrivateHelpers

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma toBlocks₂₁_of_isSymm {n₁ n₂ : Type*} {S : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hS : S.IsSymm) : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
  ext i j
  simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using
    (congr_fun (congr_fun hS.eq (.inr i)) (.inl j)).symm

private lemma transpose_vecMulVec {n m : Type*} (v : n → ℝ) (w : m → ℝ) :
    (Matrix.vecMulVec v w)ᵀ = Matrix.vecMulVec w v := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_mulVec_left {m k n : Type*} [Fintype k]
    (W : Matrix m k ℝ) (v : k → ℝ) (a : n → ℝ) :
    Matrix.vecMulVec (W *ᵥ v) a = W * Matrix.vecMulVec v a := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
    mul_assoc]

private lemma vecMulVec_add_left {m n : Type*} (u v : m → ℝ) (a : n → ℝ) :
    Matrix.vecMulVec (u + v) a = Matrix.vecMulVec u a + Matrix.vecMulVec v a := by
  ext i j; simp [Matrix.vecMulVec_apply, add_mul]

private lemma dotProduct_mulVec_eq_trace_vecMulVec_mul_transpose {m n : Type*}
    [Fintype m] [Fintype n] (D : Matrix m n ℝ) (a : n → ℝ) (b : m → ℝ) :
    (D *ᵥ a) ⬝ᵥ b = (Matrix.vecMulVec b a * Dᵀ).trace := by
  rw [Matrix.trace_mul_comm]
  have htr : (Dᵀ * Matrix.vecMulVec b a).trace = a ⬝ᵥ (Dᵀ *ᵥ b) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma trace_mul_transpose_self_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (E : Matrix m n ℝ) : 0 ≤ (E * Eᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (E i j)

private lemma trace_mul_transpose_self_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (E : Matrix m n ℝ) : (E * Eᵀ).trace = 0 ↔ E = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at h
  have hrow : ∀ i ∈ Finset.univ, ∑ j : n, E i j * E i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (E i j)).mp h
  ext i j
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (E i k)).mp
    (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j))

private lemma eq_zero_of_nonneg_of_forall_quad {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ -2 * t * a + t ^ 2 * b) : a = 0 := by
  have hc : (b + 1) * (b + 1)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h1 := mul_nonneg (sq_nonneg (b + 1)) (h (a * (b + 1)⁻¹))
  have hid : (b + 1) ^ 2 * (-2 * (a * (b + 1)⁻¹) * a + (a * (b + 1)⁻¹) ^ 2 * b) =
      -(a ^ 2 * (b + 2)) := by
    calc
      (b + 1) ^ 2 * (-2 * (a * (b + 1)⁻¹) * a + (a * (b + 1)⁻¹) ^ 2 * b)
        = -2 * a ^ 2 * (b + 1) * ((b + 1) * (b + 1)⁻¹) +
            a ^ 2 * b * ((b + 1) * (b + 1)⁻¹) ^ 2 := by ring
      _ = -(a ^ 2 * (b + 2)) := by rw [hc]; ring
  rw [hid] at h1
  nlinarith

private lemma symm_quad_add_sub {n : Type*} [Fintype n] {S : Matrix n n ℝ} (hS : S.IsSymm)
    (v δ : n → ℝ) :
    (v + δ) ⬝ᵥ (S *ᵥ (v + δ)) - v ⬝ᵥ (S *ᵥ v) = 2 * (δ ⬝ᵥ (S *ᵥ v)) + δ ⬝ᵥ (S *ᵥ δ) := by
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    hS.dotProduct_mulVec_comm (x := v) (y := δ)]
  ring

end PrivateHelpers

/-! ### Backward Riccati recursion, single-step variation, and coupled stationarity -/

section StationarityAndRiccati

variable {n₁ n₂ m₁ m₂ : Type*}

/-- **Backward Lyapunov–Riccati matrix sequence** $P(k)$ along decentralized gain schedules
$(K_1, K_2)$ on horizon $N$: initialized at terminal value $P(N+1) = P_f$ (and $P(k) = P_f$ for
$k > N$) and satisfying
$P(k) = Q + K(k)^\top R K(k) + (A + B K(k))^\top P(k+1) (A + B K(k))$ for all $k \le N$. -/
@[expose] def backwardRiccati [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (N k : ℕ) :
    Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Nat.rec Pf
    (fun d Pnext ↦
      let j := N - d
      let Kj := decentralizedGain (K₁ j) (K₂ j)
      Q + Kjᵀ * R * Kj + (A + B * Kj)ᵀ * Pnext * (A + B * Kj))
    (N + 1 - k)

@[simp, grind =] lemma backwardRiccati_terminal [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (N : ℕ) :
    backwardRiccati A B Q R Pf K₁ K₂ N (N + 1) = Pf := by
  simp [backwardRiccati]

/-- For every `k > N`, `backwardRiccati` equals the terminal matrix `Pf`. -/
theorem backwardRiccati_of_lt [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) {N k : ℕ} (hk : N < k) :
    backwardRiccati A B Q R Pf K₁ K₂ N k = Pf := by
  have hsub : N + 1 - k = 0 := Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hk)
  rw [backwardRiccati, hsub]; rfl

/-- Backward recursion step for `backwardRiccati` at every stage `k ≤ N`. -/
theorem backwardRiccati_step [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) {N k : ℕ} (hk : k ≤ N) :
    backwardRiccati A B Q R Pf K₁ K₂ N k =
      Q + (decentralizedGain (K₁ k) (K₂ k))ᵀ * R * decentralizedGain (K₁ k) (K₂ k) +
        (A + B * decentralizedGain (K₁ k) (K₂ k))ᵀ *
          backwardRiccati A B Q R Pf K₁ K₂ N (k + 1) *
          (A + B * decentralizedGain (K₁ k) (K₂ k)) := by
  unfold backwardRiccati
  rw [Nat.succ_sub hk]
  dsimp only
  rw [Nat.sub_sub_self hk, ← Nat.succ_sub_succ_eq_sub N k]

/-- Piecewise recursive characterization of `backwardRiccati`. -/
theorem backwardRiccati_def [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (N k : ℕ) :
    backwardRiccati A B Q R Pf K₁ K₂ N k =
      if k ≤ N then
        Q + (decentralizedGain (K₁ k) (K₂ k))ᵀ * R * decentralizedGain (K₁ k) (K₂ k) +
          (A + B * decentralizedGain (K₁ k) (K₂ k))ᵀ *
            backwardRiccati A B Q R Pf K₁ K₂ N (k + 1) *
            (A + B * decentralizedGain (K₁ k) (K₂ k))
      else Pf := by
  split_ifs with hk
  · exact backwardRiccati_step A B Q R Pf K₁ K₂ hk
  · exact backwardRiccati_of_lt A B Q R Pf K₁ K₂ (Nat.lt_of_not_ge hk)

/-- Future-gain locality of `backwardRiccati`: at stage `k`, `P(k)` depends only on the feedback
gains at stages `j` satisfying `k ≤ j ≤ N`. -/
theorem backwardRiccati_congr [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) {K₁ K₁' : ℕ → Matrix m₁ n₁ ℝ}
    {K₂ K₂' : ℕ → Matrix m₂ n₂ ℝ} (N k : ℕ)
    (h₁ : ∀ j, k ≤ j → j ≤ N → K₁ j = K₁' j) (h₂ : ∀ j, k ≤ j → j ≤ N → K₂ j = K₂' j) :
    backwardRiccati A B Q R Pf K₁ K₂ N k = backwardRiccati A B Q R Pf K₁' K₂' N k := by
  unfold backwardRiccati
  have haux : ∀ d ≤ N + 1 - k,
      Nat.rec (motive := fun _ ↦ Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) Pf
          (fun d Pnext ↦
            let j := N - d
            let Kj := decentralizedGain (K₁ j) (K₂ j)
            Q + Kjᵀ * R * Kj + (A + B * Kj)ᵀ * Pnext * (A + B * Kj)) d =
        Nat.rec (motive := fun _ ↦ Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) Pf
          (fun d Pnext ↦
            let j := N - d
            let Kj := decentralizedGain (K₁' j) (K₂' j)
            Q + Kjᵀ * R * Kj + (A + B * Kj)ᵀ * Pnext * (A + B * Kj)) d := by
    intro d hd; induction d with
    | zero => rfl
    | succ d ih =>
      have hk_le : k ≤ N - d := by omega
      have hle_N : N - d ≤ N := Nat.sub_le N d
      dsimp only
      rw [h₁ (N - d) hk_le hle_N, h₂ (N - d) hk_le hle_N, ih (Nat.le_of_succ_le hd)]
  exact haux (N + 1 - k) le_rfl

/-- Symmetry of `backwardRiccati` at every stage when $Q$, $R$, and $P_f$ are symmetric. -/
theorem isSymm_backwardRiccati [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hPf : Pf.IsSymm)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (N k : ℕ) :
    (backwardRiccati A B Q R Pf K₁ K₂ N k).IsSymm := by
  unfold backwardRiccati; generalize N + 1 - k = d
  induction d with
  | zero => exact hPf
  | succ d ih =>
    dsimp only
    exact (hQ.add (isSymm_transpose_mul_mul _ hR)).add (isSymm_transpose_mul_mul _ ih)

/-- Positive semidefiniteness of `backwardRiccati` at every stage when $Q, R, P_f \succeq 0$. -/
theorem posSemidef_backwardRiccati [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (N k : ℕ) :
    (backwardRiccati A B Q R Pf K₁ K₂ N k).PosSemidef := by
  unfold backwardRiccati; generalize N + 1 - k = d
  induction d with
  | zero => exact hPf
  | succ d ih =>
    dsimp only
    exact (hQ.add (posSemidef_transpose_mul_mul _ hR)).add (posSemidef_transpose_mul_mul _ ih)

/-- Control-Hessian matrix $\Upsilon(B, R, P_{\mathrm{next}}) = R + B^\top P_{\mathrm{next}} B \in
M_m(\mathbb{R})$. -/
@[expose] def upsilonMat {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (Pnext : Matrix n n ℝ) : Matrix m m ℝ :=
  R + Bᵀ * Pnext * B

/-- Definitional formula for `upsilonMat`. -/
theorem upsilonMat_def {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (Pnext : Matrix n n ℝ) :
    upsilonMat B R Pnext = R + Bᵀ * Pnext * B := rfl

@[simp, grind =] lemma upsilonMat_apply {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (Pnext : Matrix n n ℝ) (i j : m) :
    upsilonMat B R Pnext i j = (R + Bᵀ * Pnext * B) i j := rfl

/-- `upsilonMat` agrees definitionally with `Matrix.lqrControlHessian`. -/
theorem upsilonMat_eq_lqrControlHessian {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (Pnext : Matrix n n ℝ) :
    upsilonMat B R Pnext = Matrix.lqrControlHessian B R Pnext := rfl

/-- Symmetry of `upsilonMat` when $R$ and $P_{\mathrm{next}}$ are symmetric. -/
theorem isSymm_upsilonMat {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {Pnext : Matrix n n ℝ}
    (hR : R.IsSymm) (hP : Pnext.IsSymm) : (upsilonMat B R Pnext).IsSymm :=
  hR.add (isSymm_transpose_mul_mul B hP)

/-- Positive semidefiniteness of `upsilonMat` when $R \succeq 0$ and $P_{\mathrm{next}} \succeq
0$. -/
theorem posSemidef_upsilonMat {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {Pnext : Matrix n n ℝ}
    (hR : R.PosSemidef) (hP : Pnext.PosSemidef) : (upsilonMat B R Pnext).PosSemidef :=
  hR.add (posSemidef_transpose_mul_mul B hP)

/-- Symmetry of $\Upsilon(k) = R + B^\top P(k+1) B$ along `backwardRiccati` when $Q, R, P_f \succeq
0$. -/
theorem isSymm_upsilonMat_backwardRiccati [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (N k : ℕ) :
    (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))).IsSymm :=
  isSymm_upsilonMat B hR.isHermitian.isSymm
    (isSymm_backwardRiccati A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hPf.isHermitian.isSymm K₁ K₂ N (k + 1))

/-- Positive semidefiniteness of $\Upsilon(k) = R + B^\top P(k+1) B$ along `backwardRiccati` when
$Q, R, P_f \succeq 0$. -/
theorem posSemidef_upsilonMat_backwardRiccati [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (N k : ℕ) :
    (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))).PosSemidef :=
  posSemidef_upsilonMat B hR (posSemidef_backwardRiccati A B hQ hR hPf K₁ K₂ N (k + 1))

/-- Off-diagonal transpose symmetry $\Upsilon_{21} = \Upsilon_{12}^\top$ when $R$ and
$P_{\mathrm{next}}$ are symmetric. -/
theorem toBlocks₂₁_upsilonMat [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hR : R.IsSymm) (hP : Pnext.IsSymm) :
    (upsilonMat B R Pnext).toBlocks₂₁ = (upsilonMat B R Pnext).toBlocks₁₂ᵀ :=
  toBlocks₂₁_of_isSymm (isSymm_upsilonMat B hR hP)

/-- Cross-coupling matrix $M(B, A, P_{\mathrm{next}}) = B^\top P_{\mathrm{next}} A \in
M_{m \times n}(\mathbb{R})$. -/
@[expose] def mMat {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) (A : Matrix n n ℝ) (Pnext : Matrix n n ℝ) : Matrix m n ℝ :=
  Bᵀ * Pnext * A

/-- Definitional formula for `mMat`. -/
theorem mMat_def {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) (A : Matrix n n ℝ) (Pnext : Matrix n n ℝ) :
    mMat B A Pnext = Bᵀ * Pnext * A := rfl

@[simp, grind =] lemma mMat_apply {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) (A : Matrix n n ℝ) (Pnext : Matrix n n ℝ) (i : m) (j : n) :
    mMat B A Pnext i j = (Bᵀ * Pnext * A) i j := rfl

private lemma upsilonMat_eq_fromBlocks_symm [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hP : Pnext.IsSymm) :
    upsilonMat B R Pnext =
      Matrix.fromBlocks R.toBlocks₁₁ R.toBlocks₁₂ R.toBlocks₂₁ R.toBlocks₂₂ +
        Matrix.fromBlocks B.toBlocks₁₁ᵀ B.toBlocks₂₁ᵀ B.toBlocks₁₂ᵀ B.toBlocks₂₂ᵀ *
          Matrix.fromBlocks Pnext.toBlocks₁₁ Pnext.toBlocks₁₂ Pnext.toBlocks₁₂ᵀ Pnext.toBlocks₂₂ *
          Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ := by
  rw [upsilonMat_def]
  conv_lhs =>
    rw [← Matrix.fromBlocks_toBlocks R, ← Matrix.fromBlocks_toBlocks B,
      ← Matrix.fromBlocks_toBlocks Pnext]
  rw [toBlocks₂₁_of_isSymm hP, Matrix.fromBlocks_transpose]

private lemma mMat_eq_fromBlocks_symm [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hP : Pnext.IsSymm) :
    mMat B A Pnext =
      Matrix.fromBlocks B.toBlocks₁₁ᵀ B.toBlocks₂₁ᵀ B.toBlocks₁₂ᵀ B.toBlocks₂₂ᵀ *
        Matrix.fromBlocks Pnext.toBlocks₁₁ Pnext.toBlocks₁₂ Pnext.toBlocks₁₂ᵀ Pnext.toBlocks₂₂ *
        Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ := by
  rw [mMat_def]
  conv_lhs =>
    rw [← Matrix.fromBlocks_toBlocks B, ← Matrix.fromBlocks_toBlocks Pnext,
      ← Matrix.fromBlocks_toBlocks A]
  rw [toBlocks₂₁_of_isSymm hP, Matrix.fromBlocks_transpose]

/-- Exact $(1, 1)$ block expansion of `upsilonMat` for symmetric $P_{\mathrm{next}}$. -/
theorem toBlocks₁₁_upsilonMat [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hP : Pnext.IsSymm) :
    (upsilonMat B R Pnext).toBlocks₁₁ =
      R.toBlocks₁₁ + B.toBlocks₁₁ᵀ * Pnext.toBlocks₁₁ * B.toBlocks₁₁ +
        B.toBlocks₂₁ᵀ * Pnext.toBlocks₁₂ᵀ * B.toBlocks₁₁ +
        B.toBlocks₁₁ᵀ * Pnext.toBlocks₁₂ * B.toBlocks₂₁ +
        B.toBlocks₂₁ᵀ * Pnext.toBlocks₂₂ * B.toBlocks₂₁ := by
  rw [upsilonMat_eq_fromBlocks_symm B R hP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.toBlocks_fromBlocks₁₁]
  simp only [Matrix.add_mul, add_assoc]

/-- Exact $(1, 2)$ block expansion of `upsilonMat` for symmetric $P_{\mathrm{next}}$. -/
theorem toBlocks₁₂_upsilonMat [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hP : Pnext.IsSymm) :
    (upsilonMat B R Pnext).toBlocks₁₂ =
      R.toBlocks₁₂ + B.toBlocks₁₁ᵀ * Pnext.toBlocks₁₁ * B.toBlocks₁₂ +
        B.toBlocks₂₁ᵀ * Pnext.toBlocks₁₂ᵀ * B.toBlocks₁₂ +
        B.toBlocks₁₁ᵀ * Pnext.toBlocks₁₂ * B.toBlocks₂₂ +
        B.toBlocks₂₁ᵀ * Pnext.toBlocks₂₂ * B.toBlocks₂₂ := by
  rw [upsilonMat_eq_fromBlocks_symm B R hP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.toBlocks_fromBlocks₁₂]
  simp only [Matrix.add_mul, add_assoc]

/-- Exact $(2, 2)$ block expansion of `upsilonMat` for symmetric $P_{\mathrm{next}}$. -/
theorem toBlocks₂₂_upsilonMat [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hP : Pnext.IsSymm) :
    (upsilonMat B R Pnext).toBlocks₂₂ =
      R.toBlocks₂₂ + B.toBlocks₁₂ᵀ * Pnext.toBlocks₁₁ * B.toBlocks₁₂ +
        B.toBlocks₂₂ᵀ * Pnext.toBlocks₁₂ᵀ * B.toBlocks₁₂ +
        B.toBlocks₁₂ᵀ * Pnext.toBlocks₁₂ * B.toBlocks₂₂ +
        B.toBlocks₂₂ᵀ * Pnext.toBlocks₂₂ * B.toBlocks₂₂ := by
  rw [upsilonMat_eq_fromBlocks_symm B R hP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.toBlocks_fromBlocks₂₂]
  simp only [Matrix.add_mul, add_assoc]

/-- Exact $(1, 1)$ block expansion of `mMat` for symmetric $P_{\mathrm{next}}$. -/
theorem toBlocks₁₁_mMat [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hP : Pnext.IsSymm) :
    (mMat B A Pnext).toBlocks₁₁ =
      B.toBlocks₁₁ᵀ * Pnext.toBlocks₁₁ * A.toBlocks₁₁ +
        B.toBlocks₂₁ᵀ * Pnext.toBlocks₁₂ᵀ * A.toBlocks₁₁ +
        B.toBlocks₁₁ᵀ * Pnext.toBlocks₁₂ * A.toBlocks₂₁ +
        B.toBlocks₂₁ᵀ * Pnext.toBlocks₂₂ * A.toBlocks₂₁ := by
  rw [mMat_eq_fromBlocks_symm B A hP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₁]
  simp only [Matrix.add_mul, add_assoc]

/-- Exact $(1, 2)$ block expansion of `mMat` for symmetric $P_{\mathrm{next}}$. -/
theorem toBlocks₁₂_mMat [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hP : Pnext.IsSymm) :
    (mMat B A Pnext).toBlocks₁₂ =
      B.toBlocks₁₁ᵀ * Pnext.toBlocks₁₁ * A.toBlocks₁₂ +
        B.toBlocks₂₁ᵀ * Pnext.toBlocks₁₂ᵀ * A.toBlocks₁₂ +
        B.toBlocks₁₁ᵀ * Pnext.toBlocks₁₂ * A.toBlocks₂₂ +
        B.toBlocks₂₁ᵀ * Pnext.toBlocks₂₂ * A.toBlocks₂₂ := by
  rw [mMat_eq_fromBlocks_symm B A hP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₂]
  simp only [Matrix.add_mul, add_assoc]

/-- Exact $(2, 1)$ block expansion of `mMat` for symmetric $P_{\mathrm{next}}$. -/
theorem toBlocks₂₁_mMat [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hP : Pnext.IsSymm) :
    (mMat B A Pnext).toBlocks₂₁ =
      B.toBlocks₁₂ᵀ * Pnext.toBlocks₁₁ * A.toBlocks₁₁ +
        B.toBlocks₂₂ᵀ * Pnext.toBlocks₁₂ᵀ * A.toBlocks₁₁ +
        B.toBlocks₁₂ᵀ * Pnext.toBlocks₁₂ * A.toBlocks₂₁ +
        B.toBlocks₂₂ᵀ * Pnext.toBlocks₂₂ * A.toBlocks₂₁ := by
  rw [mMat_eq_fromBlocks_symm B A hP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₂₁]
  simp only [Matrix.add_mul, add_assoc]

/-- Exact $(2, 2)$ block expansion of `mMat` for symmetric $P_{\mathrm{next}}$. -/
theorem toBlocks₂₂_mMat [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    {Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hP : Pnext.IsSymm) :
    (mMat B A Pnext).toBlocks₂₂ =
      B.toBlocks₁₂ᵀ * Pnext.toBlocks₁₁ * A.toBlocks₁₂ +
        B.toBlocks₂₂ᵀ * Pnext.toBlocks₁₂ᵀ * A.toBlocks₁₂ +
        B.toBlocks₁₂ᵀ * Pnext.toBlocks₁₂ * A.toBlocks₂₂ +
        B.toBlocks₂₂ᵀ * Pnext.toBlocks₂₂ * A.toBlocks₂₂ := by
  rw [mMat_eq_fromBlocks_symm B A hP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₂₂]
  simp only [Matrix.add_mul, add_assoc]

section MainTheorem

variable [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]

private lemma stage_cost_eq_backwardRiccati_sub (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ)
    (x₀ : n₁ ⊕ n₂ → ℝ) {N k : ℕ} (hk : k ≤ N) :
    decentralizedTrajectory A B K₁ K₂ x₀ k ⬝ᵥ
        (Q *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ k) +
      decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) k ⬝ᵥ
        (R *ᵥ decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) k) =
      decentralizedTrajectory A B K₁ K₂ x₀ k ⬝ᵥ
          (backwardRiccati A B Q R Pf K₁ K₂ N k *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ k) -
        decentralizedTrajectory A B K₁ K₂ x₀ (k + 1) ⬝ᵥ
          (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1) *ᵥ
            decentralizedTrajectory A B K₁ K₂ x₀ (k + 1)) := by
  rw [backwardRiccati_step A B Q R Pf K₁ K₂ hk, Matrix.add_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_transpose_mul_mul_mulVec,
    dotProduct_transpose_mul_mul_mulVec, decentralizedControl_apply, decentralizedTrajectory_succ]
  ring

private lemma cost_to_go_telescoping (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) (N : ℕ) :
    ∀ {k : ℕ}, k ≤ N + 1 →
      decentralizedCost A B Q R Pf N K₁ K₂ x₀ =
        (∑ j ∈ Finset.range k,
            (decentralizedTrajectory A B K₁ K₂ x₀ j ⬝ᵥ
                (Q *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ j) +
              decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) j ⬝ᵥ
                (R *ᵥ decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) j))) +
          decentralizedTrajectory A B K₁ K₂ x₀ k ⬝ᵥ
            (backwardRiccati A B Q R Pf K₁ K₂ N k *ᵥ
              decentralizedTrajectory A B K₁ K₂ x₀ k) := by
  intro k hk
  have hsuff : ∀ d ≤ N + 1,
      decentralizedCost A B Q R Pf N K₁ K₂ x₀ =
        (∑ j ∈ Finset.range (N + 1 - d),
            (decentralizedTrajectory A B K₁ K₂ x₀ j ⬝ᵥ
                (Q *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ j) +
              decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) j ⬝ᵥ
                (R *ᵥ decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) j))) +
          decentralizedTrajectory A B K₁ K₂ x₀ (N + 1 - d) ⬝ᵥ
            (backwardRiccati A B Q R Pf K₁ K₂ N (N + 1 - d) *ᵥ
              decentralizedTrajectory A B K₁ K₂ x₀ (N + 1 - d)) := by
    intro d hd; induction d with
    | zero =>
      simpa only [Nat.sub_zero, backwardRiccati_terminal] using
        decentralizedCost_eq_sum A B Q R Pf N K₁ K₂ x₀
    | succ d ih =>
      have hsub_succ : N + 1 - d = (N + 1 - (d + 1)) + 1 := by omega
      have hj_le : N + 1 - (d + 1) ≤ N := by omega
      have hprev := ih (Nat.le_of_succ_le hd)
      rw [hsub_succ, Finset.sum_range_succ,
        stage_cost_eq_backwardRiccati_sub A B Q R Pf K₁ K₂ x₀ hj_le] at hprev
      linarith
  simpa only [Nat.sub_sub_self hk] using hsuff (N + 1 - k) (Nat.sub_le (N + 1) k)

/-- **Backward Riccati value identity**: for any decentralized gain schedule $(K_1, K_2)$,
$J_N(K_1, K_2; x_0) = x_0^\top P(0) x_0$. -/
theorem decentralizedCost_eq_backwardRiccati (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (N : ℕ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    decentralizedCost A B Q R Pf N K₁ K₂ x₀ =
      x₀ ⬝ᵥ (backwardRiccati A B Q R Pf K₁ K₂ N 0 *ᵥ x₀) := by
  simpa using cost_to_go_telescoping A B Q R Pf K₁ K₂ x₀ N (Nat.zero_le (N + 1))

/-- First-controller **coupled stationarity residual** at stage `k`:
$\Upsilon_{11}(k) K_1(k) X_{11}(k) + M_{11}(k) X_{11}(k) +
\Upsilon_{12}(k) K_2(k) X_{12}(k)^\top + M_{12}(k) X_{12}(k)^\top$. -/
@[expose] def decentralizedStationarity₁ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ)
    (k : ℕ) : Matrix m₁ n₁ ℝ :=
  let Pnext := backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)
  let Υ := upsilonMat B R Pnext
  let M := mMat B A Pnext
  let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
  Υ.toBlocks₁₁ * K₁ k * stateOuterProd₁₁ xk + M.toBlocks₁₁ * stateOuterProd₁₁ xk +
    Υ.toBlocks₁₂ * K₂ k * (stateOuterProd₁₂ xk)ᵀ + M.toBlocks₁₂ * (stateOuterProd₁₂ xk)ᵀ

/-- Definitional formula for `decentralizedStationarity₁`. -/
theorem decentralizedStationarity₁_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (k : ℕ) :
    decentralizedStationarity₁ A B Q R Pf N x₀ K₁ K₂ k =
      let Pnext := backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)
      let Υ := upsilonMat B R Pnext
      let M := mMat B A Pnext
      let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
      Υ.toBlocks₁₁ * K₁ k * stateOuterProd₁₁ xk + M.toBlocks₁₁ * stateOuterProd₁₁ xk +
        Υ.toBlocks₁₂ * K₂ k * (stateOuterProd₁₂ xk)ᵀ +
        M.toBlocks₁₂ * (stateOuterProd₁₂ xk)ᵀ := rfl

/-- Second-controller **coupled stationarity residual** at stage `k`:
$\Upsilon_{22}(k) K_2(k) X_{22}(k) + M_{22}(k) X_{22}(k) +
\Upsilon_{12}(k)^\top K_1(k) X_{12}(k) + M_{21}(k) X_{12}(k)$. -/
@[expose] def decentralizedStationarity₂ (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ)
    (k : ℕ) : Matrix m₂ n₂ ℝ :=
  let Pnext := backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)
  let Υ := upsilonMat B R Pnext
  let M := mMat B A Pnext
  let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
  Υ.toBlocks₂₂ * K₂ k * stateOuterProd₂₂ xk + M.toBlocks₂₂ * stateOuterProd₂₂ xk +
    Υ.toBlocks₁₂ᵀ * K₁ k * stateOuterProd₁₂ xk + M.toBlocks₂₁ * stateOuterProd₁₂ xk

/-- Definitional formula for `decentralizedStationarity₂`. -/
theorem decentralizedStationarity₂_def (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (k : ℕ) :
    decentralizedStationarity₂ A B Q R Pf N x₀ K₁ K₂ k =
      let Pnext := backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)
      let Υ := upsilonMat B R Pnext
      let M := mMat B A Pnext
      let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
      Υ.toBlocks₂₂ * K₂ k * stateOuterProd₂₂ xk + M.toBlocks₂₂ * stateOuterProd₂₂ xk +
        Υ.toBlocks₁₂ᵀ * K₁ k * stateOuterProd₁₂ xk +
        M.toBlocks₂₁ * stateOuterProd₁₂ xk := rfl

/-- **Exact single-step variation identity** for `decentralizedCost`: replacing `(K₁ k, K₂ k)` by
`(G₁, G₂)` at stage `k ≤ N` changes the cost by twice the Frobenius inner products of
`G₁ - K₁ k` and `G₂ - K₂ k` against `decentralizedStationarity₁` and `decentralizedStationarity₂`
plus the quadratic form of `upsilonMat` on the control perturbation. -/
theorem decentralizedCost_update_sub (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ} {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hPf : Pf.IsSymm) {N k : ℕ} (hk : k ≤ N)
    (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ)
    (G₁ : Matrix m₁ n₁ ℝ) (G₂ : Matrix m₂ n₂ ℝ) :
    decentralizedCost A B Q R Pf N
        (Function.update K₁ k G₁) (Function.update K₂ k G₂) x₀ -
      decentralizedCost A B Q R Pf N K₁ K₂ x₀ =
      let D₁ := G₁ - K₁ k
      let D₂ := G₂ - K₂ k
      let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
      let δu := decentralizedGain D₁ D₂ *ᵥ xk
      let Pnext := backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)
      2 * (decentralizedStationarity₁ A B Q R Pf N x₀ K₁ K₂ k * D₁ᵀ).trace +
        2 * (decentralizedStationarity₂ A B Q R Pf N x₀ K₁ K₂ k * D₂ᵀ).trace +
        δu ⬝ᵥ (upsilonMat B R Pnext *ᵥ δu) := by
  dsimp only
  set K₁' := Function.update K₁ k G₁
  set K₂' := Function.update K₂ k G₂
  have hk1 : k + 1 ≤ N + 1 := Nat.succ_le_succ hk
  rw [cost_to_go_telescoping A B Q R Pf K₁' K₂' x₀ N hk1,
    cost_to_go_telescoping A B Q R Pf K₁ K₂ x₀ N hk1,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hpref :
      (∑ j ∈ Finset.range k,
          (decentralizedTrajectory A B K₁' K₂' x₀ j ⬝ᵥ
              (Q *ᵥ decentralizedTrajectory A B K₁' K₂' x₀ j) +
            decentralizedControl K₁' K₂' (decentralizedTrajectory A B K₁' K₂' x₀) j ⬝ᵥ
              (R *ᵥ decentralizedControl K₁' K₂' (decentralizedTrajectory A B K₁' K₂' x₀) j))) =
        ∑ j ∈ Finset.range k,
          (decentralizedTrajectory A B K₁ K₂ x₀ j ⬝ᵥ
              (Q *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ j) +
            decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) j ⬝ᵥ
              (R *ᵥ decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hxj : decentralizedTrajectory A B K₁' K₂' x₀ j =
        decentralizedTrajectory A B K₁ K₂ x₀ j :=
      decentralizedTrajectory_congr A B x₀
        (fun i hi ↦ Function.update_of_ne (Nat.ne_of_lt (Nat.lt_trans hi hjk)) G₁ K₁)
        (fun i hi ↦ Function.update_of_ne (Nat.ne_of_lt (Nat.lt_trans hi hjk)) G₂ K₂)
    simp only [decentralizedControl_apply, hxj, K₁', K₂',
      Function.update_of_ne (Nat.ne_of_lt hjk)]
  have hxk : decentralizedTrajectory A B K₁' K₂' x₀ k =
      decentralizedTrajectory A B K₁ K₂ x₀ k :=
    decentralizedTrajectory_congr A B x₀
      (fun i hi ↦ Function.update_of_ne (Nat.ne_of_lt hi) G₁ K₁)
      (fun i hi ↦ Function.update_of_ne (Nat.ne_of_lt hi) G₂ K₂)
  have hPnext : backwardRiccati A B Q R Pf K₁' K₂' N (k + 1) =
      backwardRiccati A B Q R Pf K₁ K₂ N (k + 1) :=
    backwardRiccati_congr A B Q R Pf N (k + 1)
      (fun j hj _ ↦ Function.update_of_ne (Nat.ne_of_gt hj) G₁ K₁)
      (fun j hj _ ↦ Function.update_of_ne (Nat.ne_of_gt hj) G₂ K₂)
  set xk := decentralizedTrajectory A B K₁ K₂ x₀ k
  set Pnext := backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)
  have hPsymm : Pnext.IsSymm := isSymm_backwardRiccati A B hQ hR hPf K₁ K₂ N (k + 1)
  have htr_next : decentralizedTrajectory A B K₁' K₂' x₀ (k + 1) =
      (A + B * decentralizedGain G₁ G₂) *ᵥ xk := by
    simp [decentralizedTrajectory_succ, hxk, xk, K₁', K₂']
  have hctrl_k' : decentralizedControl K₁' K₂' (decentralizedTrajectory A B K₁' K₂' x₀) k =
      decentralizedGain G₁ G₂ *ᵥ xk := by
    simp [decentralizedControl_apply, hxk, xk, K₁', K₂']
  rw [hpref, htr_next, hctrl_k', hPnext, hxk]
  set D₁ := G₁ - K₁ k
  set D₂ := G₂ - K₂ k
  set Kk := decentralizedGain (K₁ k) (K₂ k)
  set Δ := decentralizedGain D₁ D₂
  set uk := Kk *ᵥ xk
  set δu := Δ *ᵥ xk
  have hD : decentralizedGain G₁ G₂ = Kk + Δ := by
    rw [← decentralizedGain_add]; simp [D₁, D₂]
  have hG_eq : decentralizedGain G₁ G₂ *ᵥ xk = uk + δu := by rw [hD, Matrix.add_mulVec]
  have hstep_eq : (A + B * decentralizedGain G₁ G₂) *ᵥ xk = (A + B * Kk) *ᵥ xk + B *ᵥ δu := by
    dsimp only [δu]
    rw [hD, Matrix.mul_add, ← add_assoc, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have hctrl_k : decentralizedControl K₁ K₂ (decentralizedTrajectory A B K₁ K₂ x₀) k = uk := rfl
  have hsucc_k : decentralizedTrajectory A B K₁ K₂ x₀ (k + 1) = (A + B * Kk) *ᵥ xk := rfl
  rw [hctrl_k, hsucc_k, hG_eq, hstep_eq]
  have hquadR := symm_quad_add_sub hR uk δu
  have hquadP := symm_quad_add_sub hPsymm ((A + B * Kk) *ᵥ xk) (B *ᵥ δu)
  have hBquad : (B *ᵥ δu) ⬝ᵥ (Pnext *ᵥ (B *ᵥ δu)) = δu ⬝ᵥ ((Bᵀ * Pnext * B) *ᵥ δu) :=
    (dotProduct_transpose_mul_mul_mulVec B Pnext δu).symm
  have hBlin : (B *ᵥ δu) ⬝ᵥ (Pnext *ᵥ ((A + B * Kk) *ᵥ xk)) =
      δu ⬝ᵥ (((Bᵀ * Pnext * B) * Kk + mMat B A Pnext) *ᵥ xk) := by
    rw [← Matrix.vecMul_transpose B δu, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    refine congrArg (fun W : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ ↦ δu ⬝ᵥ (W *ᵥ xk)) ?_
    rw [mMat_def, add_comm]
    simp only [Matrix.mul_assoc, Matrix.mul_add]
  have hcomb :
      δu ⬝ᵥ (R *ᵥ uk) + (B *ᵥ δu) ⬝ᵥ (Pnext *ᵥ ((A + B * Kk) *ᵥ xk)) =
        δu ⬝ᵥ ((upsilonMat B R Pnext * Kk + mMat B A Pnext) *ᵥ xk) := by
    rw [hBlin, upsilonMat_def, Matrix.add_mul, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add, Matrix.mulVec_mulVec]
    ring
  have hups : δu ⬝ᵥ (R *ᵥ δu) + (B *ᵥ δu) ⬝ᵥ (Pnext *ᵥ (B *ᵥ δu)) =
      δu ⬝ᵥ (upsilonMat B R Pnext *ᵥ δu) := by
    rw [hBquad, upsilonMat_def, Matrix.add_mulVec, dotProduct_add]
  set Υ := upsilonMat B R Pnext
  set M := mMat B A Pnext
  have hWblocks : Υ * Kk + M =
      Matrix.fromBlocks
        (Υ.toBlocks₁₁ * K₁ k + M.toBlocks₁₁)
        (Υ.toBlocks₁₂ * K₂ k + M.toBlocks₁₂)
        (Υ.toBlocks₁₂ᵀ * K₁ k + M.toBlocks₂₁)
        (Υ.toBlocks₂₂ * K₂ k + M.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Υ, ← Matrix.fromBlocks_toBlocks M]
    have h21 : Υ.toBlocks₂₁ = Υ.toBlocks₁₂ᵀ := toBlocks₂₁_upsilonMat B hR hPsymm
    rw [h21]
    simp [Kk, decentralizedGain_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  have hlin_trace :
      δu ⬝ᵥ ((Υ * Kk + M) *ᵥ xk) =
        (decentralizedStationarity₁ A B Q R Pf N x₀ K₁ K₂ k * D₁ᵀ).trace +
          (decentralizedStationarity₂ A B Q R Pf N x₀ K₁ K₂ k * D₂ᵀ).trace := by
    dsimp only [δu, Δ]
    rw [decentralizedGain_mulVec, hWblocks, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
      dotProduct_mulVec_eq_trace_vecMulVec_mul_transpose (D := D₁),
      dotProduct_mulVec_eq_trace_vecMulVec_mul_transpose (D := D₂),
      vecMulVec_add_left, vecMulVec_add_left,
      vecMulVec_mulVec_left, vecMulVec_mulVec_left,
      vecMulVec_mulVec_left, vecMulVec_mulVec_left]
    rw [decentralizedStationarity₁_def, decentralizedStationarity₂_def]
    dsimp only [Pnext, Υ, M, xk]
    rw [stateOuterProd₁₁_def, stateOuterProd₁₂_def, stateOuterProd₂₂_def, transpose_vecMulVec]
    congr 1
    · congr 2; simp only [Matrix.add_mul]; abel
    · congr 2; simp only [Matrix.add_mul]; abel
  linarith

/-- **Necessity of the coupled stationarity equations from single-step optimality**: under
$Q, R, P_f \succeq 0$, if `(K₁, K₂)` is single-step optimal (`IsStepOptimalDecentralizedGain`),
then for every stage `k ≤ N` both coupled matrix equations hold:
$\Upsilon_{11}(k) K_1(k) X_{11}(k) + M_{11}(k) X_{11}(k) +
\Upsilon_{12}(k) K_2(k) X_{12}(k)^\top + M_{12}(k) X_{12}(k)^\top = 0$ and
$\Upsilon_{22}(k) K_2(k) X_{22}(k) + M_{22}(k) X_{22}(k) +
\Upsilon_{12}(k)^\top K_1(k) X_{12}(k) + M_{21}(k) X_{12}(k) = 0$. -/
theorem theorem1_necessary_of_isStepOptimal
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef)
    {N : ℕ} {x₀ : n₁ ⊕ n₂ → ℝ} {K₁ : ℕ → Matrix m₁ n₁ ℝ} {K₂ : ℕ → Matrix m₂ n₂ ℝ}
    (hstep : IsStepOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂) {k : ℕ} (hk : k ≤ N) :
    let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
    let Pnext := backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)
    let Υ := upsilonMat B R Pnext
    let M := mMat B A Pnext
    Υ.toBlocks₁₁ * K₁ k * stateOuterProd₁₁ xk + M.toBlocks₁₁ * stateOuterProd₁₁ xk +
        Υ.toBlocks₁₂ * K₂ k * (stateOuterProd₁₂ xk)ᵀ + M.toBlocks₁₂ * (stateOuterProd₁₂ xk)ᵀ = 0 ∧
      Υ.toBlocks₂₂ * K₂ k * stateOuterProd₂₂ xk + M.toBlocks₂₂ * stateOuterProd₂₂ xk +
        Υ.toBlocks₁₂ᵀ * K₁ k * stateOuterProd₁₂ xk + M.toBlocks₂₁ * stateOuterProd₁₂ xk = 0 := by
  dsimp only
  rw [← decentralizedStationarity₁_def, ← decentralizedStationarity₂_def]
  set E₁ := decentralizedStationarity₁ A B Q R Pf N x₀ K₁ K₂ k
  set E₂ := decentralizedStationarity₂ A B Q R Pf N x₀ K₁ K₂ k
  set xk := decentralizedTrajectory A B K₁ K₂ x₀ k
  set Υ := upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hPfsymm : Pf.IsSymm := hPf.isHermitian.isSymm
  have hΥpsd : Υ.PosSemidef := posSemidef_upsilonMat_backwardRiccati A B hQ hR hPf K₁ K₂ N k
  constructor
  · set v₁ := decentralizedGain E₁ (0 : Matrix m₂ n₂ ℝ) *ᵥ xk
    have hquad₁ : ∀ t : ℝ, 0 ≤ -2 * t * (E₁ * E₁ᵀ).trace + t ^ 2 * (v₁ ⬝ᵥ (Υ *ᵥ v₁)) := by
      intro t
      have hvar := decentralizedCost_update_sub A B hQsymm hRsymm hPfsymm hk x₀ K₁ K₂
        (K₁ k + (-t) • E₁) (K₂ k)
      have hle : 0 ≤ decentralizedCost A B Q R Pf N
          (Function.update K₁ k (K₁ k + (-t) • E₁)) (Function.update K₂ k (K₂ k)) x₀ -
          decentralizedCost A B Q R Pf N K₁ K₂ x₀ :=
        sub_nonneg.mpr (hstep k hk (K₁ k + (-t) • E₁) (K₂ k))
      rw [hvar] at hle; dsimp only at hle
      have hD₁ : K₁ k + (-t) • E₁ - K₁ k = (-t) • E₁ := add_sub_cancel_left (K₁ k) ((-t) • E₁)
      have hD₂ : K₂ k - K₂ k = 0 := sub_self (K₂ k)
      have hδu : decentralizedGain ((-t) • E₁) (0 : Matrix m₂ n₂ ℝ) *ᵥ xk = (-t) • v₁ := by
        have hsm : decentralizedGain ((-t) • E₁) (0 : Matrix m₂ n₂ ℝ) =
            (-t) • decentralizedGain E₁ (0 : Matrix m₂ n₂ ℝ) := by
          simpa using decentralizedGain_smul (-t) E₁ (0 : Matrix m₂ n₂ ℝ)
        rw [hsm, Matrix.smul_mulVec]
      rw [hD₁, hD₂, hδu] at hle
      simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero, mul_zero, add_zero,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at hle
      linarith
    exact (trace_mul_transpose_self_eq_zero_iff E₁).mp
      (eq_zero_of_nonneg_of_forall_quad (trace_mul_transpose_self_nonneg E₁)
        (by simpa only [star_trivial] using hΥpsd.dotProduct_mulVec_nonneg v₁) hquad₁)
  · set v₂ := decentralizedGain (0 : Matrix m₁ n₁ ℝ) E₂ *ᵥ xk
    have hquad₂ : ∀ t : ℝ, 0 ≤ -2 * t * (E₂ * E₂ᵀ).trace + t ^ 2 * (v₂ ⬝ᵥ (Υ *ᵥ v₂)) := by
      intro t
      have hvar := decentralizedCost_update_sub A B hQsymm hRsymm hPfsymm hk x₀ K₁ K₂
        (K₁ k) (K₂ k + (-t) • E₂)
      have hle : 0 ≤ decentralizedCost A B Q R Pf N
          (Function.update K₁ k (K₁ k)) (Function.update K₂ k (K₂ k + (-t) • E₂)) x₀ -
          decentralizedCost A B Q R Pf N K₁ K₂ x₀ :=
        sub_nonneg.mpr (hstep k hk (K₁ k) (K₂ k + (-t) • E₂))
      rw [hvar] at hle; dsimp only at hle
      have hD₁ : K₁ k - K₁ k = 0 := sub_self (K₁ k)
      have hD₂ : K₂ k + (-t) • E₂ - K₂ k = (-t) • E₂ := add_sub_cancel_left (K₂ k) ((-t) • E₂)
      have hδu : decentralizedGain (0 : Matrix m₁ n₁ ℝ) ((-t) • E₂) *ᵥ xk = (-t) • v₂ := by
        have hsm : decentralizedGain (0 : Matrix m₁ n₁ ℝ) ((-t) • E₂) =
            (-t) • decentralizedGain (0 : Matrix m₁ n₁ ℝ) E₂ := by
          simpa using decentralizedGain_smul (-t) (0 : Matrix m₁ n₁ ℝ) E₂
        rw [hsm, Matrix.smul_mulVec]
      rw [hD₁, hD₂, hδu] at hle
      simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_add,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at hle
      linarith
    exact (trace_mul_transpose_self_eq_zero_iff E₂).mp
      (eq_zero_of_nonneg_of_forall_quad (trace_mul_transpose_self_nonneg E₂)
        (by simpa only [star_trivial] using hΥpsd.dotProduct_mulVec_nonneg v₂) hquad₂)

/-- **Necessity of the coupled decentralized stationarity equations**: under $Q, R, P_f \succeq 0$,
every globally optimal decentralized feedback gain schedule `(K₁, K₂)` satisfies both coupled
matrix equations at every stage `k ≤ N`. -/
theorem theorem1_necessary_of_isOptimal
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef)
    {N : ℕ} {x₀ : n₁ ⊕ n₂ → ℝ} {K₁ : ℕ → Matrix m₁ n₁ ℝ} {K₂ : ℕ → Matrix m₂ n₂ ℝ}
    (hopt : IsOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂) {k : ℕ} (hk : k ≤ N) :
    let Υ := upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))
    let M := mMat B A (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))
    let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
    Υ.toBlocks₁₁ * K₁ k * stateOuterProd₁₁ xk + M.toBlocks₁₁ * stateOuterProd₁₁ xk +
        Υ.toBlocks₁₂ * K₂ k * (stateOuterProd₁₂ xk)ᵀ + M.toBlocks₁₂ * (stateOuterProd₁₂ xk)ᵀ = 0 ∧
      Υ.toBlocks₂₂ * K₂ k * stateOuterProd₂₂ xk + M.toBlocks₂₂ * stateOuterProd₂₂ xk +
        Υ.toBlocks₁₂ᵀ * K₁ k * stateOuterProd₁₂ xk + M.toBlocks₂₁ * stateOuterProd₁₂ xk = 0 :=
  theorem1_necessary_of_isStepOptimal hQ hR hPf hopt.isStepOptimalDecentralizedGain hk

/-- **Single-step sufficiency of the coupled stationarity equations**: under $Q, R, P_f \succeq 0$,
at any stage `k ≤ N`, if `(K₁ k, K₂ k)` satisfies both coupled matrix stationarity equations, then
it minimizes `decentralizedCost` over all variations `(G₁, G₂)` at stage `k` (keeping all stages
`j ≠ k` fixed). -/
theorem theorem1_step_sufficient
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef)
    {N k : ℕ} (hk : k ≤ N) {x₀ : n₁ ⊕ n₂ → ℝ}
    {K₁ : ℕ → Matrix m₁ n₁ ℝ} {K₂ : ℕ → Matrix m₂ n₂ ℝ}
    (h₁ :
      let Pnext := backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)
      let Υ := upsilonMat B R Pnext
      let M := mMat B A Pnext
      let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
      Υ.toBlocks₁₁ * K₁ k * stateOuterProd₁₁ xk + M.toBlocks₁₁ * stateOuterProd₁₁ xk +
        Υ.toBlocks₁₂ * K₂ k * (stateOuterProd₁₂ xk)ᵀ + M.toBlocks₁₂ * (stateOuterProd₁₂ xk)ᵀ = 0)
    (h₂ :
      let Pnext := backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)
      let Υ := upsilonMat B R Pnext
      let M := mMat B A Pnext
      let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
      Υ.toBlocks₂₂ * K₂ k * stateOuterProd₂₂ xk + M.toBlocks₂₂ * stateOuterProd₂₂ xk +
        Υ.toBlocks₁₂ᵀ * K₁ k * stateOuterProd₁₂ xk + M.toBlocks₂₁ * stateOuterProd₁₂ xk = 0)
    (G₁ : Matrix m₁ n₁ ℝ) (G₂ : Matrix m₂ n₂ ℝ) :
    decentralizedCost A B Q R Pf N K₁ K₂ x₀ ≤
      decentralizedCost A B Q R Pf N (Function.update K₁ k G₁) (Function.update K₂ k G₂) x₀ := by
  have hvar := decentralizedCost_update_sub A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
    hPf.isHermitian.isSymm hk x₀ K₁ K₂ G₁ G₂
  have hE₁ : decentralizedStationarity₁ A B Q R Pf N x₀ K₁ K₂ k = 0 := by
    simpa only [decentralizedStationarity₁_def] using h₁
  have hE₂ : decentralizedStationarity₂ A B Q R Pf N x₀ K₁ K₂ k = 0 := by
    simpa only [decentralizedStationarity₂_def] using h₂
  have hquad : 0 ≤
      (decentralizedGain (G₁ - K₁ k) (G₂ - K₂ k) *ᵥ decentralizedTrajectory A B K₁ K₂ x₀ k) ⬝ᵥ
        (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)) *ᵥ
          (decentralizedGain (G₁ - K₁ k) (G₂ - K₂ k) *ᵥ
            decentralizedTrajectory A B K₁ K₂ x₀ k)) := by
    simpa only [star_trivial] using
      (posSemidef_upsilonMat_backwardRiccati A B hQ hR hPf K₁ K₂ N k).dotProduct_mulVec_nonneg _
  dsimp only at hvar
  simp only [hE₁, hE₂, Matrix.zero_mul, Matrix.trace_zero, mul_zero, add_zero, zero_add] at hvar
  linarith

/-- **Exact characterization of single-step optimality**: under $Q, R, P_f \succeq 0$, a
decentralized gain schedule `(K₁, K₂)` is single-step optimal if and only if it satisfies both
coupled stationarity equations at every stage `k ≤ N`. -/
theorem isStepOptimalDecentralizedGain_iff_stationarity
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) :
    IsStepOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂ ↔
      ∀ k ≤ N,
        decentralizedStationarity₁ A B Q R Pf N x₀ K₁ K₂ k = 0 ∧
          decentralizedStationarity₂ A B Q R Pf N x₀ K₁ K₂ k = 0 := by
  refine ⟨fun hstep k hk ↦ ?_, fun hstat k hk G₁ G₂ ↦ ?_⟩
  · simpa only [decentralizedStationarity₁_def, decentralizedStationarity₂_def] using
      theorem1_necessary_of_isStepOptimal hQ hR hPf hstep hk
  · exact theorem1_step_sufficient hQ hR hPf hk (hstat k hk).1 (hstat k hk).2 G₁ G₂

/-- **Exact necessity and sufficiency at horizon $N = 0$**: under $Q, R, P_f \succeq 0$, a
decentralized feedback gain `(K₁, K₂)` is globally optimal for horizon `N = 0` if and only if
`(K₁ 0, K₂ 0)` satisfies both coupled stationarity equations at `k = 0`. -/
theorem isOptimalDecentralizedGain_zero_iff
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef)
    (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) :
    IsOptimalDecentralizedGain A B Q R Pf 0 x₀ K₁ K₂ ↔
      (let Υ := upsilonMat B R Pf
       let M := mMat B A Pf
       Υ.toBlocks₁₁ * K₁ 0 * stateOuterProd₁₁ x₀ + M.toBlocks₁₁ * stateOuterProd₁₁ x₀ +
           Υ.toBlocks₁₂ * K₂ 0 * (stateOuterProd₁₂ x₀)ᵀ +
           M.toBlocks₁₂ * (stateOuterProd₁₂ x₀)ᵀ = 0 ∧
         Υ.toBlocks₂₂ * K₂ 0 * stateOuterProd₂₂ x₀ + M.toBlocks₂₂ * stateOuterProd₂₂ x₀ +
           Υ.toBlocks₁₂ᵀ * K₁ 0 * stateOuterProd₁₂ x₀ +
           M.toBlocks₂₁ * stateOuterProd₁₂ x₀ = 0) := by
  rw [isOptimalDecentralizedGain_zero_iff_isStepOptimalDecentralizedGain,
    isStepOptimalDecentralizedGain_iff_stationarity hQ hR hPf]
  refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · simpa only [decentralizedStationarity₁_def, decentralizedStationarity₂_def,
      backwardRiccati_terminal, decentralizedTrajectory_zero] using h 0 le_rfl
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    simpa only [decentralizedStationarity₁_def, decentralizedStationarity₂_def,
      backwardRiccati_terminal, decentralizedTrajectory_zero] using h

end MainTheorem

end StationarityAndRiccati

/-! ### Multi-step non-sufficiency witness -/

section DiscrepancyWitnesses

/-- Multi-step non-sufficiency of the coupled stationarity equations: at horizon `N = 1` on
`Fin 1 ⊕ Fin 1`, there exist system matrices `(A, B)`, positive-semidefinite state weights
$Q, P_f \succeq 0$, strictly positive-definite control weight $R \succ 0$, initial state $x_0$,
and gains $(K_1, K_2)$ that satisfy both coupled stationarity equations at every stage `k ≤ 1`
(and hence are single-step optimal at every stage) yet fail to be globally optimal
(`¬ IsOptimalDecentralizedGain`). -/
theorem exists_stationarity_not_isOptimalDecentralizedGain :
    ∃ (A B Q R Pf : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (x₀ : Fin 1 ⊕ Fin 1 → ℝ)
      (K₁ K₂ : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
      Q.PosSemidef ∧ R.PosDef ∧ Pf.PosSemidef ∧
        (∀ k ≤ 1,
          decentralizedStationarity₁ A B Q R Pf 1 x₀ K₁ K₂ k = 0 ∧
            decentralizedStationarity₂ A B Q R Pf 1 x₀ K₁ K₂ k = 0) ∧
        ¬ IsOptimalDecentralizedGain A B Q R Pf 1 x₀ K₁ K₂ := by
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
  let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 1 1 0
  let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 0 0 0
  let R : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
  let Pf : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks ((100 : ℝ) • 1) 0 0 0
  let x₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hQ : Q.PosSemidef := by
    have hQd : Q = Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 0)) := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Q]
    rw [hQd]; exact Matrix.PosSemidef.diagonal fun s ↦ by cases s <;> simp
  have hR : R.PosDef := Matrix.PosDef.one
  have hPf : Pf.PosSemidef := by
    have hPfd : Pf = Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (100 : ℝ)) (fun _ ↦ 0)) := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Pf]
    rw [hPfd]; exact Matrix.PosSemidef.diagonal fun s ↦ by cases s <;> norm_num
  refine ⟨A, B, Q, R, Pf, x₀, fun _ ↦ 0, fun _ ↦ 0, hQ, hR, hPf, ?_, ?_⟩
  · intro k hk
    have hkcases : k = 0 ∨ k = 1 := by omega
    rcases hkcases with rfl | rfl
    · constructor <;>
      · ext i j; fin_cases i; fin_cases j
        simp [decentralizedStationarity₁_def, decentralizedStationarity₂_def,
          backwardRiccati_step A B Q R Pf _ _ (le_rfl : 1 ≤ 1), backwardRiccati_terminal,
          upsilonMat_def, mMat_def, A, B, Q, R, Pf, x₀, stateOuterProd₁₁_def,
          stateOuterProd₁₂_def, stateOuterProd₂₂_def, Matrix.fromBlocks_transpose,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_apply,
          Matrix.vecMulVec_apply]
    · constructor <;>
      · ext i j; fin_cases i; fin_cases j
        simp [decentralizedStationarity₁_def, decentralizedStationarity₂_def,
          backwardRiccati_terminal, upsilonMat_def, mMat_def, A, B, Q, R, Pf, x₀,
          decentralizedTrajectory_succ, stateOuterProd₁₁_def, stateOuterProd₁₂_def,
          stateOuterProd₂₂_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.vecMulVec_apply]
  · rw [isOptimalDecentralizedGain_iff]
    push Not
    refine ⟨fun k ↦ if k = 0 then 1 else 0, fun k ↦ if k = 1 then -1 else 0, ?_⟩
    rw [decentralizedCost_eq_sum, decentralizedCost_eq_sum]
    simp [Finset.sum_range_succ, decentralizedTrajectory_succ, decentralizedControl_apply,
      decentralizedGain_def, A, B, Q, R, Pf, x₀, Matrix.fromBlocks_multiply, dotProduct,
      Matrix.mulVec]
    norm_num

end DiscrepancyWitnesses

end Papers.arxiv_2409_04144
