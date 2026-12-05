module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Yu Tian, Renaud
   Lambiotte, "Strong and Weak Random Walks on Signed Networks", arXiv:2406.08034 (v1),
   https://arxiv.org/abs/2406.08034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08034.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Weak Random Walks on Signed Networks and Restart Dynamics

Weak random walk, block powers of $T_w$, restart matrix $T_x$, leakage-reset iteration, signed
similarity, and parameter-free ($p_w = 1$) Seneta regime from Secs. V.A, VI.A, and Methods
(Sec. IX.B, `\label{sec:algorithm}`) of Babul, Tian, and Lambiotte (`arXiv:2406.08034v1`).

## Main declarations

* `weakLeakyTrans`, `isRowSubstochastic_weakLeakyTrans`, `weakUpperBlock`, `weakLeakyTrans_pow`,
  `paperErrataUpperBlock`, `errata_weakUpperBlock_counterexample` (`main-new.tex`, Sec. V.A,
  Eqs. (19)–(20)).
* `weakRestartBlock`, `weakRestartTrans`, `isStochasticMatrix_weakRestartTrans`,
  `weakRwrStationary`, `weakRwrStationary_fixedPoint`, `weakPosSimilarity`, `weakNegSimilarity`,
  `weakSignedSimilarity`, `weakSymmSignedSimilarity`, `weakIterReset`, `weakIterState`,
  `weakIterState_tendsto_weakRwrStationary`, `weakIterSignedSimilarity`,
  `weakIterSignedSimilarity_tendsto` (Secs. V.A, VI.A, Methods B, Eqs. (21)–(28)).
* `exists_pow_posTrans_rowSum_lt_one_of_reaches_neg`, `exists_pow_weakLeakyTrans_rowSum_lt_one`,
  `perronRoot_weakLeakyTrans_lt_one`, `weakLeakyTrans_pow_tendsto_zero`, `weakFundMatOne`,
  `weakStationaryOne`, `weakStationaryOne_vecMul_weakRestartTrans` ($p_w = 1$ Seneta regime).
-/

public section

open Filter Matrix ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2406_08034

section WeakLeakyWalk

variable {V : Type*} [Fintype V]

/-- Leaky $2N \times 2N$ weak-walk transition matrix
$T_w = \begin{pmatrix} T_+ & T_- \\ 0 & T_+ \end{pmatrix}$. -/
noncomputable def weakLeakyTrans (Apos Aneg : Matrix V V ℝ) : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks (posTrans Apos Aneg) (negTrans Apos Aneg) 0 (posTrans Apos Aneg)
/-- Definitional block formula for `weakLeakyTrans`. -/
lemma weakLeakyTrans_def (Apos Aneg : Matrix V V ℝ) : weakLeakyTrans Apos Aneg =
    Matrix.fromBlocks (posTrans Apos Aneg) (negTrans Apos Aneg) 0 (posTrans Apos Aneg) := by
  rfl
/-- Upper-left (`inl`, `inl`) entry of `weakLeakyTrans`. -/
@[simp, grind =] lemma weakLeakyTrans_apply_inl_inl (Apos Aneg : Matrix V V ℝ) (i j : V) :
    weakLeakyTrans Apos Aneg (Sum.inl i) (Sum.inl j) = posTrans Apos Aneg i j := by rfl
/-- Upper-right (`inl`, `inr`) entry of `weakLeakyTrans`. -/
@[simp, grind =] lemma weakLeakyTrans_apply_inl_inr (Apos Aneg : Matrix V V ℝ) (i j : V) :
    weakLeakyTrans Apos Aneg (Sum.inl i) (Sum.inr j) = negTrans Apos Aneg i j := by rfl
/-- Lower-left (`inr`, `inl`) entry of `weakLeakyTrans` is zero. -/
@[simp, grind =] lemma weakLeakyTrans_apply_inr_inl (Apos Aneg : Matrix V V ℝ) (i j : V) :
    weakLeakyTrans Apos Aneg (Sum.inr i) (Sum.inl j) = 0 := by rfl
/-- Lower-right (`inr`, `inr`) entry of `weakLeakyTrans`. -/
@[simp, grind =] lemma weakLeakyTrans_apply_inr_inr (Apos Aneg : Matrix V V ℝ) (i j : V) :
    weakLeakyTrans Apos Aneg (Sum.inr i) (Sum.inr j) = posTrans Apos Aneg i j := by rfl

/-- Row sum of `weakLeakyTrans` at `Sum.inl i` equals `1` when `nodeDeg Apos Aneg i ≠ 0`. -/
theorem weakLeakyTrans_row_sum_inl {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) (i : V) :
    ∑ b : V ⊕ V, weakLeakyTrans Apos Aneg (Sum.inl i) b = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [weakLeakyTrans_apply_inl_inl, weakLeakyTrans_apply_inl_inr, ← Finset.sum_add_distrib,
    posTrans_apply, negTrans_apply, ← add_div, ← Finset.sum_div, ← nodeDeg_def]
  exact div_self (hk i)

/-- Row sum of `weakLeakyTrans` at `Sum.inr i` equals $\sum_j T_{+;ij}$. -/
theorem weakLeakyTrans_row_sum_inr (Apos Aneg : Matrix V V ℝ) (i : V) :
    ∑ b : V ⊕ V, weakLeakyTrans Apos Aneg (Sum.inr i) b = ∑ j : V, posTrans Apos Aneg i j := by
  rw [Fintype.sum_sum_type]; simp

/-- Row sum of `weakLeakyTrans` at `Sum.inr i` equals $1 - \sum_j T_{-;ij}$ for nonzero degrees. -/
theorem weakLeakyTrans_row_sum_inr_eq_one_sub {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) (i : V) :
    ∑ b : V ⊕ V, weakLeakyTrans Apos Aneg (Sum.inr i) b = 1 - ∑ j : V, negTrans Apos Aneg i j := by
  have h1 := weakLeakyTrans_row_sum_inl hk i; rw [Fintype.sum_sum_type] at h1
  simp only [weakLeakyTrans_apply_inl_inl, weakLeakyTrans_apply_inl_inr] at h1
  rw [weakLeakyTrans_row_sum_inr]; linarith

private lemma sum_vecMul_weakLeakyTrans {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) (u : V ⊕ V → ℝ) :
    ∑ b : V ⊕ V, (u ᵥ* weakLeakyTrans Apos Aneg) b =
      ∑ a : V ⊕ V, u a - ∑ i : V, u (Sum.inr i) * ∑ r : V, negTrans Apos Aneg i r := by
  simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [weakLeakyTrans_row_sum_inl hk, mul_one, weakLeakyTrans_row_sum_inr_eq_one_sub hk,
    mul_sub, Finset.sum_sub_distrib]; ring

/-- For $A_+, A_- \ge 0$ and positive node degrees, $T_w$ is `Matrix.IsRowSubstochastic`. -/
theorem isRowSubstochastic_weakLeakyTrans {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i) : (weakLeakyTrans Apos Aneg).IsRowSubstochastic := by
  have hk_ne : ∀ i, nodeDeg Apos Aneg i ≠ 0 := fun i ↦ (hk i).ne'
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j)
    · rw [weakLeakyTrans_apply_inl_inl, posTrans_apply]; exact div_nonneg (hpos i j) (hk i).le
    · rw [weakLeakyTrans_apply_inl_inr, negTrans_apply]; exact div_nonneg (hneg i j) (hk i).le
    · exact le_rfl
    · rw [weakLeakyTrans_apply_inr_inr, posTrans_apply]; exact div_nonneg (hpos i j) (hk i).le
  · rintro (i | i)
    · exact (weakLeakyTrans_row_sum_inl hk_ne i).le
    · rw [weakLeakyTrans_row_sum_inr_eq_one_sub hk_ne i]
      exact sub_le_self 1 <| Finset.sum_nonneg fun j _ ↦ by
        rw [negTrans_apply]; exact div_nonneg (hneg i j) (hk i).le

/-- Exact upper-right block $U_n = \sum_{i=0}^{n-1} T_+^i T_- T_+^{n-1-i}$ of $T_w^n$. -/
def weakUpperBlock [DecidableEq V] (Tpos Tneg : Matrix V V ℝ) (n : ℕ) : Matrix V V ℝ :=
  ∑ i ∈ Finset.range n, Tpos ^ i * Tneg * Tpos ^ (n - 1 - i)
/-- Definitional formula for `weakUpperBlock`. -/
lemma weakUpperBlock_def [DecidableEq V] (Tpos Tneg : Matrix V V ℝ) (n : ℕ) :
    weakUpperBlock Tpos Tneg n = ∑ i ∈ Finset.range n, Tpos ^ i * Tneg * Tpos ^ (n - 1 - i) := by
  rfl
/-- At $n = 0$, `weakUpperBlock` vanishes. -/
@[simp, grind =] lemma weakUpperBlock_zero [DecidableEq V] (Tpos Tneg : Matrix V V ℝ) :
    weakUpperBlock Tpos Tneg 0 = 0 := by simp [weakUpperBlock_def]
/-- At $n = 1$, `weakUpperBlock` reduces to $T_-$. -/
@[simp, grind =] lemma weakUpperBlock_one [DecidableEq V] (Tpos Tneg : Matrix V V ℝ) :
    weakUpperBlock Tpos Tneg 1 = Tneg := by simp [weakUpperBlock_def]

/-- Right-multiplication recurrence $U_{n+1} = U_n T_+ + T_+^n T_-$. -/
theorem weakUpperBlock_succ_right [DecidableEq V] (Tpos Tneg : Matrix V V ℝ) (n : ℕ) :
    weakUpperBlock Tpos Tneg (n + 1) = weakUpperBlock Tpos Tneg n * Tpos + Tpos ^ n * Tneg := by
  simp only [weakUpperBlock_def, Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self,
    pow_zero, Matrix.mul_one]
  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ by
    rw [show n - i = (n - 1 - i) + 1 by have := Finset.mem_range.mp hi; omega, pow_succ]
    simp only [Matrix.mul_assoc]

/-- Left-multiplication recurrence $U_{n+1} = T_+ U_n + T_- T_+^n$. -/
theorem weakUpperBlock_succ_left [DecidableEq V] (Tpos Tneg : Matrix V V ℝ) (n : ℕ) :
    weakUpperBlock Tpos Tneg (n + 1) = Tpos * weakUpperBlock Tpos Tneg n + Tneg * Tpos ^ n := by
  simp only [weakUpperBlock_def, Nat.add_sub_cancel, Finset.sum_range_succ', pow_zero,
    Matrix.one_mul, Nat.sub_zero]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by
    rw [show n - (i + 1) = n - 1 - i by omega, pow_succ']; simp only [Matrix.mul_assoc]

/-- Exact block formula $T_w^n = \begin{pmatrix} T_+^n & U_n \\ 0 & T_+^n \end{pmatrix}$. -/
theorem weakLeakyTrans_pow [DecidableEq V] (Apos Aneg : Matrix V V ℝ) (n : ℕ) :
    weakLeakyTrans Apos Aneg ^ n = Matrix.fromBlocks (posTrans Apos Aneg ^ n)
      (weakUpperBlock (posTrans Apos Aneg) (negTrans Apos Aneg) n) 0 (posTrans Apos Aneg ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, weakUpperBlock_zero, ← Matrix.fromBlocks_one]
  | succ n ih =>
    rw [pow_succ, ih, weakLeakyTrans_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul, ← pow_succ]
    rw [add_comm (posTrans Apos Aneg ^ n * negTrans Apos Aneg), ← weakUpperBlock_succ_right]
/-- Upper-left block entry of $T_w^n$ is $(T_+^n)_{ij}$. -/
@[simp, grind =] lemma weakLeakyTrans_pow_inl_inl [DecidableEq V] (Apos Aneg : Matrix V V ℝ)
    (n : ℕ) (i j : V) : (weakLeakyTrans Apos Aneg ^ n) (Sum.inl i) (Sum.inl j) =
      (posTrans Apos Aneg ^ n) i j := by rw [weakLeakyTrans_pow]; rfl
/-- Upper-right block entry of $T_w^n$ is $(U_n)_{ij}$. -/
@[simp, grind =] lemma weakLeakyTrans_pow_inl_inr [DecidableEq V] (Apos Aneg : Matrix V V ℝ)
    (n : ℕ) (i j : V) : (weakLeakyTrans Apos Aneg ^ n) (Sum.inl i) (Sum.inr j) =
      weakUpperBlock (posTrans Apos Aneg) (negTrans Apos Aneg) n i j := by
  rw [weakLeakyTrans_pow]; rfl
/-- Lower-left block entry of $T_w^n$ vanishes for all $n$. -/
@[simp, grind =] lemma weakLeakyTrans_pow_inr_inl [DecidableEq V] (Apos Aneg : Matrix V V ℝ)
    (n : ℕ) (i j : V) : (weakLeakyTrans Apos Aneg ^ n) (Sum.inr i) (Sum.inl j) = 0 := by
  rw [weakLeakyTrans_pow]; rfl
/-- Lower-right block entry of $T_w^n$ is $(T_+^n)_{ij}$. -/
@[simp, grind =] lemma weakLeakyTrans_pow_inr_inr [DecidableEq V] (Apos Aneg : Matrix V V ℝ)
    (n : ℕ) (i j : V) : (weakLeakyTrans Apos Aneg ^ n) (Sum.inr i) (Sum.inr j) =
      (posTrans Apos Aneg ^ n) i j := by rw [weakLeakyTrans_pow]; rfl

/-- Entrywise nonnegativity of `weakUpperBlock` for $A_+, A_- \ge 0$ and positive degrees. -/
theorem weakUpperBlock_nonneg [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (n : ℕ) (i j : V) : 0 ≤ weakUpperBlock (posTrans Apos Aneg) (negTrans Apos Aneg) n i j := by
  simpa only [weakLeakyTrans_pow_inl_inr] using
    ((isRowSubstochastic_weakLeakyTrans hpos hneg hk).pow n).nonneg (Sum.inl i) (Sum.inr j)

/-- Monotone decay of row survival mass $\sum_b (T_w^n)_{ab}$ for a row-substochastic $T_w$. -/
theorem weakLeakyTrans_pow_row_sum_antitone [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (n : ℕ) (a : V ⊕ V) : ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ (n + 1)) a b ≤
      ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ n) a b :=
  (isRowSubstochastic_weakLeakyTrans hpos hneg hk).rowSum_pow_succ_le a n

/-- Total survival probability bound $\sum_j ((T_+^n)_{ij} + (U_n)_{ij}) \le 1$. -/
theorem weakUpperBlock_sub_le [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (n : ℕ) (i : V) : ∑ j : V, weakUpperBlock (posTrans Apos Aneg) (negTrans Apos Aneg) n i j ≤
      1 - ∑ j : V, (posTrans Apos Aneg ^ n) i j := by
  have hb := ((isRowSubstochastic_weakLeakyTrans hpos hneg hk).pow n).rowSum_le_one (Sum.inl i)
  rw [Fintype.sum_sum_type] at hb
  simp only [weakLeakyTrans_pow_inl_inl, weakLeakyTrans_pow_inl_inr] at hb; linarith

/-- Binomial-weighted upper-right block formula
$\sum_{i=0}^{n-1} \binom{n-1}{i} T_+^i T_- T_+^{n-1-i}$ with extraneous $\binom{n-1}{i}$. -/
def paperErrataUpperBlock [DecidableEq V] (Tpos Tneg : Matrix V V ℝ) (n : ℕ) : Matrix V V ℝ :=
  ∑ i ∈ Finset.range n, (Nat.choose (n - 1) i : ℝ) • (Tpos ^ i * Tneg * Tpos ^ (n - 1 - i))
/-- Definitional formula for `paperErrataUpperBlock`. -/
lemma paperErrataUpperBlock_def [DecidableEq V] (Tpos Tneg : Matrix V V ℝ) (n : ℕ) :
    paperErrataUpperBlock Tpos Tneg n = ∑ i ∈ Finset.range n,
      (Nat.choose (n - 1) i : ℝ) • (Tpos ^ i * Tneg * Tpos ^ (n - 1 - i)) := by rfl

/-- Counterexample showing the binomial-weighted formula for $U_n$ disagrees with $T_w^n$ on a
connected 3-node signed triangle at $n = 3$ ($1/4 \ne 1/2$). -/
theorem errata_weakUpperBlock_counterexample :
    let Apos : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then 1 else 0
    let Aneg : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then 1 else 0
    Apos.IsSymm ∧ Aneg.IsSymm ∧ (∀ i j, 0 ≤ Apos i j) ∧ (∀ i j, 0 ≤ Aneg i j) ∧
      (∀ i j, Apos i j = 0 ∨ Aneg i j = 0) ∧ (∀ i, 0 < nodeDeg Apos Aneg i) ∧
      (weakLeakyTrans Apos Aneg ^ 3) (Sum.inl 0) (Sum.inr 0) ≠
        paperErrataUpperBlock (posTrans Apos Aneg) (negTrans Apos Aneg) 3 0 0 := by
  intro Apos Aneg
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Apos],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Aneg],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Apos],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Aneg],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Apos, Aneg],
    fun i ↦ by fin_cases i <;> simp [nodeDeg_def, Fin.sum_univ_three, Apos, Aneg], ?_⟩
  rw [weakLeakyTrans_pow_inl_inr]
  simp [weakUpperBlock_def, paperErrataUpperBlock_def, Finset.sum_range_succ, Matrix.mul_apply,
    Fin.sum_univ_three, posTrans_apply, negTrans_apply, nodeDeg_def, pow_two, Apos, Aneg]

end WeakLeakyWalk

section WeakRestart

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restart block $M_x$: zero except column `x`, where `(i, x)` is $\sum_r T_{-;ir}$. -/
noncomputable def weakRestartBlock (Apos Aneg : Matrix V V ℝ) (x : V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if j = x then ∑ r, negTrans Apos Aneg i r else 0
/-- Definitional formula for `weakRestartBlock`. -/
lemma weakRestartBlock_def (Apos Aneg : Matrix V V ℝ) (x : V) : weakRestartBlock Apos Aneg x =
    Matrix.of fun i j ↦ if j = x then ∑ r, negTrans Apos Aneg i r else 0 := by rfl
/-- Entrywise evaluation of `weakRestartBlock`. -/
@[simp, grind =] lemma weakRestartBlock_apply (Apos Aneg : Matrix V V ℝ) (x i j : V) :
    weakRestartBlock Apos Aneg x i j = if j = x then ∑ r, negTrans Apos Aneg i r else 0 := by rfl

/-- Node-anchored weak-walk restart matrix
$T_x = \begin{pmatrix} T_+ & T_- \\ M_x & T_+ \end{pmatrix}$. -/
noncomputable def weakRestartTrans (Apos Aneg : Matrix V V ℝ) (x : V) :
    Matrix (V ⊕ V) (V ⊕ V) ℝ := Matrix.fromBlocks (posTrans Apos Aneg) (negTrans Apos Aneg)
  (weakRestartBlock Apos Aneg x) (posTrans Apos Aneg)
/-- Definitional block formula for `weakRestartTrans`. -/
lemma weakRestartTrans_def (Apos Aneg : Matrix V V ℝ) (x : V) : weakRestartTrans Apos Aneg x =
    Matrix.fromBlocks (posTrans Apos Aneg) (negTrans Apos Aneg)
      (weakRestartBlock Apos Aneg x) (posTrans Apos Aneg) := by rfl
/-- Upper-left (`inl`, `inl`) entry of `weakRestartTrans`. -/
@[simp, grind =] lemma weakRestartTrans_apply_inl_inl (Apos Aneg : Matrix V V ℝ) (x i j : V) :
    weakRestartTrans Apos Aneg x (Sum.inl i) (Sum.inl j) = posTrans Apos Aneg i j := by rfl
/-- Upper-right (`inl`, `inr`) entry of `weakRestartTrans`. -/
@[simp, grind =] lemma weakRestartTrans_apply_inl_inr (Apos Aneg : Matrix V V ℝ) (x i j : V) :
    weakRestartTrans Apos Aneg x (Sum.inl i) (Sum.inr j) = negTrans Apos Aneg i j := by rfl
/-- Lower-left (`inr`, `inl`) entry of `weakRestartTrans`. -/
@[simp, grind =] lemma weakRestartTrans_apply_inr_inl (Apos Aneg : Matrix V V ℝ) (x i j : V) :
    weakRestartTrans Apos Aneg x (Sum.inr i) (Sum.inl j) =
      if j = x then ∑ r, negTrans Apos Aneg i r else 0 := by rfl
/-- Lower-right (`inr`, `inr`) entry of `weakRestartTrans`. -/
@[simp, grind =] lemma weakRestartTrans_apply_inr_inr (Apos Aneg : Matrix V V ℝ) (x i j : V) :
    weakRestartTrans Apos Aneg x (Sum.inr i) (Sum.inr j) = posTrans Apos Aneg i j := by rfl

/-- For $A_+, A_- \ge 0$ and positive node degrees, $T_x$ is `IsStochasticMatrix`. -/
theorem isStochasticMatrix_weakRestartTrans {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (x : V) : IsStochasticMatrix (weakRestartTrans Apos Aneg x) := by
  have hk_ne : ∀ i, nodeDeg Apos Aneg i ≠ 0 := fun i ↦ (hk i).ne'
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j)
    · rw [weakRestartTrans_apply_inl_inl, posTrans_apply]; exact div_nonneg (hpos i j) (hk i).le
    · rw [weakRestartTrans_apply_inl_inr, negTrans_apply]; exact div_nonneg (hneg i j) (hk i).le
    · simp only [weakRestartTrans_apply_inr_inl]; split_ifs
      · exact Finset.sum_nonneg fun r _ ↦ by
          rw [negTrans_apply]; exact div_nonneg (hneg i r) (hk i).le
      · exact le_rfl
    · rw [weakRestartTrans_apply_inr_inr, posTrans_apply]; exact div_nonneg (hpos i j) (hk i).le
  · rintro (i | i) <;> rw [Fintype.sum_sum_type]
    · simp only [weakRestartTrans_apply_inl_inl, weakRestartTrans_apply_inl_inr,
        ← Finset.sum_add_distrib, posTrans_apply, negTrans_apply, ← add_div, ← Finset.sum_div,
        ← nodeDeg_def]; exact div_self (hk_ne i)
    · simp only [weakRestartTrans_apply_inr_inl, weakRestartTrans_apply_inr_inr, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, ← Finset.sum_add_distrib, negTrans_apply, posTrans_apply,
        ← add_div, ← Finset.sum_div]
      simp_rw [add_comm (Aneg i _)]; rw [← nodeDeg_def]; exact div_self (hk_ne i)

/-- Stationary distribution $\mathbf{n}_x = (1 - p_w)\mathbf{e}_{\mathrm{inl}\, x}
(I - p_w T_x)^{-1}$ of the weak random walk with restart pinned at `x`. -/
noncomputable def weakRwrStationary (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x : V) : V ⊕ V → ℝ :=
  (1 - pw) • (Pi.single (Sum.inl x) (1 : ℝ) ᵥ* (1 - pw • weakRestartTrans Apos Aneg x)⁻¹)
/-- Definitional formula for `weakRwrStationary`. -/
lemma weakRwrStationary_def (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x : V) :
    weakRwrStationary Apos Aneg pw x = (1 - pw) •
      (Pi.single (Sum.inl x) (1 : ℝ) ᵥ* (1 - pw • weakRestartTrans Apos Aneg x)⁻¹) := by rfl
/-- Entrywise evaluation of `weakRwrStationary`. -/
@[simp, grind =] lemma weakRwrStationary_apply (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x : V)
    (a : V ⊕ V) : weakRwrStationary Apos Aneg pw x a =
      (1 - pw) * ((1 - pw • weakRestartTrans Apos Aneg x)⁻¹ (Sum.inl x) a) := by
  simp [weakRwrStationary_def]

/-- Fixed-point equation $\mathbf{n}_x = (1 - p_w)\mathbf{e}_{\mathrm{inl}\, x} +
p_w (\mathbf{n}_x T_x)$ for the weak RWR stationary state. -/
theorem weakRwrStationary_fixedPoint {Apos Aneg : Matrix V V ℝ} {x : V}
    (hTx : IsStochasticMatrix (weakRestartTrans Apos Aneg x)) {pw : ℝ} (hpw₀ : 0 ≤ pw)
    (hpw₁ : pw < 1) : weakRwrStationary Apos Aneg pw x = (1 - pw) • Pi.single (Sum.inl x) (1 : ℝ) +
      pw • (weakRwrStationary Apos Aneg pw x ᵥ* weakRestartTrans Apos Aneg x) := by
  set M := weakRestartTrans Apos Aneg x; have hM := isRowSubstochastic_of_isStochasticMatrix hTx
  have hinv_mul : (1 - pw • M)⁻¹ * (1 - pw • M) = 1 := by
    rw [inv_one_sub_smul_eq_neumannSeries hM hpw₀ hpw₁]
    exact mul_eq_one_comm.mp (one_sub_smul_mul_neumannSeries hM hpw₀ hpw₁)
  have hsplit : (1 - pw • M)⁻¹ = 1 + pw • ((1 - pw • M)⁻¹ * M) := by
    calc (1 - pw • M)⁻¹ = (1 - pw • M)⁻¹ * (1 - pw • M + pw • M) := by simp
      _ = 1 + pw • ((1 - pw • M)⁻¹ * M) := by rw [Matrix.mul_add, hinv_mul, Matrix.mul_smul]
  rw [weakRwrStationary_def]; conv_lhs => rw [hsplit]
  simp [M, Matrix.vecMul_add, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, smul_add, smul_smul,
    mul_comm, Matrix.smul_vecMul]

/-- Entrywise nonnegativity of `weakRwrStationary` for $0 \le p_w < 1$. -/
theorem weakRwrStationary_nonneg {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (x : V) (a : V ⊕ V) :
    0 ≤ weakRwrStationary Apos Aneg pw x a := by
  rw [weakRwrStationary_apply]
  exact mul_nonneg (sub_nonneg.mpr hpw₁.le) (inv_one_sub_smul_nonneg_of_substochastic
    (isRowSubstochastic_of_isStochasticMatrix (isStochasticMatrix_weakRestartTrans hpos hneg hk x))
    hpw₀ hpw₁ (Sum.inl x) a)

/-- Total probability mass of `weakRwrStationary` equals `1`. -/
theorem sum_weakRwrStationary {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (x : V) :
    ∑ a : V ⊕ V, weakRwrStationary Apos Aneg pw x a = 1 := by
  have hTx := isStochasticMatrix_weakRestartTrans hpos hneg hk x
  have hM := isRowSubstochastic_of_isStochasticMatrix hTx
  simp only [weakRwrStationary_apply, ← Finset.mul_sum,
    inv_one_sub_smul_eq_neumannSeries hM hpw₀ hpw₁, neumannSeries_apply]
  rw [← Summable.tsum_finsetSum (fun a _ ↦ summable_neumannSeries_entry hM hpw₀ hpw₁ _ a)]
  have hrow : ∀ m : ℕ, ∑ a : V ⊕ V, pw ^ m * (weakRestartTrans Apos Aneg x ^ m) (Sum.inl x) a =
      pw ^ m := fun m ↦ by
    rw [← Finset.mul_sum, (isStochasticMatrix_pow hTx m).row_sum (Sum.inl x), mul_one]
  simp_rw [hrow, tsum_geometric_of_lt_one hpw₀ hpw₁]; field_simp [sub_ne_zero.mpr hpw₁.ne']

/-- Positive-walker block $\kappa_{\text{weak},+}$ of the weak-walk similarity matrix. -/
noncomputable def weakPosSimilarity (Apos Aneg : Matrix V V ℝ) (pw : ℝ) : Matrix V V ℝ :=
  Matrix.of fun x j ↦ weakRwrStationary Apos Aneg pw x (Sum.inl j)
/-- Definitional formula for `weakPosSimilarity`. -/
lemma weakPosSimilarity_def (Apos Aneg : Matrix V V ℝ) (pw : ℝ) : weakPosSimilarity Apos Aneg pw =
    Matrix.of fun x j ↦ weakRwrStationary Apos Aneg pw x (Sum.inl j) := by rfl
/-- Entrywise evaluation of `weakPosSimilarity`. -/
@[simp, grind =] lemma weakPosSimilarity_apply (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x j : V) :
    weakPosSimilarity Apos Aneg pw x j = weakRwrStationary Apos Aneg pw x (Sum.inl j) := by rfl

/-- Negative-walker block $\kappa_{\text{weak},-}$ of the weak-walk similarity matrix. -/
noncomputable def weakNegSimilarity (Apos Aneg : Matrix V V ℝ) (pw : ℝ) : Matrix V V ℝ :=
  Matrix.of fun x j ↦ weakRwrStationary Apos Aneg pw x (Sum.inr j)
/-- Definitional formula for `weakNegSimilarity`. -/
lemma weakNegSimilarity_def (Apos Aneg : Matrix V V ℝ) (pw : ℝ) : weakNegSimilarity Apos Aneg pw =
    Matrix.of fun x j ↦ weakRwrStationary Apos Aneg pw x (Sum.inr j) := by rfl
/-- Entrywise evaluation of `weakNegSimilarity`. -/
@[simp, grind =] lemma weakNegSimilarity_apply (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x j : V) :
    weakNegSimilarity Apos Aneg pw x j = weakRwrStationary Apos Aneg pw x (Sum.inr j) := by rfl

/-- Row sums of $\kappa_{\text{weak},+} + \kappa_{\text{weak},-}$ equal `1`. -/
theorem weakPosSimilarity_add_weakNegSimilarity_row_sum {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (x : V) :
    ∑ j : V, (weakPosSimilarity Apos Aneg pw x j + weakNegSimilarity Apos Aneg pw x j) = 1 := by
  have h := sum_weakRwrStationary hpos hneg hk hpw₀ hpw₁ x; rw [Fintype.sum_sum_type] at h
  simpa only [Finset.sum_add_distrib, weakPosSimilarity_apply, weakNegSimilarity_apply] using h

/-- Signed weak-walk similarity $S_{\text{weak}} = \kappa_{\text{weak},+} -
\kappa_{\text{weak},-}$. -/
noncomputable def weakSignedSimilarity (Apos Aneg : Matrix V V ℝ) (pw : ℝ) : Matrix V V ℝ :=
  weakPosSimilarity Apos Aneg pw - weakNegSimilarity Apos Aneg pw
/-- Definitional formula for `weakSignedSimilarity`. -/
lemma weakSignedSimilarity_def (Apos Aneg : Matrix V V ℝ) (pw : ℝ) :
    weakSignedSimilarity Apos Aneg pw =
      weakPosSimilarity Apos Aneg pw - weakNegSimilarity Apos Aneg pw := by rfl
/-- Entrywise evaluation of `weakSignedSimilarity`. -/
@[simp, grind =] lemma weakSignedSimilarity_apply (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x j : V) :
    weakSignedSimilarity Apos Aneg pw x j =
      weakPosSimilarity Apos Aneg pw x j - weakNegSimilarity Apos Aneg pw x j := by rfl

/-- Symmetrized weak-walk similarity $S_{\text{weak}} + S_{\text{weak}}^{\mathsf{T}}$. -/
noncomputable def weakSymmSignedSimilarity (Apos Aneg : Matrix V V ℝ) (pw : ℝ) : Matrix V V ℝ :=
  weakSignedSimilarity Apos Aneg pw + (weakSignedSimilarity Apos Aneg pw)ᵀ
/-- Definitional formula for `weakSymmSignedSimilarity`. -/
lemma weakSymmSignedSimilarity_def (Apos Aneg : Matrix V V ℝ) (pw : ℝ) :
    weakSymmSignedSimilarity Apos Aneg pw =
      weakSignedSimilarity Apos Aneg pw + (weakSignedSimilarity Apos Aneg pw)ᵀ := by rfl
/-- Entrywise evaluation of `weakSymmSignedSimilarity`. -/
@[simp, grind =] lemma weakSymmSignedSimilarity_apply (Apos Aneg : Matrix V V ℝ) (pw : ℝ)
    (x j : V) : weakSymmSignedSimilarity Apos Aneg pw x j =
      weakSignedSimilarity Apos Aneg pw x j + weakSignedSimilarity Apos Aneg pw j x := by rfl
/-- `weakSymmSignedSimilarity` is symmetric. -/
theorem weakSymmSignedSimilarity_isSymm (Apos Aneg : Matrix V V ℝ) (pw : ℝ) :
    (weakSymmSignedSimilarity Apos Aneg pw).IsSymm := by ext i j; simp [add_comm]

/-- Iterative leakage-reset map: evolves `u` by $p_w (\mathbf{u} T_w)$ and resets leaked mass
$1 - p_w (\mathbf{u} T_w) \cdot \mathbf{1}$ to $\mathbf{e}_{\mathrm{inl}\, x}$. -/
noncomputable def weakIterReset (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x : V) (u : V ⊕ V → ℝ) :
    V ⊕ V → ℝ := (1 - pw * ∑ b, (u ᵥ* weakLeakyTrans Apos Aneg) b) •
  Pi.single (Sum.inl x) (1 : ℝ) + pw • (u ᵥ* weakLeakyTrans Apos Aneg)
/-- Definitional formula for `weakIterReset`. -/
lemma weakIterReset_def (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x : V) (u : V ⊕ V → ℝ) :
    weakIterReset Apos Aneg pw x u = (1 - pw * ∑ b, (u ᵥ* weakLeakyTrans Apos Aneg) b) •
      Pi.single (Sum.inl x) (1 : ℝ) + pw • (u ᵥ* weakLeakyTrans Apos Aneg) := by rfl

/-- `weakIterReset` preserves total probability mass `1`. -/
theorem sum_weakIterReset (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x : V) (u : V ⊕ V → ℝ) :
    ∑ a : V ⊕ V, weakIterReset Apos Aneg pw x u a = 1 := by
  simp only [weakIterReset_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]; ring

/-- Decomposition of `u ᵥ* T_x` into `u ᵥ* T_w` plus leaked mass teleported to `Sum.inl x`. -/
theorem vecMul_weakRestartTrans_eq (Apos Aneg : Matrix V V ℝ) (x : V) (u : V ⊕ V → ℝ) :
    u ᵥ* weakRestartTrans Apos Aneg x = u ᵥ* weakLeakyTrans Apos Aneg +
      (∑ i : V, u (Sum.inr i) * ∑ r : V, negTrans Apos Aneg i r) •
        Pi.single (Sum.inl x) (1 : ℝ) := by
  ext (j | j)
  · by_cases hjx : j = x
    · subst hjx; simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
    · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hjx]
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

/-- Equivalence between `weakIterReset` and $(1 - p_w)\mathbf{e}_{\mathrm{inl}\, x} +
p_w (\mathbf{u} T_x)$ for normalized state vectors $\sum_a u_a = 1$. -/
theorem weakIterReset_eq_weakRestartTrans_step {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) (pw : ℝ) (x : V) {u : V ⊕ V → ℝ}
    (hu : ∑ a : V ⊕ V, u a = 1) : weakIterReset Apos Aneg pw x u =
    (1 - pw) • Pi.single (Sum.inl x) (1 : ℝ) + pw • (u ᵥ* weakRestartTrans Apos Aneg x) := by
  rw [weakIterReset_def, sum_vecMul_weakLeakyTrans hk u, hu, vecMul_weakRestartTrans_eq,
    smul_add, smul_smul, ← add_assoc, add_right_comm ((1 - pw) • _), ← add_smul]
  congr 2; ring

/-- Iterative weak-walk state sequence from $\mathbf{e}_{\mathrm{inl}\, x}$ via `weakIterReset`. -/
noncomputable def weakIterState (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x : V) : ℕ → V ⊕ V → ℝ
  | 0 => Pi.single (Sum.inl x) (1 : ℝ)
  | k + 1 => weakIterReset Apos Aneg pw x (weakIterState Apos Aneg pw x k)
/-- Initial state `k = 0` of `weakIterState`. -/
@[simp, grind =] lemma weakIterState_zero (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x : V) :
    weakIterState Apos Aneg pw x 0 = Pi.single (Sum.inl x) (1 : ℝ) := by rfl
/-- Step recurrence `k + 1` of `weakIterState`. -/
@[simp, grind =] lemma weakIterState_succ (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x : V) (k : ℕ) :
    weakIterState Apos Aneg pw x (k + 1) =
      weakIterReset Apos Aneg pw x (weakIterState Apos Aneg pw x k) := by rfl

/-- Every iterate `weakIterState` has total mass `1`. -/
theorem sum_weakIterState (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (x : V) (k : ℕ) :
    ∑ a : V ⊕ V, weakIterState Apos Aneg pw x k a = 1 := by
  cases k with
  | zero => simp [Pi.single_apply]
  | succ k => exact sum_weakIterReset Apos Aneg pw x (weakIterState Apos Aneg pw x k)

/-- Every step of `weakIterState` satisfies the restart recurrence under $T_x$. -/
theorem weakIterState_succ_eq_weakRestartTrans {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0) (pw : ℝ) (x : V) (k : ℕ) :
    weakIterState Apos Aneg pw x (k + 1) = (1 - pw) • Pi.single (Sum.inl x) (1 : ℝ) +
      pw • (weakIterState Apos Aneg pw x k ᵥ* weakRestartTrans Apos Aneg x) :=
  weakIterReset_eq_weakRestartTrans_step hk pw x (sum_weakIterState Apos Aneg pw x k)

/-- Exact $k$-step error $\mathbf{u}_k - \mathbf{n}_x = p_w^k ((\mathbf{u}_0 - \mathbf{n}_x)
T_x^k)$ for the iterative weak RWR process. -/
theorem weakIterState_sub_weakRwrStationary {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (x : V) :
    ∀ k : ℕ, weakIterState Apos Aneg pw x k - weakRwrStationary Apos Aneg pw x =
      pw ^ k • ((weakIterState Apos Aneg pw x 0 - weakRwrStationary Apos Aneg pw x) ᵥ*
        weakRestartTrans Apos Aneg x ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := weakIterState_sub_weakRwrStationary hpos hneg hk hpw₀ hpw₁ x k
    rw [weakIterState_succ_eq_weakRestartTrans (fun i ↦ (hk i).ne')]
    conv_lhs => rw [weakRwrStationary_fixedPoint
      (isStochasticMatrix_weakRestartTrans hpos hneg hk x) hpw₀ hpw₁]
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.sub_vecMul, ih, Matrix.smul_vecMul,
      smul_smul, ← pow_succ', Matrix.vecMul_vecMul, ← pow_succ]

/-- Geometric convergence $\lim_{k \to \infty} \mathbf{u}_k = \mathbf{n}_x$ for $0 \le p_w < 1$. -/
theorem weakIterState_tendsto_weakRwrStationary {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (x : V) : Tendsto
      (fun k ↦ weakIterState Apos Aneg pw x k) atTop (nhds (weakRwrStationary Apos Aneg pw x)) := by
  have hTx := isStochasticMatrix_weakRestartTrans hpos hneg hk x
  have hsub := isRowSubstochastic_of_isStochasticMatrix hTx
  rw [tendsto_pi_nhds]; intro y; rw [← tendsto_sub_nhds_zero_iff]
  set d := weakIterState Apos Aneg pw x 0 - weakRwrStationary Apos Aneg pw x
  set C := ∑ a : V ⊕ V, |d a|
  refine squeeze_zero_norm (fun k ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hpw₀ hpw₁).mul_const C)
  rw [Real.norm_eq_abs, ← Pi.sub_apply,
    congrFun (weakIterState_sub_weakRwrStationary hpos hneg hk hpw₀ hpw₁ x k) y]
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg hpw₀ k),
    Matrix.vecMul, dotProduct]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (pow_nonneg hpw₀ k)
  exact Finset.sum_le_sum fun a _ ↦ by
    rw [abs_mul, abs_of_nonneg ((isStochasticMatrix_pow hTx k).1 a y)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((hsub.pow k).le_one a y)

/-- Finite-iterate weak signed similarity matrix at iteration `k`:
$u_{x,k}(\mathrm{inl}\, j) - u_{x,k}(\mathrm{inr}\, j)$ (Eqs. (24)/(28)). -/
noncomputable def weakIterSignedSimilarity (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (k : ℕ) :
    Matrix V V ℝ := Matrix.of fun x j ↦
  weakIterState Apos Aneg pw x k (Sum.inl j) - weakIterState Apos Aneg pw x k (Sum.inr j)
/-- Definitional formula for `weakIterSignedSimilarity`. -/
lemma weakIterSignedSimilarity_def (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (k : ℕ) :
    weakIterSignedSimilarity Apos Aneg pw k = Matrix.of fun x j ↦
      weakIterState Apos Aneg pw x k (Sum.inl j) - weakIterState Apos Aneg pw x k (Sum.inr j) :=
  by rfl
/-- Entrywise evaluation of `weakIterSignedSimilarity`. -/
@[simp, grind =] lemma weakIterSignedSimilarity_apply (Apos Aneg : Matrix V V ℝ) (pw : ℝ)
    (k : ℕ) (x j : V) : weakIterSignedSimilarity Apos Aneg pw k x j =
      weakIterState Apos Aneg pw x k (Sum.inl j) - weakIterState Apos Aneg pw x k (Sum.inr j) :=
  by rfl

/-- Entrywise convergence of `weakIterSignedSimilarity` to `weakSignedSimilarity`
for $0 \le p_w < 1$. -/
theorem weakIterSignedSimilarity_tendsto_apply {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (x j : V) :
    Tendsto (fun k ↦ weakIterSignedSimilarity Apos Aneg pw k x j) atTop
      (nhds (weakSignedSimilarity Apos Aneg pw x j)) := by
  have ht := tendsto_pi_nhds.mp (weakIterState_tendsto_weakRwrStationary hpos hneg hk hpw₀ hpw₁ x)
  simpa only [weakIterSignedSimilarity_apply, weakSignedSimilarity_apply,
    weakPosSimilarity_apply, weakNegSimilarity_apply] using (ht (Sum.inl j)).sub (ht (Sum.inr j))

/-- Convergence of `weakIterSignedSimilarity` to `weakSignedSimilarity` ($0 \le p_w < 1$). -/
theorem weakIterSignedSimilarity_tendsto {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) :
    Tendsto (fun k ↦ weakIterSignedSimilarity Apos Aneg pw k) atTop
      (nhds (weakSignedSimilarity Apos Aneg pw)) :=
  tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun j ↦
    weakIterSignedSimilarity_tendsto_apply hpos hneg hk hpw₀ hpw₁ x j

end WeakRestart

section WeakParameterFree

variable {V : Type*} [Fintype V]

/-- If every node reaches a negative edge in `(unsignedAdj Apos Aneg).supportDigraph`, every row
of $T_+^m$ strictly contracts below `1` for some `m > 0`. -/
theorem exists_pow_posTrans_rowSum_lt_one_of_reaches_neg [DecidableEq V]
    {Apos Aneg : Matrix V V ℝ} (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j)
    (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hreach : ∀ i : V, ∃ j : V, (0 < ∑ r : V, negTrans Apos Aneg j r) ∧
      Relation.ReflTransGen (unsignedAdj Apos Aneg).supportDigraph.Adj i j) :
    ∀ i : V, ∃ m : ℕ, 0 < m ∧ ∑ j : V, (posTrans Apos Aneg ^ m) i j < 1 := by
  intro i; obtain ⟨j, hj, hrt⟩ := hreach i
  have hTpos := isRowSubstochastic_posTrans hpos hneg hk
  have hTu := isStochasticMatrix_unsignedTrans hpos hneg hk
  have hbase : ∀ v : V, 0 < ∑ r : V, negTrans Apos Aneg v r →
      ∑ l : V, (posTrans Apos Aneg ^ 1) v l < 1 := fun v hv ↦ by
    have hsum : ∑ l : V, posTrans Apos Aneg v l + ∑ r : V, negTrans Apos Aneg v r = 1 := by
      simpa only [← Finset.sum_add_distrib, ← Matrix.add_apply, posTrans_add_negTrans] using hTu.2 v
    rw [pow_one]; linarith
  refine Relation.ReflTransGen.head_induction_on hrt ⟨1, Nat.one_pos, hbase j hj⟩ ?_
  intro u k huk _ ih; by_cases hneg_uk : 0 < Aneg u k
  · exact ⟨1, Nat.one_pos, hbase u <| Finset.sum_pos'
      (fun r _ ↦ by rw [negTrans_apply]; exact div_nonneg (hneg u r) (hk u).le)
      ⟨k, Finset.mem_univ k, by rw [negTrans_apply]; exact div_pos hneg_uk (hk u)⟩⟩
  · have hadj : 0 < unsignedAdj Apos Aneg u k := (Matrix.supportDigraph_adj _ _ _).mp huk
    rw [unsignedAdj_apply, le_antisymm (not_lt.mp hneg_uk) (hneg u k), add_zero] at hadj
    have hTpos_uk : 0 < posTrans Apos Aneg u k := by rw [posTrans_apply]; exact div_pos hadj (hk u)
    obtain ⟨m, _, hm_lt⟩ := ih; refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    have hpow : ∑ l : V, (posTrans Apos Aneg ^ (m + 1)) u l =
        ∑ c : V, posTrans Apos Aneg u c * ∑ l : V, (posTrans Apos Aneg ^ m) c l := by
      simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hpow]
    have hlt := Finset.sum_lt_sum
      (fun c _ ↦ mul_le_of_le_one_right (hTpos.nonneg u c) ((hTpos.pow m).rowSum_le_one c))
      ⟨k, Finset.mem_univ k, by simpa only [mul_one] using mul_lt_mul_of_pos_left hm_lt hTpos_uk⟩
    simpa only [mul_one] using hlt.trans_le (hTpos.rowSum_le_one u)

/-- Under `exists_pow_posTrans_rowSum_lt_one_of_reaches_neg`, $\rho(T_+) < 1$. -/
theorem perronRoot_posTrans_lt_one_of_reaches_neg {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hreach : ∀ i : V, ∃ j : V, (0 < ∑ r : V, negTrans Apos Aneg j r) ∧
      Relation.ReflTransGen (unsignedAdj Apos Aneg).supportDigraph.Adj i j) :
    Matrix.perronRoot (posTrans Apos Aneg) < 1 := by
  classical
  exact Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one
    (isRowSubstochastic_posTrans hpos hneg hk)
    (exists_pow_posTrans_rowSum_lt_one_of_reaches_neg hpos hneg hk hreach)

/-- If every row of $T_+^m$ strictly contracts below `1` for some `m > 0`, every row of $T_w^P$
strictly contracts below `1` for some `P > 0`. -/
theorem exists_pow_weakLeakyTrans_rowSum_lt_one [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hrow : ∀ i : V, ∃ m : ℕ, 0 < m ∧ ∑ j : V, (posTrans Apos Aneg ^ m) i j < 1) :
    ∀ a : V ⊕ V, ∃ P : ℕ, 0 < P ∧ ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ P) a b < 1 := by
  obtain ⟨M, hM_pos, hM_lt⟩ :=
    (isRowSubstochastic_posTrans hpos hneg hk).exists_pow_forall_rowSum_lt_one hrow
  have hTw := isRowSubstochastic_weakLeakyTrans hpos hneg hk
  have hinr : ∀ u : V, ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ M) (Sum.inr u) b < 1 := fun u ↦ by
    rw [Fintype.sum_sum_type]
    simpa only [weakLeakyTrans_pow_inr_inl, weakLeakyTrans_pow_inr_inr,
      Finset.sum_const_zero, zero_add] using hM_lt u
  rintro (i | i)
  · refine ⟨M + M, Nat.add_pos_left hM_pos M, ?_⟩
    have hsplit : ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ (M + M)) (Sum.inl i) b =
        ∑ c : V ⊕ V, (weakLeakyTrans Apos Aneg ^ M) (Sum.inl i) c *
          ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ M) c b := by
      simp_rw [pow_add, Matrix.mul_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsplit]
    by_cases h0 : ∃ u₀ : V, 0 < (weakLeakyTrans Apos Aneg ^ M) (Sum.inl i) (Sum.inr u₀)
    · obtain ⟨u₀, hu₀⟩ := h0
      have hlt := Finset.sum_lt_sum
        (fun c _ ↦ mul_le_of_le_one_right ((hTw.pow M).nonneg (Sum.inl i) c)
          ((hTw.pow M).rowSum_le_one c))
        ⟨Sum.inr u₀, Finset.mem_univ _, by
          simpa only [mul_one] using mul_lt_mul_of_pos_left (hinr u₀) hu₀⟩
      simpa only [mul_one] using hlt.trans_le ((hTw.pow M).rowSum_le_one (Sum.inl i))
    · have hinr0 : ∀ u : V, (weakLeakyTrans Apos Aneg ^ M) (Sum.inl i) (Sum.inr u) = 0 :=
        fun u ↦ le_antisymm (not_lt.mp fun hlt ↦ h0 ⟨u, hlt⟩) ((hTw.pow M).nonneg _ _)
      rw [Fintype.sum_sum_type]; simp only [hinr0, zero_mul, Finset.sum_const_zero, add_zero]
      calc ∑ u : V, (weakLeakyTrans Apos Aneg ^ M) (Sum.inl i) (Sum.inl u) *
              ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ M) (Sum.inl u) b
          ≤ ∑ u : V, (posTrans Apos Aneg ^ M) i u := Finset.sum_le_sum fun u _ ↦ by
            rw [weakLeakyTrans_pow_inl_inl]
            exact mul_le_of_le_one_right
              (((isRowSubstochastic_posTrans hpos hneg hk).pow M).nonneg i u)
              ((hTw.pow M).rowSum_le_one (Sum.inl u))
        _ < 1 := hM_lt i
  · exact ⟨M, hM_pos, hinr i⟩

/-- Seneta spectral contraction $\rho(T_w) < 1$ from row-sum contraction of $T_+^m$. -/
theorem perronRoot_weakLeakyTrans_lt_one [DecidableEq V] {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hrow : ∀ i : V, ∃ m : ℕ, 0 < m ∧ ∑ j : V, (posTrans Apos Aneg ^ m) i j < 1) :
    Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1 :=
  Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one
    (isRowSubstochastic_weakLeakyTrans hpos hneg hk)
    (exists_pow_weakLeakyTrans_rowSum_lt_one hpos hneg hk hrow)

/-- Seneta spectral contraction $\rho(T_w) < 1$ when every node reaches a negative edge. -/
theorem perronRoot_weakLeakyTrans_lt_one_of_reaches_neg {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hreach : ∀ i : V, ∃ j : V, (0 < ∑ r : V, negTrans Apos Aneg j r) ∧
      Relation.ReflTransGen (unsignedAdj Apos Aneg).supportDigraph.Adj i j) :
    Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1 := by
  classical
  exact perronRoot_weakLeakyTrans_lt_one hpos hneg hk
    (exists_pow_posTrans_rowSum_lt_one_of_reaches_neg hpos hneg hk hreach)

variable [DecidableEq V]

/-- Asymptotic probability leakage $T_w^n \to 0$ as $n \to \infty$ when $\rho(T_w) < 1$. -/
theorem weakLeakyTrans_pow_tendsto_zero {Apos Aneg : Matrix V V ℝ}
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) :
    Tendsto (fun n : ℕ ↦ weakLeakyTrans Apos Aneg ^ n) atTop (nhds 0) :=
  Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ

/-- Parameter-free ($p_w = 1$) fundamental matrix $Q_1 = (I - T_w)^{-1}$. -/
noncomputable def weakFundMatOne (Apos Aneg : Matrix V V ℝ) : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  (1 - weakLeakyTrans Apos Aneg)⁻¹
/-- Definitional formula for `weakFundMatOne`. -/
lemma weakFundMatOne_def (Apos Aneg : Matrix V V ℝ) :
    weakFundMatOne Apos Aneg = (1 - weakLeakyTrans Apos Aneg)⁻¹ := by rfl

/-- Invertibility of $I - T_w$ when $\rho(T_w) < 1$. -/
theorem isUnit_one_sub_weakLeakyTrans {Apos Aneg : Matrix V V ℝ}
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) :
    IsUnit (1 - weakLeakyTrans Apos Aneg) := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ

/-- Neumann series `HasSum` for $(I - T_w)^{-1}$ when $\rho(T_w) < 1$. -/
theorem hasSum_weakLeakyTrans_pow_weakFundMatOne {Apos Aneg : Matrix V V ℝ}
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) :
    HasSum (fun n : ℕ ↦ weakLeakyTrans Apos Aneg ^ n) (weakFundMatOne Apos Aneg) :=
  Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ

/-- Series expansion $(I - T_w)^{-1} = \sum_{n=0}^\infty T_w^n$ when $\rho(T_w) < 1$. -/
theorem weakFundMatOne_eq_tsum {Apos Aneg : Matrix V V ℝ}
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) :
    weakFundMatOne Apos Aneg = ∑' n : ℕ, weakLeakyTrans Apos Aneg ^ n :=
  (hasSum_weakLeakyTrans_pow_weakFundMatOne hρ).tsum_eq.symm

/-- Left inverse identity $(I - T_w)^{-1} (I - T_w) = I$ when $\rho(T_w) < 1$. -/
theorem weakFundMatOne_mul_one_sub {Apos Aneg : Matrix V V ℝ}
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) :
    weakFundMatOne Apos Aneg * (1 - weakLeakyTrans Apos Aneg) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_weakLeakyTrans hρ))

/-- Right inverse identity $(I - T_w) (I - T_w)^{-1} = I$ when $\rho(T_w) < 1$. -/
theorem one_sub_mul_weakFundMatOne {Apos Aneg : Matrix V V ℝ}
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) :
    (1 - weakLeakyTrans Apos Aneg) * weakFundMatOne Apos Aneg = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_weakLeakyTrans hρ))

/-- Entrywise nonnegativity of $Q_1 = (I - T_w)^{-1}$ when $\rho(T_w) < 1$. -/
theorem weakFundMatOne_nonneg {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) (a b : V ⊕ V) :
    0 ≤ weakFundMatOne Apos Aneg a b :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
    (isRowSubstochastic_weakLeakyTrans hpos hneg hk).nonneg hρ a b

/-- Diagonal entries of $(I - T_w)^{-1}$ are at least `1` when $\rho(T_w) < 1$. -/
theorem one_le_weakFundMatOne_diag {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) (a : V ⊕ V) :
    1 ≤ weakFundMatOne Apos Aneg a a := by
  have hhas := Pi.hasSum.mp (Pi.hasSum.mp (hasSum_weakLeakyTrans_pow_weakFundMatOne hρ) a) a
  rw [← hhas.tsum_eq]
  exact (by simp : (weakLeakyTrans Apos Aneg ^ 0) a a = 1) ▸ hhas.summable.le_tsum 0 fun n _ ↦
    ((isRowSubstochastic_weakLeakyTrans hpos hneg hk).pow n).nonneg a a

/-- Row sums of $(I - T_w)^{-1}$ are at least `1` when $\rho(T_w) < 1$. -/
theorem one_le_sum_weakFundMatOne_row {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) (a : V ⊕ V) :
    1 ≤ ∑ b : V ⊕ V, weakFundMatOne Apos Aneg a b :=
  (one_le_weakFundMatOne_diag hpos hneg hk hρ a).trans
    (Finset.single_le_sum (fun b _ ↦ weakFundMatOne_nonneg hpos hneg hk hρ a b) (Finset.mem_univ a))

/-- Normalized parameter-free ($p_w = 1$) stationary distribution of $T_x$ seeded at node `x`. -/
noncomputable def weakStationaryOne (Apos Aneg : Matrix V V ℝ) (x : V) : V ⊕ V → ℝ :=
  (∑ b : V ⊕ V, weakFundMatOne Apos Aneg (Sum.inl x) b)⁻¹ •
    (Pi.single (Sum.inl x) (1 : ℝ) ᵥ* weakFundMatOne Apos Aneg)
/-- Definitional formula for `weakStationaryOne`. -/
lemma weakStationaryOne_def (Apos Aneg : Matrix V V ℝ) (x : V) : weakStationaryOne Apos Aneg x =
    (∑ b : V ⊕ V, weakFundMatOne Apos Aneg (Sum.inl x) b)⁻¹ •
      (Pi.single (Sum.inl x) (1 : ℝ) ᵥ* weakFundMatOne Apos Aneg) := by rfl
/-- Entrywise evaluation of `weakStationaryOne`. -/
@[simp, grind =] lemma weakStationaryOne_apply (Apos Aneg : Matrix V V ℝ) (x : V) (a : V ⊕ V) :
    weakStationaryOne Apos Aneg x a = (∑ b : V ⊕ V, weakFundMatOne Apos Aneg (Sum.inl x) b)⁻¹ *
      weakFundMatOne Apos Aneg (Sum.inl x) a := by simp [weakStationaryOne_def]

/-- Entrywise nonnegativity of `weakStationaryOne` when $\rho(T_w) < 1$. -/
theorem weakStationaryOne_nonneg {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) (x : V) (a : V ⊕ V) :
    0 ≤ weakStationaryOne Apos Aneg x a := by
  rw [weakStationaryOne_apply]
  exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun b _ ↦
    weakFundMatOne_nonneg hpos hneg hk hρ _ b)) (weakFundMatOne_nonneg hpos hneg hk hρ _ a)

/-- Total probability mass of `weakStationaryOne` equals `1` when $\rho(T_w) < 1$. -/
theorem sum_weakStationaryOne_eq_one {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) (x : V) :
    ∑ a : V ⊕ V, weakStationaryOne Apos Aneg x a = 1 := by
  simp only [weakStationaryOne_apply, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (one_le_sum_weakFundMatOne_row hpos hneg hk hρ (Sum.inl x))))

/-- Exact stationarity $\mathbf{n}_x^{(1)} T_x = \mathbf{n}_x^{(1)}$ at $p_w = 1$. -/
theorem weakStationaryOne_vecMul_weakRestartTrans {Apos Aneg : Matrix V V ℝ}
    (hk : ∀ i, nodeDeg Apos Aneg i ≠ 0)
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) (x : V) :
    weakStationaryOne Apos Aneg x ᵥ* weakRestartTrans Apos Aneg x =
      weakStationaryOne Apos Aneg x := by
  set v := Pi.single (Sum.inl x) (1 : ℝ) ᵥ* weakFundMatOne Apos Aneg
  have hv_sub : v - v ᵥ* weakLeakyTrans Apos Aneg = Pi.single (Sum.inl x) (1 : ℝ) := by
    calc v - v ᵥ* weakLeakyTrans Apos Aneg
        = v ᵥ* (1 - weakLeakyTrans Apos Aneg) := by simp [Matrix.vecMul_sub]
      _ = Pi.single (Sum.inl x) (1 : ℝ) ᵥ*
            (weakFundMatOne Apos Aneg * (1 - weakLeakyTrans Apos Aneg)) :=
          Matrix.vecMul_vecMul _ _ _
      _ = Pi.single (Sum.inl x) (1 : ℝ) := by rw [weakFundMatOne_mul_one_sub hρ, Matrix.vecMul_one]
  have hsum_sub : ∑ b : V ⊕ V, v b - ∑ b : V ⊕ V, (v ᵥ* weakLeakyTrans Apos Aneg) b = 1 := by
    have h1 : ∑ b : V ⊕ V, (v - v ᵥ* weakLeakyTrans Apos Aneg) b = 1 := by rw [hv_sub]; simp
    simpa only [Pi.sub_apply, Finset.sum_sub_distrib] using h1
  have hleak : ∑ i : V, v (Sum.inr i) * ∑ r : V, negTrans Apos Aneg i r = 1 := by
    linarith [sum_vecMul_weakLeakyTrans hk v]
  rw [weakStationaryOne_def, Matrix.smul_vecMul]
  change (∑ b : V ⊕ V, weakFundMatOne Apos Aneg (Sum.inl x) b)⁻¹ •
      (v ᵥ* weakRestartTrans Apos Aneg x) =
    (∑ b : V ⊕ V, weakFundMatOne Apos Aneg (Sum.inl x) b)⁻¹ • v
  rw [vecMul_weakRestartTrans_eq, hleak, one_smul, ← hv_sub, add_sub_cancel]

end WeakParameterFree

end Papers.arxiv_2406_08034
