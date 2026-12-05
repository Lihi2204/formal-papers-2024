module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, "Closing the duality
   gap of the generalized trace ratio problem", arXiv:2411.09187,
   https://arxiv.org/abs/2411.09187. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2411_09187.Defs

import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2411_09187.Farkas

/-!
# Spectral Sign Relaxation and Matrix S-Lemma

This module formalizes the Stiefel redundant matrix inequality, the spectral sign relaxation
sets and emptiness equivalences via Birkhoff's theorem, and the matrix S-lemma (in both trace
and Kronecker semidefinite forms) from Meijia Yang and Yong Xia, *Closing the duality gap of the
generalized trace ratio problem* (`arXiv:2411.09187`).

## Main declarations

- **Stiefel redundant inequality**: `stiefel_mul_transpose_le_one`, `le_of_transpose_mul_eq_one`.
- **Spectral sign relaxation sets and equivalences**: `lemma4S1`, `lemma4S1_def`,
  `mem_lemma4S1_iff`, `lemma4S2Global`, `lemma4S2Global_def`, `mem_lemma4S2Global_iff`,
  `lemma4S2Entrywise`, `lemma4S2Entrywise_def`, `mem_lemma4S2Entrywise_iff`,
  `lemma4_R1_entrywise`, `lemma4_R1_global_counterexample`, `not_lemma4_R1_global`,
  `lemma4_R2`, `lemma4_R2_entrywise`.
- **Matrix S-lemma**: `matrix_s_lemma`, `matrix_s_lemma_kronecker`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2411.09187`):
- Section 2, `\label{lemma1}`: `stiefel_mul_transpose_le_one`, `le_of_transpose_mul_eq_one`.
- Section 2, `\label{lemma4}`: `lemma4S1`, `lemma4S2Global`, `lemma4S2Entrywise`,
  `lemma4_R1_entrywise`, `lemma4_R1_global_counterexample`, `not_lemma4_R1_global`,
  `lemma4_R2`, `lemma4_R2_entrywise`.
- Section 2, `\label{thmM}` and `\label{eqM6}`: `matrix_s_lemma`, `matrix_s_lemma_kronecker`.

## Formalization notes

In Section 2 (`\label{lemma4}`, `arXiv:2411.09187v1`), the spectral sign relaxation set $S_2$ is
written with a leading sign $\pm U_q \sqrt{Z} U_h^\top$. When $\pm$ is read literally as a global
scalar sign $s \in \{1, -1\}$ (`lemma4S2Global`), the inclusion $S_1 \subseteq S_2$ fails for
$n = p = 2$, $H = Q = \mathrm{Diag}(1, -2)$, $U_h = U_q = I_2$, and
$X = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ (`lemma4_R1_global_counterexample`,
`not_lemma4_R1_global`). Allowing independent entrywise signs $Y_{ij} = \pm \sqrt{Z_{ij}}$
(`lemma4S2Entrywise`) restores the inclusion $S_1 \subseteq S_2$ (`lemma4_R1_entrywise`), while
the emptiness equivalence $S_1 = \emptyset \leftrightarrow S_2 = \emptyset$ remains valid under both
formulations (`lemma4_R2`, `lemma4_R2_entrywise`).
-/

@[expose] public section

namespace Papers.arxiv_2411_09187

open scoped BigOperators Kronecker Matrix MatrixOrder

/-! ### 1. Stiefel Redundant Matrix Inequality -/

/-- For any real matrix $X \in \mathbb{R}^{n \times p}$ satisfying $X^\top X = I_p$, the outer
product $X X^\top$ satisfies $X X^\top \preceq I_n$. -/
theorem stiefel_mul_transpose_le_one {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Xᵀ * X = 1) :
    X * Xᵀ ≤ (1 : Matrix (Fin n) (Fin n) ℝ) :=
  mul_transpose_self_le_one_of_mem_stiefelSet ((mem_stiefelSet_iff).mpr hX)

/-- Any real matrix $X \in \mathbb{R}^{n \times p}$ with $X^\top X = I_p$ satisfies $p \le n$. -/
theorem le_of_transpose_mul_eq_one {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Xᵀ * X = 1) :
    p ≤ n := by
  have hpsd : (1 - X * Xᵀ).PosSemidef := Matrix.le_iff.mp (stiefel_mul_transpose_le_one hX)
  have htr : 0 ≤ (1 - X * Xᵀ).trace := hpsd.trace_nonneg
  have htr_eq : (1 - X * Xᵀ).trace = (n : ℝ) - (p : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_mul_comm X Xᵀ, hX, Matrix.trace_one,
      Fintype.card_fin, Fintype.card_fin]
  rw [htr_eq, sub_nonneg] at htr
  exact Nat.cast_le.mp htr

/-! ### 2. Spectral Sign Relaxation Sets and Equivalences -/

/-- The Stiefel negative quadratic trace set
$\{X \in \mathbb{R}^{n \times p} : \mathrm{tr}(H X^\top Q X) < 0,\, X^\top X = I_p\}$. -/
def lemma4S1 {n p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | (H * Xᵀ * Q * X).trace < 0 ∧ Xᵀ * X = 1}

/-- Definitional formula for `lemma4S1`. -/
lemma lemma4S1_def {n p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    lemma4S1 H Q =
      {X : Matrix (Fin n) (Fin p) ℝ | (H * Xᵀ * Q * X).trace < 0 ∧ Xᵀ * X = 1} := rfl

/-- Membership characterization for `lemma4S1`. -/
@[simp, grind =]
lemma mem_lemma4S1_iff {n p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ lemma4S1 H Q ↔ (H * Xᵀ * Q * X).trace < 0 ∧ Xᵀ * X = 1 := Iff.rfl

/-- The spectral sign-relaxation set with a global sign factor $s \in \{1, -1\}$, consisting of
matrices $U_q (s \sqrt{Z}) U_h^\top$ where $Z \in \mathbb{R}^{n \times p}$ is entrywise
nonnegative with unit column sums, row sums at most $1$, and
$\sum_{i,j} \lambda_j \mu_i Z_{ij} < 0$. -/
noncomputable def lemma4S2Global {n p : ℕ} (Uq : Matrix (Fin n) (Fin n) ℝ)
    (Uh : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ) (mu : Fin n → ℝ) :
    Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | ∃ (s : ℝ) (Z : Matrix (Fin n) (Fin p) ℝ),
    (s = 1 ∨ s = -1) ∧
    (∀ i j, 0 ≤ Z i j) ∧
    (∀ j, ∑ i, Z i j = 1) ∧
    (∀ i, ∑ j, Z i j ≤ 1) ∧
    (∑ i, ∑ j, lam j * mu i * Z i j) < 0 ∧
    X = Uq * (s • Matrix.of fun i j ↦ Real.sqrt (Z i j)) * Uhᵀ}

/-- Definitional formula for `lemma4S2Global`. -/
lemma lemma4S2Global_def {n p : ℕ} (Uq : Matrix (Fin n) (Fin n) ℝ)
    (Uh : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ) (mu : Fin n → ℝ) :
    lemma4S2Global Uq Uh lam mu =
      {X : Matrix (Fin n) (Fin p) ℝ | ∃ (s : ℝ) (Z : Matrix (Fin n) (Fin p) ℝ),
        (s = 1 ∨ s = -1) ∧
        (∀ i j, 0 ≤ Z i j) ∧
        (∀ j, ∑ i, Z i j = 1) ∧
        (∀ i, ∑ j, Z i j ≤ 1) ∧
        (∑ i, ∑ j, lam j * mu i * Z i j) < 0 ∧
        X = Uq * (s • Matrix.of fun i j ↦ Real.sqrt (Z i j)) * Uhᵀ} := rfl

/-- Membership characterization for `lemma4S2Global`. -/
@[simp, grind =]
lemma mem_lemma4S2Global_iff {n p : ℕ} {Uq : Matrix (Fin n) (Fin n) ℝ}
    {Uh : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ} {mu : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ lemma4S2Global Uq Uh lam mu ↔
      ∃ (s : ℝ) (Z : Matrix (Fin n) (Fin p) ℝ),
        (s = 1 ∨ s = -1) ∧
        (∀ i j, 0 ≤ Z i j) ∧
        (∀ j, ∑ i, Z i j = 1) ∧
        (∀ i, ∑ j, Z i j ≤ 1) ∧
        (∑ i, ∑ j, lam j * mu i * Z i j) < 0 ∧
        X = Uq * (s • Matrix.of fun i j ↦ Real.sqrt (Z i j)) * Uhᵀ := Iff.rfl

/-- The spectral sign-relaxation set with entrywise sign choices, consisting of matrices
$U_q Y U_h^\top$ where $Y, Z \in \mathbb{R}^{n \times p}$ satisfy $0 \le Z_{ij}$,
$Y_{ij}^2 = Z_{ij}$, unit column sums, row sums at most $1$, and
$\sum_{i,j} \lambda_j \mu_i Z_{ij} < 0$. -/
def lemma4S2Entrywise {n p : ℕ} (Uq : Matrix (Fin n) (Fin n) ℝ)
    (Uh : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ) (mu : Fin n → ℝ) :
    Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | ∃ (Y Z : Matrix (Fin n) (Fin p) ℝ),
    (∀ i j, 0 ≤ Z i j) ∧
    (∀ i j, Y i j ^ 2 = Z i j) ∧
    (∀ j, ∑ i, Z i j = 1) ∧
    (∀ i, ∑ j, Z i j ≤ 1) ∧
    (∑ i, ∑ j, lam j * mu i * Z i j) < 0 ∧
    X = Uq * Y * Uhᵀ}

/-- Definitional formula for `lemma4S2Entrywise`. -/
lemma lemma4S2Entrywise_def {n p : ℕ} (Uq : Matrix (Fin n) (Fin n) ℝ)
    (Uh : Matrix (Fin p) (Fin p) ℝ) (lam : Fin p → ℝ) (mu : Fin n → ℝ) :
    lemma4S2Entrywise Uq Uh lam mu =
      {X : Matrix (Fin n) (Fin p) ℝ | ∃ (Y Z : Matrix (Fin n) (Fin p) ℝ),
        (∀ i j, 0 ≤ Z i j) ∧
        (∀ i j, Y i j ^ 2 = Z i j) ∧
        (∀ j, ∑ i, Z i j = 1) ∧
        (∀ i, ∑ j, Z i j ≤ 1) ∧
        (∑ i, ∑ j, lam j * mu i * Z i j) < 0 ∧
        X = Uq * Y * Uhᵀ} := rfl

/-- Membership characterization for `lemma4S2Entrywise`. -/
@[simp, grind =]
lemma mem_lemma4S2Entrywise_iff {n p : ℕ} {Uq : Matrix (Fin n) (Fin n) ℝ}
    {Uh : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ} {mu : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ lemma4S2Entrywise Uq Uh lam mu ↔
      ∃ (Y Z : Matrix (Fin n) (Fin p) ℝ),
        (∀ i j, 0 ≤ Z i j) ∧
        (∀ i j, Y i j ^ 2 = Z i j) ∧
        (∀ j, ∑ i, Z i j = 1) ∧
        (∀ i, ∑ j, Z i j ≤ 1) ∧
        (∑ i, ∑ j, lam j * mu i * Z i j) < 0 ∧
        X = Uq * Y * Uhᵀ := Iff.rfl

private lemma trace_diagonal_transpose_mul_diagonal_mul {n p : ℕ}
    (lam : Fin p → ℝ) (mu : Fin n → ℝ) (Y : Matrix (Fin n) (Fin p) ℝ) :
    (Matrix.diagonal lam * Yᵀ * Matrix.diagonal mu * Y).trace =
      ∑ i : Fin n, ∑ j : Fin p, lam j * mu i * (Y i j ^ 2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma trace_orth_conj_diagonal {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {Uq : Matrix (Fin n) (Fin n) ℝ} {Uh : Matrix (Fin p) (Fin p) ℝ}
    {lam : Fin p → ℝ} {mu : Fin n → ℝ}
    (hH : H = Uh * Matrix.diagonal lam * Uhᵀ) (hQ : Q = Uq * Matrix.diagonal mu * Uqᵀ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (H * Xᵀ * Q * X).trace =
      (Matrix.diagonal lam * (Uqᵀ * X * Uh)ᵀ * Matrix.diagonal mu * (Uqᵀ * X * Uh)).trace := by
  rw [hH, hQ]
  have hassoc :
      (Uh * Matrix.diagonal lam * Uhᵀ) * Xᵀ * (Uq * Matrix.diagonal mu * Uqᵀ) * X =
        Uh * (Matrix.diagonal lam * (Uqᵀ * X * Uh)ᵀ * Matrix.diagonal mu * (Uqᵀ * X)) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hassoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Inclusion of `lemma4S1 H Q` into the entrywise-sign spectral relaxation `lemma4S2Entrywise`. -/
theorem lemma4_R1_entrywise {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {Uq : Matrix (Fin n) (Fin n) ℝ} {Uh : Matrix (Fin p) (Fin p) ℝ}
    {lam : Fin p → ℝ} {mu : Fin n → ℝ}
    (hUh : Uhᵀ * Uh = 1) (hUq : Uqᵀ * Uq = 1)
    (hH : H = Uh * Matrix.diagonal lam * Uhᵀ) (hQ : Q = Uq * Matrix.diagonal mu * Uqᵀ) :
    lemma4S1 H Q ⊆ lemma4S2Entrywise Uq Uh lam mu := by
  intro X hX
  rw [mem_lemma4S1_iff] at hX
  rcases hX with ⟨htr_neg, hXtX⟩
  have hUht : Uh * Uhᵀ = 1 := mul_eq_one_comm.mp hUh
  have hUqt : Uq * Uqᵀ = 1 := mul_eq_one_comm.mp hUq
  let Y : Matrix (Fin n) (Fin p) ℝ := Uqᵀ * X * Uh
  let Z : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ Y i j ^ 2
  have hYtY : Yᵀ * Y = 1 := by
    calc
      Yᵀ * Y = Uhᵀ * Xᵀ * (Uq * Uqᵀ) * X * Uh := by
        simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Uhᵀ * (Xᵀ * X) * Uh := by
        rw [hUqt, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hXtX, Matrix.mul_one, hUh]
  have hYYt : Y * Yᵀ ≤ (1 : Matrix (Fin n) (Fin n) ℝ) := stiefel_mul_transpose_le_one hYtY
  have hpsd : (1 - Y * Yᵀ).PosSemidef := Matrix.le_iff.mp hYYt
  refine ⟨Y, Z, fun i j ↦ sq_nonneg (Y i j), fun i j ↦ rfl, fun j ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · have hjj := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M j j) hYtY
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Z, Matrix.of_apply,
      sq] using hjj
  · let e : Fin n → ℝ := fun k ↦ if k = i then 1 else 0
    have hquad := hpsd.dotProduct_mulVec_nonneg e
    have hdiag : star e ⬝ᵥ (1 - Y * Yᵀ) *ᵥ e = 1 - ∑ j : Fin p, Z i j := by
      simp only [e, star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
        Matrix.mul_apply, Matrix.transpose_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Z, Matrix.of_apply, sq]
    rw [hdiag, sub_nonneg] at hquad
    exact hquad
  · rwa [trace_orth_conj_diagonal hH hQ X, trace_diagonal_transpose_mul_diagonal_mul] at htr_neg
  · calc
      X = (Uq * Uqᵀ) * X * (Uh * Uhᵀ) := by rw [hUqt, hUht, Matrix.one_mul, Matrix.mul_one]
      _ = Uq * Y * Uhᵀ := by simp only [Y, Matrix.mul_assoc]

/-- Explicit $2 \times 2$ counterexample showing that `lemma4S1` need not be contained in the
global-sign relaxation `lemma4S2Global`. -/
theorem lemma4_R1_global_counterexample :
    let lam : Fin 2 → ℝ := ![1, -2]
    let mu : Fin 2 → ℝ := ![1, -2]
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    X ∈ lemma4S1 (Matrix.diagonal lam) (Matrix.diagonal mu) ∧
      X ∉ lemma4S2Global (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) lam mu := by
  intro lam mu X
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, lam, mu, X]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, X]
  · rintro ⟨s, Z, hs, _, _, _, _, hX⟩
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hX
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hX
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hX
    simp only [X, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01 h10
    rcases hs with rfl | rfl
    · have hsq : 0 ≤ Real.sqrt (Z 1 0) := Real.sqrt_nonneg _
      linarith
    · have hsq : 0 ≤ Real.sqrt (Z 0 1) := Real.sqrt_nonneg _
      linarith

/-- Negation of the inclusion `lemma4S1 H Q ⊆ lemma4S2Global Uq Uh lam mu` in general. -/
theorem not_lemma4_R1_global :
    ¬ ∀ (n p : ℕ) (H : Matrix (Fin p) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
        (Uq : Matrix (Fin n) (Fin n) ℝ) (Uh : Matrix (Fin p) (Fin p) ℝ)
        (lam : Fin p → ℝ) (mu : Fin n → ℝ),
        Uhᵀ * Uh = 1 → Uqᵀ * Uq = 1 →
        H = Uh * Matrix.diagonal lam * Uhᵀ → Q = Uq * Matrix.diagonal mu * Uqᵀ →
        lemma4S1 H Q ⊆ lemma4S2Global Uq Uh lam mu := by
  intro h
  obtain ⟨hmem, hnot⟩ := lemma4_R1_global_counterexample
  have hsub := h 2 2 (Matrix.diagonal ![1, -2]) (Matrix.diagonal ![1, -2]) 1 1 ![1, -2] ![1, -2]
    (by simp) (by simp) (by simp) (by simp)
  exact hnot (hsub hmem)

private lemma exists_mem_lemma4S1_of_exists_Z {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {Uq : Matrix (Fin n) (Fin n) ℝ} {Uh : Matrix (Fin p) (Fin p) ℝ}
    {lam : Fin p → ℝ} {mu : Fin n → ℝ}
    (hUh : Uhᵀ * Uh = 1) (hUq : Uqᵀ * Uq = 1)
    (hH : H = Uh * Matrix.diagonal lam * Uhᵀ) (hQ : Q = Uq * Matrix.diagonal mu * Uqᵀ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (hZ0 : ∀ i j, 0 ≤ Z i j)
    (hZcol : ∀ j, ∑ i, Z i j = 1) (hZrow : ∀ i, ∑ j, Z i j ≤ 1)
    (hZneg : (∑ i, ∑ j, lam j * mu i * Z i j) < 0) :
    (lemma4S1 H Q).Nonempty := by
  have hp : p ≤ n := by
    have hle : (p : ℝ) ≤ (n : ℝ) := by
      calc
        (p : ℝ) = ∑ _j : Fin p, (1 : ℝ) := by simp
        _ = ∑ j : Fin p, ∑ i : Fin n, Z i j :=
            Finset.sum_congr rfl fun j _ ↦ (hZcol j).symm
        _ = ∑ i : Fin n, ∑ j : Fin p, Z i j := Finset.sum_comm
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hZrow i
        _ = (n : ℝ) := by simp
    exact Nat.cast_le.mp hle
  let Ztilde : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦
    if h : (j : ℕ) < p then Z i ⟨j.1, h⟩
    else (1 - ∑ k : Fin p, Z i k) / ((n : ℝ) - (p : ℝ))
  let eLt : Fin p ≃ {j : Fin n // (j : ℕ) < p} :=
    { toFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hp⟩, k.2⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun k ↦ Fin.ext rfl
      right_inv := fun j ↦ Subtype.ext (Fin.ext rfl) }
  let S_lt : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < p)
  let S_ge : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ¬ ((j : ℕ) < p))
  have hS_lt_card : S_lt.card = p := by
    rw [(Fintype.card_coe S_lt).symm, ← Fintype.card_fin p]
    exact Fintype.card_congr
      { toFun := fun j ↦ eLt.symm ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
        invFun := fun k ↦ ⟨(eLt k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eLt k).2⟩⟩
        left_inv := fun j ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun k ↦ Fin.ext rfl }
  have hS_ge_card : S_ge.card = n - p := by
    have hadd : S_lt.card + S_ge.card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_filter_add_card_filter_not (fun j : Fin n ↦ (j : ℕ) < p)
    rw [hS_lt_card, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hsum_rem : ∑ i : Fin n, (1 - ∑ k : Fin p, Z i k) = (n : ℝ) - (p : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hcol_sum : (∑ i : Fin n, ∑ k : Fin p, Z i k) = (p : ℝ) := by
      rw [Finset.sum_comm (f := fun i k ↦ Z i k)]
      simp [hZcol]
    rw [hcol_sum]
  have hZtilde_ds : Ztilde ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : (j : ℕ) < p
      · simp only [Ztilde, Matrix.of_apply, hj, ↓reduceDIte]
        exact hZ0 i ⟨j.1, hj⟩
      · simp only [Ztilde, Matrix.of_apply, hj, ↓reduceDIte]
        have hnp_pos : 0 < (n : ℝ) - (p : ℝ) := by
          have hj_lt : (j : ℕ) < n := j.2
          have hlt_nat : p < n := lt_of_le_of_lt (Nat.not_lt.mp hj) hj_lt
          exact sub_pos.mpr (Nat.cast_lt.mpr hlt_nat)
        exact div_nonneg (sub_nonneg.mpr (hZrow i)) hnp_pos.le
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ (j : ℕ) < p)]
      have hpart1 : ∑ j ∈ S_lt, Ztilde i j = ∑ k : Fin p, Z i k := by
        have hsub : ∑ j ∈ S_lt, Ztilde i j = ∑ j : S_lt, Ztilde i j.1 :=
          (Finset.sum_coe_sort S_lt (fun j ↦ Ztilde i j)).symm
        rw [hsub]
        let eS : Fin p ≃ S_lt :=
          { toFun := fun k ↦ ⟨(eLt k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eLt k).2⟩⟩
            invFun := fun j ↦ eLt.symm ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
            left_inv := fun k ↦ Fin.ext rfl
            right_inv := fun j ↦ Subtype.ext (Fin.ext rfl) }
        rw [← Equiv.sum_comp eS]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Ztilde, eS, eLt]
      have hpart2 :
          ∑ j ∈ S_ge, Ztilde i j =
            ((n : ℝ) - (p : ℝ)) * ((1 - ∑ k : Fin p, Z i k) / ((n : ℝ) - (p : ℝ))) := by
        have hcon : ∀ j ∈ S_ge,
            Ztilde i j = (1 - ∑ k : Fin p, Z i k) / ((n : ℝ) - (p : ℝ)) := by
          intro j hj
          have hnot : ¬ ((j : ℕ) < p) := (Finset.mem_filter.mp hj).2
          simp [Ztilde, hnot]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, hS_ge_card, nsmul_eq_mul,
          Nat.cast_sub hp]
      change (∑ j ∈ S_lt, Ztilde i j) + (∑ j ∈ S_ge, Ztilde i j) = 1
      rw [hpart1, hpart2]
      rcases eq_or_lt_of_le hp with hpn_eq | hpn
      · have hzero : ∑ r : Fin n, (1 - ∑ k : Fin p, Z r k) = 0 := by
          rw [hsum_rem, hpn_eq, sub_self]
        rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sub_nonneg.mpr (hZrow r)] at hzero
        have hi0 := hzero i (Finset.mem_univ i)
        have hnp_zero : (n : ℝ) - (p : ℝ) = 0 := by rw [hpn_eq, sub_self]
        rw [hnp_zero, zero_mul, add_zero]
        linarith
      · have hne : (n : ℝ) - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hpn).ne'
        rw [mul_div_cancel₀ _ hne]
        ring
    · by_cases hj : (j : ℕ) < p
      · have hcol : ∀ i : Fin n, Ztilde i j = Z i ⟨j.1, hj⟩ := fun i ↦ by
          simp [Ztilde, hj]
        simp_rw [hcol]
        exact hZcol ⟨j.1, hj⟩
      · have hcol : ∀ i : Fin n,
            Ztilde i j = (1 - ∑ k : Fin p, Z i k) / ((n : ℝ) - (p : ℝ)) := fun i ↦ by
          simp [Ztilde, hj]
        simp_rw [hcol, ← Finset.sum_div, hsum_rem]
        have hpn : p < n := lt_of_le_of_lt (Nat.not_lt.mp hj) j.2
        have hne : (n : ℝ) - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hpn).ne'
        exact div_self hne
  obtain ⟨w, hw0, _, hwZ⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hZtilde_ds
  have hZ_perm :
      ∑ i : Fin n, ∑ j : Fin p, lam j * mu i * Z i j =
        ∑ τ : Equiv.Perm (Fin n),
          w τ * ∑ j : Fin p, lam j * mu (τ⁻¹ ⟨j.1, lt_of_lt_of_le j.2 hp⟩) := by
    have hZ_entry : ∀ (i : Fin n) (j : Fin p),
        Z i j = ∑ τ : Equiv.Perm (Fin n),
          if i = τ⁻¹ ⟨j.1, lt_of_lt_of_le j.2 hp⟩ then w τ else 0 := by
      intro i j
      let j' : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hp⟩
      have h1 : Z i j = Ztilde i j' := by simp [Ztilde, j', j.2]
      have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j') hwZ
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero] at h2
      rw [h1, ← h2]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hiff : (τ i = j') ↔ (i = τ⁻¹ j') :=
        ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
      exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
    simp_rw [hZ_entry]
    have hmul_sum :
        (∑ i : Fin n, ∑ j : Fin p,
          (lam j * mu i) * ∑ τ : Equiv.Perm (Fin n),
            if i = τ⁻¹ ⟨j.1, lt_of_lt_of_le j.2 hp⟩ then w τ else 0) =
          ∑ i : Fin n, ∑ j : Fin p, ∑ τ : Equiv.Perm (Fin n),
            (lam j * mu i) * (if i = τ⁻¹ ⟨j.1, lt_of_lt_of_le j.2 hp⟩ then w τ else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact Finset.mul_sum Finset.univ _ _
    rw [hmul_sum, Finset.sum_comm]
    have hinner : ∀ j : Fin p,
        (∑ i : Fin n, ∑ τ : Equiv.Perm (Fin n),
          (lam j * mu i) * (if i = τ⁻¹ ⟨j.1, lt_of_lt_of_le j.2 hp⟩ then w τ else 0)) =
          ∑ τ : Equiv.Perm (Fin n),
            w τ * (lam j * mu (τ⁻¹ ⟨j.1, lt_of_lt_of_le j.2 hp⟩)) := by
      intro j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp [Finset.sum_ite_eq', mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.mul_sum]
  have hτ_exists : ∃ τ : Equiv.Perm (Fin n),
      ∑ j : Fin p, lam j * mu (τ⁻¹ ⟨j.1, lt_of_lt_of_le j.2 hp⟩) < 0 := by
    by_contra hno
    push Not at hno
    have hnonneg : 0 ≤
        ∑ τ : Equiv.Perm (Fin n),
          w τ * ∑ j : Fin p, lam j * mu (τ⁻¹ ⟨j.1, lt_of_lt_of_le j.2 hp⟩) :=
      Finset.sum_nonneg fun τ _ ↦ mul_nonneg (hw0 τ) (hno τ)
    linarith
  obtain ⟨τ₀, hτ₀⟩ := hτ_exists
  let Y₀ : Matrix (Fin n) (Fin p) ℝ :=
    Matrix.of fun i j ↦ if i = τ₀⁻¹ ⟨j.1, lt_of_lt_of_le j.2 hp⟩ then 1 else 0
  have hY₀tY₀ : Y₀ᵀ * Y₀ = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Y₀, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have heq_iff :
        τ₀⁻¹ ⟨j₁.1, lt_of_lt_of_le j₁.2 hp⟩ = τ₀⁻¹ ⟨j₂.1, lt_of_lt_of_le j₂.2 hp⟩ ↔
          j₁ = j₂ := by
      rw [Equiv.apply_eq_iff_eq, Fin.mk.injEq, Fin.ext_iff]
    exact ite_congr (propext heq_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hUht : Uh * Uhᵀ = 1 := mul_eq_one_comm.mp hUh
  let X₀ : Matrix (Fin n) (Fin p) ℝ := Uq * Y₀ * Uhᵀ
  refine ⟨X₀, ?_⟩
  rw [mem_lemma4S1_iff]
  refine ⟨?_, ?_⟩
  · have hUXU : Uqᵀ * X₀ * Uh = Y₀ := by
      calc
        Uqᵀ * X₀ * Uh = (Uqᵀ * Uq) * Y₀ * (Uhᵀ * Uh) := by
          simp only [X₀, Matrix.mul_assoc]
        _ = Y₀ := by rw [hUq, hUh, Matrix.one_mul, Matrix.mul_one]
    rw [trace_orth_conj_diagonal hH hQ X₀, hUXU, trace_diagonal_transpose_mul_diagonal_mul,
      Finset.sum_comm]
    have hterm : ∀ j : Fin p,
        (∑ i : Fin n, lam j * mu i * (Y₀ i j ^ 2)) =
          lam j * mu (τ₀⁻¹ ⟨j.1, lt_of_lt_of_le j.2 hp⟩) := by
      intro j
      simp [Y₀, Finset.sum_ite_eq']
    simp_rw [hterm]
    exact hτ₀
  · calc
      X₀ᵀ * X₀ = Uh * Y₀ᵀ * (Uqᵀ * Uq) * Y₀ * Uhᵀ := by
        simp only [X₀, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Uh * (Y₀ᵀ * Y₀) * Uhᵀ := by
        rw [hUq, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hY₀tY₀, Matrix.mul_one, hUht]

/-- Emptiness equivalence between `lemma4S1` and the entrywise-sign relaxation `lemma4S2Entrywise`.
-/
theorem lemma4_R2_entrywise {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {Uq : Matrix (Fin n) (Fin n) ℝ} {Uh : Matrix (Fin p) (Fin p) ℝ}
    {lam : Fin p → ℝ} {mu : Fin n → ℝ}
    (hUh : Uhᵀ * Uh = 1) (hUq : Uqᵀ * Uq = 1)
    (hH : H = Uh * Matrix.diagonal lam * Uhᵀ) (hQ : Q = Uq * Matrix.diagonal mu * Uqᵀ) :
    lemma4S1 H Q = ∅ ↔ lemma4S2Entrywise Uq Uh lam mu = ∅ := by
  constructor
  · intro hS1
    by_contra hS2
    obtain ⟨X, hX⟩ := Set.nonempty_iff_ne_empty.mpr hS2
    rw [mem_lemma4S2Entrywise_iff] at hX
    rcases hX with ⟨_, Z, hZ0, _, hZcol, hZrow, hZneg, _⟩
    obtain ⟨X₀, hX₀⟩ := exists_mem_lemma4S1_of_exists_Z hUh hUq hH hQ Z hZ0 hZcol hZrow hZneg
    rw [hS1] at hX₀
    exact hX₀
  · intro hS2
    exact Set.eq_empty_of_subset_empty (hS2 ▸ lemma4_R1_entrywise hUh hUq hH hQ)

/-- Emptiness equivalence between `lemma4S1` and the global-sign relaxation `lemma4S2Global`. -/
theorem lemma4_R2 {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {Uq : Matrix (Fin n) (Fin n) ℝ} {Uh : Matrix (Fin p) (Fin p) ℝ}
    {lam : Fin p → ℝ} {mu : Fin n → ℝ}
    (hUh : Uhᵀ * Uh = 1) (hUq : Uqᵀ * Uq = 1)
    (hH : H = Uh * Matrix.diagonal lam * Uhᵀ) (hQ : Q = Uq * Matrix.diagonal mu * Uqᵀ) :
    lemma4S1 H Q = ∅ ↔ lemma4S2Global Uq Uh lam mu = ∅ := by
  rw [lemma4_R2_entrywise hUh hUq hH hQ]
  constructor
  · intro hEntry
    by_contra hGlob
    obtain ⟨X, hX⟩ := Set.nonempty_iff_ne_empty.mpr hGlob
    rw [mem_lemma4S2Global_iff] at hX
    rcases hX with ⟨s, Z, hs, hZ0, hZcol, hZrow, hZneg, rfl⟩
    let Y : Matrix (Fin n) (Fin p) ℝ := s • Matrix.of fun i j ↦ Real.sqrt (Z i j)
    have hY2 : ∀ i j, Y i j ^ 2 = Z i j := by
      intro i j
      simp only [Y, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_pow]
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [hs2, one_mul, Real.sq_sqrt (hZ0 i j)]
    have hmem : Uq * Y * Uhᵀ ∈ lemma4S2Entrywise Uq Uh lam mu :=
      ⟨Y, Z, hZ0, hY2, hZcol, hZrow, hZneg, rfl⟩
    rw [hEntry] at hmem
    exact hmem
  · intro hGlob
    by_contra hEntry
    obtain ⟨X, hX⟩ := Set.nonempty_iff_ne_empty.mpr hEntry
    rw [mem_lemma4S2Entrywise_iff] at hX
    rcases hX with ⟨_, Z, hZ0, _, hZcol, hZrow, hZneg, _⟩
    have hmem :
        Uq * ((1 : ℝ) • Matrix.of fun i j ↦ Real.sqrt (Z i j)) * Uhᵀ ∈
          lemma4S2Global Uq Uh lam mu :=
      ⟨1, Z, Or.inl rfl, hZ0, hZcol, hZrow, hZneg, rfl⟩
    rw [hGlob] at hmem
    exact hmem

/-! ### 3. Matrix S-Lemma -/

private lemma trace_s_lemma_eq_vec {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (H * Xᵀ * Q * X).trace + (M * (Xᵀ * X - 1)).trace + (W * (X * Xᵀ - 1)).trace =
      X.vec ⬝ᵥ (H ⊗ₖ Q + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W) *ᵥ X.vec - (M.trace + W.trace) := by
  have hMtr : (M * (Xᵀ * X - 1)).trace =
      X.vec ⬝ᵥ (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ X.vec - M.trace := by
    have h1 : M * (Xᵀ * X - 1) = M * Xᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * X - M := by
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, Matrix.trace_sub, trace_mul_transpose_mul_eq_vec hM 1 X]
  have hWtr : (W * (X * Xᵀ - 1)).trace =
      X.vec ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W) *ᵥ X.vec - W.trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, trace_mul_mul_transpose_eq_vec hW X]
  rw [trace_mul_transpose_mul_eq_vec hH Q X, hMtr, hWtr]
  simp only [Matrix.add_mulVec, dotProduct_add]
  ring

private lemma isSymm_kronecker_comb {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    (H ⊗ₖ Q + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
      (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W).IsSymm := by
  change (H ⊗ₖ Q + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
    (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W)ᵀ = _
  rw [Matrix.transpose_add, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose,
    ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, hH.eq, hQ.eq, hM.eq, hW.eq,
    Matrix.transpose_one, Matrix.transpose_one]

private lemma forall_trace_s_lemma_nonneg_iff {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    (∀ X : Matrix (Fin n) (Fin p) ℝ,
      0 ≤ (H * Xᵀ * Q * X).trace + (M * (Xᵀ * X - 1)).trace +
        (W * (X * Xᵀ - 1)).trace) ↔
      0 ≤ H ⊗ₖ Q + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W ∧ M.trace + W.trace ≤ 0 := by
  let K := H ⊗ₖ Q + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
    (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W
  have hKsymm : K.IsSymm := isSymm_kronecker_comb hH hQ hM hW
  simp_rw [trace_s_lemma_eq_vec hH Q hM hW]
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨⟨Matrix.isHermitian_iff_isSymm.mpr hKsymm, fun v ↦ ?_⟩, ?_⟩
    · simp only [star_trivial]
      by_contra hlt
      push Not at hlt
      let c : ℝ := -(v ⬝ᵥ K *ᵥ v)
      have hc : 0 < c := neg_pos.mpr hlt
      let t : ℝ := Real.sqrt ((|M.trace + W.trace| + 1) / c)
      have ht2 : t ^ 2 = (|M.trace + W.trace| + 1) / c := Real.sq_sqrt (by positivity)
      let X : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ t * v (j, i)
      have hXvec : X.vec = t • v := by
        ext ⟨j, i⟩
        simp [X]
      have hquad : X.vec ⬝ᵥ K *ᵥ X.vec = t ^ 2 * (v ⬝ᵥ K *ᵥ v) := by
        rw [hXvec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      have hmul : t ^ 2 * (v ⬝ᵥ K *ᵥ v) = -(|M.trace + W.trace| + 1) := by
        rw [ht2]
        have hv0 : v ⬝ᵥ K *ᵥ v ≠ 0 := hlt.ne
        dsimp [c]
        field_simp
      have hX := h X
      rw [hquad, hmul] at hX
      linarith [neg_le_abs (M.trace + W.trace)]
    · have h0 := h 0
      have hvec0 : (0 : Matrix (Fin n) (Fin p) ℝ).vec = 0 := by
        ext ⟨j, i⟩
        simp
      rw [hvec0, zero_dotProduct] at h0
      linarith
  · rintro ⟨⟨_, hK⟩, htr⟩ X
    have hv := hK X.vec
    simp only [star_trivial] at hv
    linarith

private lemma exists_smul_one_add_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∃ R : ℝ, 0 ≤ R ∧ (R • (1 : Matrix ι ι ℝ) + A).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  let R : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨R, hR0, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul R).add hA)) fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hterm : ∀ i j : ι,
      -(|A i j| * ((v i ^ 2 + v j ^ 2) / 2)) ≤ v i * (A i j * v j) := by
    intro i j
    have h1 : -(v i * (A i j * v j)) ≤ |v i * (A i j * v j)| := neg_le_abs _
    have h2 : |v i * (A i j * v j)| = |A i j| * (|v i| * |v j|) := by
      rw [abs_mul, abs_mul]
      ring
    have h3 : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      have hsq : 2 * |v i| * |v j| ≤ |v i| ^ 2 + |v j| ^ 2 := two_mul_le_add_sq |v i| |v j|
      rw [sq_abs, sq_abs] at hsq
      linarith
    have h4 : |A i j| * (|v i| * |v j|) ≤ |A i j| * ((v i ^ 2 + v j ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    linarith
  have hquad : v ⬝ᵥ A *ᵥ v = ∑ i : ι, ∑ j : ι, v i * (A i j * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hsum_ge :
      -(∑ i : ι, ∑ j : ι, |A i j| * ((v i ^ 2 + v j ^ 2) / 2)) ≤ v ⬝ᵥ A *ᵥ v := by
    rw [hquad, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hterm i j
  have hvv : v ⬝ᵥ v = ∑ k : ι, v k ^ 2 := by
    simp only [dotProduct, sq]
  have hsum_le :
      ∑ i : ι, ∑ j : ι, |A i j| * ((v i ^ 2 + v j ^ 2) / 2) ≤ R * (v ⬝ᵥ v) := by
    rw [hvv]
    calc
      ∑ i : ι, ∑ j : ι, |A i j| * ((v i ^ 2 + v j ^ 2) / 2)
        ≤ ∑ i : ι, ∑ j : ι, |A i j| * ∑ k : ι, v k ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hi : v i ^ 2 ≤ ∑ k : ι, v k ^ 2 :=
            Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i)
          have hj : v j ^ 2 ≤ ∑ k : ι, v k ^ 2 :=
            Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ j)
          linarith
      _ = R * ∑ k : ι, v k ^ 2 := by
          simp_rw [← Finset.sum_mul, R]
  linarith

private lemma matrix_s_lemma_kronecker_of_gt {n p : ℕ} (hnp : n < p)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    ∃ (M : Matrix (Fin p) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
      M.IsSymm ∧ 0 ≤ W ∧
        0 ≤ H ⊗ₖ Q + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
          (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W ∧
        M.trace + W.trace ≤ 0 := by
  have hHQsymm : (H ⊗ₖ Q).IsSymm := by
    change (H ⊗ₖ Q)ᵀ = H ⊗ₖ Q
    rw [← Matrix.kroneckerMap_transpose, hH.eq, hQ.eq]
  obtain ⟨R, hR0, hRpsd⟩ := exists_smul_one_add_posSemidef hHQsymm
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le n) hnp)
  let α : ℝ := ((p : ℝ) - (n : ℝ)) / (p : ℝ)
  have hα_pos : 0 < α := div_pos (sub_pos.mpr (Nat.cast_lt.mpr hnp)) hp_pos
  let d : ℝ := R / α
  have hd0 : 0 ≤ d := div_nonneg hR0 hα_pos.le
  let c : ℝ := ((n : ℝ) / (p : ℝ)) * d
  refine ⟨-c • (1 : Matrix (Fin p) (Fin p) ℝ), d • (1 : Matrix (Fin n) (Fin n) ℝ),
    Matrix.isSymm_one.smul (-c), Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hd0),
    ?_, ?_⟩
  · have hdc : d - c = R := by
      have h1 : d - c = d * α := by
        dsimp [c, α]
        field_simp [hp_pos.ne']
      rw [h1]
      dsimp [d]
      exact div_mul_cancel₀ R hα_pos.ne'
    have hkron :
        (-c • (1 : Matrix (Fin p) (Fin p) ℝ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
          (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (d • (1 : Matrix (Fin n) (Fin n) ℝ)) =
          R • (1 : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ) := by
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        ← add_smul, neg_add_eq_sub, hdc]
    rw [add_assoc, hkron, add_comm (H ⊗ₖ Q), Matrix.nonneg_iff_posSemidef]
    exact hRpsd
  · have htr :
        (-c • (1 : Matrix (Fin p) (Fin p) ℝ)).trace +
          (d • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = 0 := by
      rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_one,
        Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      dsimp [c]
      field_simp [hp_pos.ne']
      ring
    linarith

private lemma matrix_s_lemma_kronecker_of_le {n p : ℕ} (hp : p ≤ n)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (hEmpty : lemma4S1 H Q = ∅) :
    ∃ (M : Matrix (Fin p) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
      M.IsSymm ∧ 0 ≤ W ∧
        0 ≤ H ⊗ₖ Q + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
          (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W ∧
        M.trace + W.trace ≤ 0 := by
  let hHh := Matrix.isHermitian_iff_isSymm.mpr hH
  let Uh : Matrix (Fin p) (Fin p) ℝ := (hHh.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  let lam : Fin p → ℝ := hHh.eigenvalues
  have hUh : Uhᵀ * Uh = 1 := by
    simpa [Uh, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hHh.eigenvectorUnitary
  have hH_eq : H = Uh * Matrix.diagonal lam * Uhᵀ := by
    simpa [Uh, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hHh.spectral_theorem
  let hQh := Matrix.isHermitian_iff_isSymm.mpr hQ
  let Uq : Matrix (Fin n) (Fin n) ℝ := (hQh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let mu : Fin n → ℝ := hQh.eigenvalues
  have hUq : Uqᵀ * Uq = 1 := by
    simpa [Uq, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hQh.eigenvectorUnitary
  have hQ_eq : Q = Uq * Matrix.diagonal mu * Uqᵀ := by
    simpa [Uq, mu, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hQh.spectral_theorem
  have hS2Empty : lemma4S2Global Uq Uh lam mu = ∅ :=
    (lemma4_R2 hUh hUq hH_eq hQ_eq).mp hEmpty
  let eY : Fin p × Fin n ≃ Fin (p * n) := finProdFinEquiv
  let eX : (Fin p ⊕ Fin p) ⊕ Fin n ≃ Fin (p + p + n) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin n))).trans finSumFinEquiv
  let colEntry : Fin p × Fin n → (Fin p ⊕ Fin p) ⊕ Fin n → ℝ
    | (j, _), Sum.inl (Sum.inl j₀) => if j = j₀ then 1 else 0
    | (j, _), Sum.inl (Sum.inr j₀) => if j = j₀ then -1 else 0
    | (_, i), Sum.inr i₀ => if i = i₀ then 1 else 0
  let rhsEntry : (Fin p ⊕ Fin p) ⊕ Fin n → ℝ
    | Sum.inl (Sum.inl _) => 1
    | Sum.inl (Sum.inr _) => -1
    | Sum.inr _ => 1
  let A_mat : Matrix (Fin (p * n)) (Fin (p + p + n)) ℝ :=
    Matrix.of fun r k ↦ colEntry (eY.symm r) (eX.symm k)
  let b_vec : Fin (p * n) → ℝ := fun r ↦ lam (eY.symm r).1 * mu (eY.symm r).2
  let c_vec : Fin (p + p + n) → ℝ := fun k ↦ rhsEntry (eX.symm k)
  have hAt_inl_inl : ∀ (y : Fin (p * n) → ℝ) (j₀ : Fin p),
      (A_matᵀ *ᵥ y) (eX (Sum.inl (Sum.inl j₀))) = ∑ i : Fin n, y (eY (j₀, i)) := by
    intro y j₀
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eY, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply, A_mat, Matrix.of_apply, Equiv.symm_apply_apply,
      colEntry, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq']
  have hAt_inl_inr : ∀ (y : Fin (p * n) → ℝ) (j₀ : Fin p),
      (A_matᵀ *ᵥ y) (eX (Sum.inl (Sum.inr j₀))) = ∑ i : Fin n, -y (eY (j₀, i)) := by
    intro y j₀
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eY, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply, A_mat, Matrix.of_apply, Equiv.symm_apply_apply,
      colEntry, ite_mul, neg_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq']
  have hAt_inr : ∀ (y : Fin (p * n) → ℝ) (i₀ : Fin n),
      (A_matᵀ *ᵥ y) (eX (Sum.inr i₀)) = ∑ j : Fin p, y (eY (j, i₀)) := by
    intro y i₀
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eY, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply, A_mat, Matrix.of_apply, Equiv.symm_apply_apply,
      colEntry, ite_mul, one_mul, zero_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Finset.sum_ite_eq']
  have hb_dot : ∀ y : Fin (p * n) → ℝ,
      b_vec ⬝ᵥ y = ∑ i : Fin n, ∑ j : Fin p, lam j * mu i * y (eY (j, i)) := by
    intro y
    rw [dotProduct, ← Equiv.sum_comp eY, Fintype.sum_prod_type, Finset.sum_comm]
    simp [b_vec]
  have hfeas : ∃ y₀ : Fin (p * n) → ℝ, 0 ≤ y₀ ∧ A_matᵀ *ᵥ y₀ ≤ c_vec := by
    let y₀ : Fin (p * n) → ℝ :=
      fun r ↦ if (eY.symm r).1.1 = (eY.symm r).2.1 then 1 else 0
    refine ⟨y₀, fun r ↦ by dsimp [y₀]; split_ifs <;> norm_num, fun k ↦ ?_⟩
    obtain ⟨s, rfl⟩ := eX.surjective k
    rcases s with (j₀ | j₀) | i₀
    · rw [hAt_inl_inl]
      have hsub : (∑ i : Fin n, y₀ (eY (j₀, i))) = 1 := by
        simp only [y₀, Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single ⟨j₀.1, lt_of_lt_of_le j₀.2 hp⟩]
        · simp
        · intro i _ hi
          have hne : j₀.1 ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
          simp [hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      have hc : c_vec (eX (Sum.inl (Sum.inl j₀))) = 1 := by simp [c_vec, rhsEntry]
      linarith
    · rw [hAt_inl_inr]
      have hsub : (∑ i : Fin n, -y₀ (eY (j₀, i))) = -1 := by
        simp only [y₀, Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single ⟨j₀.1, lt_of_lt_of_le j₀.2 hp⟩]
        · simp
        · intro i _ hi
          have hne : j₀.1 ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
          simp [hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      have hc : c_vec (eX (Sum.inl (Sum.inr j₀))) = -1 := by simp [c_vec, rhsEntry]
      linarith
    · rw [hAt_inr]
      have hsub : (∑ j : Fin p, y₀ (eY (j, i₀))) ≤ 1 := by
        simp only [y₀, Equiv.symm_apply_apply]
        by_cases hi : i₀.1 < p
        · rw [Finset.sum_eq_single ⟨i₀.1, hi⟩]
          · simp
          · intro j _ hj
            have hne : j.1 ≠ i₀.1 := fun h ↦ hj (Fin.ext h)
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        · have hzero : ∀ j : Fin p, (if j.1 = i₀.1 then (1 : ℝ) else 0) = 0 := by
            intro j
            have hne : j.1 ≠ i₀.1 := fun h ↦ hi (h ▸ j.2)
            simp [hne]
          simp [hzero]
      have hc : c_vec (eX (Sum.inr i₀)) = 1 := by simp [c_vec, rhsEntry]
      linarith
  have hno_y : ¬ ∃ y : Fin (p * n) → ℝ, A_matᵀ *ᵥ y ≤ c_vec ∧ b_vec ⬝ᵥ y < 0 ∧ 0 ≤ y := by
    rintro ⟨y, hAy, hby, hy0⟩
    let Z : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ y (eY (j, i))
    have hZ0 : ∀ i j, 0 ≤ Z i j := fun i j ↦ hy0 (eY (j, i))
    have hZcol : ∀ j : Fin p, ∑ i : Fin n, Z i j = 1 := by
      intro j
      have hle1 : (∑ i : Fin n, Z i j) ≤ 1 := by
        have hk := hAy (eX (Sum.inl (Sum.inl j)))
        rw [hAt_inl_inl] at hk
        have hc : c_vec (eX (Sum.inl (Sum.inl j))) = 1 := by simp [c_vec, rhsEntry]
        simpa [Z] using hk.trans_eq hc
      have hge1 : 1 ≤ ∑ i : Fin n, Z i j := by
        have hk := hAy (eX (Sum.inl (Sum.inr j)))
        rw [hAt_inl_inr, Finset.sum_neg_distrib] at hk
        have hc : c_vec (eX (Sum.inl (Sum.inr j))) = -1 := by simp [c_vec, rhsEntry]
        have hk' : -(∑ i : Fin n, Z i j) ≤ -1 := by simpa [Z] using hk.trans_eq hc
        linarith
      linarith
    have hZrow : ∀ i : Fin n, ∑ j : Fin p, Z i j ≤ 1 := by
      intro i
      have hk := hAy (eX (Sum.inr i))
      rw [hAt_inr] at hk
      have hc : c_vec (eX (Sum.inr i)) = 1 := by simp [c_vec, rhsEntry]
      simpa [Z] using hk.trans_eq hc
    have hZneg : (∑ i : Fin n, ∑ j : Fin p, lam j * mu i * Z i j) < 0 := by
      rwa [hb_dot] at hby
    have hmem :
        Uq * ((1 : ℝ) • Matrix.of fun i j ↦ Real.sqrt (Z i j)) * Uhᵀ ∈
          lemma4S2Global Uq Uh lam mu :=
      ⟨1, Z, Or.inl rfl, hZ0, hZcol, hZrow, hZneg, rfl⟩
    rw [hS2Empty] at hmem
    exact hmem
  obtain ⟨x, hx0, hAxb, hcx⟩ := (nonhomog_farkas_repaired A_mat b_vec c_vec hfeas).mp hno_y
  let d₁ : Fin p → ℝ := fun j ↦
    x (eX (Sum.inl (Sum.inl j))) - x (eX (Sum.inl (Sum.inr j)))
  let d₂ : Fin n → ℝ := fun i ↦ x (eX (Sum.inr i))
  have hd₂0 : ∀ i, 0 ≤ d₂ i := fun i ↦ hx0 (eX (Sum.inr i))
  have hAxb_entry : ∀ (j : Fin p) (i : Fin n),
      0 ≤ lam j * mu i + d₁ j + d₂ i := by
    intro j i
    have hi := hAxb (eY (j, i))
    simp only [Pi.zero_apply, Pi.add_apply, Matrix.mulVec, dotProduct] at hi
    rw [← Equiv.sum_comp eX, Fintype.sum_sum_type, Fintype.sum_sum_type] at hi
    simp only [A_mat, b_vec, Matrix.of_apply, Equiv.symm_apply_apply, colEntry,
      ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hi
    dsimp [d₁, d₂]
    linarith
  have htr_sum : (∑ j : Fin p, d₁ j) + (∑ i : Fin n, d₂ i) ≤ 0 := by
    rw [dotProduct, ← Equiv.sum_comp eX, Fintype.sum_sum_type, Fintype.sum_sum_type] at hcx
    simp only [c_vec, Equiv.symm_apply_apply, rhsEntry, one_mul, neg_mul,
      Finset.sum_neg_distrib] at hcx
    simp only [d₁, d₂, Finset.sum_sub_distrib]
    exact hcx
  let D₁ : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal d₁
  let D₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d₂
  let M : Matrix (Fin p) (Fin p) ℝ := Uh * D₁ * Uhᵀ
  let W : Matrix (Fin n) (Fin n) ℝ := Uq * D₂ * Uqᵀ
  have hMsymm : M.IsSymm := by
    change (Uh * D₁ * Uhᵀ)ᵀ = Uh * D₁ * Uhᵀ
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, D₁, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hWpsd : W.PosSemidef := by
    have hD₂psd : D₂.PosSemidef := Matrix.PosSemidef.diagonal hd₂0
    simpa [W, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD₂psd.mul_mul_conjTranspose_same Uq
  refine ⟨M, W, hMsymm, Matrix.nonneg_iff_posSemidef.mpr hWpsd, ?_, ?_⟩
  · have hUht : Uh * Uhᵀ = 1 := mul_eq_one_comm.mp hUh
    have hUqt : Uq * Uqᵀ = 1 := mul_eq_one_comm.mp hUq
    let D_mid : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ :=
      Matrix.diagonal fun ji : Fin p × Fin n ↦ lam ji.1 * mu ji.2 + d₁ ji.1 + d₂ ji.2
    have hD_mid_eq :
        Matrix.diagonal lam ⊗ₖ Matrix.diagonal mu +
          D₁ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
          (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ D₂ = D_mid := by
      ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
      simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.diagonal_apply,
        Matrix.one_apply, D₁, D₂, D_mid]
      by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;> simp [hj, hi]
    have hK_eq :
        H ⊗ₖ Q + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
          (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W =
          (Uh ⊗ₖ Uq) * D_mid * (Uh ⊗ₖ Uq)ᴴ := by
      have h1 : H ⊗ₖ Q =
          (Uh ⊗ₖ Uq) * (Matrix.diagonal lam ⊗ₖ Matrix.diagonal mu) * (Uhᵀ ⊗ₖ Uqᵀ) := by
        rw [hH_eq, hQ_eq, kronecker_mul_kronecker, kronecker_mul_kronecker]
      have h2 : M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
          (Uh ⊗ₖ Uq) * (D₁ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * (Uhᵀ ⊗ₖ Uqᵀ) := by
        calc
          M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
            = (Uh * D₁ * Uhᵀ) ⊗ₖ (Uq * (1 : Matrix (Fin n) (Fin n) ℝ) * Uqᵀ) := by
                rw [Matrix.mul_one, hUqt]
          _ = (Uh ⊗ₖ Uq) * (D₁ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * (Uhᵀ ⊗ₖ Uqᵀ) := by
                rw [kronecker_mul_kronecker, kronecker_mul_kronecker]
      have h3 : (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W =
          (Uh ⊗ₖ Uq) * ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ D₂) * (Uhᵀ ⊗ₖ Uqᵀ) := by
        calc
          (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W
            = (Uh * (1 : Matrix (Fin p) (Fin p) ℝ) * Uhᵀ) ⊗ₖ (Uq * D₂ * Uqᵀ) := by
                rw [Matrix.mul_one, hUht]
          _ = (Uh ⊗ₖ Uq) * ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ D₂) * (Uhᵀ ⊗ₖ Uqᵀ) := by
                rw [kronecker_mul_kronecker, kronecker_mul_kronecker]
      have hconj : (Uh ⊗ₖ Uq)ᴴ = Uhᵀ ⊗ₖ Uqᵀ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [h1, h2, h3, hconj, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add,
        hD_mid_eq]
    have hD_mid_psd : D_mid.PosSemidef :=
      Matrix.PosSemidef.diagonal fun ji ↦ hAxb_entry ji.1 ji.2
    rw [Matrix.nonneg_iff_posSemidef, hK_eq]
    exact hD_mid_psd.mul_mul_conjTranspose_same (Uh ⊗ₖ Uq)
  · have hMtr : M.trace = ∑ j : Fin p, d₁ j := by
      dsimp [M]
      calc
        (Uh * D₁ * Uhᵀ).trace = (Uh * (D₁ * Uhᵀ)).trace :=
            congrArg Matrix.trace (Matrix.mul_assoc Uh D₁ Uhᵀ)
        _ = (D₁ * Uhᵀ * Uh).trace := Matrix.trace_mul_comm Uh (D₁ * Uhᵀ)
        _ = D₁.trace := by rw [Matrix.mul_assoc, hUh, Matrix.mul_one]
        _ = ∑ j : Fin p, d₁ j := Matrix.trace_diagonal d₁
    have hWtr : W.trace = ∑ i : Fin n, d₂ i := by
      dsimp [W]
      calc
        (Uq * D₂ * Uqᵀ).trace = (Uq * (D₂ * Uqᵀ)).trace :=
            congrArg Matrix.trace (Matrix.mul_assoc Uq D₂ Uqᵀ)
        _ = (D₂ * Uqᵀ * Uq).trace := Matrix.trace_mul_comm Uq (D₂ * Uqᵀ)
        _ = D₂.trace := by rw [Matrix.mul_assoc, hUq, Matrix.mul_one]
        _ = ∑ i : Fin n, d₂ i := Matrix.trace_diagonal d₂
    rw [hMtr, hWtr]
    exact htr_sum

/-- **Matrix S-lemma (Kronecker semidefinite form)**: for symmetric matrices
$H \in \mathbb{S}^{p \times p}$ and $Q \in \mathbb{S}^{n \times n}$, the Stiefel system
$\mathrm{tr}(H X^\top Q X) < 0$, $X^\top X = I_p$ has no solution if and only if there exist
symmetric $M \in \mathbb{S}^{p \times p}$ and $W \succeq 0$ in $\mathbb{S}^{n \times n}$ with
$H \otimes Q + M \otimes I_n + I_p \otimes W \succeq 0$ and $\mathrm{tr}(M) + \mathrm{tr}(W) \le 0$.
-/
theorem matrix_s_lemma_kronecker {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    {X : Matrix (Fin n) (Fin p) ℝ | (H * Xᵀ * Q * X).trace < 0 ∧ Xᵀ * X = 1} = ∅ ↔
      ∃ (M : Matrix (Fin p) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
        M.IsSymm ∧ 0 ≤ W ∧
          0 ≤ H ⊗ₖ Q + M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
            (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ W ∧
          M.trace + W.trace ≤ 0 := by
  have hHQsymm : (H ⊗ₖ Q).IsSymm := by
    change (H ⊗ₖ Q)ᵀ = H ⊗ₖ Q
    rw [← Matrix.kroneckerMap_transpose, hH.eq, hQ.eq]
  constructor
  · intro hEmpty
    by_cases hp0 : p = 0
    · subst hp0
      refine ⟨0, 0, Matrix.isSymm_zero, le_rfl, ?_, by simp⟩
      simp only [Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero]
      rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr hHQsymm, fun v ↦ ?_⟩
      have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0]
    · by_cases hn0 : n = 0
      · subst hn0
        refine ⟨0, 0, Matrix.isSymm_zero, le_rfl, ?_, by simp⟩
        simp only [Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero]
        rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨Matrix.isHermitian_iff_isSymm.mpr hHQsymm, fun v ↦ ?_⟩
        have hv0 : v = 0 := Subsingleton.elim v 0
        simp [hv0]
      · rcases le_or_gt p n with hp | hnp
        · exact matrix_s_lemma_kronecker_of_le hp hH hQ hEmpty
        · exact matrix_s_lemma_kronecker_of_gt hnp hH hQ
  · rintro ⟨M, W, hM, hW, hK, htr⟩
    have hWsymm : W.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp hW).isHermitian
    have hWpsd : W.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hW
    have hall := (forall_trace_s_lemma_nonneg_iff hH hQ hM hWsymm).mpr ⟨hK, htr⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro X ⟨htr_neg, hXtX⟩
    have hX_nonneg := hall X
    have hM0 : (M * (Xᵀ * X - 1)).trace = 0 := by
      rw [hXtX, sub_self, Matrix.mul_zero, Matrix.trace_zero]
    have hW_nonpos : (W * (X * Xᵀ - 1)).trace ≤ 0 := by
      have h1XX : (1 - X * Xᵀ).PosSemidef :=
        Matrix.le_iff.mp (stiefel_mul_transpose_le_one hXtX)
      have hnonneg : 0 ≤ (W * (1 - X * Xᵀ)).trace := hWpsd.trace_mul_nonneg h1XX
      have hneg : W * (X * Xᵀ - 1) = -(W * (1 - X * Xᵀ)) := by
        simp only [Matrix.mul_sub, Matrix.mul_one, neg_sub]
      rw [hneg, Matrix.trace_neg]
      linarith
    linarith

/-- **Matrix S-lemma (trace inequality form)**: for symmetric matrices
$H \in \mathbb{S}^{p \times p}$ and $Q \in \mathbb{S}^{n \times n}$, the Stiefel system
$\mathrm{tr}(H X^\top Q X) < 0$, $X^\top X = I_p$ has no solution if and only if there exist
symmetric $M \in \mathbb{S}^{p \times p}$ and $W \succeq 0$ in $\mathbb{S}^{n \times n}$ such that
$\mathrm{tr}(H X^\top Q X) + \mathrm{tr}(M(X^\top X - I_p)) + \mathrm{tr}(W(X X^\top - I_n)) \ge 0$
for all $X \in \mathbb{R}^{n \times p}$. -/
theorem matrix_s_lemma {n p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    {X : Matrix (Fin n) (Fin p) ℝ | (H * Xᵀ * Q * X).trace < 0 ∧ Xᵀ * X = 1} = ∅ ↔
      ∃ (M : Matrix (Fin p) (Fin p) ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
        M.IsSymm ∧ 0 ≤ W ∧
          ∀ X : Matrix (Fin n) (Fin p) ℝ,
            0 ≤ (H * Xᵀ * Q * X).trace + (M * (Xᵀ * X - 1)).trace +
              (W * (X * Xᵀ - 1)).trace := by
  rw [matrix_s_lemma_kronecker hH hQ]
  refine exists₂_congr fun M W ↦ and_congr_right fun hM ↦ and_congr_right fun hW ↦ ?_
  have hWsymm : W.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp hW).isHermitian
  exact (forall_trace_s_lemma_nonneg_iff hH hQ hM hWsymm).symm

end Papers.arxiv_2411_09187
