module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Kevin
   O'Keeffe, "On forced swarmalators that move in higher-dimensional spaces", arXiv:2411.17336
   (v1), https://arxiv.org/abs/2411.17336v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2411_17336.BlockSpectra
public import Papers.arxiv_2411_17336.ErrataCounterexamples
public import Papers.arxiv_2411_17336.Models
public import Papers.arxiv_2411_17336.OrderParameters
public import Papers.arxiv_2411_17336.SyncDotsEquilibrium
public import Papers.arxiv_2411_17336.SyncDotsJacobian

import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Linear Stability and Spectral Factorization of the Sync-Dots State (`arXiv:2411.17336`)

This module formalizes the exact characteristic-polynomial factorization, closed-form complex
eigenvalue formulas, full linear stability characterization, and zero mean speed of the
equal-cluster one-axis sync-dots equilibrium in arbitrary spatial dimension $p \ge 1$ together
with explicit 1D ($p = 1$), 2D ($p = 2$, Eq. (19)), and 3D ($p = 3$, Eq. (32)) specializations
from Sections IV.A.3, IV.B.3, and Table 2 (`table2`) of Anwar, Ghosh, and O'Keeffe
(`arXiv:2411.17336v1`, `main-v2.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_17336.syncDotsSumModeMatrix`, `syncDotsDiffModeMatrix`,
  `syncDotsTransverseMode`, `syncDotsTransverseMode_eq_transverseBlock`: reduced $2 \times 2$
  cluster-mean sum, cluster-mean difference, and within-cluster transverse Jacobian blocks.
- `Papers.arxiv_2411_17336.charpoly_syncDotsJacobian`: complete characteristic-polynomial
  factorization of `syncDotsJacobian p m K F Δ₀` for $p \ge 1, m \ge 1$.
- `Papers.arxiv_2411_17336.syncDotsDiffRoots_2D_isRoot`, `syncDotsDiffRoots_3D_isRoot`,
  `syncDotsTransverseRoots_2D_isRoot`, `syncDotsTransverseRoots_3D_isRoot`: exact quadratic root
  identities for `λ₃,₄` and `λ₅,₆` (`main-v2.tex:444-445, 547-548`).
- `Papers.arxiv_2411_17336.syncDotsDiffModeMatrix_hurwitz_iff`,
  `syncDotsJacobian_hurwitz_iff`, `syncDotsJacobian_hurwitz_iff_of_le_neg_one`: sharp Hurwitz
  stability characterization for $p \ge 1, m \ge 2, K < 0$ and Table 2 coincidence for $K \le -1$,
  with 1D, 2D, and 3D specializations.
- `Papers.arxiv_2411_17336.syncDots_meanSpeed_zero`: vanishing of `meanSpeedPeriodic` at the
  sync-dots equilibrium.

## Source correspondence

- `main-v2.tex` Section IV.A.3 (Eqs. (17)–(19), lines 428–452), Section IV.B.3 (Eqs. (30)–(32),
  lines 533–555), and Table 2 (`table2`, line 570).

## Formalization Notes

- For $-1 < K < 0$, the one-axis sync-dots transverse stability condition requires
  $F > -((p - 1) K) / \sqrt{2}$ in addition to $F > -(p K + 1) / \sqrt{2}$; both lower bounds
  coincide with $-(p K + 1) / \sqrt{2}$ whenever $K \le -1$ (see `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2411_17336

open Matrix Polynomial

/-! ### 1. Mode matrices and exact full Jacobian factorization -/

/-- Cluster-mean sum $2 \times 2$ mode matrix `!![0, 0; 0, -F / √2]`. -/
noncomputable def syncDotsSumModeMatrix (F : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, -(F / Real.sqrt 2)]

theorem syncDotsSumModeMatrix_def (F : ℝ) :
    syncDotsSumModeMatrix F = !![0, 0; 0, -(F / Real.sqrt 2)] := by
  unfold syncDotsSumModeMatrix
  rfl

/-- Cluster-mean difference $2 \times 2$ mode matrix `!![0, s; K * s, -F / √2]`. -/
noncomputable def syncDotsDiffModeMatrix (K F s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, s; K * s, -(F / Real.sqrt 2)]

theorem syncDotsDiffModeMatrix_def (K F s : ℝ) :
    syncDotsDiffModeMatrix K F s = !![0, s; K * s, -(F / Real.sqrt 2)] := by
  unfold syncDotsDiffModeMatrix
  rfl

/-- Within-cluster transverse $2 \times 2$ Jacobian block
`!![-1/2, s/2; K * s / 2, -F / √2 - p * K / 2]`. -/
noncomputable def syncDotsTransverseMode (p : ℕ) (K F s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 / 2 : ℝ), s / 2; K * s / 2, -(F / Real.sqrt 2) - (p : ℝ) * K / 2]

theorem syncDotsTransverseMode_def (p : ℕ) (K F s : ℝ) :
    syncDotsTransverseMode p K F s =
      !![-(1 / 2 : ℝ), s / 2; K * s / 2, -(F / Real.sqrt 2) - (p : ℝ) * K / 2] := by
  unfold syncDotsTransverseMode
  rfl

/-- `syncDotsTransverseMode` coincides entrywise with `syncDotsTransverseBlock` from
`ErrataCounterexamples.lean`. -/
theorem syncDotsTransverseMode_eq_transverseBlock (p : ℕ) (K F s : ℝ) :
    syncDotsTransverseMode p K F s = syncDotsTransverseBlock p K F s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [syncDotsTransverseMode_def, syncDotsTransverseBlock_def, neg_div]

theorem charpoly_syncDotsSumModeMatrix (F : ℝ) :
    (syncDotsSumModeMatrix F).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C (F / Real.sqrt 2)) := by
  rw [syncDotsSumModeMatrix_def, Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two_of, Matrix.det_fin_two_of, zero_add, zero_mul, mul_zero,
    sub_zero, map_neg, map_zero, add_zero]
  ring

theorem charpoly_syncDotsDiffModeMatrix (K F s : ℝ) :
    (syncDotsDiffModeMatrix K F s).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (F / Real.sqrt 2) * Polynomial.X -
        Polynomial.C (K * s ^ 2) := by
  rw [syncDotsDiffModeMatrix_def, Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two_of, Matrix.det_fin_two_of, zero_add, zero_mul, zero_sub,
    map_neg]
  have hsq : (Polynomial.C (s * (K * s)) : ℝ[X]) = Polynomial.C (K * s ^ 2) :=
    congrArg Polynomial.C (by ring)
  rw [hsq]
  ring

theorem charpoly_syncDotsDiffModeMatrix_2D {K : ℝ} (hK : K ≠ 0) (F s : ℝ)
    (hs : s ^ 2 = 1 - (-1 - Real.sqrt 2 * F / K) ^ 2) :
    (syncDotsDiffModeMatrix K F s).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (F / Real.sqrt 2) * Polynomial.X +
        Polynomial.C (2 * Real.sqrt 2 * F + 2 * F ^ 2 / K) := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hconst : -(K * s ^ 2) = 2 * Real.sqrt 2 * F + 2 * F ^ 2 / K := by
    rw [hs]
    field_simp [hK, hsqrt]
    ring_nf
    rw [hsq2]
    ring
  rw [charpoly_syncDotsDiffModeMatrix, sub_eq_add_neg, ← map_neg, hconst]

theorem charpoly_syncDotsDiffModeMatrix_3D {K : ℝ} (hK : K ≠ 0) (F s : ℝ)
    (hs : s ^ 2 = 1 - (-2 - Real.sqrt 2 * F / K) ^ 2) :
    (syncDotsDiffModeMatrix K F s).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (F / Real.sqrt 2) * Polynomial.X +
        Polynomial.C (3 * K + 4 * Real.sqrt 2 * F + 2 * F ^ 2 / K) := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hconst : -(K * s ^ 2) = 3 * K + 4 * Real.sqrt 2 * F + 2 * F ^ 2 / K := by
    rw [hs]
    field_simp [hK, hsqrt]
    ring_nf
    rw [hsq2]
    ring
  rw [charpoly_syncDotsDiffModeMatrix, sub_eq_add_neg, ← map_neg, hconst]

/-- Exact characteristic polynomial of `syncDotsTransverseMode p K F s` at the one-axis sync-dots
equilibrium (`s^2 = 1 - (-(p - 1) - √2 F / K)^2`, `K ≠ 0`). -/
theorem charpoly_syncDotsTransverseMode (p : ℕ) {K : ℝ} (hK : K ≠ 0) (F s : ℝ)
    (hs : s ^ 2 = 1 - (-((p : ℝ) - 1) - Real.sqrt 2 * F / K) ^ 2) :
    (syncDotsTransverseMode p K F s).charpoly =
      Polynomial.X ^ 2 +
        Polynomial.C ((Real.sqrt 2 * F + (p : ℝ) * K + 1) / 2) * Polynomial.X +
        Polynomial.C ((Real.sqrt 2 * F + (p : ℝ) * K) *
          (Real.sqrt 2 * F + ((p : ℝ) - 1) * K) / (4 * K)) := by
  rw [syncDotsTransverseMode_eq_transverseBlock]
  exact charpoly_syncDotsTransverseBlock p hK F s hs

theorem charpoly_syncDotsDecoupledSpatialBlock {m : ℕ} (hm : 0 < m) :
    (syncDotsDecoupledSpatialBlock m).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (m - 1) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : -(((m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)) +
      ((m - 1 : ℕ) : ℝ) * ((m + m : ℕ) : ℝ)⁻¹ = 0 := by
    push_cast
    field_simp [hm_ne]
    ring
  have h2 :
      -(((m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)) - ((m + m : ℕ) : ℝ)⁻¹ = -(1 / 2 : ℝ) := by
    rw [Nat.cast_pred hm]
    push_cast
    field_simp [hm_ne]
    ring
  rw [syncDotsDecoupledSpatialBlock_def, charpoly_uniformCouplingMatrix hm, h1, h2]
  simp only [map_zero, sub_zero, map_neg, sub_neg_eq_add]

theorem charpoly_syncDotsSpatialBlock {m : ℕ} (hm : 0 < m) :
    (syncDotsSpatialBlock m).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (2 * (m - 1)) := by
  have hreind :
      Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (syncDotsSpatialBlock m) =
        Matrix.fromBlocks (syncDotsDecoupledSpatialBlock m) 0 0
          (syncDotsDecoupledSpatialBlock m) := by
    ext (i | i) (j | j)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        syncDotsSpatialBlock_eq, Matrix.fromBlocks_apply₁₁]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        syncDotsSpatialBlock_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        syncDotsSpatialBlock_eq, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        syncDotsSpatialBlock_eq, Matrix.fromBlocks_apply₂₂]
  rw [← Matrix.charpoly_reindex finSumFinEquiv.symm, hreind,
    Matrix.charpoly_fromBlocks_zero₁₂, charpoly_syncDotsDecoupledSpatialBlock hm]
  ring

private def jacSplitEquiv (p' m₂ : ℕ) :
    (Fin (p' + 1) × Fin m₂) ⊕ Fin m₂ ≃ (Fin m₂ × Fin p') ⊕ (Fin m₂ ⊕ Fin m₂) where
  toFun
    | Sum.inl (d, i) => Fin.cases (Sum.inr (Sum.inl i)) (fun e ↦ Sum.inl (i, e)) d
    | Sum.inr i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl (i, e) => Sum.inl (e.succ, i)
    | Sum.inr (Sum.inl i) => Sum.inl (0, i)
    | Sum.inr (Sum.inr i) => Sum.inr i
  left_inv
    | Sum.inl (d, i) => Fin.cases (by simp) (fun e ↦ by simp) d
    | Sum.inr i => rfl
  right_inv
    | Sum.inl (i, e) => by simp
    | Sum.inr (Sum.inl i) => by simp
    | Sum.inr (Sum.inr i) => rfl

private noncomputable def clusterBasisP (m' : ℕ) :
    Matrix (Fin (m' + 1)) (Unit ⊕ Fin m') ℝ :=
  Matrix.of fun i c ↦ match c with
    | Sum.inl () => 1
    | Sum.inr k => (if i = k.succ then 1 else 0) - (if i = 0 then 1 else 0)

private noncomputable def clusterBasisQ (m' : ℕ) :
    Matrix (Unit ⊕ Fin m') (Fin (m' + 1)) ℝ :=
  Matrix.of fun c j ↦ match c with
    | Sum.inl () => ((m' + 1 : ℕ) : ℝ)⁻¹
    | Sum.inr k => (if j = k.succ then 1 else 0) - ((m' + 1 : ℕ) : ℝ)⁻¹

private lemma clusterBasisQ_mul_P (m' : ℕ) : clusterBasisQ m' * clusterBasisP m' = 1 := by
  have hm_ne' : (m' : ℝ) + 1 ≠ 0 := by positivity
  ext x y
  rw [Matrix.mul_apply]
  rcases x with ⟨⟩ | j <;> rcases y with ⟨⟩ | k
  · simp only [clusterBasisQ, Nat.cast_add, Nat.cast_one, Matrix.of_apply, clusterBasisP, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ hm_ne'
  · simp [clusterBasisQ, clusterBasisP, ← Finset.mul_sum, Finset.sum_sub_distrib]
  · simp only [clusterBasisQ, Nat.cast_add, Nat.cast_one, Matrix.of_apply, clusterBasisP, mul_one,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ne_eq, reduceCtorEq, not_false_eq_true,
      Matrix.one_apply_ne]
    rw [mul_inv_cancel₀ hm_ne', sub_self]
  · simp only [clusterBasisQ, clusterBasisP, Matrix.of_apply, Matrix.one_apply, Sum.inr.injEq]
    have hsplit : ∀ r : Fin (m' + 1),
        ((if r = j.succ then (1 : ℝ) else 0) - ((m' + 1 : ℕ) : ℝ)⁻¹) *
          ((if r = k.succ then 1 else 0) - (if r = 0 then 1 else 0)) =
          (if r = j.succ ∧ r = k.succ then (1 : ℝ) else 0) -
            (if r = j.succ ∧ r = 0 then 1 else 0) -
            ((m' + 1 : ℕ) : ℝ)⁻¹ *
              ((if r = k.succ then 1 else 0) - (if r = 0 then 1 else 0)) := fun r ↦ by
      by_cases h0 : r = 0
      · subst h0; simp [(Fin.succ_ne_zero _).symm]
      · by_cases hjk : j = k
        · subst hjk
          by_cases hj : r = j.succ <;> simp [h0, hj]
        · by_cases hj : r = j.succ <;> by_cases hk : r = k.succ
          · exfalso; exact hjk (Fin.succ_inj.mp (hj.symm.trans hk))
          · simp [hj, hjk]
          · simp [hk]
          · simp [h0, hj, hk]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : (∑ r : Fin (m' + 1), if r = j.succ ∧ r = k.succ then (1 : ℝ) else 0) =
        if j = k then 1 else 0 := by
      by_cases hjk : j = k
      · subst hjk; simp [Finset.sum_ite_eq']
      · refine (Finset.sum_eq_zero fun r _ ↦ ?_).trans (by simp [hjk])
        rw [ite_eq_right_iff]
        rintro ⟨rfl, hr⟩
        exact absurd (Fin.succ_inj.mp hr) hjk
    have hs2 : (∑ r : Fin (m' + 1), if r = j.succ ∧ r = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [ite_eq_right_iff]
        rintro ⟨rfl, hr⟩
        exact absurd hr (Fin.succ_ne_zero j)
    have hs3 : (∑ r : Fin (m' + 1), ((if r = k.succ then (1 : ℝ) else 0) -
        (if r = 0 then 1 else 0))) = 0 := by
      simp [Finset.sum_sub_distrib]
    rw [hs1, hs2, hs3, sub_zero, mul_zero, sub_zero]

private lemma clusterBasisP_mul_Q (m' : ℕ) : clusterBasisP m' * clusterBasisQ m' = 1 := by
  have hcard : Fintype.card (Unit ⊕ Fin m') = Fintype.card (Fin (m' + 1)) := by
    simp [Nat.add_comm]
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).mp (clusterBasisQ_mul_P m')

private lemma clusterBasis_conj_const_mul_one_add_allOnes (m' : ℕ) (α β : ℝ) :
    clusterBasisQ m' * (α • (1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) +
      β • Matrix.allOnes (Fin (m' + 1)) (Fin (m' + 1)) ℝ) * clusterBasisP m' =
      Matrix.of fun x y : Unit ⊕ Fin m' ↦
        (if x = y then α else 0) +
          match x, y with
          | Sum.inl (), Sum.inl () => β * ((m' + 1 : ℕ) : ℝ)
          | _, _ => 0 := by
  have hall :
      clusterBasisQ m' * Matrix.allOnes (Fin (m' + 1)) (Fin (m' + 1)) ℝ * clusterBasisP m' =
        Matrix.of fun x y : Unit ⊕ Fin m' ↦
          match x, y with | Sum.inl (), Sum.inl () => ((m' + 1 : ℕ) : ℝ) | _, _ => 0 := by
    ext x y
    have hf : (clusterBasisQ m' * Matrix.allOnes (Fin (m' + 1)) (Fin (m' + 1)) ℝ *
        clusterBasisP m') x y =
        (∑ i : Fin (m' + 1), clusterBasisQ m' x i) *
          (∑ j : Fin (m' + 1), clusterBasisP m' j y) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.allOnes_apply, mul_one]
    rw [hf]
    have hq : ∀ z : Unit ⊕ Fin m', (∑ i : Fin (m' + 1), clusterBasisQ m' z i) =
        match z with | Sum.inl () => 1 | Sum.inr _ => 0 := by
      have hm_ne' : (m' : ℝ) + 1 ≠ 0 := by positivity
      rintro (⟨⟩ | k)
      · simp only [clusterBasisQ, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        exact mul_inv_cancel₀ hm_ne'
      · simp only [clusterBasisQ, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [mul_inv_cancel₀ hm_ne', sub_self]
    have hp : ∀ z : Unit ⊕ Fin m', (∑ j : Fin (m' + 1), clusterBasisP m' j z) =
        match z with | Sum.inl () => ((m' + 1 : ℕ) : ℝ) | Sum.inr _ => 0 := by
      rintro (⟨⟩ | k) <;> simp [clusterBasisP, Finset.sum_sub_distrib]
    rw [hq x, hp y]
    cases x <;> cases y <;> simp
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    clusterBasisQ_mul_P, Matrix.mul_smul, Matrix.smul_mul, hall]
  ext x y
  cases x <;> cases y <;> simp [Matrix.one_apply]

private def meanTransverseEquiv (m' : ℕ) :
    ((Unit ⊕ Fin m') ⊕ (Unit ⊕ Fin m')) ⊕ ((Unit ⊕ Fin m') ⊕ (Unit ⊕ Fin m')) ≃
      (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin m')) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl ())) => Sum.inl (Sum.inl 0)
    | Sum.inl (Sum.inl (Sum.inr k)) => Sum.inr (0, (0, k))
    | Sum.inl (Sum.inr (Sum.inl ())) => Sum.inl (Sum.inl 1)
    | Sum.inl (Sum.inr (Sum.inr k)) => Sum.inr (0, (1, k))
    | Sum.inr (Sum.inl (Sum.inl ())) => Sum.inl (Sum.inr 0)
    | Sum.inr (Sum.inl (Sum.inr k)) => Sum.inr (1, (0, k))
    | Sum.inr (Sum.inr (Sum.inl ())) => Sum.inl (Sum.inr 1)
    | Sum.inr (Sum.inr (Sum.inr k)) => Sum.inr (1, (1, k))
  invFun
    | Sum.inl (Sum.inl 0) => Sum.inl (Sum.inl (Sum.inl ()))
    | Sum.inl (Sum.inl 1) => Sum.inl (Sum.inr (Sum.inl ()))
    | Sum.inl (Sum.inr 0) => Sum.inr (Sum.inl (Sum.inl ()))
    | Sum.inl (Sum.inr 1) => Sum.inr (Sum.inr (Sum.inl ()))
    | Sum.inr (0, (0, k)) => Sum.inl (Sum.inl (Sum.inr k))
    | Sum.inr (0, (1, k)) => Sum.inl (Sum.inr (Sum.inr k))
    | Sum.inr (1, (0, k)) => Sum.inr (Sum.inl (Sum.inr k))
    | Sum.inr (1, (1, k)) => Sum.inr (Sum.inr (Sum.inr k))
  left_inv
    | Sum.inl (Sum.inl (Sum.inl ())) => rfl
    | Sum.inl (Sum.inl (Sum.inr _)) => rfl
    | Sum.inl (Sum.inr (Sum.inl ())) => rfl
    | Sum.inl (Sum.inr (Sum.inr _)) => rfl
    | Sum.inr (Sum.inl (Sum.inl ())) => rfl
    | Sum.inr (Sum.inl (Sum.inr _)) => rfl
    | Sum.inr (Sum.inr (Sum.inl ())) => rfl
    | Sum.inr (Sum.inr (Sum.inr _)) => rfl
  right_inv
    | Sum.inl (Sum.inl 0) => rfl
    | Sum.inl (Sum.inl 1) => rfl
    | Sum.inl (Sum.inr 0) => rfl
    | Sum.inl (Sum.inr 1) => rfl
    | Sum.inr (0, (0, _)) => rfl
    | Sum.inr (0, (1, _)) => rfl
    | Sum.inr (1, (0, _)) => rfl
    | Sum.inr (1, (1, _)) => rfl

private lemma charpoly_syncDotsMeanBlock (K F s : ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) !![s / 2, -(s / 2); -(s / 2), s / 2]
      !![K * s / 2, -(K * s / 2); -(K * s / 2), K * s / 2]
      !![-(F / Real.sqrt 2), 0; 0, -(F / Real.sqrt 2)]).charpoly =
      (syncDotsSumModeMatrix F).charpoly * (syncDotsDiffModeMatrix K F s).charpoly := by
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 0 !![s / 2, -(s / 2); -(s / 2), s / 2]
      !![K * s / 2, -(K * s / 2); -(K * s / 2), K * s / 2]
      !![-(F / Real.sqrt 2), 0; 0, -(F / Real.sqrt 2)]
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  let Hinv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -(1 / 2)]
  have hHH : H * Hinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [H, Hinv, Fin.sum_univ_two]
  let H₄ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks H 0 0 H
  let H₄inv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks Hinv 0 0 Hinv
  have hH₄ : H₄ * H₄inv = 1 := by
    simp [H₄, H₄inv, Matrix.fromBlocks_multiply, hHH, Matrix.fromBlocks_one]
  have hsim : (H₄inv * M * H₄).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm (H₄inv * M) H₄, ← Matrix.mul_assoc, hH₄, Matrix.one_mul]
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun
        | Sum.inl 0 => Sum.inl 0
        | Sum.inr 0 => Sum.inl 1
        | Sum.inl 1 => Sum.inr 0
        | Sum.inr 1 => Sum.inr 1
      invFun
        | Sum.inl 0 => Sum.inl 0
        | Sum.inl 1 => Sum.inr 0
        | Sum.inr 0 => Sum.inl 1
        | Sum.inr 1 => Sum.inr 1
      left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  have hreind : Matrix.reindex e e (H₄inv * M * H₄) =
      Matrix.fromBlocks (syncDotsSumModeMatrix F) 0 0 (syncDotsDiffModeMatrix K F s) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [e, H₄, H₄inv, M, H, Hinv, syncDotsSumModeMatrix_def, syncDotsDiffModeMatrix_def,
        Matrix.fromBlocks_multiply] <;> ring
  rw [← hsim, ← Matrix.charpoly_reindex e, hreind, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma reind_meanTransverse_aux (p' m' : ℕ) (K F s : ℝ) :
    let dθ : ℝ := -(F / Real.sqrt 2) - ((p' + 1 : ℕ) : ℝ) * K / 2
    let fθ : ℝ := -(F / Real.sqrt 2)
    let Dx : Matrix (Unit ⊕ Fin m') (Unit ⊕ Fin m') ℝ := Matrix.of fun x y ↦
      match x, y with
      | Sum.inl (), Sum.inl () => 0
      | Sum.inr j, Sum.inr k => if j = k then -(1 / 2 : ℝ) else 0
      | _, _ => 0
    let Dθ : Matrix (Unit ⊕ Fin m') (Unit ⊕ Fin m') ℝ := Matrix.of fun x y ↦
      match x, y with
      | Sum.inl (), Sum.inl () => fθ
      | Sum.inr j, Sum.inr k => if j = k then dθ else 0
      | _, _ => 0
    let D1 (a : ℝ) : Matrix (Unit ⊕ Fin m') (Unit ⊕ Fin m') ℝ :=
      Matrix.of fun x y ↦ if x = y then a else 0
    let DJ (b : ℝ) : Matrix (Unit ⊕ Fin m') (Unit ⊕ Fin m') ℝ := Matrix.of fun x y ↦
      match x, y with | Sum.inl (), Sum.inl () => -(b / 2) | _, _ => 0
    let M : Matrix (((Unit ⊕ Fin m') ⊕ (Unit ⊕ Fin m')) ⊕
        ((Unit ⊕ Fin m') ⊕ (Unit ⊕ Fin m')))
        (((Unit ⊕ Fin m') ⊕ (Unit ⊕ Fin m')) ⊕
        ((Unit ⊕ Fin m') ⊕ (Unit ⊕ Fin m'))) ℝ :=
      Matrix.fromBlocks (Matrix.fromBlocks Dx 0 0 Dx)
        (Matrix.fromBlocks (D1 (s / 2)) (DJ s) (DJ s) (D1 (s / 2)))
        (Matrix.fromBlocks (D1 (K * s / 2)) (DJ (K * s)) (DJ (K * s)) (D1 (K * s / 2)))
        (Matrix.fromBlocks Dθ 0 0 Dθ)
    let Mmean : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks 0 !![s / 2, -(s / 2); -(s / 2), s / 2]
        !![K * s / 2, -(K * s / 2); -(K * s / 2), K * s / 2]
        !![fθ, 0; 0, fθ]
    let Btrans : Matrix (Fin 2 × (Fin 2 × Fin m')) (Fin 2 × (Fin 2 × Fin m')) ℝ :=
      Matrix.blockDiagonal (fun _ : Fin 2 × Fin m' ↦ syncDotsTransverseMode (p' + 1) K F s)
    Matrix.reindex (meanTransverseEquiv m') (meanTransverseEquiv m') M =
      Matrix.fromBlocks Mmean 0 0 Btrans := by
  intro dθ fθ Dx Dθ D1 DJ M Mmean Btrans
  ext a b
  rcases a with a | ⟨ia, ca, ka⟩ <;> rcases b with b | ⟨ib, cb, kb⟩
  · rcases a with ia | ia <;> rcases b with ib | ib <;>
      fin_cases ia <;> fin_cases ib <;> rfl
  · rcases a with ia | ia <;>
      fin_cases ia <;> fin_cases ib <;> fin_cases cb <;> rfl
  · rcases b with ib | ib <;>
      fin_cases ia <;> fin_cases ca <;> fin_cases ib <;> rfl
  · have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
    by_cases hkab : ka = kb
    · subst hkab
      rcases hfin2 ca with rfl | rfl <;> rcases hfin2 cb with rfl | rfl <;>
        rcases hfin2 ia with rfl | rfl <;> rcases hfin2 ib with rfl | rfl <;>
        first
        | rfl
        | { dsimp only [M, Btrans, Dx, Dθ, D1, DJ, dθ, fθ, meanTransverseEquiv,
              Equiv.coe_fn_symm_mk, Matrix.reindex_apply, Matrix.submatrix_apply,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.blockDiagonal_apply, Matrix.of_apply]
            rw [syncDotsTransverseMode_def]
            dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] }
    · rcases hfin2 ca with rfl | rfl <;> rcases hfin2 cb with rfl | rfl <;>
        rcases hfin2 ia with rfl | rfl <;> rcases hfin2 ib with rfl | rfl <;>
        first
        | rfl
        | { dsimp only [M, Btrans, Dx, Dθ, D1, DJ, dθ, fθ, meanTransverseEquiv,
              Equiv.coe_fn_symm_mk, Matrix.reindex_apply, Matrix.submatrix_apply,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.blockDiagonal_apply, Matrix.of_apply]
            first
            | rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkab),
                ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.snd h) hkab)]
            | rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Sum.inr.inj h) hkab),
                ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.snd h) hkab)] }

/-- Exact characteristic polynomial of the coupled `x₀`-and-`θ` block of `syncDotsJacobian`. -/
theorem charpoly_syncDotsCoupledZeroBlock (p' m' : ℕ) (K F Δ₀ : ℝ) :
    (Matrix.fromBlocks (syncDotsSpatialBlock (m' + 1)) (syncDotsCouplingXTheta (m' + 1) Δ₀)
      (syncDotsCouplingThetaX (m' + 1) K Δ₀)
      (syncDotsPhaseBlock (p' + 1) (m' + 1) K F)).charpoly =
      (syncDotsSumModeMatrix F).charpoly *
        (syncDotsDiffModeMatrix K F (Real.sin Δ₀)).charpoly *
        (syncDotsTransverseMode (p' + 1) K F (Real.sin Δ₀)).charpoly ^ (2 * m') := by
  let m := m' + 1
  let eSum : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let eC : (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m) ≃ Fin (m + m) ⊕ Fin (m + m) :=
    Equiv.sumCongr eSum eSum
  let P := clusterBasisP m'
  let Q := clusterBasisQ m'
  let P₂ := Matrix.fromBlocks P 0 0 P
  let Q₂ := Matrix.fromBlocks Q 0 0 Q
  let P₄ := Matrix.fromBlocks P₂ 0 0 P₂
  let Q₄ := Matrix.fromBlocks Q₂ 0 0 Q₂
  have hPQ : P * Q = 1 := clusterBasisP_mul_Q m'
  have hPQ₄ : P₄ * Q₄ = 1 := by
    simp [P₄, Q₄, P₂, Q₂, Matrix.fromBlocks_multiply, hPQ, Matrix.fromBlocks_one]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm_ne' : (m' : ℝ) + 1 ≠ 0 := by positivity
  let C₁ := Matrix.reindex eC.symm eC.symm
    (Matrix.fromBlocks (syncDotsSpatialBlock m) (syncDotsCouplingXTheta m Δ₀)
      (syncDotsCouplingThetaX m K Δ₀) (syncDotsPhaseBlock (p' + 1) m K F))
  have hcard : Fintype.card (((Unit ⊕ Fin m') ⊕ (Unit ⊕ Fin m')) ⊕
      ((Unit ⊕ Fin m') ⊕ (Unit ⊕ Fin m'))) =
      Fintype.card ((Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)) := by
    simp [m, Fintype.card_sum, Nat.add_comm]
  have hsim : (Q₄ * C₁ * P₄).charpoly = C₁.charpoly := by
    rw [Matrix.charpoly_mul_comm_of_le (Q₄ * C₁) P₄ hcard.symm.le, hcard, Nat.sub_self, pow_zero,
      one_mul, ← Matrix.mul_assoc, hPQ₄, Matrix.one_mul]
  have hD_x : syncDotsDecoupledSpatialBlock m =
      (-(1 / 2 : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) +
        (((m + m : ℕ) : ℝ)⁻¹) • Matrix.allOnes (Fin m) (Fin m) ℝ := by
    ext i j
    simp only [syncDotsDecoupledSpatialBlock_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.allOnes_apply, smul_eq_mul, mul_one]
    by_cases hij : i = j <;> simp [hij, m]
    field_simp [hm_ne]
    ring
  have hD_θ : syncDotsThetaClusterBlock (p' + 1) m K F =
      (-(F / Real.sqrt 2) - ((p' + 1 : ℕ) : ℝ) * K / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
        (((p' + 1 : ℕ) : ℝ) * K / ((m + m : ℕ) : ℝ)) • Matrix.allOnes (Fin m) (Fin m) ℝ := by
    ext i j
    simp only [syncDotsThetaClusterBlock_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.allOnes_apply, smul_eq_mul, mul_one]
    by_cases hij : i = j <;> simp [hij, m]
    field_simp [hm_ne]
    ring
  have h11 : Matrix.reindex eSum.symm eSum.symm (syncDotsSpatialBlock m) =
      Matrix.fromBlocks (syncDotsDecoupledSpatialBlock m) 0 0
        (syncDotsDecoupledSpatialBlock m) := by
    ext (i | i) (j | j)
    · exact syncDotsSpatialBlock_eq m (Sum.inl i) (Sum.inl j)
    · exact syncDotsSpatialBlock_eq m (Sum.inl i) (Sum.inr j)
    · exact syncDotsSpatialBlock_eq m (Sum.inr i) (Sum.inl j)
    · exact syncDotsSpatialBlock_eq m (Sum.inr i) (Sum.inr j)
  have h12 : Matrix.reindex eSum.symm eSum.symm (syncDotsCouplingXTheta m Δ₀) =
      Matrix.fromBlocks ((Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((-(Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
        ((-(Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
        ((Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    ext (i | i) (j | j)
    · exact (syncDotsCouplingXTheta_eq m Δ₀ (Sum.inl i) (Sum.inl j)).trans
        (by simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero])
    · exact (syncDotsCouplingXTheta_eq m Δ₀ (Sum.inl i) (Sum.inr j)).trans
        (by simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.allOnes_apply,
          smul_eq_mul, mul_one])
    · exact (syncDotsCouplingXTheta_eq m Δ₀ (Sum.inr i) (Sum.inl j)).trans
        (by simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.allOnes_apply,
          smul_eq_mul, mul_one])
    · exact (syncDotsCouplingXTheta_eq m Δ₀ (Sum.inr i) (Sum.inr j)).trans
        (by simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero])
  have h21 : Matrix.reindex eSum.symm eSum.symm (syncDotsCouplingThetaX m K Δ₀) =
      Matrix.fromBlocks ((K * Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((-(K * Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
        ((-(K * Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
        ((K * Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    ext (i | i) (j | j)
    · exact (syncDotsCouplingThetaX_eq m K Δ₀ (Sum.inl i) (Sum.inl j)).trans
        (by simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero])
    · exact (syncDotsCouplingThetaX_eq m K Δ₀ (Sum.inl i) (Sum.inr j)).trans
        (by simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.allOnes_apply,
          smul_eq_mul, mul_one])
    · exact (syncDotsCouplingThetaX_eq m K Δ₀ (Sum.inr i) (Sum.inl j)).trans
        (by simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.allOnes_apply,
          smul_eq_mul, mul_one])
    · exact (syncDotsCouplingThetaX_eq m K Δ₀ (Sum.inr i) (Sum.inr j)).trans
        (by simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero])
  have h22 : Matrix.reindex eSum.symm eSum.symm (syncDotsPhaseBlock (p' + 1) m K F) =
      Matrix.fromBlocks (syncDotsThetaClusterBlock (p' + 1) m K F) 0 0
        (syncDotsThetaClusterBlock (p' + 1) m K F) := by
    ext (i | i) (j | j)
    · exact syncDotsPhaseBlock_eq (p' + 1) m K F (Sum.inl i) (Sum.inl j)
    · exact syncDotsPhaseBlock_eq (p' + 1) m K F (Sum.inl i) (Sum.inr j)
    · exact syncDotsPhaseBlock_eq (p' + 1) m K F (Sum.inr i) (Sum.inl j)
    · exact syncDotsPhaseBlock_eq (p' + 1) m K F (Sum.inr i) (Sum.inr j)
  have hC₁_eq : C₁ = Matrix.fromBlocks
      (Matrix.fromBlocks (syncDotsDecoupledSpatialBlock m) 0 0 (syncDotsDecoupledSpatialBlock m))
      (Matrix.fromBlocks ((Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((-(Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
        ((-(Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
        ((Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))
      (Matrix.fromBlocks ((K * Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((-(K * Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
        ((-(K * Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
        ((K * Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))
      (Matrix.fromBlocks (syncDotsThetaClusterBlock (p' + 1) m K F) 0 0
        (syncDotsThetaClusterBlock (p' + 1) m K F)) := by
    have hreind_blk : C₁ = Matrix.fromBlocks
        (Matrix.reindex eSum.symm eSum.symm (syncDotsSpatialBlock m))
        (Matrix.reindex eSum.symm eSum.symm (syncDotsCouplingXTheta m Δ₀))
        (Matrix.reindex eSum.symm eSum.symm (syncDotsCouplingThetaX m K Δ₀))
        (Matrix.reindex eSum.symm eSum.symm (syncDotsPhaseBlock (p' + 1) m K F)) := by
      ext (x | x) (y | y) <;> rfl
    rw [hreind_blk, h11, h12, h21, h22]
  have hQDxP : Q * ((-(1 / 2 : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) +
      (((m + m : ℕ) : ℝ)⁻¹) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P =
      Matrix.of fun x y : Unit ⊕ Fin m' ↦
        match x, y with
        | Sum.inl (), Sum.inl () => 0
        | Sum.inr j, Sum.inr k => if j = k then -(1 / 2 : ℝ) else 0
        | _, _ => 0 := by
    refine (clusterBasis_conj_const_mul_one_add_allOnes m' (-(1 / 2 : ℝ))
      (((m + m : ℕ) : ℝ)⁻¹)).trans ?_
    ext x y
    rcases x with ⟨⟩ | j <;> rcases y with ⟨⟩ | k <;> simp [m]
    field_simp [hm_ne']; ring
  have hQDθP : Q * ((-(F / Real.sqrt 2) - ((p' + 1 : ℕ) : ℝ) * K / 2) •
      (1 : Matrix (Fin m) (Fin m) ℝ) +
      (((p' + 1 : ℕ) : ℝ) * K / ((m + m : ℕ) : ℝ)) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P =
      Matrix.of fun x y : Unit ⊕ Fin m' ↦
        match x, y with
        | Sum.inl (), Sum.inl () => -(F / Real.sqrt 2)
        | Sum.inr j, Sum.inr k =>
          if j = k then -(F / Real.sqrt 2) - ((p' + 1 : ℕ) : ℝ) * K / 2 else 0
        | _, _ => 0 := by
    refine (clusterBasis_conj_const_mul_one_add_allOnes m'
      (-(F / Real.sqrt 2) - ((p' + 1 : ℕ) : ℝ) * K / 2)
      (((p' + 1 : ℕ) : ℝ) * K / ((m + m : ℕ) : ℝ))).trans ?_
    ext x y
    rcases x with ⟨⟩ | j <;> rcases y with ⟨⟩ | k <;> simp [m]
    field_simp [hm_ne']; ring
  have hQ1P : ∀ a : ℝ, Q * (a • (1 : Matrix (Fin m) (Fin m) ℝ) +
      (0 : ℝ) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P =
      Matrix.of fun x y : Unit ⊕ Fin m' ↦ if x = y then a else 0 := fun a ↦ by
    refine (clusterBasis_conj_const_mul_one_add_allOnes m' a 0).trans ?_
    ext x y
    cases x <;> cases y <;> simp
  have hQJP : ∀ b : ℝ, Q * ((0 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) +
      (-(b / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P =
      Matrix.of fun x y : Unit ⊕ Fin m' ↦
        match x, y with | Sum.inl (), Sum.inl () => -(b / 2) | _, _ => 0 := fun b ↦ by
    refine (clusterBasis_conj_const_mul_one_add_allOnes m' 0
      (-(b / ((m + m : ℕ) : ℝ)))).trans ?_
    ext x y; cases x <;> cases y <;> simp [m]; field_simp [hm_ne']; ring
  rw [← hD_x] at hQDxP
  rw [← hD_θ] at hQDθP
  have hQCP_mul : Q₄ * C₁ * P₄ = Matrix.fromBlocks
      (Matrix.fromBlocks (Q * syncDotsDecoupledSpatialBlock m * P) 0 0
        (Q * syncDotsDecoupledSpatialBlock m * P))
      (Matrix.fromBlocks
        (Q * ((Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
          (0 : ℝ) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P)
        (Q * ((0 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) +
          (-(Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P)
        (Q * ((0 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) +
          (-(Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P)
        (Q * ((Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
          (0 : ℝ) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P))
      (Matrix.fromBlocks
        (Q * ((K * Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
          (0 : ℝ) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P)
        (Q * ((0 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) +
          (-(K * Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P)
        (Q * ((0 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) +
          (-(K * Real.sin Δ₀ / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P)
        (Q * ((K * Real.sin Δ₀ / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
          (0 : ℝ) • Matrix.allOnes (Fin m) (Fin m) ℝ) * P))
      (Matrix.fromBlocks (Q * syncDotsThetaClusterBlock (p' + 1) m K F * P) 0 0
        (Q * syncDotsThetaClusterBlock (p' + 1) m K F * P)) := by
    rw [hC₁_eq]
    simp [Q₄, P₄, Q₂, P₂, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  let Mmean : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 0 !![Real.sin Δ₀ / 2, -(Real.sin Δ₀ / 2);
        -(Real.sin Δ₀ / 2), Real.sin Δ₀ / 2]
      !![K * Real.sin Δ₀ / 2, -(K * Real.sin Δ₀ / 2);
        -(K * Real.sin Δ₀ / 2), K * Real.sin Δ₀ / 2]
      !![-(F / Real.sqrt 2), 0; 0, -(F / Real.sqrt 2)]
  let Btrans : Matrix (Fin 2 × (Fin 2 × Fin m')) (Fin 2 × (Fin 2 × Fin m')) ℝ :=
    Matrix.blockDiagonal (fun _ : Fin 2 × Fin m' ↦
      syncDotsTransverseMode (p' + 1) K F (Real.sin Δ₀))
  have hreind : Matrix.reindex (meanTransverseEquiv m') (meanTransverseEquiv m')
      (Q₄ * C₁ * P₄) = Matrix.fromBlocks Mmean 0 0 Btrans := by
    rw [hQCP_mul, hQDxP, hQDθP, hQ1P, hQ1P, hQJP, hQJP]
    exact reind_meanTransverse_aux p' m' K F (Real.sin Δ₀)
  have hBchar : Btrans.charpoly =
      (syncDotsTransverseMode (p' + 1) K F (Real.sin Δ₀)).charpoly ^ (2 * m') := by
    simp [Btrans, Matrix.charpoly_blockDiagonal, Fintype.card_prod, mul_comm]
  rw [← Matrix.charpoly_reindex eC.symm]
  change C₁.charpoly = _
  rw [← hsim, ← Matrix.charpoly_reindex (meanTransverseEquiv m'), hreind,
    Matrix.charpoly_fromBlocks_zero₁₂, hBchar, charpoly_syncDotsMeanBlock]

/-- **Full characteristic polynomial of `syncDotsJacobian p m K F Δ₀`** (`p ≥ 1, m ≥ 1`):
factors completely into `p - 1` decoupled spatial blocks (`d ≠ 0`), the cluster-mean sum and
difference $2 \times 2$ modes, and `2 * (m - 1)` within-cluster transverse $2 \times 2$ blocks. -/
theorem charpoly_syncDotsJacobian {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (K F Δ₀ : ℝ) :
    (syncDotsJacobian p m K F Δ₀).charpoly =
      (Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (2 * (m - 1))) ^ (p - 1) *
        ((syncDotsSumModeMatrix F).charpoly *
          (syncDotsDiffModeMatrix K F (Real.sin Δ₀)).charpoly *
          (syncDotsTransverseMode p K F (Real.sin Δ₀)).charpoly ^ (2 * (m - 1))) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let C₀ := Matrix.fromBlocks (syncDotsSpatialBlock (m' + 1))
    (syncDotsCouplingXTheta (m' + 1) Δ₀) (syncDotsCouplingThetaX (m' + 1) K Δ₀)
    (syncDotsPhaseBlock (p' + 1) (m' + 1) K F)
  let D := Matrix.blockDiagonal (fun _ : Fin p' ↦ syncDotsSpatialBlock (m' + 1))
  have hreind : Matrix.reindex (jacSplitEquiv p' (m' + 1 + (m' + 1)))
      (jacSplitEquiv p' (m' + 1 + (m' + 1))) (syncDotsJacobian (p' + 1) (m' + 1) K F Δ₀) =
      Matrix.fromBlocks D 0 0 C₀ := by
    ext (⟨i, e⟩ | (i | i)) (⟨k, f⟩ | (k | k)) <;>
      simp [jacSplitEquiv, syncDotsJacobian_def, D, C₀, Matrix.blockDiagonal_apply,
        Fin.succ_ne_zero, Fin.succ_inj, Fin.succ_ne_zero _ |>.symm]
  rw [← Matrix.charpoly_reindex (jacSplitEquiv p' (m' + 1 + (m' + 1))), hreind,
    Matrix.charpoly_fromBlocks_zero₁₂]
  have hD : D.charpoly =
      (Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (2 * m')) ^ p' := by
    rw [Matrix.charpoly_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      charpoly_syncDotsSpatialBlock hm]
    rfl
  rw [hD, charpoly_syncDotsCoupledZeroBlock p' m' K F Δ₀]
  rfl

/-! ### 2. Complex and real root formulas (`main-v2.tex:442-446, 545-549`) -/

private lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp [Complex.sqrt]
  · rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ) * (Complex.log z * 2⁻¹) = Complex.log z by ring, Complex.exp_log hz]

private lemma complex_monic_quadratic_isRoot_of_mul {b c A E D sign : ℂ}
    (hE : E ≠ 0) (hsign : sign ^ 2 = 1)
    (hb : E ^ 2 * b = 2 * E * A) (hc : E ^ 2 * c = A ^ 2 - D) :
    ((-A + sign * Complex.sqrt D) / E) ^ 2 +
      b * ((-A + sign * Complex.sqrt D) / E) + c = 0 := by
  set μ : ℂ := (-A + sign * Complex.sqrt D) / E
  have hlin : E * μ + A = sign * Complex.sqrt D := by
    dsimp [μ]
    field_simp [hE]
    ring
  have hsq : (E * μ + A) ^ 2 = D := by
    rw [hlin, mul_pow, hsign, one_mul, complex_sq_sqrt]
  apply mul_left_cancel₀ (pow_ne_zero 2 hE)
  rw [mul_zero]
  linear_combination hsq + μ * hb + hc

/-- Exact complex roots `λ₃,₄` of `syncDotsDiffModeMatrix` in 2D (`main-v2.tex:444`). -/
theorem syncDotsDiffRoots_2D_isRoot {K : ℝ} (hK : K ≠ 0) (F s : ℝ)
    (hs : s ^ 2 = 1 - (-1 - Real.sqrt 2 * F / K) ^ 2) (σ : Bool) :
    let sign : ℂ := if σ then 1 else -1
    let μ : ℂ := (-((F : ℂ) * Complex.sqrt K) +
        sign * Complex.sqrt ((F * (F * (K - 16) - 16 * Real.sqrt 2 * K) : ℝ) : ℂ)) /
      (2 * (Real.sqrt 2 : ℂ) * Complex.sqrt K)
    ((syncDotsDiffModeMatrix K F s).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := by
  intro sign μ
  have hK_c : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hsqrt2_c : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hr_ne : Complex.sqrt K ≠ 0 := by
    intro h0
    have hsq := congrArg (· ^ 2) h0
    rw [complex_sq_sqrt] at hsq
    exact hK_c (by simpa using hsq)
  have hden : 2 * (Real.sqrt 2 : ℂ) * Complex.sqrt K ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsqrt2_c) hr_ne
  have hr2 : Complex.sqrt K ^ 2 = (K : ℂ) := complex_sq_sqrt K
  have hsign2 : sign ^ 2 = 1 := by cases σ <;> norm_num [sign]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq2_3 : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by
    rw [pow_succ, hsq2]
  rw [Polynomial.IsRoot.def, charpoly_syncDotsDiffModeMatrix_2D hK F s hs]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Complex.coe_algebraMap]
  refine complex_monic_quadratic_isRoot_of_mul hden hsign2 ?_ ?_
  · push_cast
    field_simp [hsqrt2_c]
  · push_cast
    field_simp [hK_c]
    ring_nf
    rw [hr2]
    ring_nf
    simp only [hsq2, hsq2_3]
    ring

/-- Exact complex roots `λ₃,₄` of `syncDotsDiffModeMatrix` in 3D (`main-v2.tex:547`). -/
theorem syncDotsDiffRoots_3D_isRoot {K : ℝ} (hK : K ≠ 0) (F s : ℝ)
    (hs : s ^ 2 = 1 - (-2 - Real.sqrt 2 * F / K) ^ 2) (σ : Bool) :
    let sign : ℂ := if σ then 1 else -1
    let μ : ℂ := (-((F : ℂ) * Complex.sqrt K) +
        sign * Complex.sqrt
          ((F ^ 2 * (K - 16) - 32 * Real.sqrt 2 * F * K - 24 * K ^ 2 : ℝ) : ℂ)) /
      (2 * (Real.sqrt 2 : ℂ) * Complex.sqrt K)
    ((syncDotsDiffModeMatrix K F s).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := by
  intro sign μ
  have hK_c : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hsqrt2_c : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hr_ne : Complex.sqrt K ≠ 0 := by
    intro h0
    have hsq := congrArg (· ^ 2) h0
    rw [complex_sq_sqrt] at hsq
    exact hK_c (by simpa using hsq)
  have hden : 2 * (Real.sqrt 2 : ℂ) * Complex.sqrt K ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsqrt2_c) hr_ne
  have hr2 : Complex.sqrt K ^ 2 = (K : ℂ) := complex_sq_sqrt K
  have hsign2 : sign ^ 2 = 1 := by cases σ <;> norm_num [sign]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq2_3 : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by
    rw [pow_succ, hsq2]
  rw [Polynomial.IsRoot.def, charpoly_syncDotsDiffModeMatrix_3D hK F s hs]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Complex.coe_algebraMap]
  refine complex_monic_quadratic_isRoot_of_mul hden hsign2 ?_ ?_
  · push_cast
    field_simp [hsqrt2_c]
  · push_cast
    field_simp [hK_c]
    ring_nf
    rw [hr2]
    ring_nf
    simp only [hsq2, hsq2_3]
    ring

/-- Exact complex roots `λ₅,₆` of `syncDotsTransverseMode` in 2D (`main-v2.tex:445`). -/
theorem syncDotsTransverseRoots_2D_isRoot {K : ℝ} (hK : K ≠ 0) (F s : ℝ)
    (hs : s ^ 2 = 1 - (-1 - Real.sqrt 2 * F / K) ^ 2) (σ : Bool) :
    let sign : ℂ := if σ then 1 else -1
    let μ : ℂ := (-((K : ℂ) * (Real.sqrt 2 * F + 2 * K + 1)) +
        sign * Complex.sqrt ((K * (2 * F ^ 2 * (K - 4) +
          2 * Real.sqrt 2 * F * K * (2 * K - 5) + (1 - 2 * K) ^ 2 * K) : ℝ) : ℂ)) /
      (4 * (K : ℂ))
    ((syncDotsTransverseMode 2 K F s).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := by
  intro sign μ
  have hK_c : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hden : 4 * (K : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hK_c
  have hsign2 : sign ^ 2 = 1 := by cases σ <;> norm_num [sign]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h21 : -(((2 : ℕ) : ℝ) - 1) = -1 := by norm_num
  rw [Polynomial.IsRoot.def, charpoly_syncDotsTransverseMode 2 hK F s (by rw [h21]; exact hs)]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Complex.coe_algebraMap]
  refine complex_monic_quadratic_isRoot_of_mul hden hsign2 ?_ ?_
  · push_cast
    ring
  · push_cast
    field_simp [hK_c]
    ring_nf
    rw [hsq2]
    ring

/-- Exact complex roots `λ₅,₆` of `syncDotsTransverseMode` in 3D (`main-v2.tex:548`). -/
theorem syncDotsTransverseRoots_3D_isRoot {K : ℝ} (hK : K ≠ 0) (F s : ℝ)
    (hs : s ^ 2 = 1 - (-2 - Real.sqrt 2 * F / K) ^ 2) (σ : Bool) :
    let sign : ℂ := if σ then 1 else -1
    let μ : ℂ := (-((K : ℂ) * (Real.sqrt 2 * F + 3 * K + 1)) +
        sign * Complex.sqrt ((K * (2 * F ^ 2 * (K - 4) +
          6 * Real.sqrt 2 * F * K * (K - 3) + 9 * K ^ 2 * (K - 2) + K) : ℝ) : ℂ)) /
      (4 * (K : ℂ))
    ((syncDotsTransverseMode 3 K F s).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := by
  intro sign μ
  have hK_c : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hden : 4 * (K : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hK_c
  have hsign2 : sign ^ 2 = 1 := by cases σ <;> norm_num [sign]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h31 : -(((3 : ℕ) : ℝ) - 1) = -2 := by norm_num
  rw [Polynomial.IsRoot.def, charpoly_syncDotsTransverseMode 3 hK F s (by rw [h31]; exact hs)]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Complex.coe_algebraMap]
  refine complex_monic_quadratic_isRoot_of_mul hden hsign2 ?_ ?_
  · push_cast
    ring
  · push_cast
    field_simp [hK_c]
    ring_nf
    rw [hsq2]
    ring

/-! ### 3. Hurwitz stability characterizations and zero mean speed -/

private lemma real_monic_quadratic_hurwitz_iff (b c : ℝ) :
    (∀ μ : ℂ,
      ((Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).map
        (algebraMap ℝ ℂ)).IsRoot μ → μ.re < 0) ↔
      0 < b ∧ 0 < c := by
  have hpoly : ∀ μ : ℂ,
      ((Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).map
        (algebraMap ℝ ℂ)).eval μ = μ ^ 2 + (b : ℂ) * μ + (c : ℂ) := by
    intro μ
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    rfl
  simp_rw [Polynomial.IsRoot.def, hpoly]
  constructor
  · intro h
    by_cases hdisc : 0 ≤ b ^ 2 - 4 * c
    · let r₁ : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
      let r₂ : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2
      have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
      have hr₁_real : r₁ ^ 2 + b * r₁ + c = 0 := by dsimp [r₁]; nlinarith [hsq]
      have hr₂_real : r₂ ^ 2 + b * r₂ + c = 0 := by dsimp [r₂]; nlinarith [hsq]
      have hr₁_eq : (r₁ : ℂ) ^ 2 + (b : ℂ) * (r₁ : ℂ) + (c : ℂ) = 0 := by exact_mod_cast hr₁_real
      have hr₂_eq : (r₂ : ℂ) ^ 2 + (b : ℂ) * (r₂ : ℂ) + (c : ℂ) = 0 := by exact_mod_cast hr₂_real
      have hr₁_neg : r₁ < 0 := by simpa using h (r₁ : ℂ) hr₁_eq
      have hr₂_neg : r₂ < 0 := by simpa using h (r₂ : ℂ) hr₂_eq
      have hb_eq : b = -(r₁ + r₂) := by dsimp [r₁, r₂]; ring
      have hc_eq : c = r₁ * r₂ := by dsimp [r₁, r₂]; nlinarith [hsq]
      exact ⟨by linarith, by rw [hc_eq]; exact mul_pos_of_neg_of_neg hr₁_neg hr₂_neg⟩
    · push Not at hdisc
      let μ : ℂ := ⟨-b / 2, Real.sqrt (4 * c - b ^ 2) / 2⟩
      have hsq : Real.sqrt (4 * c - b ^ 2) ^ 2 = 4 * c - b ^ 2 :=
        Real.sq_sqrt (by linarith)
      have hμ_eq : μ ^ 2 + (b : ℂ) * μ + (c : ℂ) = 0 := by
        apply Complex.ext
        · simp only [μ, pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_re]
          have hsq' : Real.sqrt (-b ^ 2 + c * 4) ^ 2 = 4 * c - b ^ 2 := by
            have heq : -b ^ 2 + c * 4 = 4 * c - b ^ 2 := by ring
            rw [heq]
            exact hsq
          ring_nf
          rw [hsq']
          ring
        · simp only [μ, pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]
          ring
      have hμ_re : μ.re < 0 := h μ hμ_eq
      have hb_pos : 0 < b := by
        have : -b / 2 < 0 := hμ_re
        linarith
      exact ⟨hb_pos, by nlinarith [sq_nonneg b]⟩
  · rintro ⟨hb, hc⟩ μ hμ
    by_contra hge
    push Not at hge
    have hre : μ.re ^ 2 - μ.im ^ 2 + b * μ.re + c = 0 := by
      have h0 := congrArg Complex.re hμ
      simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re] at h0
      linarith
    have him : (2 * μ.re + b) * μ.im = 0 := by
      have h0 := congrArg Complex.im hμ
      simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at h0
      linarith
    rcases mul_eq_zero.mp him with h2 | him0
    · linarith
    · rw [him0] at hre
      nlinarith

/-- Hurwitz stability criterion for the cluster-mean difference block `syncDotsDiffModeMatrix`. -/
theorem syncDotsDiffModeMatrix_hurwitz_iff (K F s : ℝ) :
    (∀ μ : ℂ,
      ((syncDotsDiffModeMatrix K F s).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → μ.re < 0) ↔
      0 < F ∧ K * s ^ 2 < 0 := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [charpoly_syncDotsDiffModeMatrix, sub_eq_add_neg, ← map_neg,
    real_monic_quadratic_hurwitz_iff, div_pos_iff_of_pos_right hsqrt, neg_pos]

/-- Hurwitz stability criterion for `syncDotsDiffModeMatrix` when `K < 0`: holds iff
`0 < F` and `0 < s^2`. -/
theorem syncDotsDiffModeMatrix_hurwitz_iff_of_neg {K : ℝ} (hK : K < 0) (F s : ℝ) :
    (∀ μ : ℂ,
      ((syncDotsDiffModeMatrix K F s).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → μ.re < 0) ↔
      0 < F ∧ 0 < s ^ 2 := by
  rw [syncDotsDiffModeMatrix_hurwitz_iff]
  have hneg : K * s ^ 2 < 0 ↔ 0 < s ^ 2 := by
    rw [mul_neg_iff]
    constructor
    · rintro (⟨hK0, _⟩ | ⟨_, hs⟩)
      · exact absurd hK0 (by linarith)
      · exact hs
    · intro hs
      exact Or.inr ⟨hK, hs⟩
  rw [hneg]

private lemma sin_sq_pos_on_syncDots_branch {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : K < 0)
    (F Δ₀ : ℝ) (hcos : Real.cos Δ₀ = -((p - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K) :
    0 < Real.sin Δ₀ ^ 2 ↔
      ((p : ℝ) - 2) * (-K) / Real.sqrt 2 < F ∧ F < -((p : ℝ) * K) / Real.sqrt 2 := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnegK : 0 < -K := neg_pos.mpr hK
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
  have hdiv : -(Real.sqrt 2 * F / K) = Real.sqrt 2 * F / (-K) := by ring
  have hsin_sq : 0 < Real.sin Δ₀ ^ 2 ↔ -1 < Real.cos Δ₀ ∧ Real.cos Δ₀ < 1 := by
    rw [Real.sin_sq Δ₀, sub_pos, sq_lt_one_iff_abs_lt_one, abs_lt]
  rw [hsin_sq, hcos, hcast]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : (p : ℝ) - 2 < Real.sqrt 2 * F / (-K) := by linarith [hdiv]
    have hhi' : Real.sqrt 2 * F / (-K) < (p : ℝ) := by linarith [hdiv]
    refine ⟨(div_lt_iff₀' hsqrt).mpr ((lt_div_iff₀ hnegK).mp hlo'), ?_⟩
    have hhi'' : F < (p : ℝ) * (-K) / Real.sqrt 2 :=
      (lt_div_iff₀' hsqrt).mpr ((div_lt_iff₀ hnegK).mp hhi')
    linarith [show -((p : ℝ) * K) / Real.sqrt 2 = (p : ℝ) * (-K) / Real.sqrt 2 by ring]
  · rintro ⟨hlo, hhi⟩
    have hhi' : F < (p : ℝ) * (-K) / Real.sqrt 2 := by
      linarith [show -((p : ℝ) * K) / Real.sqrt 2 = (p : ℝ) * (-K) / Real.sqrt 2 by ring]
    have hlo1 : (p : ℝ) - 2 < Real.sqrt 2 * F / (-K) :=
      (lt_div_iff₀ hnegK).mpr ((div_lt_iff₀' hsqrt).mp hlo)
    have hhi1 : Real.sqrt 2 * F / (-K) < (p : ℝ) :=
      (div_lt_iff₀ hnegK).mpr ((lt_div_iff₀' hsqrt).mp hhi')
    constructor <;> linarith [hdiv]

/-- Hurwitz stability criterion for `syncDotsDiffModeMatrix` along the one-axis sync-dots
equilibrium branch (`p ≥ 1`, `K < 0`). -/
theorem syncDotsDiffModeMatrix_hurwitz_equilibrium_iff {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : K < 0)
    (F Δ₀ : ℝ) (hcos : Real.cos Δ₀ = -((p - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K) :
    (∀ μ : ℂ,
      ((syncDotsDiffModeMatrix K F (Real.sin Δ₀)).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ →
        μ.re < 0) ↔
      max (((p : ℝ) - 2) * (-K) / Real.sqrt 2) 0 < F ∧ F < -((p : ℝ) * K) / Real.sqrt 2 := by
  rw [syncDotsDiffModeMatrix_hurwitz_iff_of_neg hK, sin_sq_pos_on_syncDots_branch hp hK F Δ₀ hcos,
    max_lt_iff]
  tauto

/-- Hurwitz stability criterion for `syncDotsTransverseMode` along the one-axis sync-dots
equilibrium branch (`p ≥ 1`, `K < 0`). -/
theorem syncDotsTransverseMode_hurwitz_iff {p : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : K < 0)
    (F Δ₀ : ℝ) (hcos : Real.cos Δ₀ = -((p - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K) :
    (∀ μ : ℂ,
      ((syncDotsTransverseMode p K F (Real.sin Δ₀)).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ →
        μ.re < 0) ↔
      max (-((p : ℝ) * K + 1) / Real.sqrt 2) (-(((p : ℝ) - 1) * K) / Real.sqrt 2) < F ∧
        F < -((p : ℝ) * K) / Real.sqrt 2 := by
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
  have hs : Real.sin Δ₀ ^ 2 = 1 - (-((p : ℝ) - 1) - Real.sqrt 2 * F / K) ^ 2 := by
    rw [Real.sin_sq Δ₀, hcos, hcast]
  rw [charpoly_syncDotsTransverseMode p hK.ne F (Real.sin Δ₀) hs]
  simpa only [Polynomial.IsRoot.def] using syncDots_transverse_stable_iff (p := p) hK

/-- **Full Hurwitz stability characterization of `syncDotsJacobian`** (`p ≥ 1, m ≥ 2, K < 0`):
along the one-axis sync-dots equilibrium branch, all complex eigenvalues of `syncDotsJacobian`
satisfy `μ.re ≤ 0`, with zero-real-part roots consisting strictly of `0` with multiplicity
`2 * p - 1` (and every nonzero root having `μ.re < 0`), if and only if
`max (-(p K + 1) / √2) (max (-((p - 1) K) / √2) 0) < F < -(p K) / √2`. -/
theorem syncDotsJacobian_hurwitz_iff {p m : ℕ} (hp : 1 ≤ p) (hm : 2 ≤ m)
    {K F Δ₀ : ℝ} (hK : K < 0)
    (hcos : Real.cos Δ₀ = -((p - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K) :
    let P : ℂ[X] := (syncDotsJacobian p m K F Δ₀).charpoly.map (algebraMap ℝ ℂ)
    (P.roots.count 0 = 2 * p - 1 ∧
        ∀ μ ∈ P.roots, μ.re ≤ 0 ∧ (μ ≠ 0 → μ.re < 0)) ↔
      max (-((p : ℝ) * K + 1) / Real.sqrt 2)
          (max (-(((p : ℝ) - 1) * K) / Real.sqrt 2) 0) < F ∧
        F < -((p : ℝ) * K) / Real.sqrt 2 := by
  intro P
  have hp_pos : 0 < p := Nat.succ_le_iff.mp hp
  have hm_pos : 0 < m := by omega
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let A₁ : ℂ[X] := (Polynomial.X + Polynomial.C (1 / 2 : ℂ)) ^ (2 * (m - 1) * (p - 1))
  let A₂ : ℂ[X] := Polynomial.X + Polynomial.C ((F / Real.sqrt 2 : ℝ) : ℂ)
  let A₃ : ℂ[X] := (syncDotsDiffModeMatrix K F (Real.sin Δ₀)).charpoly.map (algebraMap ℝ ℂ)
  let A₄₁ : ℂ[X] := (syncDotsTransverseMode p K F (Real.sin Δ₀)).charpoly.map (algebraMap ℝ ℂ)
  let A₄ : ℂ[X] := A₄₁ ^ (2 * (m - 1))
  let R : ℂ[X] := A₁ * A₂ * A₃ * A₄
  have hA₁_ne : A₁ ≠ 0 := ((Polynomial.monic_X_add_C _).pow _).ne_zero
  have hA₂_ne : A₂ ≠ 0 := (Polynomial.monic_X_add_C _).ne_zero
  have hA₃_ne : A₃ ≠ 0 := ((Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero
  have hA₄₁_ne : A₄₁ ≠ 0 := ((Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero
  have hA₄_ne : A₄ ≠ 0 := pow_ne_zero _ hA₄₁_ne
  have hR_ne : R ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hA₁_ne hA₂_ne) hA₃_ne) hA₄_ne
  have hX_ne : (Polynomial.X : ℂ[X]) ^ (2 * p - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hP_fac : P = Polynomial.X ^ (2 * p - 1) * R := by
    dsimp [P]
    rw [charpoly_syncDotsJacobian hp_pos hm_pos K F Δ₀, charpoly_syncDotsSumModeMatrix]
    have hexp : 2 * (p - 1) + 1 = 2 * p - 1 := by omega
    have hreal :
        (Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (2 * (m - 1))) ^
            (p - 1) *
          (Polynomial.X * (Polynomial.X + Polynomial.C (F / Real.sqrt 2)) *
            (syncDotsDiffModeMatrix K F (Real.sin Δ₀)).charpoly *
            (syncDotsTransverseMode p K F (Real.sin Δ₀)).charpoly ^ (2 * (m - 1))) =
          Polynomial.X ^ (2 * p - 1) *
            ((Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (2 * (m - 1) * (p - 1)) *
              (Polynomial.X + Polynomial.C (F / Real.sqrt 2)) *
              (syncDotsDiffModeMatrix K F (Real.sin Δ₀)).charpoly *
              (syncDotsTransverseMode p K F (Real.sin Δ₀)).charpoly ^ (2 * (m - 1))) := by
      rw [mul_pow, ← pow_mul, ← hexp]
      ring
    rw [hreal]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, R, A₁, A₂, A₃, A₄, A₄₁, Complex.coe_algebraMap]
    norm_num
  have hP_roots : P.roots = Multiset.replicate (2 * p - 1) (0 : ℂ) + R.roots := by
    rw [hP_fac, Polynomial.roots_mul (mul_ne_zero hX_ne hR_ne), Polynomial.roots_pow,
      Polynomial.roots_X, Multiset.nsmul_singleton]
  have hR_roots : R.roots = A₁.roots + A₂.roots + A₃.roots + A₄.roots := by
    dsimp [R]
    rw [Polynomial.roots_mul
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hA₁_ne hA₂_ne) hA₃_ne) hA₄_ne),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hA₁_ne hA₂_ne) hA₃_ne),
      Polynomial.roots_mul (mul_ne_zero hA₁_ne hA₂_ne)]
  have hA₁_roots : A₁.roots = Multiset.replicate (2 * (m - 1) * (p - 1)) (-(1 / 2 : ℂ)) := by
    dsimp [A₁]
    rw [Polynomial.roots_pow, Polynomial.roots_X_add_C, Multiset.nsmul_singleton]
  have hA₂_roots : A₂.roots = {-((F / Real.sqrt 2 : ℝ) : ℂ)} := by
    dsimp [A₂]
    exact Polynomial.roots_X_add_C _
  have hA₄_roots : A₄.roots = (2 * (m - 1)) • A₄₁.roots := by
    dsimp [A₄]
    exact Polynomial.roots_pow _ _
  have hR_lt_iff :
      (∀ μ ∈ R.roots, μ.re < 0) ↔
        max (-((p : ℝ) * K + 1) / Real.sqrt 2)
            (max (-(((p : ℝ) - 1) * K) / Real.sqrt 2) 0) < F ∧
          F < -((p : ℝ) * K) / Real.sqrt 2 := by
    have hm2_ne : 2 * (m - 1) ≠ 0 := by omega
    constructor
    · intro hR_neg
      have h2_mem : -((F / Real.sqrt 2 : ℝ) : ℂ) ∈ R.roots := by
        rw [hR_roots, hA₂_roots]
        simp
      have hF_pos : 0 < F := by
        have hre2 : (-((F / Real.sqrt 2 : ℝ) : ℂ)).re < 0 := hR_neg _ h2_mem
        simp only [Complex.neg_re, Complex.ofReal_re] at hre2
        exact (div_pos_iff_of_pos_right hsqrt).mp (by linarith)
      have htrans_neg : ∀ μ : ℂ, A₄₁.IsRoot μ → μ.re < 0 := by
        intro μ hμ
        have hmem : μ ∈ R.roots := by
          rw [hR_roots, hA₄_roots]
          simp only [Multiset.mem_add]
          right
          rw [Multiset.mem_nsmul]
          exact ⟨hm2_ne, (Polynomial.mem_roots hA₄₁_ne).mpr hμ⟩
        exact hR_neg μ hmem
      have hbounds := (syncDotsTransverseMode_hurwitz_iff hp hK F Δ₀ hcos).mp htrans_neg
      rw [max_lt_iff, max_lt_iff]
      exact ⟨⟨(max_lt_iff.mp hbounds.1).1, (max_lt_iff.mp hbounds.1).2, hF_pos⟩, hbounds.2⟩
    · rintro ⟨hlo, hhi⟩
      rw [max_lt_iff, max_lt_iff] at hlo
      rcases hlo with ⟨hlo1, hlo2, hF_pos⟩
      have hdiff_neg : ∀ μ : ℂ, A₃.IsRoot μ → μ.re < 0 := by
        refine (syncDotsDiffModeMatrix_hurwitz_equilibrium_iff hp hK F Δ₀ hcos).mpr ⟨?_, hhi⟩
        rw [max_lt_iff]
        refine ⟨?_, hF_pos⟩
        have hle : ((p : ℝ) - 2) * (-K) / Real.sqrt 2 < -(((p : ℝ) - 1) * K) / Real.sqrt 2 := by
          apply div_lt_div_of_pos_right _ hsqrt
          linarith [show -(((p : ℝ) - 1) * K) - ((p : ℝ) - 2) * (-K) = -K by ring]
        linarith
      have htrans_neg : ∀ μ : ℂ, A₄₁.IsRoot μ → μ.re < 0 :=
        (syncDotsTransverseMode_hurwitz_iff hp hK F Δ₀ hcos).mpr ⟨max_lt hlo1 hlo2, hhi⟩
      intro μ hμ
      rw [hR_roots, hA₁_roots, hA₂_roots, hA₄_roots] at hμ
      simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton,
        Multiset.mem_nsmul] at hμ
      rcases hμ with ((⟨⟨_, rfl⟩ | rfl⟩ | h3) | ⟨_, h4⟩)
      · norm_num
      · simp only [Complex.neg_re, Complex.ofReal_re]
        exact neg_lt_zero.mpr (div_pos hF_pos hsqrt)
      · exact hdiff_neg μ ((Polynomial.mem_roots hA₃_ne).mp h3)
      · exact htrans_neg μ ((Polynomial.mem_roots hA₄₁_ne).mp h4)
  rw [← hR_lt_iff]
  constructor
  · rintro ⟨hcnt, hre⟩ μ hμ
    have hmemP : μ ∈ P.roots := by
      rw [hP_roots]
      exact Multiset.mem_add.mpr (Or.inr hμ)
    have hne0 : μ ≠ 0 := by
      rintro rfl
      have hcntP : P.roots.count (0 : ℂ) = (2 * p - 1) + R.roots.count (0 : ℂ) := by
        rw [hP_roots, Multiset.count_add, Multiset.count_replicate,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hpos : 0 < R.roots.count (0 : ℂ) := Multiset.count_pos.mpr hμ
      omega
    exact (hre μ hmemP).2 hne0
  · intro hR_neg
    refine ⟨?_, ?_⟩
    · have h0_not_mem : (0 : ℂ) ∉ R.roots := by
        intro h0
        have hlt := hR_neg 0 h0
        simp at hlt
      rw [hP_roots, Multiset.count_add, Multiset.count_replicate,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Multiset.count_eq_zero.mpr h0_not_mem, add_zero]
    · intro μ hμ
      rw [hP_roots, Multiset.mem_add, Multiset.mem_replicate] at hμ
      rcases hμ with ⟨_, rfl⟩ | hR
      · exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩
      · have hlt := hR_neg μ hR
        exact ⟨hlt.le, fun _ ↦ hlt⟩

/-- Equilibrium-hypothesis wrapper for `syncDotsJacobian_hurwitz_iff`. -/
theorem syncDotsOneAxis_hurwitz_iff_of_eq {p m : ℕ} (hp : 1 ≤ p) (hm : 2 ≤ m)
    {K F : ℝ} (hK : K < 0) (C : Fin p → ℝ) (Δ₀ : ℝ)
    (heq : IsPeriodicEquilibrium K F (syncDotsOneAxisConfig p m C Δ₀).1
      (syncDotsOneAxisConfig p m C Δ₀).2) :
    let P : ℂ[X] := (syncDotsJacobian p m K F Δ₀).charpoly.map (algebraMap ℝ ℂ)
    (P.roots.count 0 = 2 * p - 1 ∧
        ∀ μ ∈ P.roots, μ.re ≤ 0 ∧ (μ ≠ 0 → μ.re < 0)) ↔
      max (-((p : ℝ) * K + 1) / Real.sqrt 2)
          (max (-(((p : ℝ) - 1) * K) / Real.sqrt 2) 0) < F ∧
        F < -((p : ℝ) * K) / Real.sqrt 2 := by
  have hp_pos : 0 < p := Nat.succ_le_iff.mp hp
  have hm_pos : 0 < m := by omega
  have hcos := (isPeriodicEquilibrium_syncDotsOneAxis_iff hp_pos hm_pos hK.ne F C Δ₀).mp heq
  exact syncDotsJacobian_hurwitz_iff hp hm hK hcos

/-- **Combined existence and Hurwitz stability equivalence for one-axis sync dots**
(`p ≥ 1, m ≥ 2, K < 0`): a linearly stable one-axis sync-dots equilibrium exists if and only if
`max (-(p K + 1) / √2) (max (-((p - 1) K) / √2) 0) < F < -(p K) / √2`. -/
theorem exists_syncDotsOneAxis_hurwitz_iff {p m : ℕ} (hp : 1 ≤ p) (hm : 2 ≤ m)
    {K F : ℝ} (hK : K < 0) (C : Fin p → ℝ) :
    (∃ Δ₀ : ℝ,
      IsPeriodicEquilibrium K F (syncDotsOneAxisConfig p m C Δ₀).1
        (syncDotsOneAxisConfig p m C Δ₀).2 ∧
      let P : ℂ[X] := (syncDotsJacobian p m K F Δ₀).charpoly.map (algebraMap ℝ ℂ)
      P.roots.count 0 = 2 * p - 1 ∧
        ∀ μ ∈ P.roots, μ.re ≤ 0 ∧ (μ ≠ 0 → μ.re < 0)) ↔
      max (-((p : ℝ) * K + 1) / Real.sqrt 2)
          (max (-(((p : ℝ) - 1) * K) / Real.sqrt 2) 0) < F ∧
        F < -((p : ℝ) * K) / Real.sqrt 2 := by
  have hp_pos : 0 < p := Nat.succ_le_iff.mp hp
  have hm_pos : 0 < m := by omega
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro ⟨Δ₀, heq, hstab⟩
    exact (syncDotsOneAxis_hurwitz_iff_of_eq hp hm hK C Δ₀ heq).mp hstab
  · rintro ⟨hlo, hhi⟩
    have hlo' := hlo
    rw [max_lt_iff, max_lt_iff] at hlo'
    have hex : ∃ Δ₀ : ℝ, IsPeriodicEquilibrium K F (syncDotsOneAxisConfig p m C Δ₀).1
        (syncDotsOneAxisConfig p m C Δ₀).2 := by
      refine (exists_syncDotsOneAxis_equilibrium hp_pos hm_pos hK F C).mpr ⟨?_, hhi.le.trans ?_⟩
      · have hle : ((p : ℝ) - 2) * (-K) / Real.sqrt 2 ≤ -(((p : ℝ) - 1) * K) / Real.sqrt 2 := by
          apply div_le_div_of_nonneg_right _ hsqrt.le
          linarith [show -(((p : ℝ) - 1) * K) - ((p : ℝ) - 2) * (-K) = -K by ring]
        linarith [hlo'.2.1]
      · exact le_of_eq (by ring)
    obtain ⟨Δ₀, heq⟩ := hex
    exact ⟨Δ₀, heq, (syncDotsOneAxis_hurwitz_iff_of_eq hp hm hK C Δ₀ heq).mpr ⟨hlo, hhi⟩⟩

/-- **Coincidence with Table 2 / Eqs. (19) and (32) for `K ≤ -1`**: when `K ≤ -1`
(`p ≥ 1, m ≥ 2`), the sharp stability boundary reduces verbatim to
`-(p K + 1) / √2 < F < -(p K) / √2`. -/
theorem syncDotsJacobian_hurwitz_iff_of_le_neg_one {p m : ℕ} (hp : 1 ≤ p) (hm : 2 ≤ m)
    {K F Δ₀ : ℝ} (hK : K ≤ -1)
    (hcos : Real.cos Δ₀ = -((p - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K) :
    let P : ℂ[X] := (syncDotsJacobian p m K F Δ₀).charpoly.map (algebraMap ℝ ℂ)
    (P.roots.count 0 = 2 * p - 1 ∧
        ∀ μ ∈ P.roots, μ.re ≤ 0 ∧ (μ ≠ 0 → μ.re < 0)) ↔
      -((p : ℝ) * K + 1) / Real.sqrt 2 < F ∧ F < -((p : ℝ) * K) / Real.sqrt 2 := by
  have hK_neg : K < 0 := by linarith
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hnonneg : 0 ≤ -(((p : ℝ) - 1) * K) / Real.sqrt 2 := by
    apply div_nonneg _ hsqrt.le
    nlinarith
  have hge : -(((p : ℝ) - 1) * K) / Real.sqrt 2 ≤ -((p : ℝ) * K + 1) / Real.sqrt 2 := by
    apply div_le_div_of_nonneg_right _ hsqrt.le
    linarith
  have hmax :
      max (-((p : ℝ) * K + 1) / Real.sqrt 2) (max (-(((p : ℝ) - 1) * K) / Real.sqrt 2) 0) =
        -((p : ℝ) * K + 1) / Real.sqrt 2 := by
    rw [max_eq_left hnonneg, max_eq_left hge]
  have h := syncDotsJacobian_hurwitz_iff hp hm hK_neg hcos
  dsimp only at h ⊢
  rwa [hmax] at h

/-! #### Explicit 1D (`p = 1`), 2D (`p = 2`, Eq. (19)), and 3D (`p = 3`, Eq. (32)) cases -/

/-- 1D (`p = 1`) sync-dots Hurwitz stability characterization for general `K < 0` (`m ≥ 2`). -/
theorem syncDotsJacobian_hurwitz_1D_iff {m : ℕ} (hm : 2 ≤ m) {K F Δ₀ : ℝ} (hK : K < 0)
    (hcos : Real.cos Δ₀ = -(Real.sqrt 2 * F / K)) :
    let P : ℂ[X] := (syncDotsJacobian 1 m K F Δ₀).charpoly.map (algebraMap ℝ ℂ)
    (P.roots.count 0 = 1 ∧ ∀ μ ∈ P.roots, μ.re ≤ 0 ∧ (μ ≠ 0 → μ.re < 0)) ↔
      max (-(K + 1) / Real.sqrt 2) 0 < F ∧ F < -K / Real.sqrt 2 := by
  have hcos' : Real.cos Δ₀ = -((1 - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K := by
    rw [Nat.sub_self, CharP.cast_eq_zero, neg_zero, zero_sub]
    exact hcos
  have hc1 : 2 * 1 - 1 = 1 := rfl
  have h1 : -(((1 : ℕ) : ℝ) * K + 1) / Real.sqrt 2 = -(K + 1) / Real.sqrt 2 := by
    rw [Nat.cast_one, one_mul]
  have h2 : max (-((((1 : ℕ) : ℝ) - 1) * K) / Real.sqrt 2) 0 = 0 := by
    rw [Nat.cast_one, sub_self, zero_mul, neg_zero, zero_div, max_self]
  have h3 : -(((1 : ℕ) : ℝ) * K) / Real.sqrt 2 = -K / Real.sqrt 2 := by
    rw [Nat.cast_one, one_mul]
  have h := syncDotsJacobian_hurwitz_iff (p := 1) le_rfl hm hK hcos'
  dsimp only at h ⊢
  rwa [hc1, h1, h2, h3] at h

/-- 1D (`p = 1`) sync-dots Hurwitz stability characterization for `K ≤ -1` (`table2`). -/
theorem syncDotsJacobian_hurwitz_1D_iff_of_le_neg_one {m : ℕ} (hm : 2 ≤ m)
    {K F Δ₀ : ℝ} (hK : K ≤ -1) (hcos : Real.cos Δ₀ = -(Real.sqrt 2 * F / K)) :
    let P : ℂ[X] := (syncDotsJacobian 1 m K F Δ₀).charpoly.map (algebraMap ℝ ℂ)
    (P.roots.count 0 = 1 ∧ ∀ μ ∈ P.roots, μ.re ≤ 0 ∧ (μ ≠ 0 → μ.re < 0)) ↔
      -(K + 1) / Real.sqrt 2 < F ∧ F < -K / Real.sqrt 2 := by
  have hcos' : Real.cos Δ₀ = -((1 - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K := by
    rw [Nat.sub_self, CharP.cast_eq_zero, neg_zero, zero_sub]
    exact hcos
  have hc1 : 2 * 1 - 1 = 1 := rfl
  have h1 : -(((1 : ℕ) : ℝ) * K + 1) / Real.sqrt 2 = -(K + 1) / Real.sqrt 2 := by
    rw [Nat.cast_one, one_mul]
  have h3 : -(((1 : ℕ) : ℝ) * K) / Real.sqrt 2 = -K / Real.sqrt 2 := by
    rw [Nat.cast_one, one_mul]
  have h := syncDotsJacobian_hurwitz_iff_of_le_neg_one (p := 1) le_rfl hm hK hcos'
  dsimp only at h ⊢
  rwa [hc1, h1, h3] at h

/-- 2D (`p = 2`) sync-dots Hurwitz stability characterization for general `K < 0` (`m ≥ 2`). -/
theorem syncDotsJacobian_hurwitz_2D_iff {m : ℕ} (hm : 2 ≤ m) {K F Δ₀ : ℝ} (hK : K < 0)
    (hcos : Real.cos Δ₀ = -1 - Real.sqrt 2 * F / K) :
    let P : ℂ[X] := (syncDotsJacobian 2 m K F Δ₀).charpoly.map (algebraMap ℝ ℂ)
    (P.roots.count 0 = 3 ∧ ∀ μ ∈ P.roots, μ.re ≤ 0 ∧ (μ ≠ 0 → μ.re < 0)) ↔
      max (-K * Real.sqrt 2 - 1 / Real.sqrt 2) (-K / Real.sqrt 2) < F ∧
        F < -(K * Real.sqrt 2) := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos' : Real.cos Δ₀ = -((2 - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K := by
    norm_num [hcos]
  have hc2 : 2 * 2 - 1 = 3 := rfl
  have hlo1 : -(((2 : ℕ) : ℝ) * K + 1) / Real.sqrt 2 = -K * Real.sqrt 2 - 1 / Real.sqrt 2 := by
    rw [Nat.cast_ofNat]
    field_simp [hsqrt]
    nlinarith [hsq2]
  have hmid : -((((2 : ℕ) : ℝ) - 1) * K) / Real.sqrt 2 = -K / Real.sqrt 2 := by
    rw [Nat.cast_ofNat]
    ring
  have hhi1 : -(((2 : ℕ) : ℝ) * K) / Real.sqrt 2 = -(K * Real.sqrt 2) := by
    rw [Nat.cast_ofNat]
    field_simp [hsqrt]
    nlinarith [hsq2]
  have hnonneg : 0 ≤ -K / Real.sqrt 2 :=
    div_nonneg (neg_nonneg.mpr hK.le) (Real.sqrt_nonneg 2)
  have h := syncDotsJacobian_hurwitz_iff (p := 2) (by decide) hm hK hcos'
  dsimp only at h ⊢
  rwa [hc2, hlo1, hmid, hhi1, max_eq_left hnonneg] at h

/-- 2D (`p = 2`) sync-dots Hurwitz stability characterization for `K ≤ -1`, matching Eq. (19)
(`main-v2.tex:450`) and Table 2 (`table2`, `main-v2.tex:570`). -/
theorem syncDotsJacobian_hurwitz_2D_iff_of_le_neg_one {m : ℕ} (hm : 2 ≤ m)
    {K F Δ₀ : ℝ} (hK : K ≤ -1) (hcos : Real.cos Δ₀ = -1 - Real.sqrt 2 * F / K) :
    let P : ℂ[X] := (syncDotsJacobian 2 m K F Δ₀).charpoly.map (algebraMap ℝ ℂ)
    (P.roots.count 0 = 3 ∧ ∀ μ ∈ P.roots, μ.re ≤ 0 ∧ (μ ≠ 0 → μ.re < 0)) ↔
      -K * Real.sqrt 2 - 1 / Real.sqrt 2 < F ∧ F < -(K * Real.sqrt 2) := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos' : Real.cos Δ₀ = -((2 - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K := by
    norm_num [hcos]
  have hc2 : 2 * 2 - 1 = 3 := rfl
  have hlo1 : -(((2 : ℕ) : ℝ) * K + 1) / Real.sqrt 2 = -K * Real.sqrt 2 - 1 / Real.sqrt 2 := by
    rw [Nat.cast_ofNat]
    field_simp [hsqrt]
    nlinarith [hsq2]
  have hhi1 : -(((2 : ℕ) : ℝ) * K) / Real.sqrt 2 = -(K * Real.sqrt 2) := by
    rw [Nat.cast_ofNat]
    field_simp [hsqrt]
    nlinarith [hsq2]
  have h := syncDotsJacobian_hurwitz_iff_of_le_neg_one (p := 2) (by decide) hm hK hcos'
  dsimp only at h ⊢
  rwa [hc2, hlo1, hhi1] at h

/-- 3D (`p = 3`) sync-dots Hurwitz stability characterization for general `K < 0` (`m ≥ 2`). -/
theorem syncDotsJacobian_hurwitz_3D_iff {m : ℕ} (hm : 2 ≤ m) {K F Δ₀ : ℝ} (hK : K < 0)
    (hcos : Real.cos Δ₀ = -2 - Real.sqrt 2 * F / K) :
    let P : ℂ[X] := (syncDotsJacobian 3 m K F Δ₀).charpoly.map (algebraMap ℝ ℂ)
    (P.roots.count 0 = 5 ∧ ∀ μ ∈ P.roots, μ.re ≤ 0 ∧ (μ ≠ 0 → μ.re < 0)) ↔
      max (-(3 * K + 1) / Real.sqrt 2) (-(Real.sqrt 2 * K)) < F ∧
        F < -(3 * K) / Real.sqrt 2 := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos' : Real.cos Δ₀ = -((3 - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K := by
    norm_num [hcos]
  have hc3 : 2 * 3 - 1 = 5 := rfl
  have hlo1 : -(((3 : ℕ) : ℝ) * K + 1) / Real.sqrt 2 = -(3 * K + 1) / Real.sqrt 2 := by
    rw [Nat.cast_ofNat]
  have hmid : -((((3 : ℕ) : ℝ) - 1) * K) / Real.sqrt 2 = -(Real.sqrt 2 * K) := by
    rw [Nat.cast_ofNat]
    field_simp [hsqrt]
    nlinarith [hsq2]
  have hhi1 : -(((3 : ℕ) : ℝ) * K) / Real.sqrt 2 = -(3 * K) / Real.sqrt 2 := by
    rw [Nat.cast_ofNat]
  have hnonneg : 0 ≤ -(Real.sqrt 2 * K) := by nlinarith [Real.sqrt_nonneg 2]
  have h := syncDotsJacobian_hurwitz_iff (p := 3) (by decide) hm hK hcos'
  dsimp only at h ⊢
  rwa [hc3, hlo1, hmid, hhi1, max_eq_left hnonneg] at h

/-- 3D (`p = 3`) sync-dots Hurwitz stability characterization for `K ≤ -1`, matching Eq. (32)
(`main-v2.tex:553`) and Table 2 (`table2`, `main-v2.tex:570`). -/
theorem syncDotsJacobian_hurwitz_3D_iff_of_le_neg_one {m : ℕ} (hm : 2 ≤ m)
    {K F Δ₀ : ℝ} (hK : K ≤ -1) (hcos : Real.cos Δ₀ = -2 - Real.sqrt 2 * F / K) :
    let P : ℂ[X] := (syncDotsJacobian 3 m K F Δ₀).charpoly.map (algebraMap ℝ ℂ)
    (P.roots.count 0 = 5 ∧ ∀ μ ∈ P.roots, μ.re ≤ 0 ∧ (μ ≠ 0 → μ.re < 0)) ↔
      -(3 * K + 1) / Real.sqrt 2 < F ∧ F < -(3 * K) / Real.sqrt 2 := by
  have hcos' : Real.cos Δ₀ = -((3 - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K := by
    norm_num [hcos]
  have hc3 : 2 * 3 - 1 = 5 := rfl
  have hlo1 : -(((3 : ℕ) : ℝ) * K + 1) / Real.sqrt 2 = -(3 * K + 1) / Real.sqrt 2 := by
    rw [Nat.cast_ofNat]
  have hhi1 : -(((3 : ℕ) : ℝ) * K) / Real.sqrt 2 = -(3 * K) / Real.sqrt 2 := by
    rw [Nat.cast_ofNat]
  have h := syncDotsJacobian_hurwitz_iff_of_le_neg_one (p := 3) (by decide) hm hK hcos'
  dsimp only at h ⊢
  rwa [hc3, hlo1, hhi1] at h

/-- Mean population speed `meanSpeedPeriodic` of the normalized spatial RHS vanishes identically
at any equal-cluster sync-dots configuration (`main-v2.tex:317`). -/
theorem syncDots_meanSpeed_zero (p m : ℕ) (C Δ : Fin p → ℝ) :
    meanSpeedPeriodic
      (normPeriodicSpatialRHS (syncDotsConfig p m C Δ).1 (syncDotsConfig p m C Δ).2) = 0 := by
  have hzero :
      normPeriodicSpatialRHS (syncDotsConfig p m C Δ).1 (syncDotsConfig p m C Δ).2 =
        fun _ _ ↦ 0 := by
    ext i d
    exact normPeriodicSpatialRHS_syncDots p m C Δ i d
  rw [hzero, meanSpeedPeriodic_zero]

end Papers.arxiv_2411_17336

end
