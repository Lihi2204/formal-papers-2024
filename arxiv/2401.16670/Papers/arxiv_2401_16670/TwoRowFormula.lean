module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pat Devlin, Paulina Trifonova,
   "Combinatorial games played randomly: Chomp and nim", arXiv:2401.16670,
   https://arxiv.org/abs/2401.16670. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2401_16670.ChompGame

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Random Chomp on Two-Rowed Boards: Exact Win Probabilities

This module formalizes the exact formula for the first-player win probability in random Chomp
played on boards with at most two rows, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2401_16670.twoRowBoard`: the Young diagram with first row of length `n` and
  second row of length `min n k`, together with its move-decomposition API.
- `Papers.arxiv_2401_16670.twoRowWinProb`: the first-player win probability on `twoRowBoard n k`,
  its single-row values, and its two-row Markov recurrence `twoRowWinProb_succ`.
- `Papers.arxiv_2401_16670.alphaSeq`, `Papers.arxiv_2401_16670.betaSeq`,
  `Papers.arxiv_2401_16670.alphaBetaMatrix`: the mutual integer recurrence sequences, their
  matrix-vector formulation, and verified evaluations for `k = 1, ..., 8`.
- `Papers.arxiv_2401_16670.twoRowTerm`, `Papers.arxiv_2401_16670.twoRowAuxG`: the correction
  term `C(x, y)` and telescoping auxiliary function `g(n, k)` satisfying the induction identity
  `twoRowTerm_induction_identity`.
- `Papers.arxiv_2401_16670.twoRowWinProb_eq_zero_row`,
  `Papers.arxiv_2401_16670.twoRowWinProb_eq`,
  `Papers.arxiv_2401_16670.twoRowWinProb_eq_formula`,
  `Papers.arxiv_2401_16670.twoRowWinProb_four`: the exact closed-form formula for `P(n, k)`
  and its specialization at `k = 4`.

## Source correspondence

- `RandomChomp.tex` (`arXiv:2401.16670`, 2024-01-29):
  - Theorem `\ref{chomp:probability}`: `twoRowWinProb_eq_zero_row`, `twoRowWinProb_one_one`,
    `twoRowWinProb_eq`, `twoRowWinProb_eq_formula`.
  - Matrix-vector form and `P(n, 4)` specialization: `alphaBetaMatrix_mulVec`,
    `twoRowWinProb_four`.
  - Table `\ref{table:sequence values}`: `alphaSeq_betaSeq_table1`.
  - Lemma `\ref{lemma:induction}`: `twoRowAuxG_step`, `twoRowAuxG_eq_sum`,
    `twoRowAuxG_identity`, `twoRowTerm_induction_identity`.

## Formalization Notes

- In the proof of Lemma `\ref{lemma:induction}` (`RandomChomp.tex:369`), the induction step
  formula for `g` misprints `g(n+1, k) - g(n, k) = C(n+1, k)` in place of
  `g(n+1, k) - g(n, k) = C(n, k)` (since the difference of sums over `k ≤ j < n + 1` and
  `k ≤ j < n` is `C(n, k)`). Formalized accurately as `twoRowAuxG_step`.
- In the proof of Lemma `\ref{lemma:induction}` (`RandomChomp.tex:376`), the `k = 2` base case of
  the identity for `(n + k) C(n, k)` omits `- C(1, 1) - C(n, 1)`, writing
  `(n + 2) C(n, 2) = 1 / 2 - g(n, 2)` instead of
  `(n + 2) C(n, 2) = 1 / 2 - C(1, 1) - C(n, 1) - g(n, 2)` (at `n = 2`, the LHS is `1 / 3` while
  `1 / 2 - g(2, 2) = 1 / 2`). Formalized accurately in `twoRowAuxG_identity`.
-/

public section

namespace Papers.arxiv_2401_16670

open Finset
open scoped Matrix Papers.arxiv_2401_16670

section TwoRowBoard

private theorem twoRowFun_antitone (n k : ℕ) :
    Antitone (fun i : Fin 2 ↦ if i = 0 then n else min n k) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- A Chomp board with at most two rows, having `n` cells in the first row and `min n k` cells
in the second row. -/
def twoRowBoard (n k : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin 2 ↦ if i = 0 then n else min n k)
    (twoRowFun_antitone n k)

/-- The first row of `twoRowBoard n k` has length `n`. -/
@[simp]
theorem rowLen_twoRowBoard_zero (n k : ℕ) : (twoRowBoard n k).rowLen 0 = n := by
  simpa [twoRowBoard] using
    YoungDiagram.rowLen_ofRowLensFin (fun i : Fin 2 ↦ if i = 0 then n else min n k)
      (twoRowFun_antitone n k) 0

/-- The second row of `twoRowBoard n k` has length `min n k`. -/
@[simp]
theorem rowLen_twoRowBoard_one (n k : ℕ) : (twoRowBoard n k).rowLen 1 = min n k := by
  simpa [twoRowBoard] using
    YoungDiagram.rowLen_ofRowLensFin (fun i : Fin 2 ↦ if i = 0 then n else min n k)
      (twoRowFun_antitone n k) 1

/-- Rows of index `2` or greater in `twoRowBoard n k` are empty. -/
theorem rowLen_twoRowBoard_eq_zero {n k i : ℕ} (hi : 2 ≤ i) :
    (twoRowBoard n k).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (twoRowFun_antitone n k) hi

/-- Membership characterization for `twoRowBoard n k` when `k ≤ n`. -/
theorem mem_twoRowBoard_iff {n k : ℕ} (hk : k ≤ n) {c : ℕ × ℕ} :
    c ∈ twoRowBoard n k ↔ (c.1 = 0 ∧ c.2 < n) ∨ (c.1 = 1 ∧ c.2 < k) := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases c with ⟨i, j⟩
  dsimp only
  match i with
  | 0 => simp [rowLen_twoRowBoard_zero]
  | 1 => simp [rowLen_twoRowBoard_one, min_eq_right hk]
  | i + 2 =>
    have h0 : (twoRowBoard n k).rowLen (i + 2) = 0 := rowLen_twoRowBoard_eq_zero (by omega)
    simp [h0]

/-- A two-row board with empty second row reduces to the single-row board `rowBoard n`. -/
@[simp]
theorem twoRowBoard_zero (n : ℕ) : twoRowBoard n 0 = rowBoard n := by
  ext c
  simp only [YoungDiagram.mem_cells, mem_twoRowBoard_iff (Nat.zero_le n), mem_rowBoard_iff]
  simp

/-- The `(0, 0)` two-row board is the empty board `⊥`. -/
theorem twoRowBoard_zero_zero : twoRowBoard 0 0 = ⊥ := by
  rw [twoRowBoard_zero, rowBoard_zero]

/-- Number of cells in `twoRowBoard n k` when `k ≤ n`. -/
@[simp]
theorem card_twoRowBoard {n k : ℕ} (hk : k ≤ n) : (twoRowBoard n k).card = n + k := by
  rw [twoRowBoard, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]
  simp [min_eq_right hk]

private theorem twoRowBoard_ne_bot {n k : ℕ} (hk : k ≤ n) (hpos : 0 < n + k) :
    twoRowBoard n k ≠ ⊥ := by
  rw [ne_bot_iff_card_pos, card_twoRowBoard hk]
  exact hpos

private theorem cells_twoRowBoard {n k : ℕ} (hk : k ≤ n) :
    (twoRowBoard n k).cells = ({0} ×ˢ Finset.range n) ∪ ({1} ×ˢ Finset.range k) := by
  ext ⟨p, q⟩
  simp only [YoungDiagram.mem_cells, mem_twoRowBoard_iff hk, mem_union, mem_product,
    mem_singleton, mem_range]

private theorem chompMove_twoRowBoard_rowZero_lt {n k j : ℕ} (hk : k ≤ n) (hj : j < k) :
    chompMove (twoRowBoard n k) (0, j) = twoRowBoard j j := by
  ext ⟨p, q⟩
  simp only [YoungDiagram.mem_cells, mem_chompMove_iff, mem_twoRowBoard_iff hk,
    mem_twoRowBoard_iff le_rfl]
  omega

private theorem chompMove_twoRowBoard_rowZero_ge {n k j : ℕ} (hkj : k ≤ j) (hj : j < n) :
    chompMove (twoRowBoard n k) (0, j) = twoRowBoard j k := by
  ext ⟨p, q⟩
  simp only [YoungDiagram.mem_cells, mem_chompMove_iff, mem_twoRowBoard_iff (hkj.trans hj.le),
    mem_twoRowBoard_iff hkj]
  omega

private theorem chompMove_twoRowBoard_rowOne {n k j : ℕ} (hk : k ≤ n) (hj : j < k) :
    chompMove (twoRowBoard n k) (1, j) = twoRowBoard n j := by
  ext ⟨p, q⟩
  simp only [YoungDiagram.mem_cells, mem_chompMove_iff, mem_twoRowBoard_iff hk,
    mem_twoRowBoard_iff (hj.le.trans hk)]
  omega

end TwoRowBoard

section TwoRowRecurrence

/-- First-player win probability in random Chomp starting from `twoRowBoard n k`. -/
noncomputable def twoRowWinProb (n k : ℕ) : ℝ :=
  winProb (twoRowBoard n k)

/-- Definitional expansion of `twoRowWinProb`. -/
theorem twoRowWinProb_def (n k : ℕ) : twoRowWinProb n k = winProb (twoRowBoard n k) := by
  rw [twoRowWinProb]

/-- First-player win probability from the empty board `(0, 0)` is `1`. -/
@[simp]
theorem twoRowWinProb_zero_zero : twoRowWinProb 0 0 = 1 := by
  rw [twoRowWinProb_def, twoRowBoard_zero_zero, winProb_bot]

private theorem nextBoards_eq_image (B : YoungDiagram) :
    nextBoards B = B.cells.image (chompMove B) := by
  ext D
  simp [mem_nextBoards_iff]

/-- Markov recurrence for `twoRowWinProb n k` when `k ≤ n` and `0 < n + k`. -/
theorem twoRowWinProb_succ {n k : ℕ} (hk : k ≤ n) (hpos : 0 < n + k) :
    twoRowWinProb n k =
      1 - ((n + k : ℝ))⁻¹ *
        (∑ j ∈ Finset.range k, twoRowWinProb j j +
          ∑ j ∈ Finset.Ico k n, twoRowWinProb j k +
          ∑ j ∈ Finset.range k, twoRowWinProb n j) := by
  have hne := twoRowBoard_ne_bot hk hpos
  rw [twoRowWinProb_def, winProb_succ hne, card_twoRowBoard hk, nextBoards_eq_image,
    Finset.sum_image (fun a ha b hb h ↦ chompMove_injOn _ ha hb h),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← YoungDiagram.card, card_twoRowBoard hk]
  have hcells : ∑ c ∈ (twoRowBoard n k).cells, winProb (chompMove (twoRowBoard n k) c) =
      ∑ j ∈ Finset.range k, twoRowWinProb j j +
        ∑ j ∈ Finset.Ico k n, twoRowWinProb j k +
        ∑ j ∈ Finset.range k, twoRowWinProb n j := by
    rw [cells_twoRowBoard hk, Finset.sum_union]
    · have h0 : ∑ c ∈ {0} ×ˢ Finset.range n, winProb (chompMove (twoRowBoard n k) c) =
          ∑ j ∈ Finset.range k, twoRowWinProb j j +
            ∑ j ∈ Finset.Ico k n, twoRowWinProb j k := by
        rw [Finset.sum_product, Finset.sum_singleton, ← Finset.sum_range_add_sum_Ico _ hk]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [chompMove_twoRowBoard_rowZero_lt hk hj, twoRowWinProb_def]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          rw [chompMove_twoRowBoard_rowZero_ge hj.1 hj.2, twoRowWinProb_def]
      have h1 : ∑ c ∈ {1} ×ˢ Finset.range k, winProb (chompMove (twoRowBoard n k) c) =
          ∑ j ∈ Finset.range k, twoRowWinProb n j := by
        rw [Finset.sum_product, Finset.sum_singleton]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [chompMove_twoRowBoard_rowOne hk hj, twoRowWinProb_def]
      rw [h0, h1]
    · rw [Finset.disjoint_left]
      rintro ⟨p, q⟩ hp hq
      simp only [Finset.mem_product, Finset.mem_singleton] at hp hq
      omega
  rw [hcells]
  have hnk : (n : ℝ) + k ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) + k := by exact_mod_cast hpos
    exact this.ne'
  push_cast
  field_simp [hnk]

/-- First-player win probability from the single-cell board `(1, 0)` is `0`. -/
@[simp]
theorem twoRowWinProb_one_zero : twoRowWinProb 1 0 = 0 := by
  rw [twoRowWinProb_succ (Nat.zero_le 1) (by omega)]
  simp

/-- First-player win probability from a single row of `n ≥ 2` cells is `1 / 2`. -/
theorem twoRowWinProb_ge_two_zero {n : ℕ} (hn : 2 ≤ n) : twoRowWinProb n 0 = 1 / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [twoRowWinProb_succ (Nat.zero_le n) (by omega)]
    have hsplit : ∑ j ∈ Finset.range n, twoRowWinProb j 0 =
        twoRowWinProb 0 0 + twoRowWinProb 1 0 + ∑ j ∈ Finset.Ico 2 n, twoRowWinProb j 0 := by
      rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_range_succ, Finset.sum_range_one]
    have hico : ∑ j ∈ Finset.Ico 2 n, twoRowWinProb j 0 =
        ∑ _j ∈ Finset.Ico 2 n, (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      exact ih j hj.2 hj.1
    rw [Finset.range_zero, Finset.sum_empty, Nat.Ico_zero_eq_range,
      hsplit, twoRowWinProb_zero_zero, twoRowWinProb_one_zero, hico, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul]
    simp only [Nat.cast_zero, add_zero, zero_add]
    have hn_cast : (n : ℝ) ≠ 0 := by positivity
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn]
      norm_num
    rw [hn2]
    field_simp [hn_cast]
    ring

end TwoRowRecurrence

section AlphaBetaSeq

/-- Paired state `(α_k, β_k)` generating the integer recurrence sequences in the two-row
win-probability formula (`0` at `k = 0`). -/
def alphaBetaPair : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, -1)
  | k + 1 =>
    let p := alphaBetaPair k
    ((4 * (k : ℤ) ^ 2 + k) * p.1 + p.2,
      -((k : ℤ) * (k + 1)) * p.1 + (4 * (k : ℤ) ^ 2 - k - 1) * p.2)

/-- Integer coefficient sequence `α_k` appearing in the two-row win-probability formula. -/
def alphaSeq (k : ℕ) : ℤ :=
  (alphaBetaPair k).1

/-- Integer coefficient sequence `β_k` appearing in the two-row win-probability formula. -/
def betaSeq (k : ℕ) : ℤ :=
  (alphaBetaPair k).2

/-- Definitional characterization of `alphaSeq`. -/
theorem alphaSeq_def (k : ℕ) : alphaSeq k = (alphaBetaPair k).1 := by
  rw [alphaSeq]

/-- Definitional characterization of `betaSeq`. -/
theorem betaSeq_def (k : ℕ) : betaSeq k = (alphaBetaPair k).2 := by
  rw [betaSeq]

/-- Base value `α_0 = 0`. -/
@[simp]
theorem alphaSeq_zero : alphaSeq 0 = 0 := by
  rw [alphaSeq_def, alphaBetaPair]

/-- Base value `β_0 = 0`. -/
@[simp]
theorem betaSeq_zero : betaSeq 0 = 0 := by
  rw [betaSeq_def, alphaBetaPair]

/-- Base value `α_1 = 1`. -/
@[simp]
theorem alphaSeq_one : alphaSeq 1 = 1 := by
  rw [alphaSeq_def, alphaBetaPair]

/-- Base value `β_1 = -1`. -/
@[simp]
theorem betaSeq_one : betaSeq 1 = -1 := by
  rw [betaSeq_def, alphaBetaPair]

/-- Mutual recurrence step for `α_{k+1}` when `k ≥ 1`. -/
@[simp]
theorem alphaSeq_succ {k : ℕ} (hk : 1 ≤ k) :
    alphaSeq (k + 1) = (4 * (k : ℤ) ^ 2 + k) * alphaSeq k + betaSeq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [alphaSeq_def, alphaSeq_def, betaSeq_def, alphaBetaPair.eq_3 _ (by omega)]

/-- Mutual recurrence step for `β_{k+1}` when `k ≥ 1`. -/
@[simp]
theorem betaSeq_succ {k : ℕ} (hk : 1 ≤ k) :
    betaSeq (k + 1) =
      -((k : ℤ) * (k + 1)) * alphaSeq k + (4 * (k : ℤ) ^ 2 - k - 1) * betaSeq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [betaSeq_def, alphaSeq_def, betaSeq_def, alphaBetaPair.eq_3 _ (by omega)]

/-- `2 × 2` transition matrix advancing `(α_k, β_k)ᵀ` to `(α_{k+1}, β_{k+1})ᵀ`. -/
def alphaBetaMatrix (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (k : ℤ) * (4 * (k : ℤ) + 1)
    | 0, 1 => 1
    | 1, 0 => -((k : ℤ) * ((k : ℤ) + 1))
    | 1, 1 => 4 * (k : ℤ) ^ 2 - (k : ℤ) - 1

/-- Definitional entry characterization of `alphaBetaMatrix`. -/
theorem alphaBetaMatrix_apply (k : ℕ) (i j : Fin 2) :
    alphaBetaMatrix k i j =
      match i, j with
      | 0, 0 => (k : ℤ) * (4 * (k : ℤ) + 1)
      | 0, 1 => 1
      | 1, 0 => -((k : ℤ) * ((k : ℤ) + 1))
      | 1, 1 => 4 * (k : ℤ) ^ 2 - (k : ℤ) - 1 := by
  rw [alphaBetaMatrix]
  rfl

/-- Matrix-vector form of the mutual recurrence for `(α_k, β_k)` when `k ≥ 1`. -/
theorem alphaBetaMatrix_mulVec {k : ℕ} (hk : 1 ≤ k) :
    alphaBetaMatrix k *ᵥ ![alphaSeq k, betaSeq k] = ![alphaSeq (k + 1), betaSeq (k + 1)] := by
  ext i
  fin_cases i
  · change (alphaBetaMatrix k *ᵥ ![alphaSeq k, betaSeq k]) 0 = alphaSeq (k + 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, alphaBetaMatrix_apply, alphaSeq_succ hk]
    ring
  · change (alphaBetaMatrix k *ᵥ ![alphaSeq k, betaSeq k]) 1 = betaSeq (k + 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, alphaBetaMatrix_apply, betaSeq_succ hk]

/-- Verified values of `(α_k, β_k)` for `k = 1, ..., 8`. -/
theorem alphaSeq_betaSeq_table1 :
    (alphaSeq 1, betaSeq 1) = (1, -1) ∧
    (alphaSeq 2, betaSeq 2) = (4, -4) ∧
    (alphaSeq 3, betaSeq 3) = (68, -76) ∧
    (alphaSeq 4, betaSeq 4) = (2576, -3248) ∧
    (alphaSeq 5, betaSeq 5) = (171920, -243152) ∧
    (alphaSeq 6, betaSeq 6) = (17808448, -28013888) ∧
    (alphaSeq 7, betaSeq 7) = (2643253312, -4585857472) ∧
    (alphaSeq 8, betaSeq 8) = (531994564864, -1010163390208) := by
  have ha1 : alphaSeq 1 = 1 := alphaSeq_one
  have hb1 : betaSeq 1 = -1 := betaSeq_one
  have ha2 : alphaSeq 2 = 4 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, alphaSeq_succ (by omega), ha1, hb1]; norm_num
  have hb2 : betaSeq 2 = -4 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, betaSeq_succ (by omega), ha1, hb1]; norm_num
  have ha3 : alphaSeq 3 = 68 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, alphaSeq_succ (by omega), ha2, hb2]; norm_num
  have hb3 : betaSeq 3 = -76 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, betaSeq_succ (by omega), ha2, hb2]; norm_num
  have ha4 : alphaSeq 4 = 2576 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, alphaSeq_succ (by omega), ha3, hb3]; norm_num
  have hb4 : betaSeq 4 = -3248 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, betaSeq_succ (by omega), ha3, hb3]; norm_num
  have ha5 : alphaSeq 5 = 171920 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, alphaSeq_succ (by omega), ha4, hb4]; norm_num
  have hb5 : betaSeq 5 = -243152 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, betaSeq_succ (by omega), ha4, hb4]; norm_num
  have ha6 : alphaSeq 6 = 17808448 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, alphaSeq_succ (by omega), ha5, hb5]; norm_num
  have hb6 : betaSeq 6 = -28013888 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, betaSeq_succ (by omega), ha5, hb5]; norm_num
  have ha7 : alphaSeq 7 = 2643253312 := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, alphaSeq_succ (by omega), ha6, hb6]; norm_num
  have hb7 : betaSeq 7 = -4585857472 := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, betaSeq_succ (by omega), ha6, hb6]; norm_num
  have ha8 : alphaSeq 8 = 531994564864 := by
    rw [show (8 : ℕ) = 7 + 1 from rfl, alphaSeq_succ (by omega), ha7, hb7]; norm_num
  have hb8 : betaSeq 8 = -1010163390208 := by
    rw [show (8 : ℕ) = 7 + 1 from rfl, betaSeq_succ (by omega), ha7, hb7]; norm_num
  exact ⟨Prod.ext ha1 hb1, Prod.ext ha2 hb2, Prod.ext ha3 hb3, Prod.ext ha4 hb4,
    Prod.ext ha5 hb5, Prod.ext ha6 hb6, Prod.ext ha7 hb7, Prod.ext ha8 hb8⟩

end AlphaBetaSeq

section AuxiliaryFunctions

/-- Correction term `C(x, y)` in the two-row Chomp formula, with `C(1, 1) = 0`. -/
noncomputable def twoRowTerm (x : ℝ) (y : ℕ) : ℝ :=
  if x = 1 ∧ y = 1 then 0
  else
    (x * (alphaSeq y : ℝ) + (betaSeq y : ℝ)) /
      (((2 * (y - 1)).factorial : ℝ) * (x + y) * (x + y - 1) * (x + y - 2))

/-- Definitional expansion of `twoRowTerm`. -/
theorem twoRowTerm_def (x : ℝ) (y : ℕ) :
    twoRowTerm x y =
      if x = 1 ∧ y = 1 then 0
      else
        (x * (alphaSeq y : ℝ) + (betaSeq y : ℝ)) /
          (((2 * (y - 1)).factorial : ℝ) * (x + y) * (x + y - 1) * (x + y - 2)) := by
  rw [twoRowTerm]

/-- Evaluation of `twoRowTerm` at `(1, 1)`. -/
@[simp]
theorem twoRowTerm_one_one : twoRowTerm 1 1 = 0 := by
  rw [twoRowTerm_def]
  simp

/-- Closed expression for `twoRowTerm x y` whenever `x > 1`. -/
theorem twoRowTerm_apply_of_one_lt {x : ℝ} (hx : 1 < x) (y : ℕ) :
    twoRowTerm x y =
      (x * (alphaSeq y : ℝ) + (betaSeq y : ℝ)) /
        (((2 * (y - 1)).factorial : ℝ) * (x + y) * (x + y - 1) * (x + y - 2)) := by
  rw [twoRowTerm_def, ite_eq_right_iff.mpr]
  intro h
  linarith [h.1]

/-- First-column evaluation `C(x, 1) = 1 / ((x + 1) * x)` for `x > 1`. -/
@[simp]
theorem twoRowTerm_one_col {x : ℝ} (hx : 1 < x) :
    twoRowTerm x 1 = 1 / ((x + 1) * x) := by
  rw [twoRowTerm_apply_of_one_lt hx 1, alphaSeq_one, betaSeq_one]
  have hx1 : x + 1 - 2 ≠ 0 := by linarith
  have hx0 : x ≠ 0 := by linarith
  have hx2 : x + 1 ≠ 0 := by linarith
  norm_num
  field_simp [hx1, hx0, hx2]
  ring

/-- Auxiliary rational function `g(n, k)` telescoping the column sums `∑_{j=k}^{n-1} C(j, k)`. -/
noncomputable def twoRowAuxG (n : ℝ) (k : ℕ) : ℝ :=
  ((n - k) * ((alphaSeq k : ℝ) * ((k : ℝ) ^ 2 + 3 * k * (n - 1) - 2 * n + 2) +
    (betaSeq k : ℝ) * (3 * k + n - 3))) /
    (4 * ((k : ℝ) - 1) * (2 * k - 1) * ((2 * (k - 1)).factorial : ℝ) *
      (n + k - 1) * (n + k - 2))

/-- Definitional expansion of `twoRowAuxG`. -/
theorem twoRowAuxG_def (n : ℝ) (k : ℕ) :
    twoRowAuxG n k =
      ((n - k) * ((alphaSeq k : ℝ) * ((k : ℝ) ^ 2 + 3 * k * (n - 1) - 2 * n + 2) +
        (betaSeq k : ℝ) * (3 * k + n - 3))) /
        (4 * ((k : ℝ) - 1) * (2 * k - 1) * ((2 * (k - 1)).factorial : ℝ) *
          (n + k - 1) * (n + k - 2)) := by
  rw [twoRowAuxG]

/-- `twoRowAuxG` vanishes on the diagonal `n = k`. -/
@[simp]
theorem twoRowAuxG_self (k : ℕ) : twoRowAuxG k k = 0 := by
  rw [twoRowAuxG_def]
  simp

end AuxiliaryFunctions

section InductionIdentity

private theorem twoRowAuxG_step_alg (n k a b F : ℝ)
    (hk1 : k - 1 ≠ 0) (hk21 : 2 * k - 1 ≠ 0) (hF : F ≠ 0)
    (h0 : n + k ≠ 0) (h1 : n + k - 1 ≠ 0) (h2 : n + k - 2 ≠ 0) :
    ((n + 1 - k) * (a * (k ^ 2 + 3 * k * (n + 1 - 1) - 2 * (n + 1) + 2) +
        b * (3 * k + (n + 1) - 3))) /
        (4 * (k - 1) * (2 * k - 1) * F * ((n + 1) + k - 1) * ((n + 1) + k - 2)) -
      ((n - k) * (a * (k ^ 2 + 3 * k * (n - 1) - 2 * n + 2) +
        b * (3 * k + n - 3))) /
        (4 * (k - 1) * (2 * k - 1) * F * (n + k - 1) * (n + k - 2)) =
      (n * a + b) / (F * (n + k) * (n + k - 1) * (n + k - 2)) := by
  have h1' : (n + 1) + k - 2 ≠ 0 := by convert h1 using 1; ring
  have h0' : (n + 1) + k - 1 ≠ 0 := by convert h0 using 1; ring
  have hD1 : 4 * (k - 1) * (2 * k - 1) * F * ((n + 1) + k - 1) * ((n + 1) + k - 2) ≠ 0 := by
    simp [hk1, hk21, hF, h0', h1']
  have hD2 : 4 * (k - 1) * (2 * k - 1) * F * (n + k - 1) * (n + k - 2) ≠ 0 := by
    simp [hk1, hk21, hF, h1, h2]
  have hD3 : F * (n + k) * (n + k - 1) * (n + k - 2) ≠ 0 := by
    simp [hF, h0, h1, h2]
  rw [div_sub_div _ _ hD1 hD2, div_eq_div_iff (mul_ne_zero hD1 hD2) hD3]
  ring

/-- Telescoping step identity for `twoRowAuxG`: `g(n + 1, k) - g(n, k) = C(n, k)`. -/
theorem twoRowAuxG_step {n : ℝ} (hn : 1 < n) {k : ℕ} (hk : 2 ≤ k) :
    twoRowAuxG (n + 1) k - twoRowAuxG n k = twoRowTerm n k := by
  rw [twoRowAuxG_def (n + 1) k, twoRowAuxG_def n k, twoRowTerm_apply_of_one_lt hn k]
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk21 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  have hF : ((2 * (k - 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h0 : n + (k : ℝ) ≠ 0 := by linarith
  have h1 : n + (k : ℝ) - 1 ≠ 0 := by linarith
  have h2 : n + (k : ℝ) - 2 ≠ 0 := by linarith
  exact twoRowAuxG_step_alg n k (alphaSeq k) (betaSeq k) ((2 * (k - 1)).factorial)
    hk1 hk21 hF h0 h1 h2

/-- For integers `n ≥ k ≥ 2`, `g(n, k)` equals the column sum `∑_{j=k}^{n-1} C(j, k)`. -/
theorem twoRowAuxG_eq_sum {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    twoRowAuxG n k = ∑ j ∈ Finset.Ico k n, twoRowTerm j k := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ← ih, Nat.cast_add, Nat.cast_one]
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    linarith [twoRowAuxG_step hm1 hk]

private theorem twoRowAuxG_step_k_alg (n k a b F : ℝ)
    (hk1 : k - 1 ≠ 0) (hk : k ≠ 0) (hk21 : 2 * k - 1 ≠ 0) (hk21p : 2 * k + 1 ≠ 0)
    (hF : F ≠ 0)
    (hnp1 : n + k + 1 ≠ 0) (hn0 : n + k ≠ 0) (hn1 : n + k - 1 ≠ 0) (hn2 : n + k - 2 ≠ 0) :
    (n + k + 1) * ((n * ((4 * k ^ 2 + k) * a + b) +
        (-(k * (k + 1)) * a + (4 * k ^ 2 - k - 1) * b)) /
        (2 * k * (2 * k - 1) * F * (n + k + 1) * (n + k) * (n + k - 1))) +
      ((n - k - 1) * (((4 * k ^ 2 + k) * a + b) *
          ((k + 1) ^ 2 + 3 * (k + 1) * (n - 1) - 2 * n + 2) +
        (-(k * (k + 1)) * a + (4 * k ^ 2 - k - 1) * b) * (3 * (k + 1) + n - 3))) /
        (4 * k * (2 * k + 1) * (2 * k * (2 * k - 1) * F) * (n + k) * (n + k - 1)) =
      (n + k - 1) * ((n * a + b) / (F * (n + k) * (n + k - 1) * (n + k - 2))) +
        ((n - k) * (a * (k ^ 2 + 3 * k * (n - 1) - 2 * n + 2) + b * (3 * k + n - 3))) /
          (4 * (k - 1) * (2 * k - 1) * F * (n + k - 1) * (n + k - 2)) -
        (k * a + b) / (F * (2 * k) * (2 * k - 1) * (2 * (k - 1))) := by
  set P : ℝ :=
    8 * (k - 1) * k ^ 2 * (2 * k - 1) * (2 * k + 1) * F * (n + k + 1) * (n + k) *
      (n + k - 1) * (n + k - 2)
  have hP : P ≠ 0 := by simp [P, hk1, hk, hk21, hk21p, hF, hnp1, hn0, hn1, hn2]
  have hD1 : 2 * k * (2 * k - 1) * F * (n + k + 1) * (n + k) * (n + k - 1) ≠ 0 := by
    simp [hk, hk21, hF, hnp1, hn0, hn1]
  have hD2 : 4 * k * (2 * k + 1) * (2 * k * (2 * k - 1) * F) * (n + k) * (n + k - 1) ≠ 0 := by
    simp [hk, hk21p, hk21, hF, hn0, hn1]
  have hD3 : F * (n + k) * (n + k - 1) * (n + k - 2) ≠ 0 := by simp [hF, hn0, hn1, hn2]
  have hD4 : 4 * (k - 1) * (2 * k - 1) * F * (n + k - 1) * (n + k - 2) ≠ 0 := by
    simp [hk1, hk21, hF, hn1, hn2]
  have hD5 : F * (2 * k) * (2 * k - 1) * (2 * (k - 1)) ≠ 0 := by simp [hk, hk21, hk1, hF]
  apply mul_right_cancel₀ hP
  rw [add_mul _ _ P, sub_mul _ _ P, add_mul _ _ P]
  have ht1 : ∀ N : ℝ, (n + k + 1) * (N / (2 * k * (2 * k - 1) * F * (n + k + 1) * (n + k) *
      (n + k - 1))) * P =
      (n + k + 1) * (N * (4 * (k - 1) * k * (2 * k + 1) * (n + k - 2))) := by
    intro N
    rw [mul_assoc (n + k + 1), show P = (2 * k * (2 * k - 1) * F * (n + k + 1) * (n + k) *
        (n + k - 1)) * (4 * (k - 1) * k * (2 * k + 1) * (n + k - 2)) by simp only [P]; ring,
      ← mul_assoc (N / _), div_mul_cancel₀ _ hD1]
  have ht2 : ∀ N : ℝ, N / (4 * k * (2 * k + 1) * (2 * k * (2 * k - 1) * F) * (n + k) *
      (n + k - 1)) * P = N * ((k - 1) * (n + k + 1) * (n + k - 2)) := by
    intro N
    rw [show P = (4 * k * (2 * k + 1) * (2 * k * (2 * k - 1) * F) * (n + k) * (n + k - 1)) *
        ((k - 1) * (n + k + 1) * (n + k - 2)) by simp only [P]; ring,
      ← mul_assoc, div_mul_cancel₀ _ hD2]
  have ht3 : ∀ N : ℝ, (n + k - 1) * (N / (F * (n + k) * (n + k - 1) * (n + k - 2))) * P =
      (n + k - 1) * (N * (8 * (k - 1) * k ^ 2 * (2 * k - 1) * (2 * k + 1) * (n + k + 1))) := by
    intro N
    rw [mul_assoc (n + k - 1), show P = (F * (n + k) * (n + k - 1) * (n + k - 2)) *
        (8 * (k - 1) * k ^ 2 * (2 * k - 1) * (2 * k + 1) * (n + k + 1)) by simp only [P]; ring,
      ← mul_assoc (N / _), div_mul_cancel₀ _ hD3]
  have ht4 : ∀ N : ℝ, N / (4 * (k - 1) * (2 * k - 1) * F * (n + k - 1) * (n + k - 2)) * P =
      N * (2 * k ^ 2 * (2 * k + 1) * (n + k + 1) * (n + k)) := by
    intro N
    rw [show P = (4 * (k - 1) * (2 * k - 1) * F * (n + k - 1) * (n + k - 2)) *
        (2 * k ^ 2 * (2 * k + 1) * (n + k + 1) * (n + k)) by simp only [P]; ring,
      ← mul_assoc, div_mul_cancel₀ _ hD4]
  have ht5 : ∀ N : ℝ, N / (F * (2 * k) * (2 * k - 1) * (2 * (k - 1))) * P =
      N * (2 * k * (2 * k + 1) * (n + k + 1) * (n + k) * (n + k - 1) * (n + k - 2)) := by
    intro N
    rw [show P = (F * (2 * k) * (2 * k - 1) * (2 * (k - 1))) *
        (2 * k * (2 * k + 1) * (n + k + 1) * (n + k) * (n + k - 1) * (n + k - 2)) by
          simp only [P]; ring,
      ← mul_assoc, div_mul_cancel₀ _ hD5]
  rw [ht1, ht2, ht3, ht4, ht5]
  ring

private theorem twoRowAuxG_step_k {k : ℕ} (hk : 2 ≤ k) {n : ℝ} (hn : 1 < n) :
    (n + (k + 1 : ℕ)) * twoRowTerm n (k + 1) + twoRowAuxG n (k + 1) =
      (n + k - 1) * twoRowTerm n k + twoRowAuxG n k - twoRowTerm k k := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_gt_one : (1 : ℝ) < k := by linarith
  rw [twoRowTerm_apply_of_one_lt hn (k + 1), twoRowTerm_apply_of_one_lt hn k,
    twoRowTerm_apply_of_one_lt hk_gt_one k, twoRowAuxG_def n (k + 1), twoRowAuxG_def n k,
    alphaSeq_succ (by omega : 1 ≤ k), betaSeq_succ (by omega : 1 ≤ k)]
  have hfac : ((2 * k).factorial : ℝ) =
      (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ((2 * (k - 1)).factorial : ℝ) := by
    have h1 : 2 * k = 2 * (k - 1) + 2 := by omega
    have h2 : (2 * (k - 1) + 2).factorial =
        (2 * (k - 1) + 2) * (2 * (k - 1) + 1) * (2 * (k - 1)).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    rw [h1, h2]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  set F : ℝ := ((2 * (k - 1)).factorial : ℝ)
  have hF : F ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_sub_nat : (k + 1 - 1 : ℕ) = k := Nat.add_sub_cancel k 1
  rw [hk_sub_nat]
  push_cast
  rw [hfac]
  rw [show n + ((k : ℝ) + 1) - 1 = n + k by ring,
    show n + ((k : ℝ) + 1) - 2 = n + k - 1 by ring,
    show n + ((k : ℝ) + 1) = n + k + 1 by ring,
    show n - ((k : ℝ) + 1) = n - k - 1 by ring,
    show ((k : ℝ) + 1) - 1 = k by ring,
    show 2 * ((k : ℝ) + 1) - 1 = 2 * k + 1 by ring,
    show (k : ℝ) + k - 2 = 2 * (k - 1) by ring,
    show (k : ℝ) + k - 1 = 2 * k - 1 by ring,
    show (k : ℝ) + k = 2 * k by ring,
    show (2 * (k : ℝ)) * (2 * k - 1) * F = 2 * k * (2 * k - 1) * F by ring]
  exact twoRowAuxG_step_k_alg n k (alphaSeq k) (betaSeq k) F
    (by linarith) (by linarith) (by linarith) (by linarith) hF
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- Induction identity expressing `(n + k) * C(n, k)` in terms of `g(n, k)` for `k ≥ 2` and real
`n > 1`. -/
theorem twoRowAuxG_identity {k : ℕ} (hk : 2 ≤ k) {n : ℝ} (hn : 1 < n) :
    (n + k) * twoRowTerm n k =
      1 / 2 - ∑ j ∈ Finset.Ico 1 k, twoRowTerm j j -
        ∑ j ∈ Finset.Ico 1 k, twoRowTerm n j - twoRowAuxG n k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, Finset.sum_singleton, Nat.cast_one, twoRowTerm_one_one,
      twoRowTerm_one_col hn, twoRowTerm_apply_of_one_lt hn 2, twoRowAuxG_def n 2]
    have ha2 : alphaSeq 2 = 4 := (Prod.ext_iff.mp alphaSeq_betaSeq_table1.2.1).1
    have hb2 : betaSeq 2 = -4 := (Prod.ext_iff.mp alphaSeq_betaSeq_table1.2.1).2
    rw [ha2, hb2]
    have hfac2 : ((2 * (2 - 1)).factorial : ℝ) = 2 := by norm_num
    have hn0 : n ≠ 0 := by linarith
    have hn1 : n + 1 ≠ 0 := by linarith
    have hn2 : n + 2 ≠ 0 := by linarith
    rw [hfac2]
    push_cast
    rw [show n + 2 - 1 = n + 1 by ring, show n + 2 - 2 = n by ring]
    set P : ℝ := 24 * n * (n + 1) * (n + 2)
    have hP : P ≠ 0 := by simp [P, hn0, hn1, hn2]
    have hD1 : 2 * (n + 2) * (n + 1) * n ≠ 0 := by simp [hn0, hn1, hn2]
    have hD2 : (n + 1) * n ≠ 0 := mul_ne_zero hn1 hn0
    have hD3 : (4 : ℝ) * (2 - 1) * (2 * 2 - 1) * 2 * (n + 1) * n ≠ 0 := by
      norm_num
      exact ⟨hn1, hn0⟩
    apply mul_right_cancel₀ hP
    rw [sub_mul _ _ P, sub_mul _ _ P, sub_mul _ _ P]
    have ht1 : ∀ N : ℝ, (n + 2) * (N / (2 * (n + 2) * (n + 1) * n)) * P = (n + 2) * (N * 12) := by
      intro N
      rw [mul_assoc (n + 2), show P = (2 * (n + 2) * (n + 1) * n) * 12 by simp only [P]; ring,
        ← mul_assoc (N / _), div_mul_cancel₀ _ hD1]
    have ht2 : (1 : ℝ) / ((n + 1) * n) * P = 1 * (24 * (n + 2)) := by
      rw [show P = ((n + 1) * n) * (24 * (n + 2)) by simp only [P]; ring,
        ← mul_assoc (1 / _), div_mul_cancel₀ _ hD2]
    have ht3 : ∀ N : ℝ,
        N / ((4 : ℝ) * (2 - 1) * (2 * 2 - 1) * 2 * (n + 1) * n) * P = N * (n + 2) := by
      intro N
      rw [show P = ((4 : ℝ) * (2 - 1) * (2 * 2 - 1) * 2 * (n + 1) * n) * (n + 2) by
          simp only [P]; ring,
        ← mul_assoc, div_mul_cancel₀ _ hD3]
    rw [ht1, ht2, ht3]
    ring
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m), Finset.sum_Ico_succ_top (by omega : 1 ≤ m)]
    have hstep := twoRowAuxG_step_k hm hn
    push_cast at hstep ⊢
    linarith [ih, hstep]

private theorem twoRowTerm_induction_one {n : ℕ} (hn : 2 ≤ n) :
    (n + 1 : ℝ) * twoRowTerm n 1 = 1 / 2 - ∑ j ∈ Finset.Ico 1 n, twoRowTerm j 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, Nat.cast_one, twoRowTerm_one_one, sub_zero,
      twoRowTerm_one_col (by norm_num : (1 : ℝ) < (2 : ℕ))]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m)]
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hmp1 : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
    have h1 : twoRowTerm m 1 = 1 / (((m : ℝ) + 1) * m) := twoRowTerm_one_col hm1
    have h2 : twoRowTerm ((m + 1 : ℕ) : ℝ) 1 =
        1 / ((((m : ℝ) + 1) + 1) * ((m : ℝ) + 1)) := by
      rw [twoRowTerm_one_col hmp1, Nat.cast_add, Nat.cast_one]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hmp : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmp2 : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [show 1 / 2 - (∑ j ∈ Finset.Ico 1 m, twoRowTerm j 1 + twoRowTerm m 1) =
        (1 / 2 - ∑ j ∈ Finset.Ico 1 m, twoRowTerm j 1) - twoRowTerm m 1 by ring,
      ← ih, h1, h2, Nat.cast_add, Nat.cast_one]
    field_simp [hm0, hmp, hmp2]
    ring

/-- Algebraic induction identity for `twoRowTerm` at integer coordinates `n ≥ k ≥ 1` with
`(n, k) ≠ (1, 1)`. -/
theorem twoRowTerm_induction_identity {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hne : (n, k) ≠ (1, 1)) :
    (n + k : ℝ) * twoRowTerm n k =
      1 / 2 - ∑ j ∈ Finset.Ico 1 k, twoRowTerm j j -
        ∑ j ∈ Finset.Ico 1 k, twoRowTerm n j -
        ∑ j ∈ Finset.Ico k n, twoRowTerm j k := by
  by_cases hk1 : k = 1
  · subst hk1
    have hn2 : 2 ≤ n := by
      rcases eq_or_lt_of_le hkn with hkn_eq | hlt
      · subst hkn_eq
        exact absurd rfl hne
      · omega
    simp only [Nat.cast_one, Finset.Ico_self, Finset.sum_empty, sub_zero]
    exact twoRowTerm_induction_one hn2
  · have hk2 : 2 ≤ k := by omega
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    rw [twoRowAuxG_identity hk2 hn1, twoRowAuxG_eq_sum hk2 hkn]

end InductionIdentity

section MainTheorem

/-- Closed-form first-player win probability for single-row Chomp boards `(n, 0)`. -/
theorem twoRowWinProb_eq_zero_row (n : ℕ) :
    twoRowWinProb n 0 = if n = 0 then 1 else if n = 1 then 0 else 1 / 2 := by
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [twoRowWinProb_ge_two_zero (by omega : 2 ≤ n + 2)]

/-- First-player win probability from the `2 × 1` / `(1, 1)` L-shaped board is `1 / 2`. -/
@[simp]
theorem twoRowWinProb_one_one : twoRowWinProb 1 1 = 1 / 2 := by
  rw [twoRowWinProb_succ (le_rfl : 1 ≤ 1) (by omega)]
  simp [twoRowWinProb_zero_zero, twoRowWinProb_one_zero]
  norm_num

/-- Exact win probability formula for two-row Chomp: `P(n, k) = 1 / 2 - C(n, k)` for all
`1 ≤ k ≤ n` with `(n, k) ≠ (1, 1)`. -/
theorem twoRowWinProb_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hne : (n, k) ≠ (1, 1)) :
    twoRowWinProb n k = 1 / 2 - twoRowTerm n k := by
  induction hn : n + k using Nat.strong_induction_on generalizing n k with
  | ind m ih =>
    have hn2 : 2 ≤ n := by
      rcases eq_or_lt_of_le hkn with hkn_eq | hlt
      · by_contra hlt2
        have hn1 : n = 1 := by omega
        exact hne (Prod.ext hn1 (hkn_eq.trans hn1))
      · omega
    have hrec := twoRowWinProb_succ hkn (by omega : 0 < n + k)
    have ih_pair : ∀ a b : ℕ, 1 ≤ b → b ≤ a → a + b < n + k →
        twoRowWinProb a b = 1 / 2 - twoRowTerm a b := by
      intro a b hb hba hlt
      by_cases hab : (a, b) = (1, 1)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
        simp
      · exact ih (a + b) (hn ▸ hlt) hb hba hab rfl
    have hsum1 : ∑ j ∈ Finset.range k, twoRowWinProb j j =
        1 + ((k - 1 : ℕ) : ℝ) * (1 / 2) - ∑ j ∈ Finset.Ico 1 k, twoRowTerm j j := by
      rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_range_one, twoRowWinProb_zero_zero]
      have hcongr : ∑ j ∈ Finset.Ico 1 k, twoRowWinProb j j =
          ∑ j ∈ Finset.Ico 1 k, ((1 / 2 : ℝ) - twoRowTerm j j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        exact ih_pair j j hj.1 le_rfl (by omega)
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      ring
    have hsum2 : ∑ j ∈ Finset.Ico k n, twoRowWinProb j k =
        ((n - k : ℕ) : ℝ) * (1 / 2) - ∑ j ∈ Finset.Ico k n, twoRowTerm j k := by
      have hcongr : ∑ j ∈ Finset.Ico k n, twoRowWinProb j k =
          ∑ j ∈ Finset.Ico k n, ((1 / 2 : ℝ) - twoRowTerm j k) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        exact ih_pair j k hk hj.1 (by omega)
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsum3 : ∑ j ∈ Finset.range k, twoRowWinProb n j =
        1 / 2 + ((k - 1 : ℕ) : ℝ) * (1 / 2) - ∑ j ∈ Finset.Ico 1 k, twoRowTerm n j := by
      rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_range_one,
        twoRowWinProb_ge_two_zero hn2]
      have hcongr : ∑ j ∈ Finset.Ico 1 k, twoRowWinProb n j =
          ∑ j ∈ Finset.Ico 1 k, ((1 / 2 : ℝ) - twoRowTerm n j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        exact ih_pair n j hj.1 (hj.2.le.trans hkn) (by omega)
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      ring
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]
      norm_num
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
      rw [Nat.cast_sub hkn]
    have hnk_ne : (n : ℝ) + k ≠ 0 := by positivity
    rw [hrec, hsum1, hsum2, hsum3, hk1_cast, hnk_cast]
    have hid := twoRowTerm_induction_identity hk hkn hne
    field_simp [hnk_ne] at hid ⊢
    linarith

/-- Explicit expanded formula for the first-player win probability on `twoRowBoard n k` when
`1 ≤ k ≤ n` and `(n, k) ≠ (1, 1)`. -/
theorem twoRowWinProb_eq_formula {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hne : (n, k) ≠ (1, 1)) :
    twoRowWinProb n k =
      1 / 2 - ((n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ)) /
        (((2 * (k - 1)).factorial : ℝ) * ((n : ℝ) + k) * ((n : ℝ) + k - 1) *
          ((n : ℝ) + k - 2)) := by
  have hn1 : (1 : ℝ) < n := by
    rcases eq_or_lt_of_le hkn with hkn_eq | hlt
    · have hn2 : 2 ≤ n := by
        by_contra hlt2
        have h_one : n = 1 := by omega
        exact hne (Prod.ext h_one (hkn_eq.trans h_one))
      exact_mod_cast (by omega : 1 < n)
    · exact_mod_cast (by omega : 1 < n)
  rw [twoRowWinProb_eq hk hkn hne, twoRowTerm_apply_of_one_lt hn1 k]

/-- Explicit closed-form win probability for four cells in the second row (`n ≥ 4`). -/
theorem twoRowWinProb_four {n : ℕ} (hn : 4 ≤ n) :
    twoRowWinProb n 4 =
      1 / 2 - (2576 * (n : ℝ) - 3248) /
        ((Nat.factorial 6 : ℝ) * ((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  have hne : (n, 4) ≠ (1, 1) := by
    intro h
    have : 4 = 1 := congrArg Prod.snd h
    omega
  rw [twoRowWinProb_eq_formula (by omega : 1 ≤ 4) hn hne]
  have ha4 : alphaSeq 4 = 2576 := (Prod.ext_iff.mp alphaSeq_betaSeq_table1.2.2.2.1).1
  have hb4 : betaSeq 4 = -3248 := (Prod.ext_iff.mp alphaSeq_betaSeq_table1.2.2.2.1).2
  rw [ha4, hb4]
  norm_num [sub_eq_add_neg]
  ring

end MainTheorem

end Papers.arxiv_2401_16670
