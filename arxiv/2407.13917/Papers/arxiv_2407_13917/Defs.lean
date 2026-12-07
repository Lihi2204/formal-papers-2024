module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runzhong Wang, Yunhao Zhang, Ziao Guo,
   Tianyi Chen, Xiaokang Yang, Junchi Yan, "LinSATNet: The Positive Linear Satisfiability Neural
   Networks", arXiv:2407.13917 (v1), https://arxiv.org/abs/2407.13917, DOI:
   https://doi.org/10.5555/3618408.3619931. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Data.Matrix.Scaling.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LinSATNet: Core Definitions for Single-Set and Multi-Set Sinkhorn Iterations

This module formalizes the foundational definitions, algorithmic sequences, divergence measures,
score-matrix parameters, transport-matrix equivalence, and structural invariants for the single-set
and multi-set Sinkhorn algorithms studied in Wang, Zhang, Guo, Chen, Yang, and Yan,
*"LinSATNet: The Positive Linear Satisfiability Neural Networks"* (`arXiv:2407.13917v1`).

All definitions and proofs are carried out under standard Lean axioms.

## Main declarations

- **Total mass and normalized probability vectors**: `Papers.arxiv_2407_13917.totalMass`,
  `Papers.arxiv_2407_13917.normProb`, `Papers.arxiv_2407_13917.normProb_nonneg`,
  `Papers.arxiv_2407_13917.normProb_pos`, `Papers.arxiv_2407_13917.sum_normProb_eq_one`.
- **Column-normalization initialization**: `Papers.arxiv_2407_13917.initPlan`,
  `Papers.arxiv_2407_13917.initPlan_nonneg`, `Papers.arxiv_2407_13917.initPlan_pos_of_pos`,
  `Papers.arxiv_2407_13917.initPlan_pos_iff`, `Papers.arxiv_2407_13917.sum_col_initPlan`.
- **Single-set Sinkhorn algorithm and marginals**: `Papers.arxiv_2407_13917.singleRowStep`,
  `Papers.arxiv_2407_13917.singleColStep`, `Papers.arxiv_2407_13917.singleSinkhornSeq`,
  `Papers.arxiv_2407_13917.singleSinkhornHalfSeq`,
  `Papers.arxiv_2407_13917.achievedRowMarginal`,
  `Papers.arxiv_2407_13917.achievedColMarginal`, `Papers.arxiv_2407_13917.marginalL1Error`,
  `Papers.arxiv_2407_13917.singleRowL1Error`, `Papers.arxiv_2407_13917.singleColL1Error`.
- **Multi-set Sinkhorn algorithm and feasibility**: `Papers.arxiv_2407_13917.IsBalancedMarginals`,
  `Papers.arxiv_2407_13917.IsFeasiblePlan`,
  `Papers.arxiv_2407_13917.IsFeasiblePlan.col_marginal_eq`,
  `Papers.arxiv_2407_13917.IsFeasiblePlan.le_one`,
  `Papers.arxiv_2407_13917.IsFeasiblePlan.balanced`, `Papers.arxiv_2407_13917.cyclicIdx`,
  `Papers.arxiv_2407_13917.multiSinkhornSeq`, `Papers.arxiv_2407_13917.multiSinkhornHalfSeq`,
  `Papers.arxiv_2407_13917.multiSinkhornSeq_one_eq_single`,
  `Papers.arxiv_2407_13917.multiRowL1Error`, `Papers.arxiv_2407_13917.multiColL1Error`.
- **Kullback–Leibler divergences and score-matrix parameters**:
  `Papers.arxiv_2407_13917.vecKLDiv`, `Papers.arxiv_2407_13917.matrixKLDiv`,
  `Papers.arxiv_2407_13917.colSupportCount`, `Papers.arxiv_2407_13917.maxColSupport`,
  `Papers.arxiv_2407_13917.maxScore`, `Papers.arxiv_2407_13917.minPosScore`,
  `Papers.arxiv_2407_13917.scoreRatio`, `Papers.arxiv_2407_13917.one_le_maxColSupport`,
  `Papers.arxiv_2407_13917.scoreRatio_pos`, `Papers.arxiv_2407_13917.scoreRatio_le_one`,
  `Papers.arxiv_2407_13917.scoreRatio_div_maxColSupport_le_initPlan`.
- **Transport-matrix equivalence**: `Papers.arxiv_2407_13917.cuturiInitPlan`,
  `Papers.arxiv_2407_13917.cuturiRowStep`, `Papers.arxiv_2407_13917.cuturiColStep`,
  `Papers.arxiv_2407_13917.cuturiSeq`, `Papers.arxiv_2407_13917.cuturiHalfSeq`,
  `Papers.arxiv_2407_13917.cuturiSeq_eq_mul_singleSinkhornSeq`,
  `Papers.arxiv_2407_13917.cuturiHalfSeq_eq_mul_singleSinkhornHalfSeq`,
  `Papers.arxiv_2407_13917.hasMarginals_mul_vec_iff`.
- **Positivity, column-stochasticity, support preservation, and cross-ratio invariants**:
  `Papers.arxiv_2407_13917.multiSinkhornSeq_pos`,
  `Papers.arxiv_2407_13917.multiSinkhornHalfSeq_pos`,
  `Papers.arxiv_2407_13917.multiSinkhornSeq_pos_iff`,
  `Papers.arxiv_2407_13917.multiSinkhornHalfSeq_pos_iff`,
  `Papers.arxiv_2407_13917.sum_col_multiSinkhornSeq`,
  `Papers.arxiv_2407_13917.multiSinkhornSeq_crossRatio`.

## Source correspondence

- `example_paper.tex` (`arXiv:2407.13917v1`):
  - Section 3.1, Eq. (2), Algorithm 1 line 2: `initPlan`.
  - Section 3.1, Eq. (3), Algorithm 1 lines 4–5: `singleRowStep`, `singleColStep`,
    `singleSinkhornSeq`, `singleSinkhornHalfSeq`.
  - Section 3.1, Eqs. (4a)–(4b): `achievedRowMarginal`, `achievedColMarginal`,
    `marginalL1Error`, `singleRowL1Error`, `singleColL1Error`.
  - Section 3.2, Eqs. (5)–(7), Algorithm 2: `IsBalancedMarginals`, `IsFeasiblePlan`, `cyclicIdx`,
    `multiSinkhornSeq`, `multiSinkhornHalfSeq`, `multiSinkhornSeq_one_eq_single`.
  - Section 3.2, Eqs. (8)–(9), lines 345–347: `totalMass`, `normProb`, `vecKLDiv`,
    `matrixKLDiv`, `multiRowL1Error`, `multiColL1Error`.
  - Section 3.2, Theorem 3.1 / Theorem 3.2 parameters `Δ` and `α`, and Appendix B Lemma 3.3:
    `colSupportCount`, `maxColSupport`, `maxScore`, `minPosScore`, `scoreRatio`,
    `one_le_maxColSupport`, `scoreRatio_pos`, `scoreRatio_le_one`,
    `scoreRatio_div_maxColSupport_le_initPlan`.
  - Appendix A, Eqs. (21)–(22): `cuturiInitPlan`, `cuturiRowStep`, `cuturiColStep`, `cuturiSeq`,
    `cuturiHalfSeq`, `cuturiSeq_eq_mul_singleSinkhornSeq`,
    `cuturiHalfSeq_eq_mul_singleSinkhornHalfSeq`, `hasMarginals_mul_vec_iff`.
  - Structural invariants of Algorithm 2: `multiSinkhornSeq_pos`, `multiSinkhornHalfSeq_pos`,
    `multiSinkhornSeq_pos_iff`, `multiSinkhornHalfSeq_pos_iff`, `sum_col_multiSinkhornSeq`,
    `multiSinkhornSeq_crossRatio`.

## Formalization Notes

- **Zero column-weight handling (`u_j = 0`, Appendix C.1, `example_paper.tex:859`)**: When
  `u j = 0`, the column-normalization formula in Eqs. (3) and (7) is `0 / 0`, and Appendix C.1
  specifies that the corresponding elements are not normalized in either step. Both `singleRowStep`
  and `singleColStep` leave columns with `u j = 0` unchanged, preserving `[0, 1]` entry bounds
  and column-stochasticity (`∑ i, Γ_{i,j} = 1`) unconditionally for all feasible nonnegative
  inputs (see `Papers/arxiv_2407_13917/Convergence.lean`).
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2407_13917

/-! ### Total Mass and Normalized Probability Vectors -/

section MassAndProb

/-- Total mass of a finite real vector, defined as the sum of its entries. -/
def totalMass {r : ℕ} (w : Fin r → ℝ) : ℝ := ∑ i, w i

/-- Definitional unfolding of `totalMass`. -/
theorem totalMass_def {r : ℕ} (w : Fin r → ℝ) : totalMass w = ∑ i, w i := (rfl)

/-- Entrywise expansion of `totalMass`. -/
@[simp]
theorem totalMass_apply {r : ℕ} (w : Fin r → ℝ) : totalMass w = ∑ i, w i := (rfl)

/-- The total mass of an entrywise nonnegative vector is nonnegative. -/
theorem totalMass_nonneg {r : ℕ} {w : Fin r → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ totalMass w :=
  Finset.sum_nonneg fun i _ ↦ hw i

/-- The total mass of an entrywise strictly positive vector on a nonempty index type is positive. -/
theorem totalMass_pos {r : ℕ} [NeZero r] {w : Fin r → ℝ} (hw : ∀ i, 0 < w i) : 0 < totalMass w :=
  Finset.sum_pos (fun i _ ↦ hw i) ⟨⟨0, NeZero.pos r⟩, Finset.mem_univ _⟩

/-- The total mass of a nonnegative vector with at least one positive entry is positive. -/
theorem totalMass_pos_of_nonneg {r : ℕ} {w : Fin r → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hex : ∃ i, 0 < w i) : 0 < totalMass w := by
  obtain ⟨i₀, hi₀⟩ := hex
  exact lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ i₀))

/-- Normalized probability vector obtained by dividing each entry of `w` by `totalMass w`. -/
def normProb {r : ℕ} (w : Fin r → ℝ) (i : Fin r) : ℝ := w i / totalMass w

/-- Definitional unfolding of `normProb`. -/
theorem normProb_def {r : ℕ} (w : Fin r → ℝ) : normProb w = fun i ↦ w i / totalMass w := (rfl)

/-- Entrywise evaluation of `normProb`. -/
@[simp]
theorem normProb_apply {r : ℕ} (w : Fin r → ℝ) (i : Fin r) :
    normProb w i = w i / totalMass w := (rfl)

/-- Every entry of `normProb w` is nonnegative when `w` is entrywise nonnegative. -/
theorem normProb_nonneg {r : ℕ} {w : Fin r → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin r) :
    0 ≤ normProb w i :=
  div_nonneg (hw i) (totalMass_nonneg hw)

/-- Every entry of `normProb w` is strictly positive when `w` is entrywise strictly positive. -/
theorem normProb_pos {r : ℕ} {w : Fin r → ℝ} (hw : ∀ i, 0 < w i) (i : Fin r) :
    0 < normProb w i :=
  div_pos (hw i) (totalMass_pos_of_nonneg (fun j ↦ (hw j).le) ⟨i, hw i⟩)

/-- The entries of `normProb w` sum to `1` whenever `totalMass w ≠ 0`. -/
theorem sum_normProb_eq_one {r : ℕ} {w : Fin r → ℝ} (hw : totalMass w ≠ 0) :
    ∑ i, normProb w i = 1 := by
  simp only [normProb_apply, ← Finset.sum_div, totalMass_apply]
  exact div_self hw

end MassAndProb

/-! ### Column-Normalization Initialization -/

section InitPlan

/-- Column-normalized initial matrix obtained by dividing each entry of `S` by its column sum. -/
def initPlan {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ S i j / ∑ i', S i' j

/-- Definitional unfolding of `initPlan`. -/
theorem initPlan_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    initPlan S = Matrix.of fun i j ↦ S i j / ∑ i', S i' j := (rfl)

/-- Entrywise evaluation of `initPlan`. -/
@[simp]
theorem initPlan_apply {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    initPlan S i j = S i j / ∑ i', S i' j := (rfl)

/-- Every entry of `initPlan S` is nonnegative when `S` has nonnegative entries. -/
theorem initPlan_nonneg {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : ∀ i j, 0 ≤ S i j)
    (i : Fin m) (j : Fin n) : 0 ≤ initPlan S i j :=
  div_nonneg (hS i j) (Finset.sum_nonneg fun i' _ ↦ hS i' j)

/-- A positive entry of a nonnegative score matrix `S` produces a positive entry in `initPlan S`. -/
theorem initPlan_pos_of_pos {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : ∀ i j, 0 ≤ S i j)
    {i : Fin m} {j : Fin n} (hij : 0 < S i j) : 0 < initPlan S i j :=
  div_pos hij (lt_of_lt_of_le hij (Finset.single_le_sum (fun i' _ ↦ hS i' j) (Finset.mem_univ i)))

/-- Every entry of `initPlan S` is strictly positive when `S` is entrywise strictly positive. -/
theorem initPlan_pos {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : ∀ i j, 0 < S i j)
    (i : Fin m) (j : Fin n) : 0 < initPlan S i j :=
  initPlan_pos_of_pos (fun i' j' ↦ (hS i' j').le) (hS i j)

/-- For a nonnegative score matrix `S`, positivity of `initPlan S i j` is equivalent to positivity
of `S i j`. -/
theorem initPlan_pos_iff {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : ∀ i j, 0 ≤ S i j)
    (i : Fin m) (j : Fin n) : 0 < initPlan S i j ↔ 0 < S i j := by
  refine ⟨fun h ↦ ?_, initPlan_pos_of_pos hS⟩
  rcases (hS i j).eq_or_lt with heq | hlt
  · simp [initPlan_apply, ← heq] at h
  · exact hlt

/-- Each column of `initPlan S` sums to `1` whenever the corresponding column sum of `S` is
nonzero. -/
theorem sum_col_initPlan {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (hj : ∑ i, S i j ≠ 0) : ∑ i, initPlan S i j = 1 := by
  simp only [initPlan_apply, ← Finset.sum_div]
  exact div_self hj

end InitPlan

/-! ### Single-Set Sinkhorn Steps, Sequences, and Marginals -/

section SingleSetSinkhorn

/-- Row-normalization half-step of the Sinkhorn iteration with target row marginal `v` and
column weight vector `u`, leaving columns with `u j = 0` unchanged (per Appendix C.1). -/
def singleRowStep {m n : ℕ} (v : Fin m → ℝ) (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if u j = 0 then Γ i j else Γ i j * v i / ∑ j', Γ i j' * u j'

/-- Definitional unfolding of `singleRowStep`. -/
theorem singleRowStep_def {m n : ℕ} (v : Fin m → ℝ) (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) :
    singleRowStep v u Γ =
      Matrix.of fun i j ↦
        if u j = 0 then Γ i j else Γ i j * v i / ∑ j', Γ i j' * u j' := (rfl)

/-- Entrywise evaluation of `singleRowStep`. -/
@[simp]
theorem singleRowStep_apply {m n : ℕ} (v : Fin m → ℝ) (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    singleRowStep v u Γ i j =
      if u j = 0 then Γ i j else Γ i j * v i / ∑ j', Γ i j' * u j' := (rfl)

/-- Evaluation of `singleRowStep` on a column with `u j ≠ 0`. -/
theorem singleRowStep_apply_of_ne_zero {m n : ℕ} (v : Fin m → ℝ) (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) {j : Fin n} (hu : u j ≠ 0) :
    singleRowStep v u Γ i j = Γ i j * v i / ∑ j', Γ i j' * u j' := by simp [hu]

/-- Evaluation of `singleRowStep` on a column with `u j = 0`. -/
theorem singleRowStep_apply_of_zero {m n : ℕ} (v : Fin m → ℝ) (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) {j : Fin n} (hu : u j = 0) :
    singleRowStep v u Γ i j = Γ i j := by simp [hu]

/-- `singleRowStep` preserves entrywise nonnegativity. -/
theorem singleRowStep_nonneg {m n : ℕ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Γ : Matrix (Fin m) (Fin n) ℝ} (hΓ : ∀ i j, 0 ≤ Γ i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j) (i : Fin m) (j : Fin n) :
    0 ≤ singleRowStep v u Γ i j := by
  rw [singleRowStep_apply]; split_ifs
  · exact hΓ i j
  · exact div_nonneg (mul_nonneg (hΓ i j) (hv i))
      (Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hΓ i j') (hu j'))

/-- `singleRowStep` preserves entrywise strict positivity. -/
theorem singleRowStep_pos {m n : ℕ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Γ : Matrix (Fin m) (Fin n) ℝ} (hΓ : ∀ i j, 0 < Γ i j)
    (hv : ∀ i, 0 < v i) (hu : ∀ j, 0 < u j) (i : Fin m) (j : Fin n) :
    0 < singleRowStep v u Γ i j := by
  rw [singleRowStep_apply_of_ne_zero _ _ _ _ (hu j).ne']
  exact div_pos (mul_pos (hΓ i j) (hv i))
    (lt_of_lt_of_le (mul_pos (hΓ i j) (hu j))
      (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hΓ i j').le (hu j').le) (Finset.mem_univ j)))

/-- Column-normalization half-step of the Sinkhorn iteration with column weight vector `u`,
leaving columns with `u j = 0` unchanged. -/
def singleColStep {m n : ℕ} (u : Fin n → ℝ)
    (Γ' : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if u j = 0 then Γ' i j else Γ' i j * u j / ∑ i', Γ' i' j * u j

/-- Definitional unfolding of `singleColStep`. -/
theorem singleColStep_def {m n : ℕ} (u : Fin n → ℝ) (Γ' : Matrix (Fin m) (Fin n) ℝ) :
    singleColStep u Γ' =
      Matrix.of fun i j ↦
        if u j = 0 then Γ' i j else Γ' i j * u j / ∑ i', Γ' i' j * u j := (rfl)

/-- Entrywise evaluation of `singleColStep`. -/
@[simp]
theorem singleColStep_apply {m n : ℕ} (u : Fin n → ℝ) (Γ' : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    singleColStep u Γ' i j =
      if u j = 0 then Γ' i j else Γ' i j * u j / ∑ i', Γ' i' j * u j := (rfl)

/-- Evaluation of `singleColStep` on a column with `u j ≠ 0`. -/
theorem singleColStep_apply_of_ne_zero {m n : ℕ} (u : Fin n → ℝ)
    (Γ' : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) {j : Fin n} (hu : u j ≠ 0) :
    singleColStep u Γ' i j = Γ' i j * u j / ∑ i', Γ' i' j * u j := by simp [hu]

/-- Evaluation of `singleColStep` on a column with `u j = 0`. -/
theorem singleColStep_apply_of_zero {m n : ℕ} (u : Fin n → ℝ)
    (Γ' : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) {j : Fin n} (hu : u j = 0) :
    singleColStep u Γ' i j = Γ' i j := by simp [hu]

/-- On any column with `u j ≠ 0`, `singleColStep u Γ' i j` simplifies to
`Γ' i j / ∑ i', Γ' i' j`. -/
theorem singleColStep_apply_eq_div {m n : ℕ} (u : Fin n → ℝ)
    (Γ' : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) {j : Fin n} (hu : u j ≠ 0) :
    singleColStep u Γ' i j = Γ' i j / ∑ i', Γ' i' j := by
  rw [singleColStep_apply_of_ne_zero u Γ' i hu, ← Finset.sum_mul]
  exact mul_div_mul_right (Γ' i j) (∑ i', Γ' i' j) hu

/-- `singleColStep` preserves entrywise nonnegativity. -/
theorem singleColStep_nonneg {m n : ℕ} {u : Fin n → ℝ} {Γ' : Matrix (Fin m) (Fin n) ℝ}
    (hΓ' : ∀ i j, 0 ≤ Γ' i j) (hu : ∀ j, 0 ≤ u j) (i : Fin m) (j : Fin n) :
    0 ≤ singleColStep u Γ' i j := by
  rw [singleColStep_apply]; split_ifs
  · exact hΓ' i j
  · exact div_nonneg (mul_nonneg (hΓ' i j) (hu j))
      (Finset.sum_nonneg fun i' _ ↦ mul_nonneg (hΓ' i' j) (hu j))

/-- `singleColStep` preserves entrywise strict positivity when `u` is nonnegative. -/
theorem singleColStep_pos {m n : ℕ} {u : Fin n → ℝ} {Γ' : Matrix (Fin m) (Fin n) ℝ}
    (hΓ' : ∀ i j, 0 < Γ' i j) (hu : ∀ j, 0 ≤ u j) (i : Fin m) (j : Fin n) :
    0 < singleColStep u Γ' i j := by
  rw [singleColStep_apply]
  split_ifs with h0
  · exact hΓ' i j
  · have huj : 0 < u j := lt_of_le_of_ne (hu j) (Ne.symm h0)
    exact div_pos (mul_pos (hΓ' i j) huj)
      (lt_of_lt_of_le (mul_pos (hΓ' i j) huj)
        (Finset.single_le_sum (fun i' _ ↦ mul_nonneg (hΓ' i' j).le huj.le) (Finset.mem_univ i)))

/-- Column `j` of `singleColStep u Γ'` sums to `1` whenever `u j ≠ 0` and the weighted column sum
`∑ i, Γ' i j * u j` is nonzero. -/
theorem sum_col_singleColStep {m n : ℕ} {u : Fin n → ℝ} {Γ' : Matrix (Fin m) (Fin n) ℝ}
    {j : Fin n} (hu : u j ≠ 0) (hcol : ∑ i, Γ' i j * u j ≠ 0) :
    ∑ i, singleColStep u Γ' i j = 1 := by
  simp only [singleColStep_apply_of_ne_zero u Γ' _ hu, ← Finset.sum_div]
  exact div_self hcol

/-- Full-step iterate sequence `Γ^{(t)}` of the single-set Sinkhorn algorithm. -/
def singleSinkhornSeq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ :=
  Nat.rec (initPlan S) fun _ Γ ↦ singleColStep u (singleRowStep v u Γ)

/-- Definitional unfolding of `singleSinkhornSeq`. -/
theorem singleSinkhornSeq_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) :
    singleSinkhornSeq S v u =
      Nat.rec (initPlan S) fun _ Γ ↦ singleColStep u (singleRowStep v u Γ) := (rfl)

/-- Initial iterate of `singleSinkhornSeq` at `t = 0`. -/
@[simp]
theorem singleSinkhornSeq_zero {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) :
    singleSinkhornSeq S v u 0 = initPlan S := (rfl)

/-- Recursive step of `singleSinkhornSeq` from `t` to `t + 1`. -/
@[simp]
theorem singleSinkhornSeq_succ {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) :
    singleSinkhornSeq S v u (t + 1) =
      singleColStep u (singleRowStep v u (singleSinkhornSeq S v u t)) := (rfl)

/-- Half-step iterate sequence `Γ'^{(t)}` of the single-set Sinkhorn algorithm after row
normalization. -/
def singleSinkhornHalfSeq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  singleRowStep v u (singleSinkhornSeq S v u t)

/-- Definitional unfolding of `singleSinkhornHalfSeq`. -/
theorem singleSinkhornHalfSeq_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) :
    singleSinkhornHalfSeq S v u =
      fun t ↦ singleRowStep v u (singleSinkhornSeq S v u t) := (rfl)

/-- Evaluation of `singleSinkhornHalfSeq` at step `t`. -/
@[simp]
theorem singleSinkhornHalfSeq_eq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) :
    singleSinkhornHalfSeq S v u t = singleRowStep v u (singleSinkhornSeq S v u t) := (rfl)

/-- Row marginal achieved by a proportion matrix `Γ` weighted by column masses `u`. -/
def achievedRowMarginal {m n : ℕ} (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  ∑ j, Γ i j * u j

/-- Definitional unfolding of `achievedRowMarginal`. -/
theorem achievedRowMarginal_def {m n : ℕ} (u : Fin n → ℝ) (Γ : Matrix (Fin m) (Fin n) ℝ) :
    achievedRowMarginal u Γ = fun i ↦ ∑ j, Γ i j * u j := (rfl)

/-- Entrywise evaluation of `achievedRowMarginal`. -/
@[simp]
theorem achievedRowMarginal_apply {m n : ℕ} (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    achievedRowMarginal u Γ i = ∑ j, Γ i j * u j := (rfl)

/-- `achievedRowMarginal` is entrywise nonnegative when `Γ` and `u` are nonnegative. -/
theorem achievedRowMarginal_nonneg {m n : ℕ} {u : Fin n → ℝ} {Γ : Matrix (Fin m) (Fin n) ℝ}
    (hΓ : ∀ i j, 0 ≤ Γ i j) (hu : ∀ j, 0 ≤ u j) (i : Fin m) :
    0 ≤ achievedRowMarginal u Γ i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΓ i j) (hu j)

/-- Total mass of `achievedRowMarginal u Γ` equals `totalMass u` when every column of `Γ` sums
to `1`. -/
theorem totalMass_achievedRowMarginal {m n : ℕ} {u : Fin n → ℝ}
    {Γ : Matrix (Fin m) (Fin n) ℝ} (hcol : ∀ j, ∑ i, Γ i j = 1) :
    totalMass (achievedRowMarginal u Γ) = totalMass u := by
  simp only [totalMass_apply, achievedRowMarginal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, hcol j, one_mul]

/-- A row-normalization step `singleRowStep v u Γ` achieves exact row marginal `v i` whenever
`achievedRowMarginal u Γ i ≠ 0`. -/
theorem achievedRowMarginal_singleRowStep {m n : ℕ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Γ : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} (hden : achievedRowMarginal u Γ i ≠ 0) :
    achievedRowMarginal u (singleRowStep v u Γ) i = v i := by
  simp only [achievedRowMarginal_apply, singleRowStep_apply] at hden ⊢
  have hmul : ∀ j, (if u j = 0 then Γ i j else Γ i j * v i / ∑ j', Γ i j' * u j') * u j =
      v i * (Γ i j * u j) / ∑ j', Γ i j' * u j' := fun j ↦ by
    split_ifs with hu
    · simp [hu]
    · rw [div_mul_eq_mul_div]
      ring
  simp_rw [hmul, ← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ (v i) hden

/-- Column marginal achieved by a proportion matrix `Γ'` weighted by column masses `u`. -/
def achievedColMarginal {m n : ℕ} (u : Fin n → ℝ)
    (Γ' : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i, Γ' i j * u j

/-- Definitional unfolding of `achievedColMarginal`. -/
theorem achievedColMarginal_def {m n : ℕ} (u : Fin n → ℝ) (Γ' : Matrix (Fin m) (Fin n) ℝ) :
    achievedColMarginal u Γ' = fun j ↦ ∑ i, Γ' i j * u j := (rfl)

/-- Entrywise evaluation of `achievedColMarginal`. -/
@[simp]
theorem achievedColMarginal_apply {m n : ℕ} (u : Fin n → ℝ)
    (Γ' : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    achievedColMarginal u Γ' j = ∑ i, Γ' i j * u j := (rfl)

/-- `achievedColMarginal` is entrywise nonnegative when `Γ'` and `u` are nonnegative. -/
theorem achievedColMarginal_nonneg {m n : ℕ} {u : Fin n → ℝ} {Γ' : Matrix (Fin m) (Fin n) ℝ}
    (hΓ' : ∀ i j, 0 ≤ Γ' i j) (hu : ∀ j, 0 ≤ u j) (j : Fin n) :
    0 ≤ achievedColMarginal u Γ' j :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΓ' i j) (hu j)

/-- A column-normalization step `singleColStep u Γ'` achieves exact column marginal `u j` whenever
column `j` of `Γ'` has nonzero sum. -/
theorem achievedColMarginal_singleColStep {m n : ℕ} {u : Fin n → ℝ}
    {Γ' : Matrix (Fin m) (Fin n) ℝ} {j : Fin n} (hcol : ∑ i, Γ' i j ≠ 0) :
    achievedColMarginal u (singleColStep u Γ') j = u j := by
  by_cases hu : u j = 0
  · simp [achievedColMarginal_apply, hu]
  · simp only [achievedColMarginal_apply, singleColStep_apply_of_ne_zero u Γ' _ hu]
    have hden : ∑ i', Γ' i' j * u j ≠ 0 := by
      rw [← Finset.sum_mul]
      exact mul_ne_zero hcol hu
    have hmul : ∀ i, (Γ' i j * u j / ∑ i', Γ' i' j * u j) * u j =
        u j * (Γ' i j * u j) / ∑ i', Γ' i' j * u j := fun i ↦ by
      rw [div_mul_eq_mul_div]
      ring
    simp_rw [hmul, ← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ (u j) hden

/-- `L₁` distance between target and achieved marginal vectors. -/
def marginalL1Error {r : ℕ} (target actual : Fin r → ℝ) : ℝ :=
  ∑ i, |actual i - target i|

/-- Definitional unfolding of `marginalL1Error`. -/
theorem marginalL1Error_def {r : ℕ} (target actual : Fin r → ℝ) :
    marginalL1Error target actual = ∑ i, |actual i - target i| := (rfl)

/-- Entrywise evaluation of `marginalL1Error`. -/
@[simp]
theorem marginalL1Error_apply {r : ℕ} (target actual : Fin r → ℝ) :
    marginalL1Error target actual = ∑ i, |actual i - target i| := (rfl)

/-- `marginalL1Error` is always nonnegative. -/
theorem marginalL1Error_nonneg {r : ℕ} (target actual : Fin r → ℝ) :
    0 ≤ marginalL1Error target actual :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `marginalL1Error` is symmetric in its two vector arguments. -/
theorem marginalL1Error_comm {r : ℕ} (target actual : Fin r → ℝ) :
    marginalL1Error target actual = marginalL1Error actual target :=
  Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- `marginalL1Error` vanishes on identical vectors. -/
theorem marginalL1Error_self {r : ℕ} (target : Fin r → ℝ) :
    marginalL1Error target target = 0 := by
  simp [marginalL1Error_apply]

/-- `marginalL1Error` vanishes if and only if the actual and target vectors agree entrywise. -/
theorem marginalL1Error_eq_zero_iff {r : ℕ} (target actual : Fin r → ℝ) :
    marginalL1Error target actual = 0 ↔ actual = target := by
  rw [marginalL1Error_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero, funext_iff]

/-- Row-marginal `L₁` error of `singleSinkhornSeq S v u t`. -/
def singleRowL1Error {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) : ℝ :=
  marginalL1Error v (achievedRowMarginal u (singleSinkhornSeq S v u t))

/-- Definitional unfolding of `singleRowL1Error`. -/
theorem singleRowL1Error_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) :
    singleRowL1Error S v u t =
      marginalL1Error v (achievedRowMarginal u (singleSinkhornSeq S v u t)) := (rfl)

/-- Evaluation of `singleRowL1Error`. -/
@[simp]
theorem singleRowL1Error_apply {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) :
    singleRowL1Error S v u t =
      marginalL1Error v (achievedRowMarginal u (singleSinkhornSeq S v u t)) := (rfl)

/-- Column-marginal `L₁` error of `singleSinkhornHalfSeq S v u t`. -/
def singleColL1Error {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) : ℝ :=
  marginalL1Error u (achievedColMarginal u (singleSinkhornHalfSeq S v u t))

/-- Definitional unfolding of `singleColL1Error`. -/
theorem singleColL1Error_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) :
    singleColL1Error S v u t =
      marginalL1Error u (achievedColMarginal u (singleSinkhornHalfSeq S v u t)) := (rfl)

/-- Evaluation of `singleColL1Error`. -/
@[simp]
theorem singleColL1Error_apply {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) :
    singleColL1Error S v u t =
      marginalL1Error u (achievedColMarginal u (singleSinkhornHalfSeq S v u t)) := (rfl)

end SingleSetSinkhorn

/-! ### Multi-Set Sinkhorn Algorithm and Feasible Plans -/

section MultiSetSinkhorn

/-- Mass-balance condition requiring each marginal pair `(U η, V η)` to have equal total mass. -/
def IsBalancedMarginals {m n k : ℕ} (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) : Prop :=
  ∀ η : Fin k, totalMass (V η) = totalMass (U η)

/-- Definitional unfolding of `IsBalancedMarginals`. -/
theorem isBalancedMarginals_def {m n k : ℕ} (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) :
    IsBalancedMarginals U V = ∀ η : Fin k, totalMass (V η) = totalMass (U η) := (rfl)

/-- Logical equivalence unfolding `IsBalancedMarginals`. -/
@[simp]
theorem isBalancedMarginals_iff {m n k : ℕ} (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) :
    IsBalancedMarginals U V ↔ ∀ η : Fin k, totalMass (V η) = totalMass (U η) := Iff.rfl

/-- Feasibility of a column-stochastic proportion matrix `Z` for `k` marginal pairs `(U η, V η)`. -/
def IsFeasiblePlan {m n k : ℕ} (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ Z i j) ∧ (∀ j, ∑ i, Z i j = 1) ∧ (∀ η i, ∑ j, Z i j * U η j = V η i)

/-- Definitional unfolding of `IsFeasiblePlan`. -/
theorem isFeasiblePlan_def {m n k : ℕ} (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    IsFeasiblePlan U V Z =
      ((∀ i j, 0 ≤ Z i j) ∧ (∀ j, ∑ i, Z i j = 1) ∧ (∀ η i, ∑ j, Z i j * U η j = V η i)) := (rfl)

/-- Logical equivalence unfolding `IsFeasiblePlan`. -/
@[simp]
theorem isFeasiblePlan_iff {m n k : ℕ} (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    IsFeasiblePlan U V Z ↔
      (∀ i j, 0 ≤ Z i j) ∧ (∀ j, ∑ i, Z i j = 1) ∧ (∀ η i, ∑ j, Z i j * U η j = V η i) := Iff.rfl

/-- A feasible plan automatically satisfies every weighted column-marginal constraint. -/
theorem IsFeasiblePlan.col_marginal_eq {m n k : ℕ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : IsFeasiblePlan U V Z)
    (η : Fin k) (j : Fin n) : ∑ i, Z i j * U η j = U η j := by
  rw [← Finset.sum_mul, hZ.2.1 j, one_mul]

/-- Every entry of a feasible plan lies in `[0, 1]`. -/
theorem IsFeasiblePlan.le_one {m n k : ℕ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : IsFeasiblePlan U V Z) (i : Fin m) (j : Fin n) :
    Z i j ≤ 1 := by
  calc Z i j ≤ ∑ i', Z i' j := Finset.single_le_sum (fun i' _ ↦ hZ.1 i' j) (Finset.mem_univ i)
    _ = 1 := hZ.2.1 j

/-- Existence of a feasible plan implies that all marginal pairs `(U η, V η)` are balanced. -/
theorem IsFeasiblePlan.balanced {m n k : ℕ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : IsFeasiblePlan U V Z) :
    IsBalancedMarginals U V := by
  intro η
  simp only [totalMass_apply]
  calc ∑ i, V η i = ∑ i, ∑ j, Z i j * U η j := Finset.sum_congr rfl fun i _ ↦ (hZ.2.2 η i).symm
    _ = ∑ j, ∑ i, Z i j * U η j := Finset.sum_comm
    _ = ∑ j, U η j := Finset.sum_congr rfl fun j _ ↦ hZ.col_marginal_eq η j

/-- For each `η`, the induced transport plan `Z i j * U η j` has marginals `(V η, U η)`. -/
theorem IsFeasiblePlan.hasMarginals {m n k : ℕ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : IsFeasiblePlan U V Z)
    (η : Fin k) :
    Matrix.HasMarginals (Matrix.of fun i j ↦ Z i j * U η j) (V η) (U η) :=
  (Matrix.hasMarginals_def _ _ _).mpr ⟨fun i ↦ hZ.2.2 η i, fun j ↦ hZ.col_marginal_eq η j⟩

/-- Cyclic marginal-set index `t mod k` in `Fin k` for `k ≠ 0`. -/
def cyclicIdx (k : ℕ) [NeZero k] (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt t (NeZero.pos k)⟩

/-- Definitional unfolding of `cyclicIdx`. -/
theorem cyclicIdx_def (k : ℕ) [NeZero k] (t : ℕ) :
    cyclicIdx k t = ⟨t % k, Nat.mod_lt t (NeZero.pos k)⟩ := (rfl)

/-- Underlying natural-number value of `cyclicIdx k t`. -/
@[simp]
theorem cyclicIdx_val (k : ℕ) [NeZero k] (t : ℕ) : (cyclicIdx k t).val = t % k := (rfl)

/-- For `k = 1`, `cyclicIdx 1 t` is always `0`. -/
@[simp]
theorem cyclicIdx_one (t : ℕ) : cyclicIdx 1 t = 0 := by
  ext
  simp

/-- Shifting the step counter by `k` leaves `cyclicIdx k` unchanged. -/
theorem cyclicIdx_add_k (k : ℕ) [NeZero k] (t : ℕ) : cyclicIdx k (t + k) = cyclicIdx k t := by
  ext
  simp [Nat.add_mod_right]

/-- Shifting the step counter by a multiple of `k` leaves `cyclicIdx k` unchanged. -/
theorem cyclicIdx_add_mul_k (k : ℕ) [NeZero k] (t q : ℕ) :
    cyclicIdx k (t + q * k) = cyclicIdx k t := by
  ext
  simp [Nat.add_mul_mod_self_right]

/-- Full-step iterate sequence `Γ^{(t)}` of the multi-set Sinkhorn algorithm. -/
def multiSinkhornSeq {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ :=
  Nat.rec (initPlan S) fun t Γ ↦
    singleColStep (U (cyclicIdx k t)) (singleRowStep (V (cyclicIdx k t)) (U (cyclicIdx k t)) Γ)

/-- Definitional unfolding of `multiSinkhornSeq`. -/
theorem multiSinkhornSeq_def {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) :
    multiSinkhornSeq S U V =
      Nat.rec (initPlan S) fun t Γ ↦
        singleColStep (U (cyclicIdx k t))
          (singleRowStep (V (cyclicIdx k t)) (U (cyclicIdx k t)) Γ) := (rfl)

/-- Initial iterate of `multiSinkhornSeq` at `t = 0`. -/
@[simp]
theorem multiSinkhornSeq_zero {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) :
    multiSinkhornSeq S U V 0 = initPlan S := (rfl)

/-- Recursive step of `multiSinkhornSeq` from `t` to `t + 1`. -/
@[simp]
theorem multiSinkhornSeq_succ {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) (t : ℕ) :
    multiSinkhornSeq S U V (t + 1) =
      singleColStep (U (cyclicIdx k t))
        (singleRowStep (V (cyclicIdx k t)) (U (cyclicIdx k t)) (multiSinkhornSeq S U V t)) := (rfl)

/-- Half-step iterate sequence `Γ'^{(t)}` of the multi-set Sinkhorn algorithm after row
normalization at marginal set `cyclicIdx k t`. -/
def multiSinkhornHalfSeq {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) (t : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  singleRowStep (V (cyclicIdx k t)) (U (cyclicIdx k t)) (multiSinkhornSeq S U V t)

/-- Definitional unfolding of `multiSinkhornHalfSeq`. -/
theorem multiSinkhornHalfSeq_def {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) :
    multiSinkhornHalfSeq S U V =
      fun t ↦ singleRowStep (V (cyclicIdx k t)) (U (cyclicIdx k t))
        (multiSinkhornSeq S U V t) := (rfl)

/-- Evaluation of `multiSinkhornHalfSeq` at step `t`. -/
@[simp]
theorem multiSinkhornHalfSeq_eq {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) (t : ℕ) :
    multiSinkhornHalfSeq S U V t =
      singleRowStep (V (cyclicIdx k t)) (U (cyclicIdx k t)) (multiSinkhornSeq S U V t) := (rfl)

/-- Relation between `multiSinkhornSeq S U V (t + 1)` and `multiSinkhornHalfSeq S U V t`. -/
theorem multiSinkhornSeq_succ_eq_half {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) (t : ℕ) :
    multiSinkhornSeq S U V (t + 1) =
      singleColStep (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t) := (rfl)

/-- For `k = 1`, `multiSinkhornSeq` reduces identically to `singleSinkhornSeq`. -/
theorem multiSinkhornSeq_one_eq_single {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin 1 → Fin n → ℝ) (V : Fin 1 → Fin m → ℝ) (t : ℕ) :
    multiSinkhornSeq S U V t = singleSinkhornSeq S (V 0) (U 0) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- For `k = 1`, `multiSinkhornHalfSeq` reduces identically to `singleSinkhornHalfSeq`. -/
theorem multiSinkhornHalfSeq_one_eq_single {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin 1 → Fin n → ℝ) (V : Fin 1 → Fin m → ℝ) (t : ℕ) :
    multiSinkhornHalfSeq S U V t = singleSinkhornHalfSeq S (V 0) (U 0) t := by
  rw [multiSinkhornHalfSeq_eq, singleSinkhornHalfSeq_eq, cyclicIdx_one,
    multiSinkhornSeq_one_eq_single]

/-- Active row-marginal `L₁` error of `multiSinkhornSeq S U V t` at marginal index
`cyclicIdx k t`. -/
def multiRowL1Error {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) (t : ℕ) : ℝ :=
  marginalL1Error (V (cyclicIdx k t))
    (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))

/-- Definitional unfolding of `multiRowL1Error`. -/
theorem multiRowL1Error_def {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) (t : ℕ) :
    multiRowL1Error S U V t =
      marginalL1Error (V (cyclicIdx k t))
        (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t)) := (rfl)

/-- Evaluation of `multiRowL1Error`. -/
@[simp]
theorem multiRowL1Error_apply {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) (t : ℕ) :
    multiRowL1Error S U V t =
      marginalL1Error (V (cyclicIdx k t))
        (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t)) := (rfl)

/-- For `k = 1`, `multiRowL1Error` coincides with `singleRowL1Error`. -/
theorem multiRowL1Error_one_eq_single {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin 1 → Fin n → ℝ) (V : Fin 1 → Fin m → ℝ) (t : ℕ) :
    multiRowL1Error S U V t = singleRowL1Error S (V 0) (U 0) t := by
  rw [multiRowL1Error_apply, singleRowL1Error_apply, cyclicIdx_one,
    multiSinkhornSeq_one_eq_single]

/-- Active column-marginal `L₁` error of `multiSinkhornHalfSeq S U V t` at marginal index
`cyclicIdx k t`. -/
def multiColL1Error {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) (t : ℕ) : ℝ :=
  marginalL1Error (U (cyclicIdx k t))
    (achievedColMarginal (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t))

/-- Definitional unfolding of `multiColL1Error`. -/
theorem multiColL1Error_def {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) (t : ℕ) :
    multiColL1Error S U V t =
      marginalL1Error (U (cyclicIdx k t))
        (achievedColMarginal (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t)) := (rfl)

/-- Evaluation of `multiColL1Error`. -/
@[simp]
theorem multiColL1Error_apply {m n k : ℕ} [NeZero k] (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ) (t : ℕ) :
    multiColL1Error S U V t =
      marginalL1Error (U (cyclicIdx k t))
        (achievedColMarginal (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t)) := (rfl)

/-- For `k = 1`, `multiColL1Error` coincides with `singleColL1Error`. -/
theorem multiColL1Error_one_eq_single {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin 1 → Fin n → ℝ) (V : Fin 1 → Fin m → ℝ) (t : ℕ) :
    multiColL1Error S U V t = singleColL1Error S (V 0) (U 0) t := by
  rw [multiColL1Error_apply, singleColL1Error_apply, cyclicIdx_one,
    multiSinkhornHalfSeq_one_eq_single]

end MultiSetSinkhorn

/-! ### Kullback–Leibler Divergences and Score-Matrix Parameters -/

section KLAndScoreParams

/-- Vector Kullback–Leibler divergence `∑ i, p i * log (p i / q i)` using natural logarithms. -/
def vecKLDiv {r : ℕ} (p q : Fin r → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

/-- Definitional unfolding of `vecKLDiv`. -/
theorem vecKLDiv_def {r : ℕ} (p q : Fin r → ℝ) :
    vecKLDiv p q = ∑ i, p i * Real.log (p i / q i) := (rfl)

/-- Evaluation of `vecKLDiv`. -/
@[simp]
theorem vecKLDiv_apply {r : ℕ} (p q : Fin r → ℝ) :
    vecKLDiv p q = ∑ i, p i * Real.log (p i / q i) := (rfl)

/-- Gibbs' inequality for `vecKLDiv` on nonnegative vectors `p` and positive vectors `q` of
equal total mass. -/
theorem vecKLDiv_nonneg {r : ℕ} {p q : Fin r → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hmass : totalMass p = totalMass q) : 0 ≤ vecKLDiv p q := by
  have hterm : ∀ i : Fin r, p i - q i ≤ p i * Real.log (p i / q i) := fun i ↦ by
    rcases (hp i).eq_or_lt with h0 | hpos
    · simp [← h0, (hq i).le]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq i) hpos)
      have hneg : -(Real.log (q i / p i)) = Real.log (p i / q i) := by
        rw [← Real.log_inv, inv_div]
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hpos.le
      rw [hneg] at hmul
      have hrhs : p i * -(q i / p i - 1) = p i - q i := by
        field_simp [hpos.ne']
        ring
      linarith
  have hsum : ∑ i, (p i - q i) ≤ vecKLDiv p q := Finset.sum_le_sum fun i _ ↦ hterm i
  rw [Finset.sum_sub_distrib, ← totalMass_apply, ← totalMass_apply, hmass, sub_self] at hsum
  exact hsum

/-- Weighted matrix Kullback–Leibler divergence `(1 / totalMass u) * ∑ i, ∑ j, Z i j * u j *
log (Z i j / Γ i j)` between a feasible plan `Z` and an iterate `Γ`. -/
def matrixKLDiv {m n : ℕ} (Z Γ : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  (1 / totalMass u) * ∑ i, ∑ j, Z i j * u j * Real.log (Z i j / Γ i j)

/-- Definitional unfolding of `matrixKLDiv`. -/
theorem matrixKLDiv_def {m n : ℕ} (Z Γ : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) :
    matrixKLDiv Z Γ u =
      (1 / totalMass u) * ∑ i, ∑ j, Z i j * u j * Real.log (Z i j / Γ i j) := (rfl)

/-- Evaluation of `matrixKLDiv`. -/
@[simp]
theorem matrixKLDiv_apply {m n : ℕ} (Z Γ : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) :
    matrixKLDiv Z Γ u =
      (1 / totalMass u) * ∑ i, ∑ j, Z i j * u j * Real.log (Z i j / Γ i j) := (rfl)

/-- Columnwise decomposition of `matrixKLDiv` as a convex combination of column vector KL
divergences weighted by `normProb u`. -/
theorem matrixKLDiv_eq_sum_normProb_vecKLDiv {m n : ℕ} (Z Γ : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) :
    matrixKLDiv Z Γ u =
      ∑ j, normProb u j * vecKLDiv (fun i ↦ Z i j) (fun i ↦ Γ i j) := by
  rw [matrixKLDiv_apply, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [normProb_apply, vecKLDiv_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegativity of `matrixKLDiv Z Γ u` when `Z` is nonnegative, `Γ` is strictly positive, `u`
is nonnegative, and corresponding columns of `Z` and `Γ` have equal sum. -/
theorem matrixKLDiv_nonneg {m n : ℕ} {Z Γ : Matrix (Fin m) (Fin n) ℝ} {u : Fin n → ℝ}
    (hZ : ∀ i j, 0 ≤ Z i j) (hΓ : ∀ i j, 0 < Γ i j) (hu : ∀ j, 0 ≤ u j)
    (hcol : ∀ j, ∑ i, Z i j = ∑ i, Γ i j) : 0 ≤ matrixKLDiv Z Γ u := by
  rw [matrixKLDiv_eq_sum_normProb_vecKLDiv]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (normProb_nonneg hu j)
    (vecKLDiv_nonneg (fun i ↦ hZ i j) (fun i ↦ hΓ i j) (hcol j))

/-- Number of strictly positive entries in column `j` of score matrix `S`. -/
def colSupportCount {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ 0 < S i j).card

/-- Definitional unfolding of `colSupportCount`. -/
theorem colSupportCount_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colSupportCount S j = (Finset.univ.filter fun i : Fin m ↦ 0 < S i j).card := (rfl)

/-- Evaluation of `colSupportCount`. -/
@[simp]
theorem colSupportCount_apply {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colSupportCount S j = (Finset.univ.filter fun i : Fin m ↦ 0 < S i j).card := (rfl)

/-- Every column support count is at most `m`. -/
theorem colSupportCount_le {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colSupportCount S j ≤ m := by
  simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ 0 < S i j)

/-- A column containing a positive entry has support count at least `1`. -/
theorem one_le_colSupportCount {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n}
    (hij : 0 < S i j) : 1 ≤ colSupportCount S j :=
  Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩⟩

/-- Maximum column support size `Δ = max_j |{i : S_{i,j} > 0}|`. -/
def maxColSupport {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  Finset.univ.sup (colSupportCount S)

/-- Definitional unfolding of `maxColSupport`. -/
theorem maxColSupport_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    maxColSupport S = Finset.univ.sup (colSupportCount S) := (rfl)

/-- Evaluation of `maxColSupport`. -/
@[simp]
theorem maxColSupport_apply {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    maxColSupport S = Finset.univ.sup (colSupportCount S) := (rfl)

/-- Every column's support count is bounded above by `maxColSupport S`. -/
theorem colSupportCount_le_maxColSupport {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colSupportCount S j ≤ maxColSupport S :=
  Finset.le_sup (f := colSupportCount S) (Finset.mem_univ j)

/-- If `S` has at least one strictly positive entry, then `1 ≤ maxColSupport S`. -/
theorem one_le_maxColSupport_of_exists_pos {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hex : ∃ i j, 0 < S i j) : 1 ≤ maxColSupport S := by
  obtain ⟨i, j, hij⟩ := hex
  exact (one_le_colSupportCount hij).trans (colSupportCount_le_maxColSupport S j)

/-- If every column of `S` has at least one strictly positive entry (with `n ≠ 0`), then
`1 ≤ maxColSupport S`. -/
theorem one_le_maxColSupport {m n : ℕ} [NeZero n] {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ j, ∃ i, 0 < S i j) : 1 ≤ maxColSupport S := by
  obtain ⟨i, hi⟩ := hS ⟨0, NeZero.pos n⟩
  exact one_le_maxColSupport_of_exists_pos ⟨i, ⟨0, NeZero.pos n⟩, hi⟩

/-- Maximum entry `max_{i,j} S_{i,j}` of a nonempty score matrix `S`. -/
def maxScore {m n : ℕ} [NeZero m] [NeZero n] (S : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos n⟩), Finset.mem_univ _⟩
    fun p : Fin m × Fin n ↦ S p.1 p.2

/-- Definitional unfolding of `maxScore`. -/
theorem maxScore_def {m n : ℕ} [NeZero m] [NeZero n] (S : Matrix (Fin m) (Fin n) ℝ) :
    maxScore S =
      Finset.univ.sup' ⟨(⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos n⟩), Finset.mem_univ _⟩
        fun p : Fin m × Fin n ↦ S p.1 p.2 := (rfl)

/-- Every entry of `S` is at most `maxScore S`. -/
theorem le_maxScore {m n : ℕ} [NeZero m] [NeZero n] (S : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : S i j ≤ maxScore S :=
  Finset.le_sup' (fun p : Fin m × Fin n ↦ S p.1 p.2) (Finset.mem_univ (i, j))

/-- `maxScore S` is at most any uniform upper bound on all entries of `S`. -/
theorem maxScore_le {m n : ℕ} [NeZero m] [NeZero n] {S : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hc : ∀ i j, S i j ≤ c) : maxScore S ≤ c :=
  Finset.sup'_le _ _ fun p _ ↦ hc p.1 p.2

/-- If `S` has a positive entry, then `maxScore S` is strictly positive. -/
theorem maxScore_pos_of_pos {m n : ℕ} [NeZero m] [NeZero n] {S : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin m} {j : Fin n} (hij : 0 < S i j) : 0 < maxScore S :=
  lt_of_lt_of_le hij (le_maxScore S i j)

/-- Infimum over all strictly positive entries of `S`, defaulting to `0` when `S` has no
positive entries. -/
def minPosScore {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf {x : ℝ | ∃ i j, 0 < S i j ∧ S i j = x}

/-- Definitional unfolding of `minPosScore`. -/
theorem minPosScore_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    minPosScore S = sInf {x : ℝ | ∃ i j, 0 < S i j ∧ S i j = x} := (rfl)

private lemma posScoreSet_bddBelow {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    BddBelow {x : ℝ | ∃ i j, 0 < S i j ∧ S i j = x} :=
  ⟨0, by rintro x ⟨i, j, hij, rfl⟩; exact hij.le⟩

/-- When `S` has no strictly positive entries, `minPosScore S = 0`. -/
theorem minPosScore_eq_zero_of_nonpos {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, S i j ≤ 0) : minPosScore S = 0 := by
  have hemp : {x : ℝ | ∃ i j, 0 < S i j ∧ S i j = x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro i j hij
    exact absurd hij (not_lt.mpr (hS i j))
  rw [minPosScore_def, hemp, Real.sInf_empty]

/-- `minPosScore S` is always nonnegative. -/
theorem minPosScore_nonneg {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ minPosScore S := by
  rw [minPosScore_def]
  exact Real.sInf_nonneg fun x ⟨i, j, hij, hx⟩ ↦ hx ▸ hij.le

/-- Every strictly positive entry of `S` bounds `minPosScore S` from above. -/
theorem minPosScore_le {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n}
    (hij : 0 < S i j) : minPosScore S ≤ S i j :=
  csInf_le (posScoreSet_bddBelow S) ⟨i, j, hij, rfl⟩

/-- Any uniform lower bound on the positive entries of `S` bounds `minPosScore S` from below
when `S` has at least one positive entry. -/
theorem le_minPosScore {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hex : ∃ i j, 0 < S i j) (hc : ∀ i j, 0 < S i j → c ≤ S i j) : c ≤ minPosScore S := by
  obtain ⟨i₀, j₀, h₀⟩ := hex
  exact le_csInf ⟨S i₀ j₀, i₀, j₀, h₀, rfl⟩ fun x ⟨i, j, hij, hx⟩ ↦ hx ▸ hc i j hij

/-- When `S` has at least one strictly positive entry, `minPosScore S` is attained by some
positive entry of `S`. -/
theorem exists_eq_minPosScore {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hex : ∃ i j, 0 < S i j) : ∃ i j, 0 < S i j ∧ S i j = minPosScore S := by
  classical
  let s : Finset (Fin m × Fin n) := Finset.univ.filter fun p ↦ 0 < S p.1 p.2
  obtain ⟨i₀, j₀, h₀⟩ := hex
  have hs : s.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨⟨i₁, j₁⟩, hp₁, hmin⟩ := Finset.exists_mem_eq_inf' hs fun p : Fin m × Fin n ↦ S p.1 p.2
  dsimp only at hmin
  have h₁ : 0 < S i₁ j₁ := (Finset.mem_filter.mp hp₁).2
  have hle : minPosScore S ≤ S i₁ j₁ := minPosScore_le h₁
  have hge : S i₁ j₁ ≤ minPosScore S := by
    rw [← hmin]
    exact le_minPosScore ⟨i₀, j₀, h₀⟩ fun i j hij ↦
      Finset.inf'_le (fun p : Fin m × Fin n ↦ S p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  exact ⟨i₁, j₁, h₁, le_antisymm hge hle⟩

/-- When `S` has at least one strictly positive entry, `minPosScore S` is strictly positive. -/
theorem minPosScore_pos {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hex : ∃ i j, 0 < S i j) :
    0 < minPosScore S := by
  obtain ⟨i, j, hij, heq⟩ := exists_eq_minPosScore hex
  rwa [← heq]

/-- Score dynamic-range ratio `α = minPosScore S / maxScore S`. -/
def scoreRatio {m n : ℕ} [NeZero m] [NeZero n] (S : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  minPosScore S / maxScore S

/-- Definitional unfolding of `scoreRatio`. -/
theorem scoreRatio_def {m n : ℕ} [NeZero m] [NeZero n] (S : Matrix (Fin m) (Fin n) ℝ) :
    scoreRatio S = minPosScore S / maxScore S := (rfl)

/-- Evaluation of `scoreRatio`. -/
@[simp]
theorem scoreRatio_apply {m n : ℕ} [NeZero m] [NeZero n] (S : Matrix (Fin m) (Fin n) ℝ) :
    scoreRatio S = minPosScore S / maxScore S := (rfl)

/-- `scoreRatio S` is strictly positive whenever `S` has at least one strictly positive entry. -/
theorem scoreRatio_pos {m n : ℕ} [NeZero m] [NeZero n] {S : Matrix (Fin m) (Fin n) ℝ}
    (hex : ∃ i j, 0 < S i j) : 0 < scoreRatio S := by
  obtain ⟨i, j, hij⟩ := hex
  exact div_pos (minPosScore_pos ⟨i, j, hij⟩) (maxScore_pos_of_pos hij)

/-- `scoreRatio S` is always at most `1`. -/
theorem scoreRatio_le_one {m n : ℕ} [NeZero m] [NeZero n] (S : Matrix (Fin m) (Fin n) ℝ) :
    scoreRatio S ≤ 1 := by
  by_cases hex : ∃ i j, 0 < S i j
  · obtain ⟨i, j, hij, heq⟩ := exists_eq_minPosScore hex
    rw [scoreRatio_apply, ← heq]
    exact div_le_one_of_le₀ (le_maxScore S i j) (maxScore_pos_of_pos hij).le
  · push Not at hex
    rw [scoreRatio_apply, minPosScore_eq_zero_of_nonpos hex, zero_div]
    exact zero_le_one

/-- Lower bound `α / Δ ≤ Γ^{(0)}_{i,j}` on every strictly positive entry of the initial plan
`initPlan S` for a nonnegative score matrix `S`. -/
theorem scoreRatio_div_maxColSupport_le_initPlan {m n : ℕ} [NeZero m] [NeZero n]
    {S : Matrix (Fin m) (Fin n) ℝ} (hS : ∀ i j, 0 ≤ S i j)
    {i : Fin m} {j : Fin n} (hij : 0 < S i j) :
    scoreRatio S / (maxColSupport S : ℝ) ≤ initPlan S i j := by
  classical
  have hmax_pos : 0 < maxScore S := maxScore_pos_of_pos hij
  have hmin_le : minPosScore S ≤ S i j := minPosScore_le hij
  have hΔ_ge1 : (1 : ℝ) ≤ (maxColSupport S : ℝ) := by
    exact_mod_cast one_le_maxColSupport_of_exists_pos ⟨i, j, hij⟩
  have hΔ_pos : 0 < (maxColSupport S : ℝ) := lt_of_lt_of_le zero_lt_one hΔ_ge1
  let supp : Finset (Fin m) := Finset.univ.filter fun i' ↦ 0 < S i' j
  have hcol_eq : ∑ i', S i' j = ∑ i' ∈ supp, S i' j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i' _ hi' ↦ ?_
    have hnot : ¬ 0 < S i' j := fun hlt ↦ hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hlt⟩)
    exact le_antisymm (not_lt.mp hnot) (hS i' j)
  have hcol_le_supp : ∑ i', S i' j ≤ (colSupportCount S j : ℝ) * maxScore S := by
    rw [hcol_eq]
    calc ∑ i' ∈ supp, S i' j ≤ ∑ _i' ∈ supp, maxScore S :=
          Finset.sum_le_sum fun i' _ ↦ le_maxScore S i' j
      _ = (supp.card : ℝ) * maxScore S := by simp
      _ = (colSupportCount S j : ℝ) * maxScore S := rfl
  have hsupp_le_Δ : (colSupportCount S j : ℝ) ≤ (maxColSupport S : ℝ) := by
    exact_mod_cast colSupportCount_le_maxColSupport S j
  have hcol_le : ∑ i', S i' j ≤ (maxColSupport S : ℝ) * maxScore S :=
    hcol_le_supp.trans (mul_le_mul_of_nonneg_right hsupp_le_Δ hmax_pos.le)
  have hcol_pos : 0 < ∑ i', S i' j :=
    lt_of_lt_of_le hij (Finset.single_le_sum (fun i' _ ↦ hS i' j) (Finset.mem_univ i))
  calc scoreRatio S / (maxColSupport S : ℝ)
      = minPosScore S / ((maxColSupport S : ℝ) * maxScore S) := by
        rw [scoreRatio_apply, div_div, mul_comm]
    _ ≤ S i j / ((maxColSupport S : ℝ) * maxScore S) :=
        div_le_div_of_nonneg_right hmin_le (mul_nonneg hΔ_pos.le hmax_pos.le)
    _ ≤ S i j / ∑ i', S i' j :=
        div_le_div_of_nonneg_left hij.le hcol_pos hcol_le
    _ = initPlan S i j := (initPlan_apply S i j).symm

end KLAndScoreParams

/-! ### Transport-Matrix Equivalence -/

section CuturiEquivalence

/-- Initial transport matrix `P^{(0)}_{i,j} = S_{i,j} u_j / ∑_{i'} S_{i',j}` with column
marginals `u`. -/
def cuturiInitPlan {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ S i j * u j / ∑ i', S i' j

/-- Definitional unfolding of `cuturiInitPlan`. -/
theorem cuturiInitPlan_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) :
    cuturiInitPlan S u = Matrix.of fun i j ↦ S i j * u j / ∑ i', S i' j := (rfl)

/-- Entrywise evaluation of `cuturiInitPlan`. -/
@[simp]
theorem cuturiInitPlan_apply {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    cuturiInitPlan S u i j = S i j * u j / ∑ i', S i' j := (rfl)

/-- `cuturiInitPlan S u` equals `initPlan S` scaled on the right by `u`. -/
theorem cuturiInitPlan_eq_mul_initPlan {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) :
    cuturiInitPlan S u = Matrix.of fun i j ↦ initPlan S i j * u j := by
  ext i j
  simp [div_mul_eq_mul_div]

/-- Row-scaling half-step `P'_{i,j} = P_{i,j} v_i / ∑_{j'} P_{i,j'}` in transport-matrix form. -/
def cuturiRowStep {m n : ℕ} (v : Fin m → ℝ) (P : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ P i j * v i / ∑ j', P i j'

/-- Definitional unfolding of `cuturiRowStep`. -/
theorem cuturiRowStep_def {m n : ℕ} (v : Fin m → ℝ) (P : Matrix (Fin m) (Fin n) ℝ) :
    cuturiRowStep v P = Matrix.of fun i j ↦ P i j * v i / ∑ j', P i j' := (rfl)

/-- Entrywise evaluation of `cuturiRowStep`. -/
@[simp]
theorem cuturiRowStep_apply {m n : ℕ} (v : Fin m → ℝ) (P : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    cuturiRowStep v P i j = P i j * v i / ∑ j', P i j' := (rfl)

/-- Column-scaling half-step `P_{i,j} = P'_{i,j} u_j / ∑_{i'} P'_{i',j}` in transport-matrix
form. -/
def cuturiColStep {m n : ℕ} (u : Fin n → ℝ) (P' : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ P' i j * u j / ∑ i', P' i' j

/-- Definitional unfolding of `cuturiColStep`. -/
theorem cuturiColStep_def {m n : ℕ} (u : Fin n → ℝ) (P' : Matrix (Fin m) (Fin n) ℝ) :
    cuturiColStep u P' = Matrix.of fun i j ↦ P' i j * u j / ∑ i', P' i' j := (rfl)

/-- Entrywise evaluation of `cuturiColStep`. -/
@[simp]
theorem cuturiColStep_apply {m n : ℕ} (u : Fin n → ℝ) (P' : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    cuturiColStep u P' i j = P' i j * u j / ∑ i', P' i' j := (rfl)

/-- `cuturiRowStep` commutes with right column scaling by `u`. -/
theorem cuturiRowStep_mul_vec {m n : ℕ} (v : Fin m → ℝ) (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) :
    cuturiRowStep v (Matrix.of fun i j ↦ Γ i j * u j) =
      Matrix.of fun i j ↦ singleRowStep v u Γ i j * u j := by
  ext i j
  simp only [cuturiRowStep_apply, singleRowStep_apply, Matrix.of_apply]
  split_ifs with hu
  · simp [hu]
  · rw [div_mul_eq_mul_div]
    ring_nf

/-- `cuturiColStep` commutes with right column scaling by `u`. -/
theorem cuturiColStep_mul_vec {m n : ℕ} (u : Fin n → ℝ) (Γ' : Matrix (Fin m) (Fin n) ℝ) :
    cuturiColStep u (Matrix.of fun i j ↦ Γ' i j * u j) =
      Matrix.of fun i j ↦ singleColStep u Γ' i j * u j := by
  ext i j
  simp only [cuturiColStep_apply, singleColStep_apply, Matrix.of_apply]
  split_ifs with hu
  · simp [hu]
  · rw [div_mul_eq_mul_div]

/-- Full-step transport-matrix Sinkhorn sequence `P^{(t)}`. -/
def cuturiSeq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) (u : Fin n → ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ :=
  Nat.rec (cuturiInitPlan S u) fun _ P ↦ cuturiColStep u (cuturiRowStep v P)

/-- Definitional unfolding of `cuturiSeq`. -/
theorem cuturiSeq_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) (u : Fin n → ℝ) :
    cuturiSeq S v u =
      Nat.rec (cuturiInitPlan S u) fun _ P ↦ cuturiColStep u (cuturiRowStep v P) := (rfl)

/-- Initial iterate of `cuturiSeq` at `t = 0`. -/
@[simp]
theorem cuturiSeq_zero {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) (u : Fin n → ℝ) :
    cuturiSeq S v u 0 = cuturiInitPlan S u := (rfl)

/-- Recursive step of `cuturiSeq` from `t` to `t + 1`. -/
@[simp]
theorem cuturiSeq_succ {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) (u : Fin n → ℝ)
    (t : ℕ) :
    cuturiSeq S v u (t + 1) = cuturiColStep u (cuturiRowStep v (cuturiSeq S v u t)) := (rfl)

/-- Half-step transport-matrix Sinkhorn sequence `P'^{(t)}` after row normalization. -/
def cuturiHalfSeq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  cuturiRowStep v (cuturiSeq S v u t)

/-- Definitional unfolding of `cuturiHalfSeq`. -/
theorem cuturiHalfSeq_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) :
    cuturiHalfSeq S v u = fun t ↦ cuturiRowStep v (cuturiSeq S v u t) := (rfl)

/-- Evaluation of `cuturiHalfSeq` at step `t`. -/
@[simp]
theorem cuturiHalfSeq_eq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) :
    cuturiHalfSeq S v u t = cuturiRowStep v (cuturiSeq S v u t) := (rfl)

/-- Exact identity `P^{(t)}_{i,j} = Γ^{(t)}_{i,j} * u_j` between the transport-matrix Sinkhorn
sequence and the proportion-matrix Sinkhorn sequence. -/
theorem cuturiSeq_eq_mul_singleSinkhornSeq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) :
    cuturiSeq S v u t = Matrix.of fun i j ↦ singleSinkhornSeq S v u t i j * u j := by
  induction t with
  | zero => exact cuturiInitPlan_eq_mul_initPlan S u
  | succ t ih =>
    rw [cuturiSeq_succ, ih, cuturiRowStep_mul_vec, cuturiColStep_mul_vec, singleSinkhornSeq_succ]

/-- Exact identity `P'^{(t)}_{i,j} = Γ'^{(t)}_{i,j} * u_j` between the transport-matrix half-step
sequence and the proportion-matrix half-step sequence. -/
theorem cuturiHalfSeq_eq_mul_singleSinkhornHalfSeq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (t : ℕ) :
    cuturiHalfSeq S v u t = Matrix.of fun i j ↦ singleSinkhornHalfSeq S v u t i j * u j := by
  rw [cuturiHalfSeq_eq, cuturiSeq_eq_mul_singleSinkhornSeq, cuturiRowStep_mul_vec,
    singleSinkhornHalfSeq_eq]

/-- When `u` has strictly positive entries, dividing `cuturiSeq S v u t` entrywise by `u`
recovers `singleSinkhornSeq S v u t`. -/
theorem cuturiSeq_apply_div_eq_singleSinkhornSeq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) {u : Fin n → ℝ} (hu : ∀ j, 0 < u j) (t : ℕ) (i : Fin m) (j : Fin n) :
    cuturiSeq S v u t i j / u j = singleSinkhornSeq S v u t i j := by
  rw [cuturiSeq_eq_mul_singleSinkhornSeq, Matrix.of_apply]
  exact mul_div_cancel_right₀ _ (hu j).ne'

/-- When `u` has strictly positive entries, dividing `cuturiHalfSeq S v u t` entrywise by `u`
recovers `singleSinkhornHalfSeq S v u t`. -/
theorem cuturiHalfSeq_apply_div_eq_singleSinkhornHalfSeq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) {u : Fin n → ℝ} (hu : ∀ j, 0 < u j) (t : ℕ) (i : Fin m) (j : Fin n) :
    cuturiHalfSeq S v u t i j / u j = singleSinkhornHalfSeq S v u t i j := by
  rw [cuturiHalfSeq_eq_mul_singleSinkhornHalfSeq, Matrix.of_apply]
  exact mul_div_cancel_right₀ _ (hu j).ne'

/-- Equivalence between `Matrix.HasMarginals` for the transport matrix `P_{i,j} = Γ_{i,j} * u_j`
and the achieved row and column marginal equations for `Γ`. -/
theorem hasMarginals_mul_vec_iff {m n : ℕ} (Γ : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (u : Fin n → ℝ) :
    Matrix.HasMarginals (Matrix.of fun i j ↦ Γ i j * u j) v u ↔
      (∀ i, achievedRowMarginal u Γ i = v i) ∧ (∀ j, achievedColMarginal u Γ j = u j) := by
  rw [Matrix.hasMarginals_def]
  simp only [Matrix.of_apply, achievedRowMarginal_apply, achievedColMarginal_apply]

end CuturiEquivalence

/-! ### Positivity, Column-Stochasticity, Support Preservation, and Cross-Ratio Invariants -/

section Invariants

/-- Every iterate of `multiSinkhornSeq` is entrywise nonnegative when `S`, `U`, `V` are
nonnegative. -/
theorem multiSinkhornSeq_nonneg {m n k : ℕ} [NeZero k] {S : Matrix (Fin m) (Fin n) ℝ}
    {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ} (hS : ∀ i j, 0 ≤ S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i) (t : ℕ) (i : Fin m) (j : Fin n) :
    0 ≤ multiSinkhornSeq S U V t i j := by
  induction t generalizing i j with
  | zero => exact initPlan_nonneg hS i j
  | succ t ih =>
    exact singleColStep_nonneg (singleRowStep_nonneg ih (hV _) (hU _)) (hU _) i j

/-- Every iterate of `multiSinkhornHalfSeq` is entrywise nonnegative when `S`, `U`, `V` are
nonnegative. -/
theorem multiSinkhornHalfSeq_nonneg {m n k : ℕ} [NeZero k] {S : Matrix (Fin m) (Fin n) ℝ}
    {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ} (hS : ∀ i j, 0 ≤ S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i) (t : ℕ) (i : Fin m) (j : Fin n) :
    0 ≤ multiSinkhornHalfSeq S U V t i j :=
  singleRowStep_nonneg (multiSinkhornSeq_nonneg hS hU hV t) (hV _) (hU _) i j

/-- Every iterate of `multiSinkhornSeq` is entrywise strictly positive when `S`, `U`, `V` are
strictly positive. -/
theorem multiSinkhornSeq_pos {m n k : ℕ} [NeZero k] {S : Matrix (Fin m) (Fin n) ℝ}
    {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ} (hS : ∀ i j, 0 < S i j)
    (hU : ∀ η j, 0 < U η j) (hV : ∀ η i, 0 < V η i) (t : ℕ) (i : Fin m) (j : Fin n) :
    0 < multiSinkhornSeq S U V t i j := by
  induction t generalizing i j with
  | zero => exact initPlan_pos hS i j
  | succ t ih =>
    exact singleColStep_pos (singleRowStep_pos ih (hV _) (hU _))
      (fun j' ↦ (hU _ j').le) i j

/-- Every iterate of `multiSinkhornHalfSeq` is entrywise strictly positive when `S`, `U`, `V`
are strictly positive. -/
theorem multiSinkhornHalfSeq_pos {m n k : ℕ} [NeZero k] {S : Matrix (Fin m) (Fin n) ℝ}
    {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ} (hS : ∀ i j, 0 < S i j)
    (hU : ∀ η j, 0 < U η j) (hV : ∀ η i, 0 < V η i) (t : ℕ) (i : Fin m) (j : Fin n) :
    0 < multiSinkhornHalfSeq S U V t i j :=
  singleRowStep_pos (multiSinkhornSeq_pos hS hU hV t) (hV _) (hU _) i j

private lemma singleRowStep_pos_iff {m n : ℕ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Γ : Matrix (Fin m) (Fin n) ℝ} (hΓ : ∀ i j, 0 ≤ Γ i j)
    (hΓ_row : ∀ i, ∃ j, 0 < Γ i j) (hv : ∀ i, 0 < v i) (hu : ∀ j, 0 < u j)
    (i : Fin m) (j : Fin n) :
    0 < singleRowStep v u Γ i j ↔ 0 < Γ i j := by
  obtain ⟨j₀, hj₀⟩ := hΓ_row i
  have hden : 0 < ∑ j', Γ i j' * u j' :=
    lt_of_lt_of_le (mul_pos hj₀ (hu j₀))
      (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hΓ i j') (hu j').le) (Finset.mem_univ j₀))
  rw [singleRowStep_apply_of_ne_zero _ _ _ _ (hu j).ne']
  refine ⟨fun h ↦ ?_, fun h ↦ div_pos (mul_pos h (hv i)) hden⟩
  rcases (hΓ i j).eq_or_lt with h0 | hpos
  · simp [← h0] at h
  · exact hpos

private lemma singleColStep_pos_iff {m n : ℕ} {u : Fin n → ℝ}
    {Γ' : Matrix (Fin m) (Fin n) ℝ} (hΓ' : ∀ i j, 0 ≤ Γ' i j)
    (hΓ'_col : ∀ j, ∃ i, 0 < Γ' i j) (hu : ∀ j, 0 ≤ u j)
    (i : Fin m) (j : Fin n) :
    0 < singleColStep u Γ' i j ↔ 0 < Γ' i j := by
  rw [singleColStep_apply]
  split_ifs with h0
  · exact Iff.rfl
  · have huj : 0 < u j := lt_of_le_of_ne (hu j) (Ne.symm h0)
    obtain ⟨i₀, hi₀⟩ := hΓ'_col j
    have hden : 0 < ∑ i', Γ' i' j * u j :=
      lt_of_lt_of_le (mul_pos hi₀ huj)
        (Finset.single_le_sum (fun i' _ ↦ mul_nonneg (hΓ' i' j) huj.le) (Finset.mem_univ i₀))
    refine ⟨fun h ↦ ?_, fun h ↦ div_pos (mul_pos h huj) hden⟩
    rcases (hΓ' i j).eq_or_lt with heq | hpos
    · simp [← heq] at h
    · exact hpos

/-- Exact support preservation for `multiSinkhornSeq`: when `S` is nonnegative with no zero
rows or columns and `U, V` are strictly positive, `multiSinkhornSeq S U V t` has the same
positive entries as `S`. -/
theorem multiSinkhornSeq_pos_iff {m n k : ℕ} [NeZero k] {S : Matrix (Fin m) (Fin n) ℝ}
    {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ} (hS : ∀ i j, 0 ≤ S i j)
    (hS_row : ∀ i, ∃ j, 0 < S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 < U η j) (hV : ∀ η i, 0 < V η i) (t : ℕ) (i : Fin m) (j : Fin n) :
    0 < multiSinkhornSeq S U V t i j ↔ 0 < S i j := by
  induction t generalizing i j with
  | zero => exact initPlan_pos_iff hS i j
  | succ t ih =>
    have hnn := multiSinkhornSeq_nonneg hS (fun η j' ↦ (hU η j').le) (fun η i' ↦ (hV η i').le) t
    have hrow : ∀ i', ∃ j', 0 < multiSinkhornSeq S U V t i' j' := fun i' ↦ by
      obtain ⟨j', hj'⟩ := hS_row i'
      exact ⟨j', (ih i' j').mpr hj'⟩
    have hhalf_nn : ∀ i' j',
        0 ≤ singleRowStep (V (cyclicIdx k t)) (U (cyclicIdx k t))
          (multiSinkhornSeq S U V t) i' j' :=
      singleRowStep_nonneg hnn (fun i' ↦ (hV (cyclicIdx k t) i').le)
        (fun j' ↦ (hU (cyclicIdx k t) j').le)
    have hhalf_col : ∀ j', ∃ i',
        0 < singleRowStep (V (cyclicIdx k t)) (U (cyclicIdx k t))
          (multiSinkhornSeq S U V t) i' j' := fun j' ↦ by
      obtain ⟨i', hi'⟩ := hS_col j'
      exact ⟨i', (singleRowStep_pos_iff hnn hrow (hV _) (hU _) i' j').mpr ((ih i' j').mpr hi')⟩
    rw [multiSinkhornSeq_succ,
      singleColStep_pos_iff hhalf_nn hhalf_col (fun j' ↦ (hU _ j').le) i j,
      singleRowStep_pos_iff hnn hrow (hV _) (hU _) i j, ih i j]

/-- Exact support preservation for `multiSinkhornHalfSeq`. -/
theorem multiSinkhornHalfSeq_pos_iff {m n k : ℕ} [NeZero k] {S : Matrix (Fin m) (Fin n) ℝ}
    {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ} (hS : ∀ i j, 0 ≤ S i j)
    (hS_row : ∀ i, ∃ j, 0 < S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 < U η j) (hV : ∀ η i, 0 < V η i) (t : ℕ) (i : Fin m) (j : Fin n) :
    0 < multiSinkhornHalfSeq S U V t i j ↔ 0 < S i j := by
  have hnn := multiSinkhornSeq_nonneg hS (fun η j' ↦ (hU η j').le) (fun η i' ↦ (hV η i').le) t
  have hrow : ∀ i', ∃ j', 0 < multiSinkhornSeq S U V t i' j' := fun i' ↦ by
    obtain ⟨j', hj'⟩ := hS_row i'
    exact ⟨j', (multiSinkhornSeq_pos_iff hS hS_row hS_col hU hV t i' j').mpr hj'⟩
  rw [multiSinkhornHalfSeq_eq, singleRowStep_pos_iff hnn hrow (hV _) (hU _) i j,
    multiSinkhornSeq_pos_iff hS hS_row hS_col hU hV t i j]

private lemma sum_mul_ne_zero_of_pos {ι : Type*} [Fintype ι] {a b : ι → ℝ} {i₀ : ι}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (ha₀ : 0 < a i₀) (hb₀ : 0 < b i₀) :
    ∑ i, a i * b i ≠ 0 :=
  (lt_of_lt_of_le (mul_pos ha₀ hb₀)
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (ha i) (hb i)) (Finset.mem_univ i₀))).ne'

/-- Every iterate `multiSinkhornSeq S U V t` is column-stochastic (`∑ i, Γ^{(t)}_{i,j} = 1`)
when `S` is nonnegative with no zero rows or columns and `U, V` are strictly positive. -/
theorem sum_col_multiSinkhornSeq_of_nonneg {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_row : ∀ i, ∃ j, 0 < S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 < U η j) (hV : ∀ η i, 0 < V η i) (t : ℕ) (j : Fin n) :
    ∑ i, multiSinkhornSeq S U V t i j = 1 := by
  obtain ⟨i₀, hi₀⟩ := hS_col j
  cases t with
  | zero =>
    exact sum_col_initPlan (lt_of_lt_of_le hi₀
      (Finset.single_le_sum (fun i _ ↦ hS i j) (Finset.mem_univ i₀))).ne'
  | succ t =>
    have hhalf_nn :=
      multiSinkhornHalfSeq_nonneg hS (fun η j' ↦ (hU η j').le) (fun η i ↦ (hV η i).le) t
    have hhalf_i₀ : 0 < multiSinkhornHalfSeq S U V t i₀ j :=
      (multiSinkhornHalfSeq_pos_iff hS hS_row hS_col hU hV t i₀ j).mpr hi₀
    exact sum_col_singleColStep (hU _ j).ne'
      (sum_mul_ne_zero_of_pos (fun i ↦ hhalf_nn i j) (fun _ ↦ (hU _ j).le) hhalf_i₀ (hU _ j))

/-- Every iterate `multiSinkhornSeq S U V t` is column-stochastic (`∑ i, Γ^{(t)}_{i,j} = 1`)
when `S`, `U`, and `V` are strictly positive. -/
theorem sum_col_multiSinkhornSeq {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 < U η j) (hV : ∀ η i, 0 < V η i)
    (t : ℕ) (j : Fin n) :
    ∑ i, multiSinkhornSeq S U V t i j = 1 :=
  sum_col_multiSinkhornSeq_of_nonneg (fun i j' ↦ (hS i j').le)
    (fun i ↦ ⟨⟨0, NeZero.pos n⟩, hS i _⟩) (fun j' ↦ ⟨⟨0, NeZero.pos m⟩, hS _ j'⟩) hU hV t j

private lemma crossRatio_eq_of_row_col_scale {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0) (hAB : ∀ i j, A i j = r i * B i j * c j)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    (A i₁ j₁ * A i₂ j₂) / (A i₁ j₂ * A i₂ j₁) = (B i₁ j₁ * B i₂ j₂) / (B i₁ j₂ * B i₂ j₁) := by
  let scale : ℝ := r i₁ * r i₂ * (c j₁ * c j₂)
  have hscale : scale ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hr i₁) (hr i₂)) (mul_ne_zero (hc j₁) (hc j₂))
  have hnum : A i₁ j₁ * A i₂ j₂ = scale * (B i₁ j₁ * B i₂ j₂) := by simp only [hAB, scale]; ring
  have hden : A i₁ j₂ * A i₂ j₁ = scale * (B i₁ j₂ * B i₂ j₁) := by simp only [hAB, scale]; ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ hscale

/-- Column normalization `initPlan S` preserves all `2 × 2` cross ratios whenever every column
sum of `S` is nonzero. -/
theorem initPlan_crossRatio {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hcol : ∀ j, ∑ i, S i j ≠ 0) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    (initPlan S i₁ j₁ * initPlan S i₂ j₂) / (initPlan S i₁ j₂ * initPlan S i₂ j₁) =
      (S i₁ j₁ * S i₂ j₂) / (S i₁ j₂ * S i₂ j₁) := by
  refine crossRatio_eq_of_row_col_scale (r := fun _ ↦ 1) (c := fun j ↦ (∑ i, S i j)⁻¹)
    (fun _ ↦ one_ne_zero) (fun j ↦ inv_ne_zero (hcol j)) (fun i j ↦ ?_) i₁ i₂ j₁ j₂
  rw [initPlan_apply, one_mul, div_eq_mul_inv]

/-- Row normalization `singleRowStep v u Γ` preserves `2 × 2` cross ratios on active columns
(`u j₁ ≠ 0`, `u j₂ ≠ 0`) when `v` and the row denominators of `Γ` are nonzero. -/
theorem singleRowStep_crossRatio {m n : ℕ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Γ : Matrix (Fin m) (Fin n) ℝ} (hv : ∀ i, v i ≠ 0)
    (hden : ∀ i, ∑ j, Γ i j * u j ≠ 0) {j₁ j₂ : Fin n}
    (hu₁ : u j₁ ≠ 0) (hu₂ : u j₂ ≠ 0) (i₁ i₂ : Fin m) :
    (singleRowStep v u Γ i₁ j₁ * singleRowStep v u Γ i₂ j₂) /
        (singleRowStep v u Γ i₁ j₂ * singleRowStep v u Γ i₂ j₁) =
      (Γ i₁ j₁ * Γ i₂ j₂) / (Γ i₁ j₂ * Γ i₂ j₁) := by
  let s : ℝ := (v i₁ / ∑ j, Γ i₁ j * u j) * (v i₂ / ∑ j, Γ i₂ j * u j)
  have hs : s ≠ 0 := mul_ne_zero (div_ne_zero (hv i₁) (hden i₁)) (div_ne_zero (hv i₂) (hden i₂))
  have h1 : singleRowStep v u Γ i₁ j₁ * singleRowStep v u Γ i₂ j₂ = s * (Γ i₁ j₁ * Γ i₂ j₂) := by
    simp only [singleRowStep_apply, hu₁, hu₂, ↓reduceIte, s]; ring
  have h2 : singleRowStep v u Γ i₁ j₂ * singleRowStep v u Γ i₂ j₁ = s * (Γ i₁ j₂ * Γ i₂ j₁) := by
    simp only [singleRowStep_apply, hu₁, hu₂, ↓reduceIte, s]; ring
  rw [h1, h2, mul_div_mul_left _ _ hs]

/-- Column normalization `singleColStep u Γ'` preserves all `2 × 2` cross ratios when each
nonzero-weight column has nonzero weighted sum. -/
theorem singleColStep_crossRatio {m n : ℕ} {u : Fin n → ℝ}
    {Γ' : Matrix (Fin m) (Fin n) ℝ}
    (hden : ∀ j, u j ≠ 0 → ∑ i, Γ' i j * u j ≠ 0)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    (singleColStep u Γ' i₁ j₁ * singleColStep u Γ' i₂ j₂) /
        (singleColStep u Γ' i₁ j₂ * singleColStep u Γ' i₂ j₁) =
      (Γ' i₁ j₁ * Γ' i₂ j₂) / (Γ' i₁ j₂ * Γ' i₂ j₁) := by
  classical
  refine crossRatio_eq_of_row_col_scale (r := fun _ ↦ 1)
    (c := fun j ↦ if u j = 0 then 1 else u j / ∑ i, Γ' i j * u j)
    (fun _ ↦ one_ne_zero) (fun j ↦ ?_) (fun i j ↦ ?_) i₁ i₂ j₁ j₂
  · split_ifs with h0 <;> [exact one_ne_zero; exact div_ne_zero h0 (hden j h0)]
  · rw [singleColStep_apply, one_mul]
    split_ifs with h0 <;> [simp; rw [mul_div_assoc']]

/-- Every half-step iterate `multiSinkhornHalfSeq S U V t` preserves the `2 × 2` cross ratios of
`S` when `S`, `U`, and `V` are strictly positive. -/
theorem multiSinkhornHalfSeq_crossRatio {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 < U η j) (hV : ∀ η i, 0 < V η i)
    (t : ℕ) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    (multiSinkhornHalfSeq S U V t i₁ j₁ * multiSinkhornHalfSeq S U V t i₂ j₂) /
        (multiSinkhornHalfSeq S U V t i₁ j₂ * multiSinkhornHalfSeq S U V t i₂ j₁) =
      (S i₁ j₁ * S i₂ j₂) / (S i₁ j₂ * S i₂ j₁) := by
  induction t with
  | zero =>
    rw [multiSinkhornHalfSeq_eq, multiSinkhornSeq_zero]
    have hden0 : ∀ i, ∑ j, initPlan S i j * U (cyclicIdx k 0) j ≠ 0 := fun i ↦
      sum_mul_ne_zero_of_pos (fun j ↦ (initPlan_pos hS i j).le) (fun j ↦ (hU _ j).le)
        (initPlan_pos hS i j₁) (hU _ j₁)
    have hcol0 : ∀ j, ∑ i, S i j ≠ 0 := fun j ↦
      (lt_of_lt_of_le (hS i₁ j)
        (Finset.single_le_sum (fun i _ ↦ (hS i j).le) (Finset.mem_univ i₁))).ne'
    rw [singleRowStep_crossRatio (fun i ↦ (hV _ i).ne') hden0 (hU _ j₁).ne' (hU _ j₂).ne',
      initPlan_crossRatio hcol0]
  | succ t ih =>
    have hpos_half := multiSinkhornHalfSeq_pos hS hU hV t
    have hpos_succ := multiSinkhornSeq_pos hS hU hV (t + 1)
    have hden_row : ∀ i,
        ∑ j, multiSinkhornSeq S U V (t + 1) i j * U (cyclicIdx k (t + 1)) j ≠ 0 := fun i ↦
      sum_mul_ne_zero_of_pos (fun j ↦ (hpos_succ i j).le) (fun j ↦ (hU _ j).le)
        (hpos_succ i j₁) (hU _ j₁)
    have hden_col : ∀ j, U (cyclicIdx k t) j ≠ 0 →
        ∑ i, multiSinkhornHalfSeq S U V t i j * U (cyclicIdx k t) j ≠ 0 := fun j _ ↦
      sum_mul_ne_zero_of_pos (fun i ↦ (hpos_half i j).le) (fun _ ↦ (hU _ j).le)
        (hpos_half i₁ j) (hU _ j)
    rw [multiSinkhornHalfSeq_eq,
      singleRowStep_crossRatio (fun i ↦ (hV _ i).ne') hden_row (hU _ j₁).ne' (hU _ j₂).ne',
      multiSinkhornSeq_succ_eq_half,
      singleColStep_crossRatio hden_col, ih]

/-- Every iterate `multiSinkhornSeq S U V t` preserves the `2 × 2` cross ratios of `S` when `S`,
`U`, and `V` are strictly positive. -/
theorem multiSinkhornSeq_crossRatio {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 < U η j) (hV : ∀ η i, 0 < V η i)
    (t : ℕ) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    (multiSinkhornSeq S U V t i₁ j₁ * multiSinkhornSeq S U V t i₂ j₂) /
        (multiSinkhornSeq S U V t i₁ j₂ * multiSinkhornSeq S U V t i₂ j₁) =
      (S i₁ j₁ * S i₂ j₂) / (S i₁ j₂ * S i₂ j₁) := by
  cases t with
  | zero =>
    have hcol0 : ∀ j, ∑ i, S i j ≠ 0 := fun j ↦
      (lt_of_lt_of_le (hS i₁ j)
        (Finset.single_le_sum (fun i _ ↦ (hS i j).le) (Finset.mem_univ i₁))).ne'
    exact initPlan_crossRatio hcol0 i₁ i₂ j₁ j₂
  | succ t =>
    have hpos_half := multiSinkhornHalfSeq_pos hS hU hV t
    have hden_col : ∀ j, U (cyclicIdx k t) j ≠ 0 →
        ∑ i, multiSinkhornHalfSeq S U V t i j * U (cyclicIdx k t) j ≠ 0 := fun j _ ↦
      sum_mul_ne_zero_of_pos (fun i ↦ (hpos_half i j).le) (fun _ ↦ (hU _ j).le)
        (hpos_half i₁ j) (hU _ j)
    rw [multiSinkhornSeq_succ_eq_half,
      singleColStep_crossRatio hden_col,
      multiSinkhornHalfSeq_crossRatio hS hU hV t]

end Invariants

end Papers.arxiv_2407_13917
