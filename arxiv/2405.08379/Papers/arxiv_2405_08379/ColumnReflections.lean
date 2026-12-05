module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_08379.MatrixSymmetries

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Column Reflection Symmetries and Combined Row-Column Reflection Normal Forms

This module formalizes recursive half-domain block sizes and column-reflection symmetry handling
for matrices admitting row permutations and individual column reflections, together with the
3 × 3 counterexample and sharp repaired normal form when column permutations are also present,
from Sections 6.3, 6.4, and 7.2 of Christopher Hojny, *"Detecting and Handling Reflection
Symmetries in Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`)
under standard Lean axioms.

## Main declarations

- **Recursive reflection block sizes & column-reflection handling** (`Papers.arxiv_2405_08379`):
  - `reflBlockSize`, `reflBlockSize_succ_le`, `reflBlockSize_antitone`, `reflBlockSize_le`,
    `reflBlockSize_le_self`, `reflBlockSize_add`, `le_two_mul_reflBlockSize_succ`,
    `reflBlockSize_pos_iff`, `reflBlockSize_ten_one`, `reflBlockSize_ten_two`,
    `reflBlockSize_ten_three`, `reflBlockSize_ten_four`: iterated ceiling-halving block sizes
    `n_0 = p`, `n_{j+1} = ⌈n_j / 2⌉` and worked values for `p = 10`.
  - `SatisfiesColReflHandling`, `prop_handlerefl`, `prop_handlerefl_two`: simultaneous
    upper-half column domain restrictions and blockwise lexicographic row sorting under row
    permutations and individual column reflections, plus the two-column zero-centered
    specialization.
- **Combined row, column, and column-reflection counterexample & repaired normal form**
  (`Papers.arxiv_2405_08379`):
  - `counterexampleMat3`, `not_exists_colRefl_and_firstRow_sorted_counterexampleMat3`,
    `not_exists_satisfiesColReflHandling_and_colsLexSorted_counterexampleMat3`: explicit `3 × 3`
    matrix refuting simultaneous `SatisfiesColReflHandling 0` and `ColsLexSorted` (as well as
    simultaneous `sym1` and `sym5` inequalities) under row permutations, column permutations,
    and column reflections.
  - `exists_rowPerm_colPerm_colRefl_sorted_firstRow_nonneg`: sharp valid combined normal form
    achieving `RowsLexSorted`, `ColsLexSorted`, and `c ≤ M' 0 j` across the entire first row.

## Source correspondence

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`):
- Section 6.3 (`\label{sec:colrefl}`, Figure 9 `\label{fig:rowsymrefl}`, Proposition 6.1
  `\label{prop:handlerefl}`, lines 2599–2681): `reflBlockSize`, `reflBlockSize_ten_one`,
  `reflBlockSize_ten_two`, `reflBlockSize_ten_three`, `reflBlockSize_ten_four`,
  `SatisfiesColReflHandling`, `prop_handlerefl`, `prop_handlerefl_two`.
- Section 6.4 (lines 2712–2714) and Section 7.2 (`\label{sec:numericsApplications}`, setting
  `sym6`, lines 3221–3232): `counterexampleMat3`,
  `not_exists_colRefl_and_firstRow_sorted_counterexampleMat3`,
  `not_exists_satisfiesColReflHandling_and_colsLexSorted_counterexampleMat3`,
  `exists_rowPerm_colPerm_colRefl_sorted_firstRow_nonneg`.

## Formalization Notes

1. **Proposition 6.1 (`\label{prop:handlerefl}`, lines 2672–2673, `arXiv:2405.08379v1`) block
   index range**: The printed bullet writes `j ∈ [q] ∪ {0}` with block
   `M_{n_j+1, ·} ≥_lex ... ≥_lex M_{n_{j-1}, ·}`, which references the undefined symbol `n_{-1}`
   at `j = 0` and omits the top block `1, ..., n_q`. As shown in Figure 9 for `p = 10, q = 4`,
   the `q + 1` sorted row blocks are `[1, n_q]`
   and `[n_j + 1, n_{j-1}]` for `j ∈ [q]`; `SatisfiesColReflHandling` formalizes this `q + 1`-block
   partition.
2. **Section 6.4 (lines 2712–2714) and Section 7.2 (`sym6`, line 3231, `arXiv:2405.08379v1`)
   combining column-lex sorting with Proposition 6.1**: Section 6.4 states that when reflection
   symmetries act on individual columns alongside row and column symmetries, row-symmetry handling
   can be replaced by Proposition 6.1 while retaining column-lexicographic sorting, and Section 7.2
   (`sym6`) combines `sym1` (`M_{1,1} ≥ ... ≥ M_{1,q}`) with `sym5` (`M_{i,j} ≥ 0` for `j ∈ [q]`,
   `i ∈ [n_j]`). `counterexampleMat3` (`[[-1, 1, 2], [2, 1, -1], [-1, -2, -1]]`) shows that no
   choice of row permutation, column permutation, and column reflections around `0` satisfies both
   `SatisfiesColReflHandling 0` and `ColsLexSorted` (or the `sym6` first-row/first-column sign and
   monotonicity inequalities). `exists_rowPerm_colPerm_colRefl_sorted_firstRow_nonneg` proves the
   sharp valid combined normal form: for any uniform center `c`, simultaneous row permutations,
   column permutations, and column reflections achieve `RowsLexSorted`, `ColsLexSorted`, and
   `c ≤ M' 0 j` across the entire first row.
-/

@[expose] public section

namespace Papers.arxiv_2405_08379

open scoped Matrix

section ColumnReflections

/-- Iterated ceiling-halving block sizes `n_0 = p` and `n_{j+1} = ⌈n_j / 2⌉ = (n_j + 1) / 2`
governing nested upper-half column domain restrictions. -/
def reflBlockSize (p : ℕ) : ℕ → ℕ
  | 0 => p
  | j + 1 => (reflBlockSize p j + 1) / 2

@[simp, grind =] lemma reflBlockSize_zero (p : ℕ) : reflBlockSize p 0 = p := rfl

@[simp, grind =] lemma reflBlockSize_succ (p j : ℕ) :
    reflBlockSize p (j + 1) = (reflBlockSize p j + 1) / 2 := rfl

/-- Each reflection block size is at most the preceding block size. -/
theorem reflBlockSize_succ_le (p j : ℕ) : reflBlockSize p (j + 1) ≤ reflBlockSize p j := by
  rw [reflBlockSize_succ]; omega

/-- `reflBlockSize p` is antitone in the column step `j`. -/
theorem reflBlockSize_antitone (p : ℕ) : Antitone (reflBlockSize p) :=
  antitone_nat_of_succ_le (reflBlockSize_succ_le p)

/-- Monotonicity bound `reflBlockSize p j₂ ≤ reflBlockSize p j₁` for `j₁ ≤ j₂`. -/
theorem reflBlockSize_le {p j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    reflBlockSize p j₂ ≤ reflBlockSize p j₁ := reflBlockSize_antitone p h

/-- Every reflection block size is at most `p`. -/
theorem reflBlockSize_le_self (p j : ℕ) : reflBlockSize p j ≤ p :=
  (reflBlockSize_antitone p (Nat.zero_le j)).trans_eq (reflBlockSize_zero p)

/-- Shift law for `reflBlockSize`: starting from `reflBlockSize p a` and stepping `b` times
yields `reflBlockSize p (a + b)`. -/
theorem reflBlockSize_add (p a b : ℕ) :
    reflBlockSize (reflBlockSize p a) b = reflBlockSize p (a + b) := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, reflBlockSize_succ, reflBlockSize_succ, ih]

/-- Lower bound `reflBlockSize p j ≤ 2 * reflBlockSize p (j + 1)`. -/
theorem le_two_mul_reflBlockSize_succ (p j : ℕ) :
    reflBlockSize p j ≤ 2 * reflBlockSize p (j + 1) := by
  rw [reflBlockSize_succ]; omega

/-- `reflBlockSize p j` is positive if and only if the row count `p` is positive. -/
theorem reflBlockSize_pos_iff (p j : ℕ) : 0 < reflBlockSize p j ↔ 0 < p := by
  induction j with
  | zero => simp
  | succ j ih => rw [reflBlockSize_succ, ← ih]; omega

/-- Iterated ceiling-halving block size at step `1` for `10` rows equals `5`. -/
theorem reflBlockSize_ten_one : reflBlockSize 10 1 = 5 := by decide

/-- Iterated ceiling-halving block size at step `2` for `10` rows equals `3`. -/
theorem reflBlockSize_ten_two : reflBlockSize 10 2 = 3 := by decide

/-- Iterated ceiling-halving block size at step `3` for `10` rows equals `2`. -/
theorem reflBlockSize_ten_three : reflBlockSize 10 3 = 2 := by decide

/-- Iterated ceiling-halving block size at step `4` for `10` rows equals `1`. -/
theorem reflBlockSize_ten_four : reflBlockSize 10 4 = 1 := by decide

/-- Column-reflection symmetry-handling normal form for a `p × q` matrix `M` with column
reflection centers `ξ`: for each column `j`, the first `reflBlockSize p (j + 1)` entries are at
least `ξ j`, each intermediate row block `[reflBlockSize p (j + 1), reflBlockSize p j)` is
lexicographically sorted, and the top row block `[0, reflBlockSize p q)` is lexicographically
sorted. -/
def SatisfiesColReflHandling {p q : ℕ} (ξ : Fin q → ℝ) (M : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  (∀ (j : Fin q) (i : Fin p), i.val < reflBlockSize p (j.val + 1) → ξ j ≤ M i j) ∧
  (∀ (j : Fin q) (i₁ i₂ : Fin p),
    reflBlockSize p (j.val + 1) ≤ i₁.val → i₁ ≤ i₂ → i₂.val < reflBlockSize p j.val →
    LexGe (M i₁) (M i₂)) ∧
  (∀ (i₁ i₂ : Fin p), i₁ ≤ i₂ → i₂.val < reflBlockSize p q → LexGe (M i₁) (M i₂))

lemma satisfiesColReflHandling_def {p q : ℕ} (ξ : Fin q → ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    SatisfiesColReflHandling ξ M =
      ((∀ (j : Fin q) (i : Fin p), i.val < reflBlockSize p (j.val + 1) → ξ j ≤ M i j) ∧
       (∀ (j : Fin q) (i₁ i₂ : Fin p),
         reflBlockSize p (j.val + 1) ≤ i₁.val → i₁ ≤ i₂ → i₂.val < reflBlockSize p j.val →
         LexGe (M i₁) (M i₂)) ∧
       (∀ (i₁ i₂ : Fin p), i₁ ≤ i₂ → i₂.val < reflBlockSize p q → LexGe (M i₁) (M i₂))) := rfl

lemma satisfiesColReflHandling_iff {p q : ℕ} {ξ : Fin q → ℝ} {M : Matrix (Fin p) (Fin q) ℝ} :
    SatisfiesColReflHandling ξ M ↔
      ((∀ (j : Fin q) (i : Fin p), i.val < reflBlockSize p (j.val + 1) → ξ j ≤ M i j) ∧
       (∀ (j : Fin q) (i₁ i₂ : Fin p),
         reflBlockSize p (j.val + 1) ≤ i₁.val → i₁ ≤ i₂ → i₂.val < reflBlockSize p j.val →
         LexGe (M i₁) (M i₂)) ∧
       (∀ (i₁ i₂ : Fin p), i₁ ≤ i₂ → i₂.val < reflBlockSize p q → LexGe (M i₁) (M i₂))) :=
  Iff.rfl

private theorem exists_perm_prefix_subset {p k : ℕ} {G : Finset (Fin p)} (hk : k ≤ G.card) :
    ∃ π : Equiv.Perm (Fin p), ∀ i : Fin p, i.val < k → π⁻¹ i ∈ G := by
  classical
  obtain ⟨G', hG'sub, hG'card⟩ := Finset.exists_subset_card_eq hk
  have hkp : k ≤ p := hk.trans ((Finset.card_le_univ G).trans_eq (Fintype.card_fin p))
  let P : Fin p → Prop := fun i ↦ i.val < k; let Q : Fin p → Prop := fun i ↦ i ∈ G'
  have hP_card : Fintype.card {i : Fin p // P i} = k := by
    let e : {i : Fin p // P i} ≃ Fin k :=
      { toFun := fun i ↦ ⟨i.1.val, i.2⟩
        invFun := fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hkp⟩, i.isLt⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hQ_card : Fintype.card {i : Fin p // Q i} = k := by simpa [Q] using hG'card
  have hPn_card : Fintype.card {i : Fin p // ¬ P i} = p - k := by
    have hsum := Fintype.card_subtype_compl P; rwa [Fintype.card_fin, hP_card] at hsum
  have hQn_card : Fintype.card {i : Fin p // ¬ Q i} = p - k := by
    have hsum := Fintype.card_subtype_compl Q; rwa [Fintype.card_fin, hQ_card] at hsum
  let e₁ : {i : Fin p // P i} ≃ {i : Fin p // Q i} :=
    (Fintype.equivFinOfCardEq hP_card).trans (Fintype.equivFinOfCardEq hQ_card).symm
  let e₂ : {i : Fin p // ¬ P i} ≃ {i : Fin p // ¬ Q i} :=
    (Fintype.equivFinOfCardEq hPn_card).trans (Fintype.equivFinOfCardEq hQn_card).symm
  let τ : Equiv.Perm (Fin p) :=
    ((Equiv.sumCompl P).symm.trans (Equiv.sumCongr e₁ e₂)).trans (Equiv.sumCompl Q)
  refine ⟨τ⁻¹, fun i hi ↦ ?_⟩
  have hτ : τ i = (e₁ ⟨i, hi⟩).1 := by
    change (Equiv.sumCompl Q) ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl P).symm i)) = _
    rw [Equiv.sumCompl_symm_apply_of_pos (p := P) hi, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
  rw [inv_inv, hτ]; exact hG'sub (e₁ ⟨i, hi⟩).2

private def liftPrefixPerm {p n₁ : ℕ} (hn₁ : n₁ ≤ p) (π : Equiv.Perm (Fin n₁)) :
    Equiv.Perm (Fin p) where
  toFun i := if h : i.val < n₁ then
    ⟨(π ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (π ⟨i.val, h⟩).isLt hn₁⟩ else i
  invFun i := if h : i.val < n₁ then
    ⟨(π⁻¹ ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (π⁻¹ ⟨i.val, h⟩).isLt hn₁⟩ else i
  left_inv i := by
    by_cases h : i.val < n₁
    · have h' : (π ⟨i.val, h⟩).val < n₁ := (π ⟨i.val, h⟩).isLt; ext; simp [h, h']
    · simp [h]
  right_inv i := by
    by_cases h : i.val < n₁
    · ext; simp [h]
    · simp [h]

private lemma liftPrefixPerm_inv_lt {p n₁ : ℕ} (hn₁ : n₁ ≤ p) (π : Equiv.Perm (Fin n₁))
    {i : Fin p} (hi : i.val < n₁) :
    ((liftPrefixPerm hn₁ π)⁻¹ i).val = (π⁻¹ ⟨i.val, hi⟩).val := by
  change (if h : i.val < n₁ then
    (⟨(π⁻¹ ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (π⁻¹ ⟨i.val, h⟩).isLt hn₁⟩ : Fin p) else i).val = _
  simp [hi]

private theorem exists_colRefl_rowPerm_upperHalf (q : ℕ) :
    ∀ {p : ℕ} (ξ : Fin q → ℝ) (M : Matrix (Fin p) (Fin q) ℝ),
      ∃ (π : Equiv.Perm (Fin p)) (s : Fin q → Bool),
        ∀ (j : Fin q) (i : Fin p), i.val < reflBlockSize p (j.val + 1) →
          ξ j ≤ colReflAction ξ s (rowPermAction π M) i j := by
  classical
  induction q with
  | zero => intro p ξ M; exact ⟨1, Fin.elim0, fun j ↦ Fin.elim0 j⟩
  | succ q ih =>
    intro p ξ M
    let A : Finset (Fin p) := Finset.univ.filter fun i ↦ ξ 0 ≤ M i 0
    let B : Finset (Fin p) := Finset.univ.filter fun i ↦ M i 0 < ξ 0
    have hAB : A.card + B.card = p := by
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
        rw [Finset.mem_filter] at hiA hiB; exact not_lt_of_ge hiA.2 hiB.2
      have hunion : A ∪ B = Finset.univ := by
        ext i
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_or_gt (ξ 0) (M i 0)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    let n₁ : ℕ := reflBlockSize p 1
    let s0 : Bool := decide (A.card < n₁)
    let M₀ : Matrix (Fin p) (Fin (q + 1)) ℝ :=
      colReflAction ξ (Fin.cons s0 (fun _ ↦ false)) M
    let G : Finset (Fin p) := Finset.univ.filter fun i ↦ ξ 0 ≤ M₀ i 0
    have hG_card : n₁ ≤ G.card := by
      by_cases hs0 : A.card < n₁
      · have hs0_true : s0 = true := decide_eq_true hs0
        have hn₁_def : n₁ = (p + 1) / 2 := rfl
        have hB_ge : n₁ ≤ B.card := by omega
        have hBG : B ⊆ G := fun i hiB ↦ by
          rw [Finset.mem_filter] at hiB ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [M₀, colReflAction_apply, Fin.cons_zero, hs0_true, ↓reduceIte]; linarith
        exact hB_ge.trans (Finset.card_le_card hBG)
      · have hs0_false : s0 = false := decide_eq_false hs0
        have hAG : A ⊆ G := fun i hiA ↦ by
          rw [Finset.mem_filter] at hiA ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [M₀, colReflAction_apply, Fin.cons_zero, hs0_false, Bool.false_eq_true,
            ↓reduceIte]
          exact hiA.2
        exact (le_of_not_gt hs0).trans (Finset.card_le_card hAG)
    obtain ⟨π₀, hπ₀⟩ := exists_perm_prefix_subset hG_card
    let M₁ : Matrix (Fin p) (Fin (q + 1)) ℝ := rowPermAction π₀ M₀
    have hn₁_le : n₁ ≤ p := reflBlockSize_le_self p 1
    let Mtop : Matrix (Fin n₁) (Fin q) ℝ :=
      Matrix.of fun i j ↦ M₁ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn₁_le⟩ j.succ
    let ξtail : Fin q → ℝ := fun j ↦ ξ j.succ
    obtain ⟨πtop, stail, htop⟩ := ih ξtail Mtop
    let πext : Equiv.Perm (Fin p) := liftPrefixPerm hn₁_le πtop
    refine ⟨πext * π₀, Fin.cons s0 stail, fun j i hi ↦ ?_⟩
    have hcomm : colReflAction ξ (Fin.cons s0 stail) (rowPermAction (πext * π₀) M) =
        colReflAction ξ (Fin.cons false stail) (rowPermAction πext M₁) := by
      let s₁ : Fin (q + 1) → Bool := Fin.cons false stail
      let s₂ : Fin (q + 1) → Bool := Fin.cons s0 (fun _ ↦ false)
      have hmask : (fun k : Fin (q + 1) ↦ xor (s₁ k) (s₂ k)) = Fin.cons s0 stail := by
        funext k; refine Fin.cases ?_ ?_ k <;> simp [s₁, s₂]
      rw [rowPermAction_mul]; dsimp only [M₁, M₀]
      rw [rowPermAction_colReflAction_comm π₀, rowPermAction_colReflAction_comm πext,
        ← colReflAction_xor, hmask]
    rw [hcomm]; revert hi; refine Fin.cases (fun hi0 ↦ ?_) (fun j' hij' ↦ ?_) j
    · have hi_n₁ : i.val < n₁ := hi0
      have hinv_lt : (πext⁻¹ i).val < n₁ := by
        rw [liftPrefixPerm_inv_lt hn₁_le πtop hi_n₁]; exact (πtop⁻¹ ⟨i.val, hi_n₁⟩).isLt
      have hG_mem := hπ₀ (πext⁻¹ i) hinv_lt
      rw [Finset.mem_filter] at hG_mem
      simpa [M₁, rowPermAction_apply] using hG_mem.2
    · have hblk_eq : reflBlockSize p (j'.succ.val + 1) = reflBlockSize n₁ (j'.val + 1) := by
        simpa [n₁, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (reflBlockSize_add p 1 (j'.val + 1)).symm
      rw [hblk_eq] at hij'
      have hi_n₁ : i.val < n₁ := lt_of_lt_of_le hij' (reflBlockSize_le_self n₁ (j'.val + 1))
      have hspec := htop j' ⟨i.val, hi_n₁⟩ hij'
      have hinv_eq : πext⁻¹ i = ⟨(πtop⁻¹ ⟨i.val, hi_n₁⟩).val,
          Nat.lt_of_lt_of_le (πtop⁻¹ ⟨i.val, hi_n₁⟩).isLt hn₁_le⟩ := by
        ext; exact liftPrefixPerm_inv_lt hn₁_le πtop hi_n₁
      simpa [colReflAction_apply, rowPermAction_apply, Mtop, ξtail, hinv_eq] using hspec

private def sameReflBlock (p q : ℕ) (i₁ i₂ : Fin p) : Prop :=
  ∀ k : Fin (q + 1), i₁.val < reflBlockSize p k.val ↔ i₂.val < reflBlockSize p k.val

private lemma sameReflBlock_of_interval {p q : ℕ} {j : Fin q} {i₁ i₂ : Fin p}
    (hlow : reflBlockSize p (j.val + 1) ≤ i₁.val) (hle : i₁ ≤ i₂)
    (hhigh : i₂.val < reflBlockSize p j.val) : sameReflBlock p q i₁ i₂ := by
  intro k
  rcases le_or_gt k.val j.val with hkj | hjk
  · have hmono := reflBlockSize_le (p := p) hkj
    exact ⟨fun _ ↦ lt_of_lt_of_le hhigh hmono,
      fun _ ↦ lt_of_lt_of_le (lt_of_le_of_lt hle hhigh) hmono⟩
  · have hmono := reflBlockSize_le (p := p) hjk
    exact ⟨fun h ↦ absurd h (not_lt_of_ge (hmono.trans hlow)),
      fun h ↦ absurd h (not_lt_of_ge ((hmono.trans hlow).trans hle))⟩

private lemma sameReflBlock_of_top {p q : ℕ} {i₁ i₂ : Fin p}
    (hle : i₁ ≤ i₂) (hhigh : i₂.val < reflBlockSize p q) : sameReflBlock p q i₁ i₂ := by
  intro k
  have hmono := reflBlockSize_le (p := p) (Nat.lt_succ_iff.mp k.isLt)
  exact ⟨fun _ ↦ lt_of_lt_of_le hhigh hmono,
    fun _ ↦ lt_of_lt_of_le (lt_of_le_of_lt (Fin.le_def.mp hle) hhigh) hmono⟩

private lemma lexGe_of_sameReflBlock_max {p q : ℕ} {M₀ : Matrix (Fin p) (Fin q) ℝ}
    {H : Finset (Equiv.Perm (Fin p))} {τ₀ : Equiv.Perm (Fin p)}
    (hH_mem : ∀ τ, (∀ i, sameReflBlock p q (τ i) i) → τ ∈ H)
    (hτ₀_blk : ∀ i, sameReflBlock p q (τ₀ i) i)
    (hmax : ∀ τ ∈ H, toLex (rowMajorVec (rowPermAction τ M₀)) ≤
      toLex (rowMajorVec (rowPermAction τ₀ M₀)))
    {i₁ i₂ : Fin p} (hle : i₁ ≤ i₂) (hsame : sameReflBlock p q i₁ i₂) :
    LexGe (rowPermAction τ₀ M₀ i₁) (rowPermAction τ₀ M₀ i₂) := by
  refine lexGe_of_rowMajorVec_swap hle ?_
  have hswap_blk : ∀ i, sameReflBlock p q (Equiv.swap i₁ i₂ i) i := fun i k ↦ by
    by_cases h1 : i = i₁
    · subst h1; simpa using (hsame k).symm
    · by_cases h2 : i = i₂
      · subst h2; simpa using hsame k
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hprod_mem : Equiv.swap i₁ i₂ * τ₀ ∈ H := hH_mem _ fun i k ↦
    (hswap_blk (τ₀ i) k).trans (hτ₀_blk i k)
  rw [lexGe_toLex_iff, ← rowPermAction_mul]; exact hmax _ hprod_mem

/-- For any real `p × q` matrix `M` and column reflection centers `ξ`, there exist a row
permutation `π` and column reflections `s` such that `colReflAction ξ s (rowPermAction π M)`
satisfies `SatisfiesColReflHandling ξ`: the first `reflBlockSize p (j + 1)` rows in column `j`
are at least `ξ j`, and each of the `q + 1` resulting row blocks is lexicographically sorted. -/
theorem prop_handlerefl {p q : ℕ} (ξ : Fin q → ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    ∃ (π : Equiv.Perm (Fin p)) (s : Fin q → Bool),
      SatisfiesColReflHandling ξ (colReflAction ξ s (rowPermAction π M)) := by
  classical
  obtain ⟨π₀, s, hupper⟩ := exists_colRefl_rowPerm_upperHalf q ξ M
  let M₀ : Matrix (Fin p) (Fin q) ℝ := colReflAction ξ s (rowPermAction π₀ M)
  let H : Finset (Equiv.Perm (Fin p)) :=
    Finset.univ.filter fun τ ↦ ∀ i : Fin p, sameReflBlock p q (τ i) i
  have h1_mem : (1 : Equiv.Perm (Fin p)) ∈ H :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 1, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨τ₀, hτ₀_mem, hmax⟩ := Finset.exists_max_image H
    (fun τ ↦ toLex (rowMajorVec (rowPermAction τ M₀))) ⟨1, h1_mem⟩
  have hτ₀_blk : ∀ i : Fin p, sameReflBlock p q (τ₀ i) i := (Finset.mem_filter.mp hτ₀_mem).2
  have hM'_eq : rowPermAction τ₀ M₀ = colReflAction ξ s (rowPermAction (τ₀ * π₀) M) := by
    dsimp only [M₀]; rw [rowPermAction_colReflAction_comm, ← rowPermAction_mul]
  have hH_mem : ∀ τ, (∀ i, sameReflBlock p q (τ i) i) → τ ∈ H := fun τ h ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ τ, h⟩
  refine ⟨τ₀ * π₀, s, satisfiesColReflHandling_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [← hM'_eq]; intro j i hi
    have hinv_lt : (τ₀⁻¹ i).val < reflBlockSize p (j.val + 1) := by
      have hsame := hτ₀_blk (τ₀⁻¹ i) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      rw [show τ₀ (τ₀⁻¹ i) = i from by simp] at hsame; exact hsame.mp hi
    simpa [M₀, rowPermAction_apply] using hupper j (τ₀⁻¹ i) hinv_lt
  · rw [← hM'_eq]; intro j i₁ i₂ hlow hle hhigh
    exact lexGe_of_sameReflBlock_max hH_mem hτ₀_blk hmax hle
      (sameReflBlock_of_interval hlow hle hhigh)
  · rw [← hM'_eq]; intro i₁ i₂ hle hhigh
    exact lexGe_of_sameReflBlock_max hH_mem hτ₀_blk hmax hle (sameReflBlock_of_top hle hhigh)

/-- Two-column zero-centered specialization of `prop_handlerefl`: for any `D × 2` real matrix `M`,
some row permutation and column reflections around `0` place the first `reflBlockSize D 1` entries
of column `0` and the first `reflBlockSize D 2` entries of column `1` in `[0, ∞)` while
lexicographically sorting each of the three row blocks `[0, reflBlockSize D 2)`,
`[reflBlockSize D 2, reflBlockSize D 1)`, and `[reflBlockSize D 1, D)`. -/
theorem prop_handlerefl_two {D : ℕ} (M : Matrix (Fin D) (Fin 2) ℝ) :
    ∃ (π : Equiv.Perm (Fin D)) (s : Fin 2 → Bool),
      let M' := colReflAction 0 s (rowPermAction π M)
      (∀ i : Fin D, i.val < reflBlockSize D 1 → 0 ≤ M' i 0) ∧
      (∀ i : Fin D, i.val < reflBlockSize D 2 → 0 ≤ M' i 1) ∧
      (∀ i₁ i₂ : Fin D, reflBlockSize D 1 ≤ i₁.val → i₁ ≤ i₂ → LexGe (M' i₁) (M' i₂)) ∧
      (∀ i₁ i₂ : Fin D, reflBlockSize D 2 ≤ i₁.val → i₁ ≤ i₂ →
        i₂.val < reflBlockSize D 1 → LexGe (M' i₁) (M' i₂)) ∧
      (∀ i₁ i₂ : Fin D, i₁ ≤ i₂ → i₂.val < reflBlockSize D 2 → LexGe (M' i₁) (M' i₂)) := by
  obtain ⟨π, s, h⟩ := prop_handlerefl (0 : Fin 2 → ℝ) M
  obtain ⟨h1, h2, h3⟩ := satisfiesColReflHandling_iff.mp h
  exact ⟨π, s, fun i hi ↦ h1 0 i hi, fun i hi ↦ h1 1 i hi,
    fun i₁ i₂ hlow hle ↦ h2 0 i₁ i₂ hlow hle i₂.isLt,
    fun i₁ i₂ hlow hle hhigh ↦ h2 1 i₁ i₂ hlow hle hhigh, h3⟩

end ColumnReflections

section CombinedErratumAndRepair

/-- Explicit `3 × 3` real matrix `[[-1, 1, 2], [2, 1, -1], [-1, -2, -1]]` witnessing that
nested column-reflection upper-half restrictions (`SatisfiesColReflHandling 0`) cannot in general
be satisfied simultaneously with column-lexicographic sorting (`ColsLexSorted`). -/
def counterexampleMat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -1 | 0, 1 => 1  | 0, 2 => 2
    | 1, 0 => 2  | 1, 1 => 1  | 1, 2 => -1
    | 2, 0 => -1 | 2, 1 => -2 | _, _ => -1

lemma counterexampleMat3_def :
    counterexampleMat3 = Matrix.of (fun i j : Fin 3 ↦
      match i.val, j.val with
      | 0, 0 => (-1 : ℝ) | 0, 1 => 1  | 0, 2 => 2
      | 1, 0 => 2        | 1, 1 => 1  | 1, 2 => -1
      | 2, 0 => -1       | 2, 1 => -2 | _, _ => -1) := rfl

private lemma counterexampleMat3_entry_vals (i j : Fin 3) :
    counterexampleMat3 i j = 1 ∨ counterexampleMat3 i j = -1 ∨
      counterexampleMat3 i j = 2 ∨ counterexampleMat3 i j = -2 := by
  fin_cases i <;> fin_cases j <;> simp [counterexampleMat3]

private lemma counterexampleMat3_row_has_two (i : Fin 3) :
    ∃ j : Fin 3, |counterexampleMat3 i j| = 2 := by
  fin_cases i
  · exact ⟨2, by simp [counterexampleMat3]⟩
  · exact ⟨0, by simp [counterexampleMat3]⟩
  · exact ⟨1, by simp [counterexampleMat3]⟩

private lemma counterexampleMat3_col_opp_of_abs_two {i i' j : Fin 3} (hne : i ≠ i')
    (htwo : |counterexampleMat3 i j| = 2) :
    counterexampleMat3 i j * counterexampleMat3 i' j < 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> simp [counterexampleMat3] at hne htwo ⊢

/-- No row permutation, column permutation, and column reflections around `0` applied to
`counterexampleMat3` can simultaneously make `M' 0 0, M' 1 0, M' 0 1, M' 0 2 ≥ 0` and
`M' 0 0 ≥ M' 0 1 ≥ M' 0 2`. -/
theorem not_exists_colRefl_and_firstRow_sorted_counterexampleMat3 :
    ¬ ∃ (π : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
      let M' := colReflAction 0 s (colPermAction σ (rowPermAction π counterexampleMat3))
      0 ≤ M' 0 0 ∧ 0 ≤ M' 1 0 ∧ 0 ≤ M' 0 1 ∧ 0 ≤ M' 0 2 ∧
        M' 0 1 ≤ M' 0 0 ∧ M' 0 2 ≤ M' 0 1 := by
  rintro ⟨π, σ, s, h00, h10, h01, h02, hs01, hs12⟩
  let M' := colReflAction (0 : Fin 3 → ℝ) s (colPermAction σ (rowPermAction π counterexampleMat3))
  have hcol_abs : ∀ j : Fin 3, |M' 0 j| = |counterexampleMat3 (π⁻¹ 0) (σ⁻¹ j)| := fun j ↦ by
    simp only [M', colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub, colPermAction_apply,
      rowPermAction_apply]
    cases s j <;> simp [abs_neg]
  have habs_two : |counterexampleMat3 (π⁻¹ 0) (σ⁻¹ 0)| = 2 := by
    obtain ⟨j₀, hj₀⟩ := counterexampleMat3_row_has_two (π⁻¹ 0)
    have hle_j : ∀ k : Fin 3, |M' 0 k| ≤ M' 0 0 := fun k ↦ by
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · rw [abs_of_nonneg h00]
      · rw [abs_of_nonneg h01]; exact hs01
      · rw [abs_of_nonneg h02]; exact hs12.trans hs01
    have hle_j₀ := hle_j (σ j₀)
    have h00_ge2 : (2 : ℝ) ≤ M' 0 0 := by
      have htmp := hcol_abs (σ j₀)
      have hj_eq : σ⁻¹ (σ j₀) = j₀ := by simp
      rw [hj_eq, hj₀] at htmp
      linarith
    have h_abs_eq : |M' 0 0| = 1 ∨ |M' 0 0| = 2 := by
      rw [hcol_abs 0]
      rcases counterexampleMat3_entry_vals (π⁻¹ 0) (σ⁻¹ 0) with h | h | h | h <;>
        rw [h] <;> norm_num
    have h00_abs2 : |M' 0 0| = 2 := by
      rcases h_abs_eq with h1 | h2
      · rw [abs_of_nonneg h00] at h1; linarith
      · exact h2
    rwa [← hcol_abs 0]
  have hne : π⁻¹ 0 ≠ π⁻¹ 1 := fun heq ↦ absurd (π⁻¹.injective heq) (by decide)
  have hopp := counterexampleMat3_col_opp_of_abs_two hne habs_two
  have hprod_nonneg : 0 ≤ M' 0 0 * M' 1 0 := mul_nonneg h00 h10
  simp only [M', colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub, colPermAction_apply,
    rowPermAction_apply] at hprod_nonneg
  cases hs0 : s 0 <;> simp only [hs0, ↓reduceIte, Bool.false_eq_true, neg_mul_neg] at hprod_nonneg
  · exact not_lt_of_ge hprod_nonneg hopp
  · exact not_lt_of_ge hprod_nonneg hopp

/-- No choice of row permutation, column permutation, and column reflections around `0` applied to
`counterexampleMat3` can simultaneously satisfy `SatisfiesColReflHandling 0` and
`ColsLexSorted`. -/
theorem not_exists_satisfiesColReflHandling_and_colsLexSorted_counterexampleMat3 :
    ¬ ∃ (π : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
      let M' := colReflAction 0 s (colPermAction σ (rowPermAction π counterexampleMat3))
      SatisfiesColReflHandling 0 M' ∧ ColsLexSorted M' := by
  rintro ⟨π, σ, s, hrefl, hcols⟩
  obtain ⟨hupper, _, _⟩ := satisfiesColReflHandling_iff.mp hrefl
  have hcols' := rowsLexSorted_iff.mp (colsLexSorted_iff.mp hcols)
  refine not_exists_colRefl_and_firstRow_sorted_counterexampleMat3 ⟨π, σ, s, ?_⟩
  refine ⟨hupper 0 0 (by decide), hupper 0 1 (by decide), hupper 1 0 (by decide),
    hupper 2 0 (by decide), ?_, ?_⟩
  · exact lexGe_zero_le (by decide : 0 < 3) (hcols' 0 1 (by decide))
  · exact lexGe_zero_le (by decide : 0 < 3) (hcols' 1 2 (by decide))

/-- For any real `p × q` matrix `M` and uniform column reflection center `c`, there exist a row
permutation `π`, a column permutation `σ`, and column reflections `s` around `c` such that
`M' := colReflAction (fun _ ↦ c) s (colPermAction σ (rowPermAction π M))` has both
lexicographically sorted rows (`RowsLexSorted M'`) and lexicographically sorted columns
(`ColsLexSorted M'`), as well as `c ≤ M' 0 j` across the entire first row when `0 < p`. -/
theorem exists_rowPerm_colPerm_colRefl_sorted_firstRow_nonneg {p q : ℕ} (c : ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    ∃ (π : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) (s : Fin q → Bool),
      let M' := colReflAction (fun _ ↦ c) s (colPermAction σ (rowPermAction π M))
      RowsLexSorted M' ∧ ColsLexSorted M' ∧ (∀ (hp : 0 < p) (j : Fin q), c ≤ M' ⟨0, hp⟩ j) := by
  classical
  let ξ : Fin q → ℝ := fun _ ↦ c
  let act : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) × (Fin q → Bool) →
      Matrix (Fin p) (Fin q) ℝ :=
    fun g ↦ colReflAction ξ g.2.2 (colPermAction g.2.1 (rowPermAction g.1 M))
  obtain ⟨⟨π₀, σ₀, s₀⟩, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Equiv.Perm (Fin p) × Equiv.Perm (Fin q) × (Fin q → Bool)))
    (fun g ↦ toLex (rowMajorVec (act g))) ⟨(1, 1, fun _ ↦ false), Finset.mem_univ _⟩
  let M' : Matrix (Fin p) (Fin q) ℝ := act (π₀, σ₀, s₀)
  refine ⟨π₀, σ₀, s₀, ?_, ?_, ?_⟩
  · rw [rowsLexSorted_iff_rowMajorVec_lexMax]
    intro π
    have hcomm : rowPermAction π M' = act (π * π₀, σ₀, s₀) := by
      dsimp only [M', act]
      rw [rowPermAction_colReflAction_comm, rowPermAction_colPermAction_comm, ← rowPermAction_mul]
    rw [hcomm, lexGe_toLex_iff]
    exact hmax (π * π₀, σ₀, s₀) (Finset.mem_univ _)
  · rw [colsLexSorted_iff_rowMajorVec_lexMax]
    intro σ
    have hcomm : colPermAction σ M' = act (π₀, σ * σ₀, fun j ↦ s₀ (σ⁻¹ j)) := by
      dsimp only [M', act, ξ]
      rw [colPermAction_colReflAction_const, ← colPermAction_mul]
    rw [hcomm, lexGe_toLex_iff]
    exact hmax (π₀, σ * σ₀, fun j ↦ s₀ (σ⁻¹ j)) (Finset.mem_univ _)
  · intro hp j
    let sflip : Fin q → Bool := fun k ↦ decide (k = j)
    have hle_flip : LexGe (rowMajorVec M') (rowMajorVec (colReflAction ξ sflip M')) := by
      have hact : colReflAction ξ sflip M' = act (π₀, σ₀, fun k ↦ xor (sflip k) (s₀ k)) := by
        dsimp only [M', act]
        rw [← colReflAction_xor]
      rw [hact, lexGe_toLex_iff]
      exact hmax (π₀, σ₀, fun k ↦ xor (sflip k) (s₀ k)) (Finset.mem_univ _)
    let k₀ : Fin (p * q) := finProdFinEquiv (⟨0, hp⟩, j)
    have hpref : ∀ k : Fin (p * q), k < k₀ →
        rowMajorVec M' k = rowMajorVec (colReflAction ξ sflip M') k := by
      intro k hk
      obtain ⟨⟨i, j'⟩, rfl⟩ := finProdFinEquiv.surjective k
      have hk_val : j'.val + q * i.val < j.val := by
        simpa [k₀, Fin.lt_def, finProdFinEquiv] using hk
      have hj_lt : j.val < q := j.isLt
      have hi0 : i.val = 0 := by
        by_contra hne
        have hpos : 1 ≤ i.val := Nat.pos_of_ne_zero hne
        have hqle : q * 1 ≤ q * i.val := Nat.mul_le_mul_left q hpos
        omega
      have hj'_ne : j' ≠ j := fun heq ↦ by subst heq; omega
      simp [rowMajorVec_apply, colReflAction_apply, sflip, hj'_ne]
    have hle_k₀ := lexGe_iff_forall_le.mp hle_flip k₀ hpref
    simp only [k₀, rowMajorVec_apply, finProdFinEquiv.symm_apply_apply, colReflAction_apply,
      sflip, decide_true, ↓reduceIte, ξ] at hle_k₀
    linarith

end CombinedErratumAndRepair

end Papers.arxiv_2405_08379
