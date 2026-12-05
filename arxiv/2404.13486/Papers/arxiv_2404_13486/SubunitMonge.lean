module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Subunit-Monge Matrices and Implicit Min-Plus Multiplication

This module formalizes Section 2.1 of Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge
Matrix Multiplication, with Applications to LIS* (`arXiv:2404.13486`), together with the algebraic
properties of the implicit subunit-Monge matrix multiplication `boxdot` ($\boxdot$).

## Main definitions

- `IsSubPermMatrix`, `IsPermMatrix`: 0–1 matrix predicates for sub-permutation and permutation
  matrices, shown equivalent to Mathlib's `PEquiv (Fin m) (Fin n)` and `Equiv.Perm (Fin n)`.
- `distMatrix`: the distribution matrix $M^\Sigma(i, j) = \sum_{r \ge i, c < j} M(r, c)$.
- `minPlusProd`: the $(\min, +)$-product of two distribution tables.
- `boxdot`, `permBoxdot`: computable implicit subunit-Monge and unit-Monge matrix products
  $P_A \boxdot P_B$.

## Main results

- `existsUnique_subPerm_minPlusProd`, `existsUnique_perm_minPlusProd`: Tiskin's closure and
  uniqueness lemmas (Section 2.1, `main.tex:310-316`).
- `distMatrix_boxdot`, `boxdot_assoc`, `boxdot_refl_left`, `boxdot_refl_right`: fundamental
  identities of $\boxdot$.
- `permBoxdot_padPermId`: bottom-right identity padding commutes with `permBoxdot`.
-/

public section

namespace Papers.arxiv_2404_13486

/-- Helper: when at most one index satisfies `p`, `Fin.find? p = some i` iff `p i = true`. -/
theorem fin_find?_eq_some_iff_of_unique {n : ℕ} (p : Fin n → Bool)
    (huniq : ∀ i j, p i = true → p j = true → i = j) (i : Fin n) :
    Fin.find? p = some i ↔ p i = true := by
  rw [← Option.mem_def, Fin.mem_find?_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hi
    refine ⟨hi, fun j hlt hj ↦ ?_⟩
    exact ne_of_lt hlt (huniq j i hj hi)

/-- An `m × n` natural-number matrix is a sub-permutation matrix iff every entry is `0` or `1`,
and every row sum and column sum is at most `1` (`main.tex:294-298`). -/
structure IsSubPermMatrix {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℕ) : Prop where
  /-- Every entry is `0` or `1`. -/
  entry_zero_or_one : ∀ i j, P i j = 0 ∨ P i j = 1
  /-- Every row contains at most one `1`. -/
  row_sum_le_one : ∀ i, ∑ j : Fin n, P i j ≤ 1
  /-- Every column contains at most one `1`. -/
  col_sum_le_one : ∀ j, ∑ i : Fin m, P i j ≤ 1

/-- An `n × n` natural-number matrix is a permutation matrix iff every entry is `0` or `1`,
and every row sum and column sum equals `1` (`main.tex:300-304`). -/
structure IsPermMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℕ) : Prop where
  /-- Every entry is `0` or `1`. -/
  entry_zero_or_one : ∀ i j, P i j = 0 ∨ P i j = 1
  /-- Every row contains exactly one `1`. -/
  row_sum_eq_one : ∀ i, ∑ j : Fin n, P i j = 1
  /-- Every column contains exactly one `1`. -/
  col_sum_eq_one : ∀ j, ∑ i : Fin n, P i j = 1

/-- Every permutation matrix is a sub-permutation matrix. -/
theorem IsPermMatrix.isSubPermMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℕ}
    (hP : IsPermMatrix P) : IsSubPermMatrix P where
  entry_zero_or_one := hP.entry_zero_or_one
  row_sum_le_one i := (hP.row_sum_eq_one i).le
  col_sum_le_one j := (hP.col_sum_eq_one j).le

/-- The matrix of any partial equivalence `PEquiv (Fin m) (Fin n)` is a sub-permutation matrix. -/
theorem isSubPermMatrix_pequiv_toMatrix {m n : ℕ} (f : Fin m ≃. Fin n) :
    IsSubPermMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) where
  entry_zero_or_one i j := by
    simp only [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  row_sum_le_one i := by
    simp only [PEquiv.toMatrix_apply]
    cases h : f i with
    | none => simp
    | some k =>
      have h1 : ∀ j : Fin n, (if j ∈ some k then (1 : ℕ) else 0) = if j = k then 1 else 0 := by
        intro j; simp [Option.mem_def, eq_comm]
      simp_rw [h1]
      simp
  col_sum_le_one j := by
    simp only [PEquiv.toMatrix_apply]
    cases h : f.symm j with
    | none =>
      have h1 : ∀ i : Fin m, j ∉ f i := by
        intro i hj
        rw [← PEquiv.mem_iff_mem, h] at hj
        simp at hj
      simp [h1]
    | some k =>
      have h1 : ∀ i : Fin m, (if j ∈ f i then (1 : ℕ) else 0) = if i = k then 1 else 0 := by
        intro i
        have hmem : j ∈ f i ↔ i = k := by
          rw [← PEquiv.mem_iff_mem, h, Option.mem_def, Option.some.injEq]
          exact eq_comm
        simp [hmem]
      simp_rw [h1]
      simp

/-- The permutation matrix of any `Equiv.Perm (Fin n)` satisfies `IsPermMatrix`. -/
theorem isPermMatrix_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsPermMatrix (σ.permMatrix ℕ) where
  entry_zero_or_one i j := by
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    split_ifs <;> simp
  row_sum_eq_one i := by
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    have : ∀ j : Fin n, (if σ i = j then (1 : ℕ) else 0) = if j = σ i then 1 else 0 := by
      intro j; simp [eq_comm]
    simp [this]
  col_sum_eq_one j := by
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    have : ∀ i : Fin n, (if σ i = j then (1 : ℕ) else 0) = if i = σ.symm j then 1 else 0 := by
      intro i; simp [Equiv.eq_symm_apply]
    simp [this]

/-- Every sub-permutation matrix arises uniquely from a `PEquiv (Fin m) (Fin n)`. -/
theorem exists_pequiv_of_isSubPermMatrix {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℕ}
    (hP : IsSubPermMatrix P) :
    ∃ f : Fin m ≃. Fin n, (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) = P := by
  have hrow_uniq : ∀ i j₁ j₂, P i j₁ = 1 → P i j₂ = 1 → j₁ = j₂ := by
    intro i j₁ j₂ h₁ h₂
    by_contra hne
    have hsum := hP.row_sum_le_one i
    have hge : P i j₁ + P i j₂ ≤ ∑ j : Fin n, P i j := by
      have := Finset.sum_le_sum_of_subset (f := fun j ↦ P i j)
        (Finset.subset_univ ({j₁, j₂} : Finset (Fin n)))
      simpa [Finset.sum_pair hne] using this
    omega
  have hcol_uniq : ∀ i₁ i₂ j, P i₁ j = 1 → P i₂ j = 1 → i₁ = i₂ := by
    intro i₁ i₂ j h₁ h₂
    by_contra hne
    have hsum := hP.col_sum_le_one j
    have hge : P i₁ j + P i₂ j ≤ ∑ i : Fin m, P i j := by
      have := Finset.sum_le_sum_of_subset (f := fun i ↦ P i j)
        (Finset.subset_univ ({i₁, i₂} : Finset (Fin m)))
      simpa [Finset.sum_pair hne] using this
    omega
  have hrow_find : ∀ i j, Fin.find? (fun c : Fin n ↦ decide (P i c = 1)) = some j ↔ P i j = 1 := by
    intro i j
    rw [fin_find?_eq_some_iff_of_unique _ (fun c₁ c₂ h₁ h₂ ↦
      hrow_uniq i c₁ c₂ (of_decide_eq_true h₁) (of_decide_eq_true h₂)), decide_eq_true_eq]
  have hcol_find : ∀ i j, Fin.find? (fun r : Fin m ↦ decide (P r j = 1)) = some i ↔ P i j = 1 := by
    intro i j
    rw [fin_find?_eq_some_iff_of_unique _ (fun r₁ r₂ h₁ h₂ ↦
      hcol_uniq r₁ r₂ j (of_decide_eq_true h₁) (of_decide_eq_true h₂)), decide_eq_true_eq]
  refine ⟨{
    toFun := fun i ↦ Fin.find? fun j ↦ decide (P i j = 1)
    invFun := fun j ↦ Fin.find? fun i ↦ decide (P i j = 1)
    inv := fun i j ↦ by rw [hcol_find, hrow_find]
  }, ?_⟩
  ext i j
  simp only [PEquiv.toMatrix_apply, PEquiv.coe_mk_apply, Option.mem_def, hrow_find]
  split_ifs with h
  · exact h.symm
  · rcases hP.entry_zero_or_one i j with h0 | h1
    · exact h0.symm
    · exact absurd h1 h

/-- Every permutation matrix arises uniquely from an `Equiv.Perm (Fin n)`. -/
theorem exists_perm_of_isPermMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℕ}
    (hP : IsPermMatrix P) : ∃ σ : Equiv.Perm (Fin n), σ.permMatrix ℕ = P := by
  rcases exists_pequiv_of_isSubPermMatrix hP.isSubPermMatrix with ⟨f, hf⟩
  have hsome : ∀ i : Fin n, (f i).isSome := by
    intro i
    by_contra hnone
    have hfn : f i = none := Option.not_isSome_iff_eq_none.mp hnone
    have hrow := hP.row_sum_eq_one i
    rw [← hf] at hrow
    simp [PEquiv.toMatrix_apply, hfn] at hrow
  have hsymm_some : ∀ j : Fin n, (f.symm j).isSome := by
    intro j
    by_contra hnone
    have hfn : f.symm j = none := Option.not_isSome_iff_eq_none.mp hnone
    have hcol := hP.col_sum_eq_one j
    rw [← hf] at hcol
    have : ∀ i : Fin n, j ∉ f i := by
      intro i hj
      rw [← PEquiv.mem_iff_mem, hfn] at hj
      simp at hj
    simp [PEquiv.toMatrix_apply, this] at hcol
  refine ⟨{
    toFun := fun i ↦ (f i).get (hsome i)
    invFun := fun j ↦ (f.symm j).get (hsymm_some j)
    left_inv := fun i ↦ by
      have h1 : f i = some ((f i).get (hsome i)) := (Option.some_get (hsome i)).symm
      have h2 : f.symm ((f i).get (hsome i)) = some i := f.eq_some_iff.mpr h1
      simp [h2]
    right_inv := fun j ↦ by
      have h1 : f.symm j = some ((f.symm j).get (hsymm_some j)) :=
        (Option.some_get (hsymm_some j)).symm
      have h2 : f ((f.symm j).get (hsymm_some j)) = some j := f.eq_some_iff.mp h1
      simp [h2]
  }, ?_⟩
  rw [← hf]
  ext i j
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Equiv.coe_fn_mk, Option.mem_def]
  have hiff : (some ((f i).get (hsome i)) = some j) ↔ (f i = some j) := by
    rw [Option.some_get]
  exact if_congr hiff rfl rfl

/-- The distribution matrix $M^\Sigma(i, j) = \sum_{r \ge i, c < j} M(\hat{r}, \hat{c})$
for an `m × n` matrix `M` (`main.tex:286-292`). -/
def distMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : ℕ :=
  ∑ r : Fin m, ∑ c : Fin n, if i.val ≤ r.val ∧ c.val < j.val then M r c else 0

/-- Explicit double-sum formula for `distMatrix`. -/
theorem distMatrix_eq_sum {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    distMatrix M i j =
      ∑ r : Fin m, ∑ c : Fin n, if i.val ≤ r.val ∧ c.val < j.val then M r c else 0 := by
  rfl

/-- At the bottom boundary `i = m`, the distribution matrix is `0`. -/
@[simp]
theorem distMatrix_last_row {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ) (j : Fin (n + 1)) :
    distMatrix M (Fin.last m) j = 0 := by
  simp only [distMatrix, Fin.val_last]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  have hr : ¬ m ≤ r.val := Nat.not_le.mpr r.isLt
  simp [hr]

/-- At the left boundary `j = 0`, the distribution matrix is `0`. -/
@[simp]
theorem distMatrix_zero_col {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ) (i : Fin (m + 1)) :
    distMatrix M i 0 = 0 := by
  simp [distMatrix]

/-- Stepping one column to the right adds the suffix sum of column `j` starting at row `i`. -/
theorem distMatrix_succ_col {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin (m + 1)) (j : Fin n) :
    distMatrix M i j.succ =
      distMatrix M i j.castSucc + ∑ r : Fin m, if i.val ≤ r.val then M r j else 0 := by
  simp only [distMatrix, Fin.val_succ, Fin.val_castSucc]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsplit :
      (∑ c : Fin n, if i.val ≤ r.val ∧ c.val < j.val + 1 then M r c else 0) =
      (∑ c : Fin n, if i.val ≤ r.val ∧ c.val < j.val then M r c else 0) +
      (∑ c : Fin n, if i.val ≤ r.val ∧ c.val = j.val then M r c else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> omega
  rw [hsplit]
  congr 1
  have hsingle :
      (∑ c : Fin n, if i.val ≤ r.val ∧ c.val = j.val then M r c else 0) =
      ∑ c : Fin n, if c = j then (if i.val ≤ r.val then M r j else 0) else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hcj : c = j
    · subst hcj; simp
    · have hne : c.val ≠ j.val := fun h ↦ hcj (Fin.ext h)
      simp [hcj, hne]
  rw [hsingle, Finset.sum_ite_eq' Finset.univ j]
  simp

/-- Stepping one row upward adds the prefix sum of row `i` before column `j`. -/
theorem distMatrix_castSucc_row {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin (n + 1)) :
    distMatrix M i.castSucc j =
      distMatrix M i.succ j + ∑ c : Fin n, if c.val < j.val then M i c else 0 := by
  simp only [distMatrix, Fin.val_succ, Fin.val_castSucc]
  have hsplit :
      (∑ r : Fin m, ∑ c : Fin n, if i.val ≤ r.val ∧ c.val < j.val then M r c else 0) =
      (∑ r : Fin m, ∑ c : Fin n, if i.val + 1 ≤ r.val ∧ c.val < j.val then M r c else 0) +
      (∑ r : Fin m, ∑ c : Fin n, if r.val = i.val ∧ c.val < j.val then M r c else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> omega
  rw [hsplit]
  congr 1
  have hsingle :
      (∑ r : Fin m, ∑ c : Fin n, if r.val = i.val ∧ c.val < j.val then M r c else 0) =
      ∑ r : Fin m, if r = i then (∑ c : Fin n, if c.val < j.val then M i c else 0) else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hri : r = i
    · subst hri; simp
    · have hne : r.val ≠ i.val := fun h ↦ hri (Fin.ext h)
      simp [hri, hne]
  rw [hsingle, Finset.sum_ite_eq' Finset.univ i]
  simp

/-- 2D inclusion-exclusion recovery identity: the entry `M i j` equals the cross-difference
of `distMatrix M` around cell `(i, j)`. -/
theorem distMatrix_crossDiff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) :
    distMatrix M i.castSucc j.succ + distMatrix M i.succ j.castSucc =
      distMatrix M i.castSucc j.castSucc + distMatrix M i.succ j.succ + M i j := by
  rw [distMatrix_succ_col M i.castSucc j, distMatrix_succ_col M i.succ j]
  have hcol :
      (∑ r : Fin m, if i.castSucc.val ≤ r.val then M r j else 0) =
      (∑ r : Fin m, if i.succ.val ≤ r.val then M r j else 0) + M i j := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hsp :
        (∑ r : Fin m, if i.val ≤ r.val then M r j else 0) =
        (∑ r : Fin m, if i.val + 1 ≤ r.val then M r j else 0) +
        (∑ r : Fin m, if r = i then M i j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hri : r = i
      · subst hri; simp
      · have hne : r.val ≠ i.val := fun h ↦ hri (Fin.ext h)
        by_cases hle : i.val + 1 ≤ r.val
        · have h1 : i.val ≤ r.val := by omega
          simp [hri, hle, h1]
        · have h1 : ¬ i.val ≤ r.val := by omega
          simp [hri, hle, h1]
    rw [hsp, Finset.sum_ite_eq' Finset.univ i]
    simp
  omega

/-- A matrix is uniquely determined by its distribution matrix (`main.tex:318`). -/
theorem distMatrix_injective {m n : ℕ} :
    Function.Injective (distMatrix (m := m) (n := n)) := by
  intro M₁ M₂ h
  ext i j
  have h1 := distMatrix_crossDiff M₁ i j
  have h2 := distMatrix_crossDiff M₂ i j
  rw [h] at h1
  omega

/-- `distMatrix M` is antitone (nonincreasing) in the row index. -/
theorem distMatrix_antitone_row {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ)
    {i₁ i₂ : Fin (m + 1)} (hi : i₁ ≤ i₂) (j : Fin (n + 1)) :
    distMatrix M i₂ j ≤ distMatrix M i₁ j := by
  simp only [distMatrix]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨le_trans hi h1.1, h1.2⟩
  · exact Nat.zero_le _
  · exact le_rfl

/-- `distMatrix M` is monotone (nondecreasing) in the column index. -/
theorem distMatrix_monotone_col {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin (m + 1)) {j₁ j₂ : Fin (n + 1)} (hj : j₁ ≤ j₂) :
    distMatrix M i j₁ ≤ distMatrix M i j₂ := by
  simp only [distMatrix]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨h1.1, lt_of_lt_of_le h1.2 hj⟩
  · exact Nat.zero_le _
  · exact le_rfl

/-- General Monge (submodularity) inequality for any nonnegative matrix's distribution matrix:
for `i₁ ≤ i₂` and `j₁ ≤ j₂`,
`M^\Sigma(i₁, j₁) + M^\Sigma(i₂, j₂) ≤ M^\Sigma(i₁, j₂) + M^\Sigma(i₂, j₁)`. -/
theorem distMatrix_monge {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ)
    {i₁ i₂ : Fin (m + 1)} (hi : i₁ ≤ i₂) {j₁ j₂ : Fin (n + 1)} (hj : j₁ ≤ j₂) :
    distMatrix M i₁ j₁ + distMatrix M i₂ j₂ ≤ distMatrix M i₁ j₂ + distMatrix M i₂ j₁ := by
  simp only [distMatrix]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hi' : i₁.val ≤ i₂.val := hi
  have hj' : j₁.val ≤ j₂.val := hj
  split_ifs <;> omega

/-- Row step upper bound for a sub-permutation matrix: stepping up one row increases
`distMatrix P` by at most `1`. -/
theorem distMatrix_row_step_le_one {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℕ}
    (hP : IsSubPermMatrix P) (i : Fin m) (j : Fin (n + 1)) :
    distMatrix P i.castSucc j ≤ distMatrix P i.succ j + 1 := by
  rw [distMatrix_castSucc_row]
  have hle : (∑ c : Fin n, if c.val < j.val then P i c else 0) ≤ ∑ c : Fin n, P i c :=
    Finset.sum_le_sum fun c _ ↦ by split_ifs <;> omega
  have hrow := hP.row_sum_le_one i
  omega

/-- Column step upper bound for a sub-permutation matrix: stepping right one column increases
`distMatrix P` by at most `1`. -/
theorem distMatrix_col_step_le_one {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℕ}
    (hP : IsSubPermMatrix P) (i : Fin (m + 1)) (j : Fin n) :
    distMatrix P i j.succ ≤ distMatrix P i j.castSucc + 1 := by
  rw [distMatrix_succ_col]
  have hle : (∑ r : Fin m, if i.val ≤ r.val then P r j else 0) ≤ ∑ r : Fin m, P r j :=
    Finset.sum_le_sum fun r _ ↦ by split_ifs <;> omega
  have hcol := hP.col_sum_le_one j
  omega

/-- For a matrix whose rows all sum to `1`, `distMatrix P i n = m - i`. -/
theorem distMatrix_last_col_of_row_sum_eq_one {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℕ}
    (hrow : ∀ r : Fin m, ∑ c : Fin n, P r c = 1) (i : Fin (m + 1)) :
    distMatrix P i (Fin.last n) = m - i.val := by
  simp only [distMatrix, Fin.val_last]
  have h1 : ∀ r : Fin m,
      (∑ c : Fin n, if i.val ≤ r.val ∧ c.val < n then P r c else 0) =
      if i.val ≤ r.val then 1 else 0 := by
    intro r
    by_cases hr : i.val ≤ r.val
    · have h2 : ∀ c : Fin n, (if i.val ≤ r.val ∧ c.val < n then P r c else 0) = P r c :=
        fun c ↦ by simp [hr, c.isLt]
      simp_rw [h2]
      simp [hrow r, hr]
    · simp [hr]
  simp_rw [h1]
  rw [Finset.sum_boole, Nat.cast_id]
  have hbij :
      (Finset.univ.filter fun r : Fin m ↦ i.val ≤ r.val).card =
      (Finset.Ico i.val m).card := by
    refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Ico.mpr ⟨hr, r.isLt⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
      exact ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- For a matrix whose columns all sum to `1`, `distMatrix P 0 j = j`. -/
theorem distMatrix_zero_row_of_col_sum_eq_one {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℕ}
    (hcol : ∀ c : Fin n, ∑ r : Fin m, P r c = 1) (j : Fin (n + 1)) :
    distMatrix P 0 j = j.val := by
  simp only [distMatrix, Fin.val_zero, zero_le, true_and]
  rw [Finset.sum_comm]
  have h1 : ∀ c : Fin n,
      (∑ r : Fin m, if c.val < j.val then P r c else 0) =
      if c.val < j.val then 1 else 0 := by
    intro c
    by_cases hc : c.val < j.val
    · simp [hc, hcol c]
    · simp [hc]
  simp_rw [h1]
  rw [Finset.sum_boole, Nat.cast_id]
  have hbij :
      (Finset.univ.filter fun c : Fin n ↦ c.val < j.val).card =
      (Finset.range j.val).card := by
    refine Finset.card_bij (fun c _ ↦ c.val) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact Finset.mem_range.mpr hc
    · intro c₁ _ c₂ _ h; exact Fin.ext h
    · intro k hk
      have hlt : k < j.val := Finset.mem_range.mp hk
      have hkn : k < n := lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)
      exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Distribution matrix of the `n × n` identity matrix: `distMatrix 1 i j = j - i`
(with natural-number subtraction, i.e. `0` when `j ≤ i`). -/
theorem distMatrix_one {n : ℕ} (i j : Fin (n + 1)) :
    distMatrix (1 : Matrix (Fin n) (Fin n) ℕ) i j = j.val - i.val := by
  simp only [distMatrix]
  have h1 : ∀ r : Fin n,
      (∑ c : Fin n,
        if i.val ≤ r.val ∧ c.val < j.val then
          (1 : Matrix (Fin n) (Fin n) ℕ) r c else 0) =
      if i.val ≤ r.val ∧ r.val < j.val then 1 else 0 := by
    intro r
    have : ∀ c : Fin n,
        (if i.val ≤ r.val ∧ c.val < j.val then
          (1 : Matrix (Fin n) (Fin n) ℕ) r c else 0) =
        if c = r then (if i.val ≤ r.val ∧ r.val < j.val then 1 else 0) else 0 := by
      intro c
      by_cases hcr : c = r
      · subst hcr; simp
      · simp [hcr, Ne.symm hcr]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ r]
    simp
  simp_rw [h1]
  rw [Finset.sum_boole, Nat.cast_id]
  have hbij :
      (Finset.univ.filter fun r : Fin n ↦ i.val ≤ r.val ∧ r.val < j.val).card =
      (Finset.Ico i.val j.val).card := by
    refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Ico.mpr hr
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
      have hkn : k < n := lt_of_lt_of_le h2 (Nat.le_of_lt_succ j.isLt)
      exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- The $(\min, +)$-matrix product of two distribution tables `A` (`(m+1)×(p+1)`) and
`B` (`(p+1)×(n+1)`): `(minPlusProd A B) i k = min_{0 ≤ j ≤ p} (A i j + B j k)`. -/
def minPlusProd {m p n : ℕ}
    (A : Fin (m + 1) → Fin (p + 1) → ℕ) (B : Fin (p + 1) → Fin (n + 1) → ℕ)
    (i : Fin (m + 1)) (k : Fin (n + 1)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1) ↦ A i j + B j k

/-- Explicit `Finset.inf'` formula for `minPlusProd`. -/
theorem minPlusProd_eq_inf' {m p n : ℕ}
    (A : Fin (m + 1) → Fin (p + 1) → ℕ) (B : Fin (p + 1) → Fin (n + 1) → ℕ)
    (i : Fin (m + 1)) (k : Fin (n + 1)) :
    minPlusProd A B i k =
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1) ↦ A i j + B j k := by
  rfl

/-- Every intermediate index `j` gives an upper bound on `minPlusProd A B i k`. -/
theorem minPlusProd_le {m p n : ℕ}
    (A : Fin (m + 1) → Fin (p + 1) → ℕ) (B : Fin (p + 1) → Fin (n + 1) → ℕ)
    (i : Fin (m + 1)) (j : Fin (p + 1)) (k : Fin (n + 1)) :
    minPlusProd A B i k ≤ A i j + B j k :=
  Finset.inf'_le (f := fun j ↦ A i j + B j k) (Finset.mem_univ j)

/-- The minimum in `minPlusProd A B i k` is attained at some intermediate index `j`. -/
theorem exists_eq_minPlusProd {m p n : ℕ}
    (A : Fin (m + 1) → Fin (p + 1) → ℕ) (B : Fin (p + 1) → Fin (n + 1) → ℕ)
    (i : Fin (m + 1)) (k : Fin (n + 1)) :
    ∃ j : Fin (p + 1), minPlusProd A B i k = A i j + B j k := by
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin (p + 1) ↦ A i j + B j k)
    with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-- `minPlusProd` is associative. -/
theorem minPlusProd_assoc {m p q n : ℕ}
    (A : Fin (m + 1) → Fin (p + 1) → ℕ)
    (B : Fin (p + 1) → Fin (q + 1) → ℕ)
    (C : Fin (q + 1) → Fin (n + 1) → ℕ) :
    minPlusProd (minPlusProd A B) C = minPlusProd A (minPlusProd B C) := by
  funext i l
  apply le_antisymm
  · rcases exists_eq_minPlusProd A (minPlusProd B C) i l with ⟨j, hj⟩
    rcases exists_eq_minPlusProd B C j l with ⟨k, hk⟩
    calc minPlusProd (minPlusProd A B) C i l
        ≤ minPlusProd A B i k + C k l := minPlusProd_le _ _ i k l
      _ ≤ (A i j + B j k) + C k l := Nat.add_le_add_right (minPlusProd_le _ _ i j k) _
      _ = A i j + (B j k + C k l) := Nat.add_assoc _ _ _
      _ = minPlusProd A (minPlusProd B C) i l := by rw [hj, hk]
  · rcases exists_eq_minPlusProd (minPlusProd A B) C i l with ⟨k, hk⟩
    rcases exists_eq_minPlusProd A B i k with ⟨j, hj⟩
    calc minPlusProd A (minPlusProd B C) i l
        ≤ A i j + minPlusProd B C j l := minPlusProd_le _ _ i j l
      _ ≤ A i j + (B j k + C k l) := Nat.add_le_add_left (minPlusProd_le _ _ j k l) _
      _ = (A i j + B j k) + C k l := (Nat.add_assoc _ _ _).symm
      _ = minPlusProd (minPlusProd A B) C i l := by rw [hk, hj]

/-- Boundary, step, and Monge properties of the $(\min, +)$-product of two subunit-Monge
distribution matrices. -/
private lemma minPlusProd_distMatrix_props {m p n : ℕ}
    {A : Matrix (Fin m) (Fin p) ℕ} {B : Matrix (Fin p) (Fin n) ℕ}
    (hA : IsSubPermMatrix A) (hB : IsSubPermMatrix B) :
    (∀ k, minPlusProd (distMatrix A) (distMatrix B) (Fin.last m) k = 0) ∧
    (∀ i, minPlusProd (distMatrix A) (distMatrix B) i 0 = 0) ∧
    (∀ i : Fin m, ∀ k : Fin (n + 1),
      minPlusProd (distMatrix A) (distMatrix B) i.succ k ≤
        minPlusProd (distMatrix A) (distMatrix B) i.castSucc k ∧
      minPlusProd (distMatrix A) (distMatrix B) i.castSucc k ≤
        minPlusProd (distMatrix A) (distMatrix B) i.succ k + 1) ∧
    (∀ i : Fin (m + 1), ∀ k : Fin n,
      minPlusProd (distMatrix A) (distMatrix B) i k.castSucc ≤
        minPlusProd (distMatrix A) (distMatrix B) i k.succ ∧
      minPlusProd (distMatrix A) (distMatrix B) i k.succ ≤
        minPlusProd (distMatrix A) (distMatrix B) i k.castSucc + 1) ∧
    (∀ i : Fin m, ∀ k : Fin n,
      minPlusProd (distMatrix A) (distMatrix B) i.castSucc k.castSucc +
        minPlusProd (distMatrix A) (distMatrix B) i.succ k.succ ≤
      minPlusProd (distMatrix A) (distMatrix B) i.castSucc k.succ +
        minPlusProd (distMatrix A) (distMatrix B) i.succ k.castSucc) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hle : minPlusProd (distMatrix A) (distMatrix B) (Fin.last m) k ≤
        distMatrix A (Fin.last m) (Fin.last p) + distMatrix B (Fin.last p) k :=
      minPlusProd_le _ _ _ _ _
    simp only [distMatrix_last_row, add_zero] at hle
    exact Nat.eq_zero_of_le_zero hle
  · intro i
    have hle : minPlusProd (distMatrix A) (distMatrix B) i 0 ≤
        distMatrix A i 0 + distMatrix B 0 0 := minPlusProd_le _ _ _ _ _
    simp only [distMatrix_zero_col, add_zero] at hle
    exact Nat.eq_zero_of_le_zero hle
  · intro i k
    constructor
    · rcases exists_eq_minPlusProd (distMatrix A) (distMatrix B) i.castSucc k with ⟨j, hj⟩
      calc minPlusProd (distMatrix A) (distMatrix B) i.succ k
          ≤ distMatrix A i.succ j + distMatrix B j k := minPlusProd_le _ _ _ _ _
        _ ≤ distMatrix A i.castSucc j + distMatrix B j k :=
            Nat.add_le_add_right (distMatrix_antitone_row A (Fin.castSucc_le_succ i) j) _
        _ = minPlusProd (distMatrix A) (distMatrix B) i.castSucc k := hj.symm
    · rcases exists_eq_minPlusProd (distMatrix A) (distMatrix B) i.succ k with ⟨j, hj⟩
      calc minPlusProd (distMatrix A) (distMatrix B) i.castSucc k
          ≤ distMatrix A i.castSucc j + distMatrix B j k := minPlusProd_le _ _ _ _ _
        _ ≤ (distMatrix A i.succ j + 1) + distMatrix B j k :=
            Nat.add_le_add_right (distMatrix_row_step_le_one hA i j) _
        _ = (distMatrix A i.succ j + distMatrix B j k) + 1 := by omega
        _ = minPlusProd (distMatrix A) (distMatrix B) i.succ k + 1 := by rw [hj]
  · intro i k
    constructor
    · rcases exists_eq_minPlusProd (distMatrix A) (distMatrix B) i k.succ with ⟨j, hj⟩
      calc minPlusProd (distMatrix A) (distMatrix B) i k.castSucc
          ≤ distMatrix A i j + distMatrix B j k.castSucc := minPlusProd_le _ _ _ _ _
        _ ≤ distMatrix A i j + distMatrix B j k.succ :=
            Nat.add_le_add_left (distMatrix_monotone_col B j (Fin.castSucc_le_succ k)) _
        _ = minPlusProd (distMatrix A) (distMatrix B) i k.succ := hj.symm
    · rcases exists_eq_minPlusProd (distMatrix A) (distMatrix B) i k.castSucc with ⟨j, hj⟩
      calc minPlusProd (distMatrix A) (distMatrix B) i k.succ
          ≤ distMatrix A i j + distMatrix B j k.succ := minPlusProd_le _ _ _ _ _
        _ ≤ distMatrix A i j + (distMatrix B j k.castSucc + 1) :=
            Nat.add_le_add_left (distMatrix_col_step_le_one hB j k) _
        _ = (distMatrix A i j + distMatrix B j k.castSucc) + 1 := by omega
        _ = minPlusProd (distMatrix A) (distMatrix B) i k.castSucc + 1 := by rw [hj]
  · intro i k
    rcases exists_eq_minPlusProd (distMatrix A) (distMatrix B) i.castSucc k.succ with ⟨j₁, hj₁⟩
    rcases exists_eq_minPlusProd (distMatrix A) (distMatrix B) i.succ k.castSucc with ⟨j₂, hj₂⟩
    by_cases hle : j₁ ≤ j₂
    · have hB_monge := distMatrix_monge B hle (Fin.castSucc_le_succ k)
      have hc1 : minPlusProd (distMatrix A) (distMatrix B) i.castSucc k.castSucc ≤
          distMatrix A i.castSucc j₁ + distMatrix B j₁ k.castSucc := minPlusProd_le _ _ _ _ _
      have hc2 : minPlusProd (distMatrix A) (distMatrix B) i.succ k.succ ≤
          distMatrix A i.succ j₂ + distMatrix B j₂ k.succ := minPlusProd_le _ _ _ _ _
      linarith
    · have hle' : j₂ ≤ j₁ := le_of_not_ge hle
      have hA_monge := distMatrix_monge A (Fin.castSucc_le_succ i) hle'
      have hc1 : minPlusProd (distMatrix A) (distMatrix B) i.castSucc k.castSucc ≤
          distMatrix A i.castSucc j₂ + distMatrix B j₂ k.castSucc := minPlusProd_le _ _ _ _ _
      have hc2 : minPlusProd (distMatrix A) (distMatrix B) i.succ k.succ ≤
          distMatrix A i.succ j₁ + distMatrix B j₁ k.succ := minPlusProd_le _ _ _ _ _
      linarith

/-- Reconstruct a matrix from a distribution table satisfying the boundary and Monge
inequalities. -/
private lemma exists_matrix_of_distTable {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → ℕ)
    (hbot : ∀ k, C (Fin.last m) k = 0)
    (hleft : ∀ i, C i 0 = 0)
    (hmonge : ∀ i : Fin m, ∀ k : Fin n,
      C i.castSucc k.castSucc + C i.succ k.succ ≤ C i.castSucc k.succ + C i.succ k.castSucc) :
    let P : Matrix (Fin m) (Fin n) ℕ := fun i k ↦
      (C i.castSucc k.succ + C i.succ k.castSucc) - (C i.castSucc k.castSucc + C i.succ k.succ)
    distMatrix P = C := by
  intro P
  have hcol_tele : ∀ (i : Fin m) (j : Fin (n + 1)),
      (∑ c : Fin n, if c.val < j.val then P i c else 0) + C i.succ j = C i.castSucc j := by
    intro i j
    induction j using Fin.induction with
    | zero =>
      simp [hleft]
    | succ k ih =>
      have hstep :
          (∑ c : Fin n, if c.val < k.succ.val then P i c else 0) =
          (∑ c : Fin n, if c.val < k.castSucc.val then P i c else 0) + P i k := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        have hsp :
            (∑ c : Fin n, if c.val < k.val + 1 then P i c else 0) =
            (∑ c : Fin n, if c.val < k.val then P i c else 0) +
            (∑ c : Fin n, if c = k then P i k else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hck : c = k
          · subst hck; simp
          · have hne : c.val ≠ k.val := fun h ↦ hck (Fin.ext h)
            by_cases hlt : c.val < k.val
            · have h1 : c.val < k.val + 1 := by omega
              simp [hck, hlt, h1]
            · have h1 : ¬ c.val < k.val + 1 := by omega
              simp [hck, hlt, h1]
        rw [hsp, Finset.sum_ite_eq' Finset.univ k]
        simp
      have hm := hmonge i k
      rw [hstep]
      have hP : P i k + (C i.castSucc k.castSucc + C i.succ k.succ) =
          C i.castSucc k.succ + C i.succ k.castSucc := Nat.sub_add_cancel hm
      omega
  funext i j
  induction i using Fin.reverseInduction with
  | last =>
    rw [distMatrix_last_row, hbot]
  | cast r ih =>
    rw [distMatrix_castSucc_row, ih]
    have ht := hcol_tele r j
    omega

/-- **Tiskin's Subunit-Monge Closure Lemma** (general rectangular form, `main.tex:314-316`):
for any `m × p` sub-permutation matrix `P_A` and `p × n` sub-permutation matrix `P_B`, there
exists a unique `m × n` sub-permutation matrix `P_C` whose distribution matrix is the
$(\min, +)$-product of `distMatrix P_A` and `distMatrix P_B`. -/
theorem existsUnique_subPerm_minPlusProd {m p n : ℕ}
    {A : Matrix (Fin m) (Fin p) ℕ} {B : Matrix (Fin p) (Fin n) ℕ}
    (hA : IsSubPermMatrix A) (hB : IsSubPermMatrix B) :
    ∃! C : Matrix (Fin m) (Fin n) ℕ,
      IsSubPermMatrix C ∧ distMatrix C = minPlusProd (distMatrix A) (distMatrix B) := by
  set D := minPlusProd (distMatrix A) (distMatrix B)
  obtain ⟨hbot, hleft, hrow, hcol, hmonge⟩ := minPlusProd_distMatrix_props hA hB
  set P : Matrix (Fin m) (Fin n) ℕ := fun i k ↦
    (D i.castSucc k.succ + D i.succ k.castSucc) - (D i.castSucc k.castSucc + D i.succ k.succ)
  have hdist : distMatrix P = D := exists_matrix_of_distTable D hbot hleft hmonge
  have hrow_sum : ∀ i : Fin m, ∑ k : Fin n, P i k ≤ 1 := by
    intro i
    have hstep := distMatrix_castSucc_row P i (Fin.last n)
    rw [hdist] at hstep
    have hr := (hrow i (Fin.last n)).2
    have hall : (∑ k : Fin n, if k.val < (Fin.last n).val then P i k else 0) =
        ∑ k : Fin n, P i k := Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
    rw [hall] at hstep
    change D i.castSucc (Fin.last n) = D i.succ (Fin.last n) + ∑ k : Fin n, P i k at hstep
    change D i.castSucc (Fin.last n) ≤ D i.succ (Fin.last n) + 1 at hr
    omega
  have hcol_sum : ∀ k : Fin n, ∑ i : Fin m, P i k ≤ 1 := by
    intro k
    have hstep := distMatrix_succ_col P 0 k
    rw [hdist] at hstep
    have hc := (hcol 0 k).2
    have hall : (∑ i : Fin m, if (0 : Fin (m + 1)).val ≤ i.val then P i k else 0) =
        ∑ i : Fin m, P i k := Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hall] at hstep
    change D 0 k.succ = D 0 k.castSucc + ∑ i : Fin m, P i k at hstep
    change D 0 k.succ ≤ D 0 k.castSucc + 1 at hc
    omega
  have hP : IsSubPermMatrix P := {
    entry_zero_or_one := fun i k ↦ by
      have hle : P i k ≤ ∑ c : Fin n, P i c :=
        Finset.single_le_sum (f := fun c ↦ P i c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      have hs := hrow_sum i
      omega
    row_sum_le_one := hrow_sum
    col_sum_le_one := hcol_sum
  }
  refine ⟨P, ⟨hP, hdist⟩, ?_⟩
  rintro Q ⟨_, hQ⟩
  exact distMatrix_injective (hQ.trans hdist.symm)

/-- Square specialization of Tiskin's subunit-Monge closure lemma (`main.tex:314-316`). -/
theorem lemma_subPerm_closure {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℕ} (hA : IsSubPermMatrix A) (hB : IsSubPermMatrix B) :
    ∃! C : Matrix (Fin n) (Fin n) ℕ,
      IsSubPermMatrix C ∧ distMatrix C = minPlusProd (distMatrix A) (distMatrix B) :=
  existsUnique_subPerm_minPlusProd hA hB

/-- **Boundary value lemma for rectangular products where `B` has row sums `1`**:
`minPlusProd A^\Sigma B^\Sigma i n = A^\Sigma i p` (used in `lem:idk` and permutation closure). -/
theorem minPlusProd_last_col_of_row_sum_eq_one {m p n : ℕ}
    {A : Matrix (Fin m) (Fin p) ℕ} {B : Matrix (Fin p) (Fin n) ℕ}
    (hA : IsSubPermMatrix A) (hBrow : ∀ j : Fin p, ∑ k : Fin n, B j k = 1)
    (i : Fin (m + 1)) :
    minPlusProd (distMatrix A) (distMatrix B) i (Fin.last n) = distMatrix A i (Fin.last p) := by
  apply le_antisymm
  · calc minPlusProd (distMatrix A) (distMatrix B) i (Fin.last n)
        ≤ distMatrix A i (Fin.last p) + distMatrix B (Fin.last p) (Fin.last n) :=
          minPlusProd_le _ _ _ _ _
      _ = distMatrix A i (Fin.last p) := by rw [distMatrix_last_row, add_zero]
  · rcases exists_eq_minPlusProd (distMatrix A) (distMatrix B) i (Fin.last n) with ⟨j, hj⟩
    rw [hj, distMatrix_last_col_of_row_sum_eq_one hBrow j]
    have hstep : ∀ d : ℕ, ∀ (j' : Fin (p + 1)), j'.val + d = p →
        distMatrix A i (Fin.last p) ≤ distMatrix A i j' + d := by
      intro d
      induction d with
      | zero =>
        intro j' hjp
        have hEq : j' = Fin.last p := Fin.ext (by simpa using hjp)
        subst hEq; simp
      | succ d ih =>
        intro j' hjp
        have hlt : j'.val < p := by omega
        let jf : Fin p := ⟨j'.val, hlt⟩
        have hcs : jf.castSucc = j' := Fin.ext rfl
        have hstep1 := distMatrix_col_step_le_one hA i jf
        rw [hcs] at hstep1
        have ih' := ih jf.succ (by simp [jf]; omega)
        omega
    exact hstep (p - j.val) j (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))

/-- **Boundary value lemma for rectangular products where `A` has column sums `1`**:
`minPlusProd A^\Sigma B^\Sigma 0 k = B^\Sigma 0 k` (used in `lem:idk` and permutation closure). -/
theorem minPlusProd_zero_row_of_col_sum_eq_one {m p n : ℕ}
    {A : Matrix (Fin m) (Fin p) ℕ} {B : Matrix (Fin p) (Fin n) ℕ}
    (hAcol : ∀ j : Fin p, ∑ i : Fin m, A i j = 1) (hB : IsSubPermMatrix B)
    (k : Fin (n + 1)) :
    minPlusProd (distMatrix A) (distMatrix B) 0 k = distMatrix B 0 k := by
  apply le_antisymm
  · calc minPlusProd (distMatrix A) (distMatrix B) 0 k
        ≤ distMatrix A 0 0 + distMatrix B 0 k := minPlusProd_le _ _ _ _ _
      _ = distMatrix B 0 k := by rw [distMatrix_zero_col, zero_add]
  · rcases exists_eq_minPlusProd (distMatrix A) (distMatrix B) 0 k with ⟨j, hj⟩
    rw [hj, distMatrix_zero_row_of_col_sum_eq_one hAcol j]
    have hstep : ∀ (j' : Fin (p + 1)),
        distMatrix B 0 k ≤ j'.val + distMatrix B j' k := by
      intro j'
      induction j' using Fin.induction with
      | zero => simp
      | succ r ih =>
        have h1 := distMatrix_row_step_le_one hB r k
        simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
        omega
    exact hstep j

/-- **Tiskin's Unit-Monge Closure Lemma** (`main.tex:310-312`):
for any two `n × n` permutation matrices `P_A, P_B`, there exists a unique permutation matrix
`P_C` such that `P_C^\Sigma = minPlusProd P_A^\Sigma P_B^\Sigma`. -/
theorem existsUnique_perm_minPlusProd {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℕ} (hA : IsPermMatrix A) (hB : IsPermMatrix B) :
    ∃! C : Matrix (Fin n) (Fin n) ℕ,
      IsPermMatrix C ∧ distMatrix C = minPlusProd (distMatrix A) (distMatrix B) := by
  rcases existsUnique_subPerm_minPlusProd hA.isSubPermMatrix hB.isSubPermMatrix
    with ⟨C, ⟨hCsub, hCdist⟩, huniq⟩
  have hCrow : ∀ i : Fin n, ∑ k : Fin n, C i k = 1 := by
    intro i
    have hstep := distMatrix_castSucc_row C i (Fin.last n)
    have hall : (∑ k : Fin n, if k.val < (Fin.last n).val then C i k else 0) =
        ∑ k : Fin n, C i k := Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
    rw [hall, hCdist,
      minPlusProd_last_col_of_row_sum_eq_one hA.isSubPermMatrix hB.row_sum_eq_one i.castSucc,
      minPlusProd_last_col_of_row_sum_eq_one hA.isSubPermMatrix hB.row_sum_eq_one i.succ,
      distMatrix_last_col_of_row_sum_eq_one hA.row_sum_eq_one i.castSucc,
      distMatrix_last_col_of_row_sum_eq_one hA.row_sum_eq_one i.succ] at hstep
    simp only [Fin.val_castSucc, Fin.val_succ] at hstep
    omega
  have hCcol : ∀ k : Fin n, ∑ i : Fin n, C i k = 1 := by
    intro k
    have hstep := distMatrix_succ_col C 0 k
    have hall : (∑ i : Fin n, if (0 : Fin (n + 1)).val ≤ i.val then C i k else 0) =
        ∑ i : Fin n, C i k := Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hall, hCdist,
      minPlusProd_zero_row_of_col_sum_eq_one hA.col_sum_eq_one hB.isSubPermMatrix k.succ,
      minPlusProd_zero_row_of_col_sum_eq_one hA.col_sum_eq_one hB.isSubPermMatrix k.castSucc,
      distMatrix_zero_row_of_col_sum_eq_one hB.col_sum_eq_one k.succ,
      distMatrix_zero_row_of_col_sum_eq_one hB.col_sum_eq_one k.castSucc] at hstep
    simp only [Fin.val_castSucc, Fin.val_succ] at hstep
    omega
  refine ⟨C, ⟨⟨hCsub.entry_zero_or_one, hCrow, hCcol⟩, hCdist⟩, ?_⟩
  rintro Q ⟨hQperm, hQdist⟩
  exact huniq Q ⟨hQperm.isSubPermMatrix, hQdist⟩

/-- Helper lemma summarizing row/column uniqueness of the cross-difference entry matrix for
`boxdot`. -/
private lemma boxdot_entry_props {m p n : ℕ} (f : Fin m ≃. Fin p) (g : Fin p ≃. Fin n) :
    let D := minPlusProd (distMatrix (f.toMatrix : Matrix (Fin m) (Fin p) ℕ))
      (distMatrix (g.toMatrix : Matrix (Fin p) (Fin n) ℕ))
    let entry : Matrix (Fin m) (Fin n) ℕ := fun i k ↦
      (D i.castSucc k.succ + D i.succ k.castSucc) - (D i.castSucc k.castSucc + D i.succ k.succ)
    distMatrix entry = D ∧ IsSubPermMatrix entry := by
  intro D entry
  obtain ⟨hbot, hleft, hrow, hcol, hmonge⟩ := minPlusProd_distMatrix_props
    (isSubPermMatrix_pequiv_toMatrix f) (isSubPermMatrix_pequiv_toMatrix g)
  have hdist : distMatrix entry = D := exists_matrix_of_distTable D hbot hleft hmonge
  have hrow_sum : ∀ r : Fin m, ∑ c : Fin n, entry r c ≤ 1 := by
    intro r
    have hstep := distMatrix_castSucc_row entry r (Fin.last n)
    rw [hdist] at hstep
    have hr := (hrow r (Fin.last n)).2
    have hall : (∑ c : Fin n, if c.val < (Fin.last n).val then entry r c else 0) =
        ∑ c : Fin n, entry r c := Finset.sum_congr rfl fun c _ ↦ by simp [c.isLt]
    rw [hall] at hstep
    change D r.castSucc (Fin.last n) = D r.succ (Fin.last n) + ∑ c : Fin n, entry r c at hstep
    change D r.castSucc (Fin.last n) ≤ D r.succ (Fin.last n) + 1 at hr
    omega
  have hcol_sum : ∀ c : Fin n, ∑ r : Fin m, entry r c ≤ 1 := by
    intro c
    have hstep := distMatrix_succ_col entry 0 c
    rw [hdist] at hstep
    have hc := (hcol 0 c).2
    have hall : (∑ r : Fin m, if (0 : Fin (m + 1)).val ≤ r.val then entry r c else 0) =
        ∑ r : Fin m, entry r c := Finset.sum_congr rfl fun r _ ↦ by simp
    rw [hall] at hstep
    change D 0 c.succ = D 0 c.castSucc + ∑ r : Fin m, entry r c at hstep
    change D 0 c.succ ≤ D 0 c.castSucc + 1 at hc
    omega
  refine ⟨hdist, ⟨?_, hrow_sum, hcol_sum⟩⟩
  intro r c
  have hle : entry r c ≤ ∑ j : Fin n, entry r j :=
    Finset.single_le_sum (f := fun j ↦ entry r j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
  have hs := hrow_sum r
  omega

/-- Computable implicit subunit-Monge matrix multiplication `P_A ⊞ P_B` on `PEquiv`
(`main.tex:318`). -/
def boxdot {m p n : ℕ} (f : Fin m ≃. Fin p) (g : Fin p ≃. Fin n) : Fin m ≃. Fin n :=
  let D := minPlusProd (distMatrix (f.toMatrix : Matrix (Fin m) (Fin p) ℕ))
    (distMatrix (g.toMatrix : Matrix (Fin p) (Fin n) ℕ))
  let entry : Matrix (Fin m) (Fin n) ℕ := fun i k ↦
    (D i.castSucc k.succ + D i.succ k.castSucc) - (D i.castSucc k.castSucc + D i.succ k.succ)
  { toFun := fun i ↦ Fin.find? fun k ↦ decide (entry i k = 1)
    invFun := fun k ↦ Fin.find? fun i ↦ decide (entry i k = 1)
    inv := fun i k ↦ by
      have hSub : IsSubPermMatrix entry := (boxdot_entry_props f g).2
      have hrow_uniq : ∀ r c₁ c₂, entry r c₁ = 1 → entry r c₂ = 1 → c₁ = c₂ := by
        intro r c₁ c₂ h₁ h₂
        by_contra hne
        have hge : entry r c₁ + entry r c₂ ≤ ∑ c : Fin n, entry r c := by
          have := Finset.sum_le_sum_of_subset (f := fun c ↦ entry r c)
            (Finset.subset_univ ({c₁, c₂} : Finset (Fin n)))
          simpa [Finset.sum_pair hne] using this
        have := hSub.row_sum_le_one r; omega
      have hcol_uniq : ∀ r₁ r₂ c, entry r₁ c = 1 → entry r₂ c = 1 → r₁ = r₂ := by
        intro r₁ r₂ c h₁ h₂
        by_contra hne
        have hge : entry r₁ c + entry r₂ c ≤ ∑ r : Fin m, entry r c := by
          have := Finset.sum_le_sum_of_subset (f := fun r ↦ entry r c)
            (Finset.subset_univ ({r₁, r₂} : Finset (Fin m)))
          simpa [Finset.sum_pair hne] using this
        have := hSub.col_sum_le_one c; omega
      have hr : Fin.find? (fun c : Fin n ↦ decide (entry i c = 1)) = some k ↔ entry i k = 1 := by
        rw [fin_find?_eq_some_iff_of_unique _ (fun c₁ c₂ h₁ h₂ ↦
          hrow_uniq i c₁ c₂ (of_decide_eq_true h₁) (of_decide_eq_true h₂)), decide_eq_true_eq]
      have hc : Fin.find? (fun r : Fin m ↦ decide (entry r k = 1)) = some i ↔ entry i k = 1 := by
        rw [fin_find?_eq_some_iff_of_unique _ (fun r₁ r₂ h₁ h₂ ↦
          hcol_uniq r₁ r₂ k (of_decide_eq_true h₁) (of_decide_eq_true h₂)), decide_eq_true_eq]
      rw [hc, hr] }

/-- Fundamental defining property of `boxdot`: its distribution matrix is the
$(\min, +)$-product of the input distribution matrices. -/
theorem distMatrix_boxdot {m p n : ℕ} (f : Fin m ≃. Fin p) (g : Fin p ≃. Fin n) :
    distMatrix ((boxdot f g).toMatrix : Matrix (Fin m) (Fin n) ℕ) =
      minPlusProd (distMatrix (f.toMatrix : Matrix (Fin m) (Fin p) ℕ))
        (distMatrix (g.toMatrix : Matrix (Fin p) (Fin n) ℕ)) := by
  let D := minPlusProd (distMatrix (f.toMatrix : Matrix (Fin m) (Fin p) ℕ))
    (distMatrix (g.toMatrix : Matrix (Fin p) (Fin n) ℕ))
  let entry : Matrix (Fin m) (Fin n) ℕ := fun i k ↦
    (D i.castSucc k.succ + D i.succ k.castSucc) - (D i.castSucc k.castSucc + D i.succ k.succ)
  obtain ⟨hdist, hSub⟩ := boxdot_entry_props f g
  have hrow_uniq : ∀ r c₁ c₂, entry r c₁ = 1 → entry r c₂ = 1 → c₁ = c₂ := by
    intro r c₁ c₂ h₁ h₂
    by_contra hne
    have hge : entry r c₁ + entry r c₂ ≤ ∑ c : Fin n, entry r c := by
      have := Finset.sum_le_sum_of_subset (f := fun c ↦ entry r c)
        (Finset.subset_univ ({c₁, c₂} : Finset (Fin n)))
      simpa [Finset.sum_pair hne] using this
    have hsum : ∑ c : Fin n, entry r c ≤ 1 := hSub.row_sum_le_one r
    omega
  have hmat : ((boxdot f g).toMatrix : Matrix (Fin m) (Fin n) ℕ) = entry := by
    ext i k
    have hr : Fin.find? (fun c : Fin n ↦ decide (entry i c = 1)) = some k ↔ entry i k = 1 := by
      rw [fin_find?_eq_some_iff_of_unique _ (fun c₁ c₂ h₁ h₂ ↦
        hrow_uniq i c₁ c₂ (of_decide_eq_true h₁) (of_decide_eq_true h₂)), decide_eq_true_eq]
    have hmem : (k ∈ boxdot f g i) ↔ entry i k = 1 := by
      change (Fin.find? fun c : Fin n ↦ decide (entry i c = 1)) = some k ↔ entry i k = 1
      exact hr
    rw [PEquiv.toMatrix_apply, if_congr hmem rfl rfl]
    split_ifs with h
    · exact h.symm
    · rcases hSub.entry_zero_or_one i k with h0 | h1
      · exact h0.symm
      · exact absurd h1 h
  rw [hmat]
  exact hdist

/-- Uniqueness characterization of `boxdot`: any `h : Fin m ≃. Fin n` whose distribution matrix
equals `minPlusProd f^\Sigma g^\Sigma` must equal `boxdot f g`. -/
theorem eq_boxdot_of_distMatrix {m p n : ℕ} {f : Fin m ≃. Fin p} {g : Fin p ≃. Fin n}
    {h : Fin m ≃. Fin n}
    (hh : distMatrix (h.toMatrix : Matrix (Fin m) (Fin n) ℕ) =
      minPlusProd (distMatrix (f.toMatrix : Matrix (Fin m) (Fin p) ℕ))
        (distMatrix (g.toMatrix : Matrix (Fin p) (Fin n) ℕ))) :
    h = boxdot f g := by
  apply PEquiv.toMatrix_injective (α := ℕ)
  exact distMatrix_injective (hh.trans (distMatrix_boxdot f g).symm)

/-- `boxdot` is associative. -/
theorem boxdot_assoc {m p q n : ℕ}
    (f : Fin m ≃. Fin p) (g : Fin p ≃. Fin q) (h : Fin q ≃. Fin n) :
    boxdot (boxdot f g) h = boxdot f (boxdot g h) := by
  apply eq_boxdot_of_distMatrix
  rw [distMatrix_boxdot, distMatrix_boxdot, distMatrix_boxdot, minPlusProd_assoc]

/-- The identity partial equivalence `PEquiv.refl (Fin n)` is a right identity for `boxdot`. -/
theorem boxdot_refl_right {m n : ℕ} (f : Fin m ≃. Fin n) :
    boxdot f (PEquiv.refl (Fin n)) = f := by
  symm
  apply eq_boxdot_of_distMatrix
  funext i k
  rw [PEquiv.toMatrix_refl]
  apply le_antisymm
  · rcases exists_eq_minPlusProd
      (distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ))
      (distMatrix (1 : Matrix (Fin n) (Fin n) ℕ)) i k with ⟨j, hj⟩
    rw [hj, distMatrix_one]
    by_cases hjk : j ≤ k
    · have hstep : ∀ d : ℕ, ∀ (j' : Fin (n + 1)), j'.val + d = k.val →
          distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) i k ≤
          distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) i j' + d := by
        intro d
        induction d with
        | zero =>
          intro j' hjk'
          have hEq : j' = k := Fin.ext (by simpa using hjk')
          subst hEq; simp
        | succ d ih =>
          intro j' hjk'
          have hlt : j'.val < n := by have := k.isLt; omega
          let jf : Fin n := ⟨j'.val, hlt⟩
          have hcs : jf.castSucc = j' := Fin.ext rfl
          have h1 := distMatrix_col_step_le_one (isSubPermMatrix_pequiv_toMatrix f) i jf
          rw [hcs] at h1
          have ih' := ih jf.succ (by simp [jf]; omega)
          omega
      exact hstep (k.val - j.val) j (Nat.add_sub_of_le hjk)
    · have hkj : k ≤ j := le_of_not_ge hjk
      have hmono := distMatrix_monotone_col (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) i hkj
      omega
  · calc minPlusProd (distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ))
          (distMatrix (1 : Matrix (Fin n) (Fin n) ℕ)) i k
        ≤ distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) i k +
          distMatrix (1 : Matrix (Fin n) (Fin n) ℕ) k k := minPlusProd_le _ _ _ _ _
      _ = distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) i k := by rw [distMatrix_one]; simp

/-- The identity partial equivalence `PEquiv.refl (Fin m)` is a left identity for `boxdot`. -/
theorem boxdot_refl_left {m n : ℕ} (f : Fin m ≃. Fin n) :
    boxdot (PEquiv.refl (Fin m)) f = f := by
  symm
  apply eq_boxdot_of_distMatrix
  funext i k
  rw [PEquiv.toMatrix_refl]
  apply le_antisymm
  · rcases exists_eq_minPlusProd
      (distMatrix (1 : Matrix (Fin m) (Fin m) ℕ))
      (distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ)) i k with ⟨j, hj⟩
    rw [hj, distMatrix_one]
    by_cases hij : i ≤ j
    · have hstep : ∀ d : ℕ, ∀ (j' : Fin (m + 1)), i.val + d = j'.val →
          distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) i k ≤
          d + distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) j' k := by
        intro d
        induction d with
        | zero =>
          intro j' hij'
          have hEq : j' = i := Fin.ext (by simpa using hij'.symm)
          subst hEq; simp
        | succ d ih =>
          intro j' hij'
          have hpos : 0 < j'.val := by omega
          let jf : Fin m := ⟨j'.val - 1, by have := j'.isLt; omega⟩
          have hsc : jf.succ = j' := Fin.ext (by simp [jf]; omega)
          have h1 := distMatrix_row_step_le_one (isSubPermMatrix_pequiv_toMatrix f) jf k
          rw [hsc] at h1
          have ih' := ih jf.castSucc (by simp [jf]; omega)
          omega
      exact hstep (j.val - i.val) j (Nat.add_sub_of_le hij)
    · have hji : j ≤ i := le_of_not_ge hij
      have hanti := distMatrix_antitone_row (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) hji k
      omega
  · calc minPlusProd (distMatrix (1 : Matrix (Fin m) (Fin m) ℕ))
          (distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ)) i k
        ≤ distMatrix (1 : Matrix (Fin m) (Fin m) ℕ) i i +
          distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) i k := minPlusProd_le _ _ _ _ _
      _ = distMatrix (f.toMatrix : Matrix (Fin m) (Fin n) ℕ) i k := by rw [distMatrix_one]; simp

/-- Helper: `boxdot` of two total permutations (`Equiv.toPEquiv`) is everywhere defined. -/
private lemma boxdot_toPEquiv_isSome {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (i : Fin n) :
    (boxdot σ.toPEquiv τ.toPEquiv i).isSome := by
  have hC : IsPermMatrix ((boxdot σ.toPEquiv τ.toPEquiv).toMatrix : Matrix (Fin n) (Fin n) ℕ) := by
    rcases existsUnique_perm_minPlusProd (isPermMatrix_permMatrix σ) (isPermMatrix_permMatrix τ)
      with ⟨C, ⟨hCperm, hCdist⟩, _⟩
    have hEq : ((boxdot σ.toPEquiv τ.toPEquiv).toMatrix : Matrix (Fin n) (Fin n) ℕ) = C := by
      apply distMatrix_injective
      rw [distMatrix_boxdot, hCdist]
    rwa [hEq]
  by_contra hnone
  have hfn : boxdot σ.toPEquiv τ.toPEquiv i = none := Option.not_isSome_iff_eq_none.mp hnone
  have hrow := hC.row_sum_eq_one i
  simp [PEquiv.toMatrix_apply, hfn] at hrow

/-- Helper: the inverse of `boxdot` of two total permutations is everywhere defined. -/
private lemma boxdot_toPEquiv_symm_isSome {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (k : Fin n) :
    ((boxdot σ.toPEquiv τ.toPEquiv).symm k).isSome := by
  have hC : IsPermMatrix ((boxdot σ.toPEquiv τ.toPEquiv).toMatrix : Matrix (Fin n) (Fin n) ℕ) := by
    rcases existsUnique_perm_minPlusProd (isPermMatrix_permMatrix σ) (isPermMatrix_permMatrix τ)
      with ⟨C, ⟨hCperm, hCdist⟩, _⟩
    have hEq : ((boxdot σ.toPEquiv τ.toPEquiv).toMatrix : Matrix (Fin n) (Fin n) ℕ) = C := by
      apply distMatrix_injective
      rw [distMatrix_boxdot, hCdist]
    rwa [hEq]
  by_contra hnone
  have hfn : (boxdot σ.toPEquiv τ.toPEquiv).symm k = none :=
    Option.not_isSome_iff_eq_none.mp hnone
  have hcol := hC.col_sum_eq_one k
  have : ∀ i : Fin n, k ∉ boxdot σ.toPEquiv τ.toPEquiv i := by
    intro i hk
    rw [← PEquiv.mem_iff_mem, hfn] at hk
    simp at hk
  simp [PEquiv.toMatrix_apply, this] at hcol

/-- Computable implicit unit-Monge multiplication `σ ⊞ τ` on `Equiv.Perm (Fin n)`. -/
def permBoxdot {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) where
  toFun i := (boxdot σ.toPEquiv τ.toPEquiv i).get (boxdot_toPEquiv_isSome σ τ i)
  invFun k := ((boxdot σ.toPEquiv τ.toPEquiv).symm k).get (boxdot_toPEquiv_symm_isSome σ τ k)
  left_inv i := by
    have h1 : boxdot σ.toPEquiv τ.toPEquiv i =
        some ((boxdot σ.toPEquiv τ.toPEquiv i).get (boxdot_toPEquiv_isSome σ τ i)) :=
      (Option.some_get _).symm
    have h2 := (boxdot σ.toPEquiv τ.toPEquiv).eq_some_iff.mpr h1
    simp [h2]
  right_inv k := by
    have h1 : (boxdot σ.toPEquiv τ.toPEquiv).symm k =
        some (((boxdot σ.toPEquiv τ.toPEquiv).symm k).get (boxdot_toPEquiv_symm_isSome σ τ k)) :=
      (Option.some_get _).symm
    have h2 := (boxdot σ.toPEquiv τ.toPEquiv).eq_some_iff.mp h1
    simp [h2]

/-- Compatibility of `permBoxdot` with `boxdot` via `Equiv.toPEquiv`. -/
theorem toPEquiv_permBoxdot {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (permBoxdot σ τ).toPEquiv = boxdot σ.toPEquiv τ.toPEquiv := by
  apply PEquiv.ext
  intro i
  simp only [Equiv.toPEquiv_apply, permBoxdot, Equiv.coe_fn_mk]
  exact Option.some_get (boxdot_toPEquiv_isSome σ τ i)

/-- Distribution matrix of `permBoxdot σ τ` is the $(\min, +)$-product of
`distMatrix (σ.permMatrix ℕ)` and `distMatrix (τ.permMatrix ℕ)`. -/
theorem distMatrix_permBoxdot {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    distMatrix ((permBoxdot σ τ).permMatrix ℕ) =
      minPlusProd (distMatrix (σ.permMatrix ℕ)) (distMatrix (τ.permMatrix ℕ)) := by
  change distMatrix ((permBoxdot σ τ).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) = _
  rw [toPEquiv_permBoxdot, distMatrix_boxdot]

/-- `permBoxdot` is associative. -/
theorem permBoxdot_assoc {n : ℕ} (σ τ ρ : Equiv.Perm (Fin n)) :
    permBoxdot (permBoxdot σ τ) ρ = permBoxdot σ (permBoxdot τ ρ) := by
  ext i
  have h := boxdot_assoc σ.toPEquiv τ.toPEquiv ρ.toPEquiv
  rw [← toPEquiv_permBoxdot, ← toPEquiv_permBoxdot, ← toPEquiv_permBoxdot,
    ← toPEquiv_permBoxdot] at h
  have hi : (permBoxdot (permBoxdot σ τ) ρ).toPEquiv i =
      (permBoxdot σ (permBoxdot τ ρ)).toPEquiv i := by rw [h]
  simp only [Equiv.toPEquiv_apply, Option.some.injEq] at hi
  exact congrArg Fin.val hi

/-- Right identity for `permBoxdot`. -/
theorem permBoxdot_one_right {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permBoxdot σ 1 = σ := by
  ext i
  have h := boxdot_refl_right σ.toPEquiv
  have h1 : (1 : Equiv.Perm (Fin n)).toPEquiv = PEquiv.refl (Fin n) := Equiv.toPEquiv_refl
  rw [← h1, ← toPEquiv_permBoxdot] at h
  have hi : (permBoxdot σ 1).toPEquiv i = σ.toPEquiv i := by rw [h]
  simp only [Equiv.toPEquiv_apply, Option.some.injEq] at hi
  exact congrArg Fin.val hi

/-- Left identity for `permBoxdot`. -/
theorem permBoxdot_one_left {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permBoxdot 1 σ = σ := by
  ext i
  have h := boxdot_refl_left σ.toPEquiv
  have h1 : (1 : Equiv.Perm (Fin n)).toPEquiv = PEquiv.refl (Fin n) := Equiv.toPEquiv_refl
  rw [← h1, ← toPEquiv_permBoxdot] at h
  have hi : (permBoxdot 1 σ).toPEquiv i = σ.toPEquiv i := by rw [h]
  simp only [Equiv.toPEquiv_apply, Option.some.injEq] at hi
  exact congrArg Fin.val hi

/-- Pad a permutation `σ : Equiv.Perm (Fin n)` with an identity block of size `r` on the
bottom-right (`Fin (n + r)`). -/
def padPermId {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + r)) where
  toFun x := if h : x.val < n then Fin.castAdd r (σ ⟨x.val, h⟩) else x
  invFun x := if h : x.val < n then Fin.castAdd r (σ.symm ⟨x.val, h⟩) else x
  left_inv x := by
    by_cases h : x.val < n
    · simp [h]
    · simp [h]
  right_inv x := by
    by_cases h : x.val < n
    · simp [h]
    · simp [h]

/-- Helper embedding `Fin (n + 1) → Fin (n + r + 1)` preserving `.val`. -/
private def castAddDist {n : ℕ} (r : ℕ) (i : Fin (n + 1)) : Fin (n + r + 1) :=
  ⟨i.val, by omega⟩

/-- Distribution matrix of `padPermId r σ` agrees with `distMatrix (σ.permMatrix ℕ)` on
`[0..n] × [0..n]`. -/
theorem distMatrix_padPermId_topLeft {n r : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin (n + 1)) :
    distMatrix ((padPermId r σ).permMatrix ℕ) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      distMatrix (σ.permMatrix ℕ) i j := by
  simp only [distMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  have hzero : ∀ (x : Fin (n + r)), ¬ x.val < n →
      (∑ c : Fin (n + r),
        if i.val ≤ x.val ∧ c.val < j.val then (if padPermId r σ x = c then 1 else 0) else 0) =
      0 := by
    intro x hx
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hcond : i.val ≤ x.val ∧ c.val < j.val
    · have hne : padPermId r σ x ≠ c := by
        intro heq
        have hpx : (padPermId r σ x).val = x.val := by simp [padPermId, hx]
        have hc : c.val < n := lt_of_lt_of_le hcond.2 (Nat.le_of_lt_succ j.isLt)
        have : x.val = c.val := by rw [← hpx, heq]
        omega
      simp [hcond, hne]
    · simp [hcond]
  rw [Fin.sum_univ_add]
  have h2 : (∑ x : Fin r, ∑ c : Fin (n + r),
      if i.val ≤ (Fin.natAdd n x).val ∧ c.val < j.val then
        (if padPermId r σ (Fin.natAdd n x) = c then 1 else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ hzero (Fin.natAdd n x) (by simp)
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fin.sum_univ_add]
  have h3 : (∑ c : Fin r,
      if i.val ≤ (Fin.castAdd r x).val ∧ (Fin.natAdd n c).val < j.val then
        (if padPermId r σ (Fin.castAdd r x) = Fin.natAdd n c then 1 else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hlt : ¬ (n + c.val < j.val) := by have := j.isLt; omega
    simp [hlt]
  rw [h3, add_zero]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Fin.val_castAdd, padPermId, Equiv.coe_fn_mk, x.isLt, dite_true]
  congr 1
  simp [Fin.ext_iff]

/-- Bottom-right identity padding commutes with `permBoxdot`:
`permBoxdot (padPermId r σ) (padPermId r τ) = padPermId r (permBoxdot σ τ)`. -/
theorem permBoxdot_padPermId {n r : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permBoxdot (padPermId r σ) (padPermId r τ) = padPermId r (permBoxdot σ τ) := by
  have hsub : ∀ i k : Fin (n + 1),
      distMatrix ((permBoxdot (padPermId r σ) (padPermId r τ)).permMatrix ℕ)
        (castAddDist r i) (castAddDist r k) =
      distMatrix ((permBoxdot σ τ).permMatrix ℕ) i k := by
    intro i k
    rw [distMatrix_permBoxdot, distMatrix_permBoxdot]
    apply le_antisymm
    · rcases exists_eq_minPlusProd (distMatrix (σ.permMatrix ℕ))
        (distMatrix (τ.permMatrix ℕ)) i k with ⟨j, hj⟩
      rw [hj]
      calc minPlusProd (distMatrix ((padPermId r σ).permMatrix ℕ))
            (distMatrix ((padPermId r τ).permMatrix ℕ)) (castAddDist r i) (castAddDist r k)
          ≤ distMatrix ((padPermId r σ).permMatrix ℕ) (castAddDist r i) (castAddDist r j) +
            distMatrix ((padPermId r τ).permMatrix ℕ) (castAddDist r j) (castAddDist r k) :=
            minPlusProd_le _ _ _ _ _
        _ = distMatrix (σ.permMatrix ℕ) i j + distMatrix (τ.permMatrix ℕ) j k := by
            simp only [castAddDist]
            rw [distMatrix_padPermId_topLeft, distMatrix_padPermId_topLeft]
    · rcases exists_eq_minPlusProd (distMatrix ((padPermId r σ).permMatrix ℕ))
        (distMatrix ((padPermId r τ).permMatrix ℕ)) (castAddDist r i) (castAddDist r k) with ⟨j, hj⟩
      rw [hj]
      by_cases hjn : j.val ≤ n
      · let j' : Fin (n + 1) := ⟨j.val, Nat.lt_succ_of_le hjn⟩
        have hjEq : castAddDist r j' = j := Fin.ext rfl
        rw [← hjEq]
        simp only [castAddDist]
        rw [distMatrix_padPermId_topLeft, distMatrix_padPermId_topLeft]
        exact minPlusProd_le _ _ _ _ _
      · have hle : castAddDist r (Fin.last n) ≤ j := by
          change n ≤ j.val; omega
        have hmono := distMatrix_monotone_col ((padPermId r σ).permMatrix ℕ) (castAddDist r i) hle
        have htop : distMatrix ((padPermId r σ).permMatrix ℕ) (castAddDist r i)
            (castAddDist r (Fin.last n)) = distMatrix (σ.permMatrix ℕ) i (Fin.last n) :=
          distMatrix_padPermId_topLeft σ i (Fin.last n)
        rw [htop] at hmono
        have hlast : distMatrix (τ.permMatrix ℕ) (Fin.last n) k = 0 := distMatrix_last_row _ _
        have h1 := minPlusProd_le (distMatrix (σ.permMatrix ℕ)) (distMatrix (τ.permMatrix ℕ))
          i (Fin.last n) k
        omega
  have htopLeft : ∀ (x : Fin n),
      permBoxdot (padPermId r σ) (padPermId r τ) (Fin.castAdd r x) =
        Fin.castAdd r (permBoxdot σ τ x) := by
    intro x
    set y := permBoxdot σ τ x
    have hcd1 := distMatrix_crossDiff ((permBoxdot (padPermId r σ) (padPermId r τ)).permMatrix ℕ)
      (Fin.castAdd r x) (Fin.castAdd r y)
    have hcd2 := distMatrix_crossDiff ((permBoxdot σ τ).permMatrix ℕ) x y
    have hcs1 : (Fin.castAdd r x).castSucc = castAddDist r x.castSucc := Fin.ext rfl
    have hcs2 : (Fin.castAdd r x).succ = castAddDist r x.succ := Fin.ext rfl
    have hcs3 : (Fin.castAdd r y).castSucc = castAddDist r y.castSucc := Fin.ext rfl
    have hcs4 : (Fin.castAdd r y).succ = castAddDist r y.succ := Fin.ext rfl
    rw [hcs1, hcs2, hcs3, hcs4, hsub, hsub, hsub, hsub] at hcd1
    have hent : ((permBoxdot σ τ).permMatrix ℕ) x y = 1 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, y]
    have hent' : ((permBoxdot (padPermId r σ) (padPermId r τ)).permMatrix ℕ)
        (Fin.castAdd r x) (Fin.castAdd r y) = 1 := by omega
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq] at hent'
    by_contra hne
    simp [hne] at hent'
  ext x
  by_cases hx : x.val < n
  · let x' : Fin n := ⟨x.val, hx⟩
    have hxEq : Fin.castAdd r x' = x := Fin.ext rfl
    rw [← hxEq, htopLeft x']
    simp [padPermId, hx, x']
  · have hbr : ∀ (i k : Fin (r + 1)),
        distMatrix ((permBoxdot (padPermId r σ) (padPermId r τ)).permMatrix ℕ)
          (Fin.natAdd n i) (Fin.natAdd n k) = k.val - i.val := by
      intro i k
      have hpad_br : ∀ (ρ : Equiv.Perm (Fin n)) (a b : Fin (r + 1)),
          distMatrix ((padPermId r ρ).permMatrix ℕ) (Fin.natAdd n a) (Fin.natAdd n b) =
            b.val - a.val := by
        intro ρ a b
        simp only [distMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq, Fin.val_natAdd]
        rw [Fin.sum_univ_add]
        have htop0 : (∑ u : Fin n, ∑ c : Fin (n + r),
            if n + a.val ≤ (Fin.castAdd r u).val ∧ c.val < n + b.val then
              (if padPermId r ρ (Fin.castAdd r u) = c then 1 else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
          have hnot : ¬ (n + a.val ≤ u.val) := by omega
          simp [hnot]
        rw [htop0, zero_add]
        have hrow : ∀ u : Fin r,
            (∑ c : Fin (n + r),
              if n + a.val ≤ (Fin.natAdd n u).val ∧ c.val < n + b.val then
                (if padPermId r ρ (Fin.natAdd n u) = c then 1 else 0) else 0) =
            if a.val ≤ u.val ∧ u.val < b.val then 1 else 0 := by
          intro u
          have hpu : padPermId r ρ (Fin.natAdd n u) = Fin.natAdd n u := by
            simp [padPermId]
          rw [hpu]
          have hcond : ∀ c : Fin (n + r),
              (if n + a.val ≤ (Fin.natAdd n u).val ∧ c.val < n + b.val then
                (if Fin.natAdd n u = c then 1 else 0) else 0) =
              if c = Fin.natAdd n u then
                (if a.val ≤ u.val ∧ u.val < b.val then 1 else 0) else 0 := by
            intro c
            by_cases hc : c = Fin.natAdd n u
            · subst hc; simp
            · simp [hc, Ne.symm hc]
          simp_rw [hcond]
          rw [Finset.sum_ite_eq' Finset.univ (Fin.natAdd n u)]
          simp
        simp_rw [hrow]
        rw [Finset.sum_boole, Nat.cast_id]
        have hbij :
            (Finset.univ.filter fun u : Fin r ↦ a.val ≤ u.val ∧ u.val < b.val).card =
            (Finset.Ico a.val b.val).card := by
          refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact Finset.mem_Ico.mpr hu
          · intro u₁ _ u₂ _ h; exact Fin.ext h
          · intro v hv
            rcases Finset.mem_Ico.mp hv with ⟨h1, h2⟩
            have hvr : v < r := lt_of_lt_of_le h2 (Nat.le_of_lt_succ b.isLt)
            exact ⟨⟨v, hvr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      rw [distMatrix_permBoxdot]
      apply le_antisymm
      · calc minPlusProd (distMatrix ((padPermId r σ).permMatrix ℕ))
              (distMatrix ((padPermId r τ).permMatrix ℕ)) (Fin.natAdd n i) (Fin.natAdd n k)
            ≤ distMatrix ((padPermId r σ).permMatrix ℕ) (Fin.natAdd n i) (Fin.natAdd n i) +
              distMatrix ((padPermId r τ).permMatrix ℕ) (Fin.natAdd n i) (Fin.natAdd n k) :=
              minPlusProd_le _ _ _ _ _
          _ = k.val - i.val := by rw [hpad_br, hpad_br]; simp
      · rcases exists_eq_minPlusProd (distMatrix ((padPermId r σ).permMatrix ℕ))
          (distMatrix ((padPermId r τ).permMatrix ℕ)) (Fin.natAdd n i) (Fin.natAdd n k) with ⟨j, hj⟩
        rw [hj]
        by_cases hjn : j.val < n
        · have hle : j ≤ Fin.natAdd n (0 : Fin (r + 1)) := by change j.val ≤ n + 0; omega
          have hanti := distMatrix_antitone_row ((padPermId r τ).permMatrix ℕ) hle (Fin.natAdd n k)
          rw [hpad_br] at hanti
          simp only [Fin.val_zero, Nat.sub_zero] at hanti
          omega
        · let j' : Fin (r + 1) := ⟨j.val - n, by have := j.isLt; omega⟩
          have hjEq : Fin.natAdd n j' = j := Fin.ext (by simp [j']; omega)
          rw [← hjEq, hpad_br, hpad_br]
          omega
    let x' : Fin r := ⟨x.val - n, by have := x.isLt; omega⟩
    have hxEq : Fin.natAdd n x' = x := Fin.ext (by simp [x']; omega)
    have hcd := distMatrix_crossDiff ((permBoxdot (padPermId r σ) (padPermId r τ)).permMatrix ℕ)
      (Fin.natAdd n x') (Fin.natAdd n x')
    have hcs1 : (Fin.natAdd n x').castSucc = Fin.natAdd n x'.castSucc := Fin.ext rfl
    have hcs2 : (Fin.natAdd n x').succ = Fin.natAdd n x'.succ := Fin.ext (by simp; omega)
    rw [hcs1, hcs2, hbr, hbr, hbr, hbr] at hcd
    simp only [Fin.val_castSucc, Fin.val_succ] at hcd
    have hent : ((permBoxdot (padPermId r σ) (padPermId r τ)).permMatrix ℕ)
        (Fin.natAdd n x') (Fin.natAdd n x') = 1 := by omega
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq] at hent
    have heq : permBoxdot (padPermId r σ) (padPermId r τ) (Fin.natAdd n x') = Fin.natAdd n x' := by
      by_contra hne
      simp [hne] at hent
    rw [← hxEq, heq]
    simp [padPermId]

end Papers.arxiv_2404_13486
