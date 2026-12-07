module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Dun Qiu, "On a family of
   universal cycles for multi-dimensional permutations", arXiv:2408.05984,
   https://arxiv.org/abs/2408.05984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05984.MultiDimPerm
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Extensions of Word Matrices and Multi-Dimensional Permutations

This module formalizes the right-extension operation $C_B(\Pi)B$ for $(d - 1) \times m$ word
matrices and $d$-dimensional permutations from Section 2 of Sergey Kitaev and Dun Qiu, *"On a
family of universal cycles for multi-dimensional permutations"* (`arXiv:2408.05984`), under
standard Lean axioms:

1. **Lexicographic tuple enumeration**:
   `lexTupleEquiv r m` establishes an order-preserving bijection between `Fin ((m + 1) ^ r)` and
   `Fin r → Fin (m + 1)` equipped with the column-lexicographic order `colLexLt`, mapping `0` to
   the all-zeros tuple (`lexTupleEquiv_zero`) and `(m + 1) ^ r - 1` to the all-`m` tuple
   (`lexTupleEquiv_last`).
2. **Row insertion values and right extensions**:
   `rowInsertVal` selects the $k$-th smallest element of a row (or one plus its maximum when
   $k = m$), `rowBump` increments entries greater than or equal to the inserted value, and
   `WordMatrix.extendCol`, `WordMatrix.extendWith`, `WordMatrix.extend`, and `MultiDimPerm.extend`
   form the $i$-th extension $C_B(\Pi)B$ to the right.
3. **Order-isomorphism and prefix characterization**:
   We show that right extension preserves row distinctness (`WordMatrix.hasDistinctRows_extend`),
   commutes with row-wise reduced form (`WordMatrix.red_extend`), captures any fresh-column
   extension up to reduced form (`WordMatrix.red_extendWith_eq_red_extend`), is injective on
   $d$-dimensional permutations (`MultiDimPerm.extend_injective`), and parametrizes all
   $d$-dimensional $(m + 1)$-permutations whose $m$-prefix reduces to a given $P$
   (`MultiDimPerm.red_window_zero_extend`, `MultiDimPerm.exists_extend_of_prefix`), together with
   explicit formulas for the smallest and largest extensions and verification of the concrete
   3-dimensional extensions from Section 2.

## Main declarations

- `lexTupleEquiv`, `lexTupleEquiv_zero`, `lexTupleEquiv_last`, `lexTupleEquiv_lt_iff`
- `rowInsertVal`, `rowBump`, `WordMatrix.extendCol`, `WordMatrix.extendWith`,
  `WordMatrix.extend`, `MultiDimPerm.toWordMatrix`, `MultiDimPerm.extend`
- `WordMatrix.hasDistinctRows_extend`, `WordMatrix.red_extend`,
  `WordMatrix.red_extendWith_eq_red_extend`
- `MultiDimPerm.extend_apply_last`, `MultiDimPerm.extend_apply_castSucc`,
  `MultiDimPerm.extend_injective`, `MultiDimPerm.red_window_zero_extend`,
  `MultiDimPerm.exists_extend_of_prefix`
- `MultiDimPerm.extend_zero_apply_last`, `MultiDimPerm.extend_last_apply_last`,
  `MultiDimPerm.extend_last_apply_castSucc`, `MultiDimPerm.extend_identity_last`
- `examplePi_extend_second`, `examplePi_extend_thirtyFirst`
-/

public section

namespace Papers.arxiv_2408_05984

open Finset

section LexicographicTupleEnumeration

private lemma colLexLt_cons_iff {r : ℕ} {α : Type*} [LT α] (a₀ b₀ : α) (a' b' : Fin r → α) :
    colLexLt (Fin.cons a₀ a') (Fin.cons b₀ b') ↔ a₀ < b₀ ∨ (a₀ = b₀ ∧ colLexLt a' b') := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, heq, hlt⟩
    cases j using Fin.cases with
    | zero => exact Or.inl hlt
    | succ k =>
      refine Or.inr ⟨heq 0 (by simp), k, fun i hi ↦ ?_, hlt⟩
      exact heq i.succ (Fin.succ_lt_succ_iff.mpr hi)
  · rintro (h0 | ⟨heq0, k, heq', hlt'⟩)
    · exact ⟨0, fun i hi ↦ absurd hi (by simp), h0⟩
    · refine ⟨k.succ, fun i hi ↦ ?_, hlt'⟩
      cases i using Fin.cases with
      | zero => exact heq0
      | succ i' => exact heq' i' (Fin.succ_lt_succ_iff.mp hi)

private lemma nat_lt_iff_div_mod {B : ℕ} (hB : 0 < B) (a b : ℕ) :
    a < b ↔ a / B < b / B ∨ (a / B = b / B ∧ a % B < b % B) := by
  have ha := Nat.div_add_mod a B
  have hb := Nat.div_add_mod b B
  have hma := Nat.mod_lt a hB
  have hmb := Nat.mod_lt b hB
  refine ⟨fun hab ↦ ?_, ?_⟩
  · by_cases hq : a / B < b / B
    · exact Or.inl hq
    · have hqeq : a / B = b / B := by
        by_contra hne
        have hgt : b / B + 1 ≤ a / B := by omega
        have hmul : B * (b / B + 1) ≤ B * (a / B) := Nat.mul_le_mul_left B hgt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      exact Or.inr ⟨hqeq, by rw [hqeq] at ha; omega⟩
  · rintro (hq | ⟨hq, hr⟩)
    · have hle : B * (a / B + 1) ≤ B * (b / B) := Nat.mul_le_mul_left B hq
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · rw [hq] at ha
      omega

/-- Order-preserving bijection between `Fin ((m + 1) ^ r)` and `Fin r → Fin (m + 1)` ordered
lexicographically, assigning coordinate `0` as the most significant base-`(m + 1)` digit. -/
def lexTupleEquiv : (r m : ℕ) → Fin ((m + 1) ^ r) ≃ (Fin r → Fin (m + 1))
  | 0, _ =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      left_inv := fun i ↦ by
        ext
        have hi : i.1 < 1 := by simpa only [pow_zero] using i.2
        dsimp only
        omega
      right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i }
  | r + 1, m =>
    { toFun := fun idx ↦
        Fin.cons
          ⟨idx.1 / (m + 1) ^ r,
            Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ (m + 1) r]; exact idx.2)⟩
          (lexTupleEquiv r m ⟨idx.1 % (m + 1) ^ r,
            Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos m))⟩)
      invFun := fun f ↦
        ⟨(m + 1) ^ r * (f 0).1 + ((lexTupleEquiv r m).symm (Fin.tail f)).1, by
          have hf0 : (f 0).1 ≤ m := Nat.lt_succ_iff.mp (f 0).2
          have hrem : ((lexTupleEquiv r m).symm (Fin.tail f)).1 < (m + 1) ^ r :=
            ((lexTupleEquiv r m).symm (Fin.tail f)).2
          have hmul : (m + 1) ^ r * (f 0).1 ≤ (m + 1) ^ r * m :=
            Nat.mul_le_mul_left ((m + 1) ^ r) hf0
          rw [Nat.pow_succ (m + 1) r, Nat.mul_succ]
          omega⟩
      left_inv := fun idx ↦ by
        ext
        simp only [Fin.cons_zero, Fin.tail_cons]
        have hsymm : ((lexTupleEquiv r m).symm
            (lexTupleEquiv r m ⟨idx.1 % (m + 1) ^ r,
              Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos m))⟩)).1 = idx.1 % (m + 1) ^ r :=
          congrArg Fin.val ((lexTupleEquiv r m).left_inv
            ⟨idx.1 % (m + 1) ^ r, Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos m))⟩)
        rw [hsymm]
        exact Nat.div_add_mod idx.1 ((m + 1) ^ r)
      right_inv := fun f ↦ by
        dsimp only
        have hB : 0 < (m + 1) ^ r := Nat.pow_pos (Nat.succ_pos m)
        have hrem : ((lexTupleEquiv r m).symm (Fin.tail f)).1 < (m + 1) ^ r :=
          ((lexTupleEquiv r m).symm (Fin.tail f)).2
        have hdiv : ((m + 1) ^ r * (f 0).1 +
            ((lexTupleEquiv r m).symm (Fin.tail f)).1) / (m + 1) ^ r = (f 0).1 := by
          rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hrem, Nat.add_zero]
        have hmod : ((m + 1) ^ r * (f 0).1 +
            ((lexTupleEquiv r m).symm (Fin.tail f)).1) % (m + 1) ^ r =
            ((lexTupleEquiv r m).symm (Fin.tail f)).1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        funext i
        cases i using Fin.cases with
        | zero => exact Fin.ext hdiv
        | succ i' =>
          simp only [Fin.cons_succ]
          have heq : (⟨((m + 1) ^ r * (f 0).1 +
              ((lexTupleEquiv r m).symm (Fin.tail f)).1) % (m + 1) ^ r,
              Nat.mod_lt _ hB⟩ : Fin ((m + 1) ^ r)) =
              (lexTupleEquiv r m).symm (Fin.tail f) := Fin.ext hmod
          rw [heq]
          exact congrFun ((lexTupleEquiv r m).apply_symm_apply (Fin.tail f)) i' }

private lemma lexTupleEquiv_succ_apply (r m : ℕ) (idx : Fin ((m + 1) ^ (r + 1))) :
    lexTupleEquiv (r + 1) m idx =
      Fin.cons
        ⟨idx.1 / (m + 1) ^ r,
          Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ (m + 1) r]; exact idx.2)⟩
        (lexTupleEquiv r m ⟨idx.1 % (m + 1) ^ r,
          Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos m))⟩) :=
  rfl

@[simp]
theorem lexTupleEquiv_zero (r m : ℕ) :
    lexTupleEquiv r m 0 = fun _ ↦ 0 := by
  change lexTupleEquiv r m ⟨0, Nat.pow_pos (Nat.succ_pos m)⟩ = fun _ ↦ 0
  induction r with
  | zero => exact funext fun i ↦ Fin.elim0 i
  | succ r ih =>
    rw [lexTupleEquiv_succ_apply]
    simp only [Nat.zero_div, Nat.zero_mod, ih]
    funext i
    cases i using Fin.cases <;> rfl

@[simp]
theorem lexTupleEquiv_last (r m : ℕ) :
    lexTupleEquiv r m ⟨(m + 1) ^ r - 1, Nat.sub_lt (Nat.pow_pos (Nat.succ_pos m)) Nat.one_pos⟩ =
      fun _ ↦ Fin.last m := by
  induction r with
  | zero => exact funext fun i ↦ Fin.elim0 i
  | succ r ih =>
    let B := (m + 1) ^ r
    have hB : 0 < B := Nat.pow_pos (Nat.succ_pos m)
    have hpow : (m + 1) ^ (r + 1) = B * (m + 1) := Nat.pow_succ (m + 1) r
    have hsplit : (m + 1) ^ (r + 1) - 1 = B * m + (B - 1) := by
      rw [hpow, Nat.mul_succ]
      omega
    have hdiv : ((m + 1) ^ (r + 1) - 1) / B = m := by
      rw [hsplit, Nat.mul_add_div hB, Nat.div_eq_of_lt (Nat.sub_lt hB Nat.one_pos), Nat.add_zero]
    have hmod : ((m + 1) ^ (r + 1) - 1) % B = B - 1 := by
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hB Nat.one_pos)]
    rw [lexTupleEquiv_succ_apply]
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext hdiv
    | succ i' =>
      simp only [Fin.cons_succ]
      have hidx : (⟨((m + 1) ^ (r + 1) - 1) % B, Nat.mod_lt _ hB⟩ : Fin B) =
          ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩ := Fin.ext hmod
      exact (congrFun (congrArg (lexTupleEquiv r m) hidx) i').trans (congrFun ih i')

/-- `lexTupleEquiv r m` is a strict order-isomorphism from `Fin ((m + 1) ^ r)` onto
`Fin r → Fin (m + 1)` ordered lexicographically by `colLexLt`. -/
theorem lexTupleEquiv_lt_iff {r m : ℕ} (a b : Fin ((m + 1) ^ r)) :
    a < b ↔ colLexLt (lexTupleEquiv r m a) (lexTupleEquiv r m b) := by
  induction r with
  | zero =>
    have ha : a.1 < 1 := by simpa only [pow_zero] using a.2
    have hb : b.1 < 1 := by simpa only [pow_zero] using b.2
    refine ⟨fun h ↦ absurd h (by omega), ?_⟩
    rintro ⟨j, _⟩
    exact Fin.elim0 j
  | succ r ih =>
    let B := (m + 1) ^ r
    have hB : 0 < B := Nat.pow_pos (Nat.succ_pos m)
    rw [lexTupleEquiv_succ_apply, lexTupleEquiv_succ_apply, colLexLt_cons_iff, Fin.lt_def,
      nat_lt_iff_div_mod hB a.1 b.1]
    have hdiv :
        ((⟨a.1 / B, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ (m + 1) r]; exact a.2)⟩ :
          Fin (m + 1)) <
         ⟨b.1 / B, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ (m + 1) r]; exact b.2)⟩) ↔
          a.1 / B < b.1 / B := .rfl
    have hdiveq :
        ((⟨a.1 / B, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ (m + 1) r]; exact a.2)⟩ :
          Fin (m + 1)) =
         ⟨b.1 / B, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ (m + 1) r]; exact b.2)⟩) ↔
          a.1 / B = b.1 / B := Fin.ext_iff
    rw [hdiv, hdiveq, ← ih ⟨a.1 % B, Nat.mod_lt _ hB⟩ ⟨b.1 % B, Nat.mod_lt _ hB⟩]
    rfl

end LexicographicTupleEnumeration

section RowInsertionAndWordMatrixExtension

/-- The value $b_j$ selected for insertion into a row `row : Fin m → ℕ` at rank
`rank : Fin (m + 1)`: the `rank.1`-th smallest entry of `row` when `rank.1 < m`, and one plus the
maximum entry of `row` when `rank.1 = m` (or `0` when `m = 0`). -/
noncomputable def rowInsertVal {m : ℕ} (row : Fin m → ℕ) (rank : Fin (m + 1)) : ℕ :=
  if h : rank.1 < m then
    row (Tuple.sort row ⟨rank.1, h⟩)
  else if hm : m = 0 then
    0
  else
    (Finset.univ.image row).max'
      ((Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩).image row) + 1

lemma rowInsertVal_lt {m : ℕ} (row : Fin m → ℕ) (rank : Fin (m + 1)) (h : rank.1 < m) :
    rowInsertVal row rank = row (Tuple.sort row ⟨rank.1, h⟩) := by
  simp [rowInsertVal, h]

lemma rowInsertVal_last {m : ℕ} (hm : 0 < m) (row : Fin m → ℕ) :
    rowInsertVal row (Fin.last m) =
      (Finset.univ.image row).max' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).image row) + 1 := by
  have h2 : m ≠ 0 := Nat.ne_of_gt hm
  simp [rowInsertVal, h2]

theorem apply_lt_rowInsertVal_last {m : ℕ} (row : Fin m → ℕ) (i : Fin m) :
    row i < rowInsertVal row (Fin.last m) := by
  have hm : 0 < m := i.pos
  rw [rowInsertVal_last hm]
  have hmem : row i ∈ Finset.univ.image row := Finset.mem_image_of_mem row (Finset.mem_univ i)
  exact Nat.lt_succ_of_le (Finset.le_max' _ _ hmem)

/-- Bumping operation on a single entry `x` relative to an inserted value `b`: entries strictly
smaller than `b` remain unchanged, while entries `≥ b` increase by `1`. -/
def rowBump (b x : ℕ) : ℕ :=
  if x < b then x else x + 1

lemma rowBump_def (b x : ℕ) : rowBump b x = if x < b then x else x + 1 := by rfl

lemma rowBump_of_lt {b x : ℕ} (h : x < b) : rowBump b x = x := by
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

lemma rowBump_of_ge {b x : ℕ} (h : b ≤ x) : rowBump b x = x + 1 := by
  exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr h)

theorem rowBump_ne_self (b x : ℕ) : rowBump b x ≠ b := by
  dsimp [rowBump]
  split_ifs <;> omega

theorem strictMono_rowBump (b : ℕ) : StrictMono (rowBump b) := by
  intro x y hxy
  dsimp [rowBump]
  split_ifs <;> omega

theorem rowBump_lt_iff_lt (b x : ℕ) : rowBump b x < b ↔ x < b := by
  dsimp [rowBump]
  split_ifs <;> omega

theorem self_lt_rowBump_iff_ge (b x : ℕ) : b < rowBump b x ↔ b ≤ x := by
  dsimp [rowBump]
  split_ifs <;> omega

/-- The column $B = (b_1, \dots, b_r)^T$ appended in the `idx`-th right extension of `M`. -/
noncomputable def WordMatrix.extendCol {r m : ℕ} (M : WordMatrix r m ℕ) (idx : Fin ((m + 1) ^ r)) :
    Fin r → ℕ :=
  fun j ↦ rowInsertVal (M j) (lexTupleEquiv r m idx j)

lemma WordMatrix.extendCol_def {r m : ℕ} (M : WordMatrix r m ℕ) (idx : Fin ((m + 1) ^ r)) :
    M.extendCol idx = fun j ↦ rowInsertVal (M j) (lexTupleEquiv r m idx j) := by rfl

@[simp, grind =]
theorem WordMatrix.extendCol_apply {r m : ℕ} (M : WordMatrix r m ℕ) (idx : Fin ((m + 1) ^ r))
    (j : Fin r) :
    M.extendCol idx j = rowInsertVal (M j) (lexTupleEquiv r m idx j) := by rfl

/-- The matrix $C_B(M)B$ obtained from `M` by bumping entries `≥ B j` in each row `j` and
appending column `B` on the right. -/
def WordMatrix.extendWith {r m : ℕ} (M : WordMatrix r m ℕ) (B : Fin r → ℕ) :
    WordMatrix r (m + 1) ℕ :=
  fun j i ↦ if h : i.1 < m then rowBump (B j) (M j ⟨i.1, h⟩) else B j

lemma WordMatrix.extendWith_def {r m : ℕ} (M : WordMatrix r m ℕ) (B : Fin r → ℕ) :
    M.extendWith B = fun j i ↦ if h : i.1 < m then rowBump (B j) (M j ⟨i.1, h⟩) else B j := by rfl

@[simp, grind =]
theorem WordMatrix.extendWith_apply_castSucc {r m : ℕ} (M : WordMatrix r m ℕ) (B : Fin r → ℕ)
    (j : Fin r) (i : Fin m) :
    M.extendWith B j i.castSucc = rowBump (B j) (M j i) := by
  simp [WordMatrix.extendWith, i.2]

@[simp, grind =]
theorem WordMatrix.extendWith_apply_last {r m : ℕ} (M : WordMatrix r m ℕ) (B : Fin r → ℕ)
    (j : Fin r) :
    M.extendWith B j (Fin.last m) = B j := by
  simp [WordMatrix.extendWith]

/-- The `idx`-th right extension of an $r \times m$ word matrix `M`. -/
noncomputable def WordMatrix.extend {r m : ℕ} (M : WordMatrix r m ℕ) (idx : Fin ((m + 1) ^ r)) :
    WordMatrix r (m + 1) ℕ :=
  M.extendWith (M.extendCol idx)

lemma WordMatrix.extend_def {r m : ℕ} (M : WordMatrix r m ℕ) (idx : Fin ((m + 1) ^ r)) :
    M.extend idx = M.extendWith (M.extendCol idx) := by rfl

@[simp, grind =]
theorem WordMatrix.extend_apply_castSucc {r m : ℕ} (M : WordMatrix r m ℕ)
    (idx : Fin ((m + 1) ^ r)) (j : Fin r) (i : Fin m) :
    M.extend idx j i.castSucc = rowBump (M.extendCol idx j) (M j i) := by
  exact M.extendWith_apply_castSucc (M.extendCol idx) j i

@[simp, grind =]
theorem WordMatrix.extend_apply_last {r m : ℕ} (M : WordMatrix r m ℕ)
    (idx : Fin ((m + 1) ^ r)) (j : Fin r) :
    M.extend idx j (Fin.last m) = M.extendCol idx j := by
  exact M.extendWith_apply_last (M.extendCol idx) j

/-- Appending any column `B` via `WordMatrix.extendWith` preserves row distinctness. -/
theorem WordMatrix.hasDistinctRows_extendWith {r m : ℕ} {M : WordMatrix r m ℕ}
    (hM : M.HasDistinctRows) (B : Fin r → ℕ) :
    (M.extendWith B).HasDistinctRows := by
  intro j i₁ i₂ heq
  cases i₁ using Fin.lastCases with
  | last =>
    cases i₂ using Fin.lastCases with
    | last => rfl
    | cast a₂ =>
      rw [WordMatrix.extendWith_apply_last, WordMatrix.extendWith_apply_castSucc] at heq
      exact absurd heq.symm (rowBump_ne_self _ _)
  | cast a₁ =>
    cases i₂ using Fin.lastCases with
    | last =>
      rw [WordMatrix.extendWith_apply_castSucc, WordMatrix.extendWith_apply_last] at heq
      exact absurd heq (rowBump_ne_self _ _)
    | cast a₂ =>
      rw [WordMatrix.extendWith_apply_castSucc, WordMatrix.extendWith_apply_castSucc] at heq
      exact congrArg Fin.castSucc (hM j ((strictMono_rowBump (B j)).injective heq))

/-- Every right extension `M.extend idx` of a matrix with distinct rows has distinct rows. -/
theorem WordMatrix.hasDistinctRows_extend {r m : ℕ} {M : WordMatrix r m ℕ}
    (hM : M.HasDistinctRows) (idx : Fin ((m + 1) ^ r)) :
    (M.extend idx).HasDistinctRows :=
  M.hasDistinctRows_extendWith hM (M.extendCol idx)

private lemma card_filter_lt_rowInsertVal {m : ℕ} {row : Fin m → ℕ} (hinj : Function.Injective row)
    (rank : Fin (m + 1)) :
    #{i : Fin m | row i < rowInsertVal row rank} = rank.1 := by
  by_cases h : rank.1 < m
  · let k : Fin m := ⟨rank.1, h⟩
    let σ := Tuple.sort row
    have hstrict : StrictMono (row ∘ σ) :=
      (Tuple.monotone_sort row).strictMono_of_injective (hinj.comp σ.injective)
    rw [rowInsertVal_lt row rank h]
    have hcard : #{i : Fin m | row i < row (σ k)} = #{t : Fin m | t < k} := by
      refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hstrict.lt_iff_lt]
        simpa [σ] using hi.2
      · intro i₁ _ i₂ _ h12
        exact σ.symm.injective h12
      · intro t ht
        rw [Finset.mem_filter] at ht
        refine ⟨σ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrict ht.2⟩, σ.symm_apply_apply t⟩
    rw [hcard]
    have hfin : (Finset.univ.filter fun t : Fin m ↦ t < k) = Finset.Iio k := by
      ext t
      simp
    rw [hfin, Fin.card_Iio]
  · have hlast : rank = Fin.last m := Fin.ext (by have := rank.2; simp only [Fin.val_last]; omega)
    subst hlast
    have huniv : (Finset.univ.filter fun i : Fin m ↦ row i < rowInsertVal row (Fin.last m)) =
        Finset.univ := by
      ext i
      simp [apply_lt_rowInsertVal_last]
    rw [huniv, Finset.card_univ, Fintype.card_fin, Fin.val_last]

private lemma card_filter_perm_lt (m : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    #{k : Fin m | σ k < σ i} = (σ i).1 := by
  have hcard : #{k : Fin m | σ k < σ i} = #{t : Fin m | t < σ i} := by
    refine Finset.card_bij (fun k _ ↦ σ k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, hk.2⟩
    · intro k₁ _ k₂ _ h12
      exact σ.injective h12
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨σ.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply t⟩
      simpa using ht.2
  rw [hcard]
  have hfin : (Finset.univ.filter fun t : Fin m ↦ t < σ i) = Finset.Iio (σ i) := by
    ext t
    simp
  rw [hfin, Fin.card_Iio]

private lemma card_filter_lt_eq_red {r m : ℕ} {M : WordMatrix r m ℕ} (hM : M.HasDistinctRows)
    (j : Fin r) (i : Fin m) :
    #{k : Fin m | M j k < M j i} = (M.red j i).1 := by
  have hfilter : (Finset.univ.filter fun k : Fin m ↦ M j k < M j i) =
      (Finset.univ.filter fun k : Fin m ↦ M.red j k < M.red j i) := by
    ext k
    simp [WordMatrix.red_apply_lt_iff_of_injective (hM j)]
  rw [hfilter, card_filter_perm_lt]

private lemma apply_lt_rowInsertVal_iff {r m : ℕ} {M : WordMatrix r m ℕ}
    (hM : M.HasDistinctRows) (j : Fin r) (i : Fin m) (rank : Fin (m + 1)) :
    M j i < rowInsertVal (M j) rank ↔ (M.red j i).1 < rank.1 := by
  rw [← card_filter_lt_eq_red hM j i, ← card_filter_lt_rowInsertVal (hM j) rank]
  refine ⟨fun hlt ↦ Finset.card_lt_card ?_, fun hcard ↦ ?_⟩
  · rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, ?_⟩
      simp
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ k, hk.2.trans hlt⟩
  · by_contra hnot
    have hle : rowInsertVal (M j) rank ≤ M j i := Nat.not_lt.mp hnot
    have hsub : (Finset.univ.filter fun k : Fin m ↦ M j k < rowInsertVal (M j) rank) ⊆
        (Finset.univ.filter fun k : Fin m ↦ M j k < M j i) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ k, hk.2.trans_le hle⟩
    exact Nat.not_lt.mpr (Finset.card_le_card hsub) hcard

/-- Taking the row-wise reduced form of an extension `M.extend idx` depends only on `M.red` and
`idx`. -/
theorem WordMatrix.red_extend {r m : ℕ} {M : WordMatrix r m ℕ} (hM : M.HasDistinctRows)
    (idx : Fin ((m + 1) ^ r)) :
    (M.extend idx).red =
      (WordMatrix.extend (fun (j : Fin r) (i : Fin m) ↦ (M.red j i : ℕ)) idx).red := by
  let R : WordMatrix r m ℕ := fun j i ↦ (M.red j i : ℕ)
  have hred_dist : R.HasDistinctRows := fun j i₁ i₂ h ↦ (M.red j).injective (Fin.ext h)
  have hred_id : R.red = M.red := by
    symm
    apply WordMatrix.eq_red_of_lt_iff
    intro j' i₁ i₂
    simp only [R, Fin.val_fin_lt, Fin.val_inj, (M.red j').injective.eq_iff]
    refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨heq, hlt⟩ ↦ absurd heq hlt.ne⟩
  apply WordMatrix.red_eq_red_of_lt_iff
  intro j a b
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a
  · refine Fin.lastCases (by simp) (fun b' ↦ ?_) b
    simp only [WordMatrix.extend_apply_last, WordMatrix.extend_apply_castSucc,
      WordMatrix.extendCol_apply, self_lt_rowBump_iff_ge, ← Nat.not_lt]
    rw [apply_lt_rowInsertVal_iff hM, apply_lt_rowInsertVal_iff hred_dist, hred_id]
  · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · simp only [WordMatrix.extend_apply_castSucc, WordMatrix.extend_apply_last,
        WordMatrix.extendCol_apply, rowBump_lt_iff_lt]
      rw [apply_lt_rowInsertVal_iff hM, apply_lt_rowInsertVal_iff hred_dist, hred_id]
    · simp only [WordMatrix.extend_apply_castSucc, (strictMono_rowBump _).lt_iff_lt,
        Fin.val_fin_lt]
      rw [← WordMatrix.red_apply_lt_iff_of_injective (hM j)]

/-- Appending any fresh column `B` (having entries distinct from every entry in the corresponding
row of `M`) yields a matrix whose reduced form equals `(M.extend idx).red` for some `idx`. -/
theorem WordMatrix.red_extendWith_eq_red_extend {r m : ℕ} {M : WordMatrix r m ℕ}
    (hM : M.HasDistinctRows) (B : Fin r → ℕ) (hB : ∀ j i, M j i ≠ B j) :
    ∃ idx : Fin ((m + 1) ^ r), (M.extendWith B).red = (M.extend idx).red := by
  let rank : Fin r → Fin (m + 1) := fun j ↦
    ⟨#{i : Fin m | M j i < B j},
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  let idx : Fin ((m + 1) ^ r) := (lexTupleEquiv r m).symm rank
  refine ⟨idx, ?_⟩
  have hrank : ∀ j : Fin r, lexTupleEquiv r m idx j = rank j := fun j ↦
    congrFun ((lexTupleEquiv r m).apply_symm_apply rank) j
  have hlt_iff : ∀ (j : Fin r) (i : Fin m),
      M j i < B j ↔ M j i < rowInsertVal (M j) (lexTupleEquiv r m idx j) := by
    intro j i
    rw [hrank j, apply_lt_rowInsertVal_iff hM, ← card_filter_lt_eq_red hM j i]
    dsimp only [rank]
    refine ⟨fun hlt ↦ Finset.card_lt_card ?_, fun hcard ↦ ?_⟩
    · rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, ?_⟩
        simp
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ k, hk.2.trans hlt⟩
    · by_contra hnot
      have hgt : B j < M j i := Nat.lt_of_le_of_ne (Nat.not_lt.mp hnot) (hB j i).symm
      have hsub : (Finset.univ.filter fun k : Fin m ↦ M j k < B j) ⊆
          (Finset.univ.filter fun k : Fin m ↦ M j k < M j i) := by
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ k, hk.2.trans hgt⟩
      exact Nat.not_lt.mpr (Finset.card_le_card hsub) hcard
  apply WordMatrix.red_eq_red_of_lt_iff
  intro j a b
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a
  · refine Fin.lastCases (by simp) (fun b' ↦ ?_) b
    simp only [WordMatrix.extendWith_apply_last, WordMatrix.extendWith_apply_castSucc,
      WordMatrix.extend_apply_last, WordMatrix.extend_apply_castSucc,
      WordMatrix.extendCol_apply, self_lt_rowBump_iff_ge, ← Nat.not_lt, hlt_iff j b']
  · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · simp only [WordMatrix.extendWith_apply_castSucc, WordMatrix.extendWith_apply_last,
        WordMatrix.extend_apply_castSucc, WordMatrix.extend_apply_last,
        WordMatrix.extendCol_apply, rowBump_lt_iff_lt, hlt_iff j a']
    · simp only [WordMatrix.extendWith_apply_castSucc, WordMatrix.extend_apply_castSucc,
        (strictMono_rowBump _).lt_iff_lt]

end RowInsertionAndWordMatrixExtension

section MultiDimPermExtension

/-- View a $d$-dimensional permutation `P` as a $(d - 1) \times n$ word matrix over `ℕ`. -/
@[expose] def MultiDimPerm.toWordMatrix {d n : ℕ} (P : MultiDimPerm d n) : WordMatrix (d - 1) n ℕ :=
  fun j i ↦ (P j i : ℕ)

lemma MultiDimPerm.toWordMatrix_def {d n : ℕ} (P : MultiDimPerm d n) :
    P.toWordMatrix = fun j i ↦ (P j i : ℕ) := by rfl

@[simp, grind =]
theorem MultiDimPerm.toWordMatrix_apply {d n : ℕ} (P : MultiDimPerm d n) (j : Fin (d - 1))
    (i : Fin n) :
    P.toWordMatrix j i = (P j i : ℕ) := by rfl

theorem MultiDimPerm.hasDistinctRows_toWordMatrix {d n : ℕ} (P : MultiDimPerm d n) :
    P.toWordMatrix.HasDistinctRows :=
  fun j _ _ h ↦ (P j).injective (Fin.ext h)

@[simp]
theorem MultiDimPerm.red_toWordMatrix {d n : ℕ} (P : MultiDimPerm d n) :
    P.toWordMatrix.red = P :=
  WordMatrix.red_perm P

/-- The `idx`-th right extension of a $d$-dimensional $m$-permutation `P`, producing a
$d$-dimensional $(m + 1)$-permutation. -/
@[expose] noncomputable def MultiDimPerm.extend {d m : ℕ} (P : MultiDimPerm d m)
    (idx : Fin ((m + 1) ^ (d - 1))) : MultiDimPerm d (m + 1) :=
  (WordMatrix.extend (MultiDimPerm.toWordMatrix P) idx).red

lemma MultiDimPerm.extend_def {d m : ℕ} (P : MultiDimPerm d m) (idx : Fin ((m + 1) ^ (d - 1))) :
    P.extend idx = (WordMatrix.extend (MultiDimPerm.toWordMatrix P) idx).red := by rfl

theorem WordMatrix.red_extend_eq_red_extend {d m : ℕ} {M : WordMatrix (d - 1) m ℕ}
    (hM : M.HasDistinctRows) (idx : Fin ((m + 1) ^ (d - 1))) :
    (M.extend idx).red = (WordMatrix.extend (MultiDimPerm.toWordMatrix M.red) idx).red :=
  WordMatrix.red_extend hM idx

/-- In `P.extend idx`, the appended last column equals `lexTupleEquiv (d - 1) m idx`. -/
@[simp, grind =]
theorem MultiDimPerm.extend_apply_last {d m : ℕ} (P : MultiDimPerm d m)
    (idx : Fin ((m + 1) ^ (d - 1))) (j : Fin (d - 1)) :
    P.extend idx j (Fin.last m) = lexTupleEquiv (d - 1) m idx j := by
  ext
  rw [← card_filter_perm_lt (m + 1) (P.extend idx j) (Fin.last m)]
  let M : WordMatrix (d - 1) m ℕ := MultiDimPerm.toWordMatrix P
  have hdist : (WordMatrix.extend M idx).HasDistinctRows :=
    WordMatrix.hasDistinctRows_extend P.hasDistinctRows_toWordMatrix idx
  have hfilter : (Finset.univ.filter fun a : Fin (m + 1) ↦
        (WordMatrix.extend M idx).red j a < (WordMatrix.extend M idx).red j (Fin.last m)) =
      Finset.image Fin.castSucc
        (Finset.univ.filter fun i : Fin m ↦
          M j i < rowInsertVal (M j) (lexTupleEquiv (d - 1) m idx j)) := by
    ext a
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [WordMatrix.red_apply_lt_iff_of_injective (hdist j),
        WordMatrix.extend_apply_castSucc, WordMatrix.extend_apply_last,
        WordMatrix.extendCol_apply, rowBump_lt_iff_lt]
      refine ⟨fun hlt ↦ ⟨i, hlt, rfl⟩, ?_⟩
      rintro ⟨i', hlt, hi'⟩
      cases Fin.castSucc_inj.mp hi'
      exact hlt
  rw [MultiDimPerm.extend_def, hfilter, Finset.card_image_of_injective _ (Fin.castSucc_injective m),
    card_filter_lt_rowInsertVal (P.hasDistinctRows_toWordMatrix j)]

/-- In `P.extend idx`, each prefix column `i.castSucc` has values bumped according to
`lexTupleEquiv (d - 1) m idx`. -/
theorem MultiDimPerm.extend_apply_castSucc {d m : ℕ} (P : MultiDimPerm d m)
    (idx : Fin ((m + 1) ^ (d - 1))) (j : Fin (d - 1)) (i : Fin m) :
    (P.extend idx j i.castSucc : ℕ) = rowBump (lexTupleEquiv (d - 1) m idx j).1 (P j i).1 := by
  rw [← card_filter_perm_lt (m + 1) (P.extend idx j) i.castSucc]
  let M : WordMatrix (d - 1) m ℕ := MultiDimPerm.toWordMatrix P
  have hdist : (WordMatrix.extend M idx).HasDistinctRows :=
    WordMatrix.hasDistinctRows_extend P.hasDistinctRows_toWordMatrix idx
  let rank := lexTupleEquiv (d - 1) m idx j
  have hpart : (Finset.univ.filter fun a : Fin (m + 1) ↦
        (WordMatrix.extend M idx).red j a < (WordMatrix.extend M idx).red j i.castSucc) =
      Finset.image Fin.castSucc (Finset.univ.filter fun k : Fin m ↦ P j k < P j i) ∪
        (if rank.1 ≤ (P j i).1 then {Fin.last m} else ∅) := by
    ext a
    refine Fin.lastCases ?_ (fun k ↦ ?_) a
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Fin.castSucc_ne_last, and_false, exists_false, false_or]
      rw [WordMatrix.red_apply_lt_iff_of_injective (hdist j),
        WordMatrix.extend_apply_last, WordMatrix.extend_apply_castSucc,
        WordMatrix.extendCol_apply, self_lt_rowBump_iff_ge, ← Nat.not_lt,
        apply_lt_rowInsertVal_iff P.hasDistinctRows_toWordMatrix, P.red_toWordMatrix, Nat.not_lt]
      split_ifs with h <;> simp <;> (dsimp only [rank] at h; omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
      have hnotlast : (k.castSucc : Fin (m + 1)) ∉
          (if rank.1 ≤ (P j i).1 then ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
        split_ifs <;> simp [Fin.castSucc_ne_last]
      rw [or_iff_left hnotlast, WordMatrix.red_apply_lt_iff_of_injective (hdist j),
        WordMatrix.extend_apply_castSucc, WordMatrix.extend_apply_castSucc,
        (strictMono_rowBump _).lt_iff_lt]
      rfl
  have hdisj : Disjoint
      (Finset.image Fin.castSucc (Finset.univ.filter fun k : Fin m ↦ P j k < P j i))
      (if rank.1 ≤ (P j i).1 then ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
    rw [Finset.disjoint_left]
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
    split_ifs <;> simp [Fin.castSucc_ne_last]
  rw [MultiDimPerm.extend_def, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.castSucc_injective m), card_filter_perm_lt]
  dsimp [rowBump, rank]
  split_ifs <;> simp <;> omega

/-- All $(m + 1)^{d - 1}$ extensions of a $d$-dimensional $m$-permutation are distinct. -/
theorem MultiDimPerm.extend_injective {d m : ℕ} (P : MultiDimPerm d m) :
    Function.Injective (MultiDimPerm.extend P) := by
  intro idx₁ idx₂ heq
  apply (lexTupleEquiv (d - 1) m).injective
  funext j
  have hlast := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ (Fin.last m)) (congrFun heq j)
  simpa [MultiDimPerm.extend_apply_last] using hlast

/-- Removing the last column of `P.extend idx` and taking the row-wise reduced form recovers
`P`. -/
theorem MultiDimPerm.red_window_zero_extend {d m : ℕ} (P : MultiDimPerm d m)
    (idx : Fin ((m + 1) ^ (d - 1))) :
    ((P.extend idx).toWordMatrix.window 0 m (by omega)).red = P := by
  rw [← P.red_toWordMatrix]
  apply WordMatrix.red_eq_red_of_lt_iff
  intro j i₁ i₂
  have hidx₁ : (⟨0 + i₁.1, by omega⟩ : Fin (m + 1)) = i₁.castSucc := Fin.ext (Nat.zero_add i₁.1)
  have hidx₂ : (⟨0 + i₂.1, by omega⟩ : Fin (m + 1)) = i₂.castSucc := Fin.ext (Nat.zero_add i₂.1)
  simp only [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply, hidx₁, hidx₂,
    MultiDimPerm.extend_apply_castSucc, (strictMono_rowBump _).lt_iff_lt, Fin.val_fin_lt]
  rw [MultiDimPerm.red_toWordMatrix]

private lemma extend_symm_eq_of_prefix {d m : ℕ} (P : MultiDimPerm d m)
    (Q : MultiDimPerm d (m + 1))
    (hpref : (Q.toWordMatrix.window 0 m (by omega)).red = P) :
    P.extend ((lexTupleEquiv (d - 1) m).symm fun j ↦ Q j (Fin.last m)) = Q := by
  let rank : Fin (d - 1) → Fin (m + 1) := fun j ↦ Q j (Fin.last m)
  let idx : Fin ((m + 1) ^ (d - 1)) := (lexTupleEquiv (d - 1) m).symm rank
  change P.extend idx = Q
  funext j
  apply Equiv.Perm.ext
  intro a
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · rw [MultiDimPerm.extend_apply_last]
    exact congrFun ((lexTupleEquiv (d - 1) m).apply_symm_apply rank) j
  · ext
    rw [MultiDimPerm.extend_apply_castSucc]
    have hrankj : lexTupleEquiv (d - 1) m idx j = Q j (Fin.last m) :=
      congrFun ((lexTupleEquiv (d - 1) m).apply_symm_apply rank) j
    rw [hrankj]
    have hPi : (P j i).1 = #{k : Fin m | Q j k.castSucc < Q j i.castSucc} := by
      have hPeq : P j i = (Q.toWordMatrix.window 0 m (by omega)).red j i := by rw [hpref]
      rw [hPeq, ← card_filter_perm_lt]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hwdist : (Q.toWordMatrix.window 0 m (by omega)).HasDistinctRows := by
        intro j' k₁ k₂ h
        simp only [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply] at h
        have hc := (Q j').injective (Fin.ext h)
        exact Fin.ext (by simpa using congrArg Fin.val hc)
      rw [WordMatrix.red_apply_lt_iff_of_injective (hwdist j)]
      have hk : (⟨0 + k.1, by omega⟩ : Fin (m + 1)) = k.castSucc := Fin.ext (Nat.zero_add k.1)
      have hi : (⟨0 + i.1, by omega⟩ : Fin (m + 1)) = i.castSucc := Fin.ext (Nat.zero_add i.1)
      simp only [WordMatrix.window_apply, MultiDimPerm.toWordMatrix_apply, hk, hi, Fin.val_fin_lt]
    have hQi : (Q j i.castSucc).1 = #{b : Fin (m + 1) | Q j b < Q j i.castSucc} :=
      (card_filter_perm_lt (m + 1) (Q j) i.castSucc).symm
    have hsplit : (Finset.univ.filter fun b : Fin (m + 1) ↦ Q j b < Q j i.castSucc) =
        Finset.image Fin.castSucc
            (Finset.univ.filter fun k : Fin m ↦ Q j k.castSucc < Q j i.castSucc) ∪
          (if Q j (Fin.last m) < Q j i.castSucc then {Fin.last m} else ∅) := by
      ext b
      refine Fin.lastCases ?_ (fun k ↦ ?_) b
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Fin.castSucc_ne_last, and_false, exists_false, false_or]
        split_ifs with h <;> simp [h]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
        have hnotlast : (k.castSucc : Fin (m + 1)) ∉
            (if Q j (Fin.last m) < Q j i.castSucc then
              ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
          split_ifs <;> simp [Fin.castSucc_ne_last]
        rw [or_iff_left hnotlast]
    have hdisj : Disjoint
        (Finset.image Fin.castSucc
          (Finset.univ.filter fun k : Fin m ↦ Q j k.castSucc < Q j i.castSucc))
        (if Q j (Fin.last m) < Q j i.castSucc then
          ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
      rw [Finset.disjoint_left]
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨k, _, rfl⟩
      split_ifs <;> simp [Fin.castSucc_ne_last]
    have hne : Q j (Fin.last m) ≠ Q j i.castSucc :=
      (Q j).injective.ne (Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc]; omega))
    have hne' : (Q j (Fin.last m)).1 ≠ (Q j i.castSucc).1 := Fin.val_ne_of_ne hne
    have hQval : (Q j i.castSucc).1 =
        #{k : Fin m | Q j k.castSucc < Q j i.castSucc} +
          if Q j (Fin.last m) < Q j i.castSucc then 1 else 0 := by
      rw [hQi, hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
      split_ifs <;> simp
    rw [hQval, ← hPi]
    dsimp [rowBump]
    split_ifs with h1 h2 h3
    · exfalso
      have h2' : (Q j (Fin.last m)).1 < (Q j i.castSucc).1 := h2
      simp only [h2, ↓reduceIte] at hQval
      omega
    · rfl
    · rfl
    · exfalso
      have h3' : ¬ ((Q j (Fin.last m)).1 < (Q j i.castSucc).1) := h3
      simp only [h3, ↓reduceIte, add_zero] at hQval
      omega

/-- Every $d$-dimensional $(m + 1)$-permutation `Q` whose first $m$ columns reduce to `P` is a
unique right extension `P.extend idx` of `P`. -/
theorem MultiDimPerm.exists_extend_of_prefix {d m : ℕ} (P : MultiDimPerm d m)
    (Q : MultiDimPerm d (m + 1))
    (hpref : (Q.toWordMatrix.window 0 m (by omega)).red = P) :
    ∃! idx : Fin ((m + 1) ^ (d - 1)), P.extend idx = Q := by
  have heq := extend_symm_eq_of_prefix P Q hpref
  exact ⟨_, heq, fun idx' h' ↦ P.extend_injective (h'.trans heq.symm)⟩

/-- In the smallest extension (`idx = 0`), the appended last column is all zeros. -/
theorem MultiDimPerm.extend_zero_apply_last {d m : ℕ} (P : MultiDimPerm d m) (j : Fin (d - 1)) :
    P.extend ⟨0, Nat.pow_pos (Nat.succ_pos m)⟩ j (Fin.last m) = 0 := by
  rw [MultiDimPerm.extend_apply_last]
  exact congrFun (lexTupleEquiv_zero (d - 1) m) j

/-- In the largest extension (`idx = (m + 1) ^ (d - 1) - 1`), the appended last column is all
`Fin.last m`. -/
theorem MultiDimPerm.extend_last_apply_last {d m : ℕ} (P : MultiDimPerm d m) (j : Fin (d - 1)) :
    P.extend ⟨(m + 1) ^ (d - 1) - 1, Nat.sub_lt (Nat.pow_pos (Nat.succ_pos m)) Nat.one_pos⟩ j
      (Fin.last m) = Fin.last m := by
  rw [MultiDimPerm.extend_apply_last, lexTupleEquiv_last]

/-- In the largest extension (`idx = (m + 1) ^ (d - 1) - 1`), the prefix entries remain unshifted
(`(P j i).castSucc`). -/
@[simp]
theorem MultiDimPerm.extend_last_apply_castSucc {d m : ℕ} (P : MultiDimPerm d m)
    (j : Fin (d - 1)) (i : Fin m) :
    P.extend ⟨(m + 1) ^ (d - 1) - 1, Nat.sub_lt (Nat.pow_pos (Nat.succ_pos m)) Nat.one_pos⟩ j
      i.castSucc = (P j i).castSucc := by
  ext
  rw [MultiDimPerm.extend_apply_castSucc, lexTupleEquiv_last, Fin.val_last,
    rowBump_of_lt (P j i).2, Fin.val_castSucc]

/-- The largest extension of `MultiDimPerm.identity d m` is `MultiDimPerm.identity d (m + 1)`. -/
@[simp]
theorem MultiDimPerm.extend_identity_last (d m : ℕ) :
    (MultiDimPerm.identity d m).extend
      ⟨(m + 1) ^ (d - 1) - 1, Nat.sub_lt (Nat.pow_pos (Nat.succ_pos m)) Nat.one_pos⟩ =
      MultiDimPerm.identity d (m + 1) := by
  funext j
  apply Equiv.Perm.ext
  intro a
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · simp
  · simp

end MultiDimPermExtension

section PaperExtensionExamples

/-- The $3 \times 3$ matrix $\Pi$ from the Section 2 extension example. -/
@[expose] def examplePi : WordMatrix 3 3 ℕ :=
  ![![4, 2, 5], ![2, 6, 1], ![4, 1, 2]]

/-- The expected $2$-nd extension of `examplePi` (given by tuple $(1, 1, 2)^T$, i.e.,
0-indexed `(0, 0, 1)`). -/
@[expose] def examplePiExt2 : WordMatrix 3 4 ℕ :=
  ![![5, 3, 6, 2], ![3, 7, 2, 1], ![5, 1, 3, 2]]

/-- The expected $31$-st extension of `examplePi` (given by tuple $(2, 4, 3)^T$, i.e.,
0-indexed `(1, 3, 2)`). -/
@[expose] def examplePiExt31 : WordMatrix 3 4 ℕ :=
  ![![5, 2, 6, 4], ![2, 6, 1, 7], ![5, 1, 2, 4]]

private lemma rowInsertVal_eq_of_perm_monotone {m : ℕ} (row : Fin m → ℕ)
    (σ : Equiv.Perm (Fin m)) (hmono : Monotone (row ∘ σ)) (rank : Fin (m + 1))
    (h : rank.1 < m) :
    rowInsertVal row rank = row (σ ⟨rank.1, h⟩) := by
  rw [rowInsertVal_lt row rank h]
  have hcomp : row ∘ σ = row ∘ Tuple.sort row :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
  exact (congrFun hcomp ⟨rank.1, h⟩).symm

private lemma lexTupleEquiv_3_3_one :
    lexTupleEquiv 3 3 (1 : Fin 64) = ![0, 0, 1] := by
  rw [lexTupleEquiv_succ_apply, lexTupleEquiv_succ_apply, lexTupleEquiv_succ_apply]
  funext j
  fin_cases j <;> rfl

private lemma lexTupleEquiv_3_3_thirty :
    lexTupleEquiv 3 3 (30 : Fin 64) = ![1, 3, 2] := by
  rw [lexTupleEquiv_succ_apply, lexTupleEquiv_succ_apply, lexTupleEquiv_succ_apply]
  funext j
  fin_cases j <;> rfl

private lemma examplePi_row0_insert_0 : rowInsertVal (examplePi 0) 0 = 2 := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 0, 2]
      invFun := ![1, 0, 2]
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  rw [rowInsertVal_eq_of_perm_monotone (examplePi 0) σ (fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [σ, examplePi]) 0 (by decide)]
  decide

private lemma examplePi_row0_insert_1 : rowInsertVal (examplePi 0) 1 = 4 := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 0, 2]
      invFun := ![1, 0, 2]
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  rw [rowInsertVal_eq_of_perm_monotone (examplePi 0) σ (fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [σ, examplePi]) 1 (by decide)]
  decide

private lemma examplePi_row1_insert_0 : rowInsertVal (examplePi 1) 0 = 1 := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  rw [rowInsertVal_eq_of_perm_monotone (examplePi 1) σ (fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [σ, examplePi]) 0 (by decide)]
  decide

private lemma examplePi_row1_insert_3 : rowInsertVal (examplePi 1) 3 = 7 := by
  rw [show (3 : Fin 4) = Fin.last 3 from rfl, rowInsertVal_last (by decide)]
  decide

private lemma examplePi_row2_insert_1 : rowInsertVal (examplePi 2) 1 = 2 := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  rw [rowInsertVal_eq_of_perm_monotone (examplePi 2) σ (fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [σ, examplePi]) 1 (by decide)]
  decide

private lemma examplePi_row2_insert_2 : rowInsertVal (examplePi 2) 2 = 4 := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  rw [rowInsertVal_eq_of_perm_monotone (examplePi 2) σ (fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [σ, examplePi]) 2 (by decide)]
  decide

/-- Verification of the $2$-nd right extension of `examplePi` from Section 2 of the paper. -/
theorem examplePi_extend_second :
    examplePi.extend ⟨1, by decide⟩ = examplePiExt2 := by
  have hcol : examplePi.extendCol ⟨1, by decide⟩ = ![2, 1, 2] := by
    rw [WordMatrix.extendCol_def,
      show (⟨1, by decide⟩ : Fin ((3 + 1) ^ 3)) = (1 : Fin 64) from rfl,
      lexTupleEquiv_3_3_one]
    funext k
    fin_cases k <;>
      simp [examplePi_row0_insert_0, examplePi_row1_insert_0, examplePi_row2_insert_1]
  rw [WordMatrix.extend_def, hcol]
  funext j i
  fin_cases j <;> fin_cases i <;> simp [WordMatrix.extendWith, rowBump, examplePi, examplePiExt2]

/-- Verification of the $31$-st right extension of `examplePi` from Section 2 of the paper. -/
theorem examplePi_extend_thirtyFirst :
    examplePi.extend ⟨30, by decide⟩ = examplePiExt31 := by
  have hcol : examplePi.extendCol ⟨30, by decide⟩ = ![4, 7, 4] := by
    rw [WordMatrix.extendCol_def,
      show (⟨30, by decide⟩ : Fin ((3 + 1) ^ 3)) = (30 : Fin 64) from rfl,
      lexTupleEquiv_3_3_thirty]
    funext k
    fin_cases k <;>
      simp [examplePi_row0_insert_1, examplePi_row1_insert_3, examplePi_row2_insert_2]
  rw [WordMatrix.extend_def, hcol]
  funext j i
  fin_cases j <;> fin_cases i <;> simp [WordMatrix.extendWith, rowBump, examplePi, examplePiExt31]

end PaperExtensionExamples

end Papers.arxiv_2408_05984
