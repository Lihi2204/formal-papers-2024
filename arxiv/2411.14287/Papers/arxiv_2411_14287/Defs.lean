module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Constructing strictly sign regular matrices of all sizes and sign patterns",
   arXiv:2411.14287, https://arxiv.org/abs/2411.14287v2, DOI: https://doi.org/10.1112/blms.70080.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SignRegularity.Order

/-!
# Line Insertion Operations, Alternating Column Relations, and Foundational Criteria

Matrix line insertion operations (border and interior row/column insertion via `Fin.insertNth`,
`Fin.cons`, and `Fin.snoc`), transpose and exchange-matrix conjugation symmetries, order-bounded
exchange-matrix sign-regularity equivalences, the alternating column linear combination relation
for `(n - 1) × n` strictly sign-regular matrices, the explicit `3 × 4` counterexample refuting its
converse, and Karlin's contiguous-minor criterion for strict sign-regularity.

All results in this module are proved under standard Lean axioms.

## Main declarations

* Line insertion operations & API: `insertCol`, `insertRow`, `prependCol`, `appendCol`,
  `prependRow`, `appendRow`, together with `_def`, `_apply`, `_apply_self`, `_apply_succAbove`,
  `_apply_zero`, `_apply_succ`, `_apply_castSucc`, `_apply_last`, `submatrix_*`,
  `insertCol_zero`, `insertCol_last`, `insertRow_zero`, `insertRow_last`, `transpose_*`,
  `prependCol_exchangeMatrix_mul_exchangeMatrix`, and
  `exchangeMatrix_mul_prependRow_exchangeMatrix`.
* Order-bounded exchange-matrix symmetries:
  `isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff`,
  `isStrictlySignRegularOfOrderWith_submatrix_rev_id_iff`,
  `isStrictlySignRegularOfOrderWith_mul_exchangeMatrix_iff`,
  `isStrictlySignRegularOfOrderWith_exchangeMatrix_mul_iff`,
  `isStrictlySignRegularOfOrder_submatrix_id_rev_iff`,
  `isStrictlySignRegularOfOrder_submatrix_rev_id_iff`,
  `isStrictlySignRegularOfOrder_mul_exchangeMatrix_iff`, and
  `isStrictlySignRegularOfOrder_exchangeMatrix_mul_iff`.
* Alternating column linear combination relation:
  `ite_odd_add_one_neg_one_pow`, `exists_col_linear_combination_alt_sign`,
  `exists_col_linear_combination_of_isStrictlySignRegularWith`, and
  `exists_col_linear_combination_of_isStrictlySignRegular`.
* Counterexample to the converse: `counterexampleColRelationMatrix`,
  `counterexampleColRelationMatrix_col_relation`,
  `counterexampleColRelationMatrix_submatrix_succ_isStrictlySignRegularWith`,
  `counterexampleColRelationMatrix_submatrix_succ_isStrictlySignRegular`,
  `not_isStrictlySignRegular_counterexampleColRelationMatrix`,
  `counterexampleColRelationMatrix_props`, and
  `exists_col_linear_combination_not_isStrictlySignRegular`.
* Karlin's contiguous-minor criterion: `karlin_isStrictlySignRegularOfOrderWith_iff` and
  `karlin_isStrictlySignRegularWith_iff`.

## Source correspondence

* `main.tex` (`arXiv:2411.14287v2`):
  - Definition 2.1 -> `Matrix.contiguousSubmatrix`, `Matrix.exchangeMatrix`,
    `Matrix.IsStrictlySignRegularWith`, `Matrix.IsStrictlySignRegularOfOrderWith` (imported from
    `PaperLib.Analysis.SignRegularity.Order`), together with the line insertion operations
    `insertCol`, `insertRow`, `prependCol`, `appendCol`, `prependRow`, `appendRow` and
    exchange-matrix symmetries.
  - Lemma 2.2 ->
    `exists_col_linear_combination_of_isStrictlySignRegularWith` and
    `exists_col_linear_combination_alt_sign`.
  - Remark 2.3 (lines 180–190) -> `counterexampleColRelationMatrix`,
    `counterexampleColRelationMatrix_props`, and
    `exists_col_linear_combination_not_isStrictlySignRegular`.
  - Theorem 2.4 (`\label{Theorem_Karlin}`, Karlin's contiguous-minor theorem) ->
    `karlin_isStrictlySignRegularOfOrderWith_iff` and `karlin_isStrictlySignRegularWith_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2411_14287

/-! ### 1. Matrix line insertion operations and symmetries -/

section LineInsertion

variable {m n : ℕ} {R : Type*}

/-- Insert a column `c : Fin m → R` at column position `p : Fin (n + 1)` into an `m × n` matrix
`A`, producing an `m × (n + 1)` matrix. -/
def insertCol (A : Matrix (Fin m) (Fin n) R) (p : Fin (n + 1)) (c : Fin m → R) :
    Matrix (Fin m) (Fin (n + 1)) R :=
  Matrix.of fun i ↦ p.insertNth (c i) (A i)

/-- Insert a row `r : Fin n → R` at row position `p : Fin (m + 1)` into an `m × n` matrix `A`,
producing an `(m + 1) × n` matrix. -/
def insertRow (A : Matrix (Fin m) (Fin n) R) (p : Fin (m + 1)) (r : Fin n → R) :
    Matrix (Fin (m + 1)) (Fin n) R :=
  Matrix.of (p.insertNth r A)

/-- Prepend a column `c : Fin m → R` at the left border (column `0`) of an `m × n` matrix `A`. -/
def prependCol (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    Matrix (Fin m) (Fin (n + 1)) R :=
  Matrix.of fun i ↦ Fin.cons (c i) (A i)

/-- Append a column `c : Fin m → R` at the right border (column `Fin.last n`) of an `m × n` matrix
`A`. -/
def appendCol (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    Matrix (Fin m) (Fin (n + 1)) R :=
  Matrix.of fun i ↦ Fin.snoc (A i) (c i)

/-- Prepend a row `r : Fin n → R` at the top border (row `0`) of an `m × n` matrix `A`. -/
def prependRow (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    Matrix (Fin (m + 1)) (Fin n) R :=
  Matrix.of (Fin.cons r A)

/-- Append a row `r : Fin n → R` at the bottom border (row `Fin.last m`) of an `m × n` matrix
`A`. -/
def appendRow (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    Matrix (Fin (m + 1)) (Fin n) R :=
  Matrix.of (Fin.snoc A r)

theorem insertCol_def (A : Matrix (Fin m) (Fin n) R) (p : Fin (n + 1)) (c : Fin m → R) :
    insertCol A p c = Matrix.of fun i ↦ p.insertNth (c i) (A i) := rfl

theorem insertRow_def (A : Matrix (Fin m) (Fin n) R) (p : Fin (m + 1)) (r : Fin n → R) :
    insertRow A p r = Matrix.of (p.insertNth r A) := rfl

theorem prependCol_def (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    prependCol A c = Matrix.of fun i ↦ Fin.cons (c i) (A i) := rfl

theorem appendCol_def (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    appendCol A c = Matrix.of fun i ↦ Fin.snoc (A i) (c i) := rfl

theorem prependRow_def (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    prependRow A r = Matrix.of (Fin.cons r A) := rfl

theorem appendRow_def (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    appendRow A r = Matrix.of (Fin.snoc A r) := rfl

@[grind =]
theorem insertCol_apply (A : Matrix (Fin m) (Fin n) R) (p : Fin (n + 1)) (c : Fin m → R)
    (i : Fin m) (j : Fin (n + 1)) :
    insertCol A p c i j = p.insertNth (α := fun _ ↦ R) (c i) (A i) j := rfl

@[grind =]
theorem insertRow_apply (A : Matrix (Fin m) (Fin n) R) (p : Fin (m + 1)) (r : Fin n → R)
    (i : Fin (m + 1)) (j : Fin n) :
    insertRow A p r i j = p.insertNth (α := fun _ ↦ Fin n → R) r A i j := rfl

@[grind =]
theorem prependCol_apply (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R)
    (i : Fin m) (j : Fin (n + 1)) :
    prependCol A c i j = Fin.cons (α := fun _ ↦ R) (c i) (A i) j := rfl

@[grind =]
theorem appendCol_apply (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R)
    (i : Fin m) (j : Fin (n + 1)) :
    appendCol A c i j = Fin.snoc (α := fun _ ↦ R) (A i) (c i) j := rfl

@[grind =]
theorem prependRow_apply (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R)
    (i : Fin (m + 1)) (j : Fin n) :
    prependRow A r i j = Fin.cons (α := fun _ ↦ Fin n → R) r A i j := rfl

@[grind =]
theorem appendRow_apply (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R)
    (i : Fin (m + 1)) (j : Fin n) :
    appendRow A r i j = Fin.snoc (α := fun _ ↦ Fin n → R) A r i j := rfl

@[simp, grind =]
theorem insertCol_apply_self (A : Matrix (Fin m) (Fin n) R) (p : Fin (n + 1)) (c : Fin m → R)
    (i : Fin m) :
    insertCol A p c i p = c i :=
  p.insertNth_apply_same (α := fun _ ↦ R) (c i) (A i)

@[simp, grind =]
theorem insertCol_apply_succAbove (A : Matrix (Fin m) (Fin n) R) (p : Fin (n + 1)) (c : Fin m → R)
    (i : Fin m) (j : Fin n) :
    insertCol A p c i (p.succAbove j) = A i j :=
  p.insertNth_apply_succAbove (α := fun _ ↦ R) (c i) (A i) j

@[simp, grind =]
theorem insertRow_apply_self (A : Matrix (Fin m) (Fin n) R) (p : Fin (m + 1)) (r : Fin n → R)
    (j : Fin n) :
    insertRow A p r p j = r j :=
  congrFun (p.insertNth_apply_same (α := fun _ ↦ Fin n → R) r A) j

@[simp, grind =]
theorem insertRow_apply_succAbove (A : Matrix (Fin m) (Fin n) R) (p : Fin (m + 1)) (r : Fin n → R)
    (i : Fin m) (j : Fin n) :
    insertRow A p r (p.succAbove i) j = A i j :=
  congrFun (p.insertNth_apply_succAbove (α := fun _ ↦ Fin n → R) r A i) j

@[simp, grind =]
theorem prependCol_apply_zero (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) (i : Fin m) :
    prependCol A c i 0 = c i :=
  Fin.cons_zero (α := fun _ ↦ R) (c i) (A i)

@[simp, grind =]
theorem prependCol_apply_succ (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R)
    (i : Fin m) (j : Fin n) :
    prependCol A c i j.succ = A i j :=
  Fin.cons_succ (α := fun _ ↦ R) (c i) (A i) j

@[simp, grind =]
theorem appendCol_apply_castSucc (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R)
    (i : Fin m) (j : Fin n) :
    appendCol A c i j.castSucc = A i j :=
  Fin.snoc_castSucc (α := fun _ ↦ R) (c i) (A i) j

@[simp, grind =]
theorem appendCol_apply_last (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) (i : Fin m) :
    appendCol A c i (Fin.last n) = c i :=
  Fin.snoc_last (α := fun _ ↦ R) (c i) (A i)

@[simp, grind =]
theorem prependRow_apply_zero (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) (j : Fin n) :
    prependRow A r 0 j = r j :=
  congrFun (Fin.cons_zero (α := fun _ ↦ Fin n → R) r A) j

@[simp, grind =]
theorem prependRow_apply_succ (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R)
    (i : Fin m) (j : Fin n) :
    prependRow A r i.succ j = A i j :=
  congrFun (Fin.cons_succ (α := fun _ ↦ Fin n → R) r A i) j

@[simp, grind =]
theorem appendRow_apply_castSucc (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R)
    (i : Fin m) (j : Fin n) :
    appendRow A r i.castSucc j = A i j :=
  congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin n → R) r A i) j

@[simp, grind =]
theorem appendRow_apply_last (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) (j : Fin n) :
    appendRow A r (Fin.last m) j = r j :=
  congrFun (Fin.snoc_last (α := fun _ ↦ Fin n → R) r A) j

@[simp, grind =]
theorem submatrix_insertCol_succAbove (A : Matrix (Fin m) (Fin n) R) (p : Fin (n + 1))
    (c : Fin m → R) :
    (insertCol A p c).submatrix id p.succAbove = A := by
  ext i j
  simp

@[simp, grind =]
theorem submatrix_insertRow_succAbove (A : Matrix (Fin m) (Fin n) R) (p : Fin (m + 1))
    (r : Fin n → R) :
    (insertRow A p r).submatrix p.succAbove id = A := by
  ext i j
  simp

@[simp, grind =]
theorem submatrix_prependCol_succ (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    (prependCol A c).submatrix id Fin.succ = A := by
  ext i j
  simp

@[simp, grind =]
theorem submatrix_appendCol_castSucc (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    (appendCol A c).submatrix id Fin.castSucc = A := by
  ext i j
  simp

@[simp, grind =]
theorem submatrix_prependRow_succ (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    (prependRow A r).submatrix Fin.succ id = A := by
  ext i j
  simp

@[simp, grind =]
theorem submatrix_appendRow_castSucc (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    (appendRow A r).submatrix Fin.castSucc id = A := by
  ext i j
  simp

/-- Inserting a column at index `0` agrees with `prependCol`. -/
theorem insertCol_zero (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    insertCol A 0 c = prependCol A c := by
  ext i j
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · rw [prependCol_apply_succ, ← Fin.zero_succAbove j', insertCol_apply_succAbove]

/-- Inserting a column at `Fin.last n` agrees with `appendCol`. -/
theorem insertCol_last (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    insertCol A (Fin.last n) c = appendCol A c := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · rw [appendCol_apply_castSucc, ← congrFun Fin.succAbove_last j', insertCol_apply_succAbove]

/-- Inserting a row at index `0` agrees with `prependRow`. -/
theorem insertRow_zero (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    insertRow A 0 r = prependRow A r := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp
  · rw [prependRow_apply_succ, ← Fin.zero_succAbove i', insertRow_apply_succAbove]

/-- Inserting a row at `Fin.last m` agrees with `appendRow`. -/
theorem insertRow_last (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    insertRow A (Fin.last m) r = appendRow A r := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp
  · rw [appendRow_apply_castSucc, ← congrFun Fin.succAbove_last i', insertRow_apply_succAbove]

@[simp, grind =]
theorem transpose_insertCol (A : Matrix (Fin m) (Fin n) R) (p : Fin (n + 1)) (c : Fin m → R) :
    (insertCol A p c)ᵀ = insertRow Aᵀ p c := by
  ext i j
  refine p.succAboveCases ?_ (fun i' ↦ ?_) i <;> simp

@[simp, grind =]
theorem transpose_insertRow (A : Matrix (Fin m) (Fin n) R) (p : Fin (m + 1)) (r : Fin n → R) :
    (insertRow A p r)ᵀ = insertCol Aᵀ p r := by
  ext i j
  refine p.succAboveCases ?_ (fun j' ↦ ?_) j <;> simp

@[simp, grind =]
theorem transpose_prependCol (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    (prependCol A c)ᵀ = prependRow Aᵀ c := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp

@[simp, grind =]
theorem transpose_appendCol (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    (appendCol A c)ᵀ = appendRow Aᵀ c := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp

@[simp, grind =]
theorem transpose_prependRow (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    (prependRow A r)ᵀ = prependCol Aᵀ r := by
  ext i j
  refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

@[simp, grind =]
theorem transpose_appendRow (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    (appendRow A r)ᵀ = appendCol Aᵀ r := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- Right-conjugating `prependCol` by exchange matrices converts left-border column insertion into
right-border column insertion. -/
theorem prependCol_exchangeMatrix_mul_exchangeMatrix [NonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (c : Fin m → R) :
    prependCol (A * Matrix.exchangeMatrix n R) c * Matrix.exchangeMatrix (n + 1) R =
      appendCol A c := by
  rw [Matrix.mul_exchangeMatrix, Matrix.mul_exchangeMatrix]
  ext i j
  simp only [Matrix.submatrix_apply, id_eq]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · rw [Fin.rev_castSucc, prependCol_apply_succ, appendCol_apply_castSucc, Matrix.submatrix_apply,
      id_eq, Fin.rev_rev]

/-- Left-conjugating `prependRow` by exchange matrices converts top-border row insertion into
bottom-border row insertion. -/
theorem exchangeMatrix_mul_prependRow_exchangeMatrix [NonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (r : Fin n → R) :
    Matrix.exchangeMatrix (m + 1) R * prependRow (Matrix.exchangeMatrix m R * A) r =
      appendRow A r := by
  rw [Matrix.exchangeMatrix_mul, Matrix.exchangeMatrix_mul]
  ext i j
  simp only [Matrix.submatrix_apply, id_eq]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp
  · rw [Fin.rev_castSucc, prependRow_apply_succ, appendRow_apply_castSucc, Matrix.submatrix_apply,
      id_eq, Fin.rev_rev]

end LineInsertion

/-! ### 2. Order-bounded exchange-matrix sign-regularity symmetries -/

section OrderReversalSymmetries

variable {m n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]

private lemma strictMono_rev_comp_rev {k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    StrictMono (Fin.rev ∘ f ∘ Fin.rev) :=
  fun _ _ hab ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))

omit [PartialOrder R] in
private lemma revSignPattern_mul_pow {k : ℕ} (ε : ℕ → ℤˣ) (d : R) :
    ((Matrix.revSignPattern ε k : ℤ) : R) * ((-1 : R) ^ (k / 2) * d) = ((ε k : ℤ) : R) * d := by
  rw [Matrix.revSignPattern_apply]
  push_cast
  have hsq : (-1 : R) ^ (k / 2) * (-1 : R) ^ (k / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ (k / 2) * ((ε k : ℤ) : R) * ((-1 : R) ^ (k / 2) * d)
        = ((-1 : R) ^ (k / 2) * (-1 : R) ^ (k / 2)) * (((ε k : ℤ) : R) * d) := by ring
    _ = ((ε k : ℤ) : R) * d := by rw [hsq, one_mul]

/-- Reversing columns transforms `IsStrictlySignRegularOfOrderWith p ε` by
`Matrix.revSignPattern`. -/
theorem isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff (p : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix id Fin.rev).IsStrictlySignRegularOfOrderWith p ε ↔
      A.IsStrictlySignRegularOfOrderWith p (Matrix.revSignPattern ε) := by
  have fwd : ∀ (B : Matrix (Fin m) (Fin n) R) (η : ℕ → ℤˣ),
      B.IsStrictlySignRegularOfOrderWith p η →
      (B.submatrix id Fin.rev).IsStrictlySignRegularOfOrderWith p (Matrix.revSignPattern η) :=
    fun B η hB r hr1 hrp rows cols hrows hcols ↦ by
      rw [Matrix.det_submatrix_id_rev, revSignPattern_mul_pow]
      exact hB hr1 hrp hrows (strictMono_rev_comp_rev hcols)
  constructor
  · intro h
    have h1 := fwd (A.submatrix id Fin.rev) ε h
    have hsub : (A.submatrix id Fin.rev).submatrix id Fin.rev = A := by ext i j; simp
    rwa [hsub] at h1
  · intro h
    have h1 := fwd A (Matrix.revSignPattern ε) h
    rwa [Matrix.revSignPattern_revSignPattern] at h1

/-- Reversing rows transforms `IsStrictlySignRegularOfOrderWith p ε` by
`Matrix.revSignPattern`. -/
theorem isStrictlySignRegularOfOrderWith_submatrix_rev_id_iff (p : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev id).IsStrictlySignRegularOfOrderWith p ε ↔
      A.IsStrictlySignRegularOfOrderWith p (Matrix.revSignPattern ε) := by
  rw [← Matrix.isStrictlySignRegularOfOrderWith_transpose_iff p ε (A.submatrix Fin.rev id),
    ← Matrix.isStrictlySignRegularOfOrderWith_transpose_iff p (Matrix.revSignPattern ε) A]
  have htr : (A.submatrix Fin.rev id)ᵀ = Aᵀ.submatrix id Fin.rev := by ext i j; rfl
  rw [htr, isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff]

/-- Right multiplication by the exchange matrix transforms `IsStrictlySignRegularOfOrderWith p ε`
by `Matrix.revSignPattern`. -/
theorem isStrictlySignRegularOfOrderWith_mul_exchangeMatrix_iff (p : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A * Matrix.exchangeMatrix n R).IsStrictlySignRegularOfOrderWith p ε ↔
      A.IsStrictlySignRegularOfOrderWith p (Matrix.revSignPattern ε) := by
  rw [Matrix.mul_exchangeMatrix, isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff]

/-- Left multiplication by the exchange matrix transforms `IsStrictlySignRegularOfOrderWith p ε`
by `Matrix.revSignPattern`. -/
theorem isStrictlySignRegularOfOrderWith_exchangeMatrix_mul_iff (p : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (Matrix.exchangeMatrix m R * A).IsStrictlySignRegularOfOrderWith p ε ↔
      A.IsStrictlySignRegularOfOrderWith p (Matrix.revSignPattern ε) := by
  rw [Matrix.exchangeMatrix_mul, isStrictlySignRegularOfOrderWith_submatrix_rev_id_iff]

@[simp]
theorem isStrictlySignRegularOfOrder_submatrix_id_rev_iff (p : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix id Fin.rev).IsStrictlySignRegularOfOrder p ↔
      A.IsStrictlySignRegularOfOrder p :=
  ⟨fun ⟨ε, hε⟩ ↦ ⟨Matrix.revSignPattern ε,
      (isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff p ε A).mp hε⟩,
   fun ⟨ε, hε⟩ ↦ ⟨Matrix.revSignPattern ε,
      (isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff p (Matrix.revSignPattern ε) A).mpr
        (by simpa using hε)⟩⟩

@[simp]
theorem isStrictlySignRegularOfOrder_submatrix_rev_id_iff (p : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev id).IsStrictlySignRegularOfOrder p ↔
      A.IsStrictlySignRegularOfOrder p :=
  ⟨fun ⟨ε, hε⟩ ↦ ⟨Matrix.revSignPattern ε,
      (isStrictlySignRegularOfOrderWith_submatrix_rev_id_iff p ε A).mp hε⟩,
   fun ⟨ε, hε⟩ ↦ ⟨Matrix.revSignPattern ε,
      (isStrictlySignRegularOfOrderWith_submatrix_rev_id_iff p (Matrix.revSignPattern ε) A).mpr
        (by simpa using hε)⟩⟩

@[simp]
theorem isStrictlySignRegularOfOrder_mul_exchangeMatrix_iff (p : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A * Matrix.exchangeMatrix n R).IsStrictlySignRegularOfOrder p ↔
      A.IsStrictlySignRegularOfOrder p := by
  rw [Matrix.mul_exchangeMatrix, isStrictlySignRegularOfOrder_submatrix_id_rev_iff]

@[simp]
theorem isStrictlySignRegularOfOrder_exchangeMatrix_mul_iff (p : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (Matrix.exchangeMatrix m R * A).IsStrictlySignRegularOfOrder p ↔
      A.IsStrictlySignRegularOfOrder p := by
  rw [Matrix.exchangeMatrix_mul, isStrictlySignRegularOfOrder_submatrix_rev_id_iff]

end OrderReversalSymmetries

/-! ### 3. Alternating column linear combination relation for `(n - 1) × n` SSR matrices -/

section ColRelation

/-- Equivalence between the 1-indexed parity-split alternating sign formula and the uniform power
`(-1) ^ (k + i + 1)` for 0-indexed column indices `k, i : ℕ`. -/
theorem ite_odd_add_one_neg_one_pow (k i : ℕ) :
    (if Odd (k + 1) then (-1 : ℝ) ^ (i + 1) else (-1 : ℝ) ^ i) = (-1 : ℝ) ^ (k + i + 1) := by
  split_ifs with hk
  · obtain ⟨m, hm⟩ := hk
    have hki : k + i + 1 = 2 * m + (i + 1) := by omega
    rw [hki]
    simp [pow_add, pow_mul]
  · rw [Nat.not_odd_iff_even] at hk
    obtain ⟨m, hm⟩ := hk
    have hki : k + i + 1 = 2 * m + i := by omega
    rw [hki]
    simp [pow_add, pow_mul]

/-- Every column `k` of a real `(n - 1) × n` strictly sign-regular matrix (`n ≥ 2`) is a linear
combination of the remaining columns with coefficients `x i` satisfying
`0 < (-1) ^ (k.1 + i.1 + 1) * x i` for all `i ≠ k`. -/
theorem exists_col_linear_combination_alt_sign {n : ℕ} (hn : 2 ≤ n)
    {ε : ℕ → ℤˣ} {A : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularWith ε) (k : Fin n) :
    ∃ x : Fin n → ℝ,
      (∀ r : Fin (n - 1), A r k = ∑ i ∈ Finset.univ.erase k, x i * A r i) ∧
      ∀ i : Fin n, i ≠ k → 0 < (-1 : ℝ) ^ (k.1 + i.1 + 1) * x i := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  let D : Fin (d + 2) → ℝ := fun t ↦ (A.submatrix id t.succAbove).det
  have hD_pos : ∀ t : Fin (d + 2), 0 < (ε (d + 1) : ℝ) * D t := fun t ↦
    hA (Nat.succ_pos d) strictMono_id t.strictMono_succAbove
  have hε_ne : (ε (d + 1) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
  have hDk_ne : D k ≠ 0 := fun h0 ↦ by
    have h := hD_pos k
    rw [h0, mul_zero] at h
    exact lt_irrefl 0 h
  refine ⟨fun i ↦ (-1 : ℝ) ^ (k.1 + i.1 + 1) * (D i / D k), ?_, ?_⟩
  · intro r
    let M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := prependRow A (A r)
    have hM_det_zero : M.det = 0 := by
      refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm ?_
      ext j
      change prependRow A (A r) 0 j = prependRow A (A r) r.succ j
      rw [prependRow_apply_zero, prependRow_apply_succ]
    have hlaplace : ∑ t : Fin (d + 2), (-1 : ℝ) ^ t.1 * A r t * D t = 0 := by
      rw [← hM_det_zero, Matrix.det_succ_row_zero M]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hsub : M.submatrix Fin.succ t.succAbove = A.submatrix id t.succAbove := by
        ext a b
        change prependRow A (A r) a.succ (t.succAbove b) = A a (t.succAbove b)
        exact prependRow_apply_succ A (A r) a (t.succAbove b)
      have h0 : M 0 t = A r t := prependRow_apply_zero A (A r) t
      rw [h0, hsub]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun t : Fin (d + 2) ↦ (-1 : ℝ) ^ t.1 * A r t * D t) (Finset.mem_univ k)
    rw [hlaplace] at hsplit
    have hk_sq : (-1 : ℝ) ^ k.1 * (-1 : ℝ) ^ k.1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hArk_mul : A r k * D k =
        ∑ i ∈ Finset.univ.erase k, (-1 : ℝ) ^ (k.1 + i.1 + 1) * D i * A r i := by
      have hmul := congrArg ((-1 : ℝ) ^ k.1 * ·) (eq_neg_of_add_eq_zero_left hsplit)
      rw [← Finset.sum_neg_distrib, Finset.mul_sum] at hmul
      calc
        A r k * D k = ((-1 : ℝ) ^ k.1 * (-1 : ℝ) ^ k.1) * (A r k * D k) := by
          rw [hk_sq, one_mul]
        _ = (-1 : ℝ) ^ k.1 * ((-1 : ℝ) ^ k.1 * A r k * D k) := by ring
        _ = ∑ i ∈ Finset.univ.erase k,
              (-1 : ℝ) ^ k.1 * -((-1 : ℝ) ^ i.1 * A r i * D i) := hmul
        _ = ∑ i ∈ Finset.univ.erase k, (-1 : ℝ) ^ (k.1 + i.1 + 1) * D i * A r i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add, pow_add, pow_one]
          ring
    calc
      A r k = (A r k * D k) / D k := (mul_div_cancel_right₀ (A r k) hDk_ne).symm
      _ = (∑ i ∈ Finset.univ.erase k, (-1 : ℝ) ^ (k.1 + i.1 + 1) * D i * A r i) / D k := by
        rw [hArk_mul]
      _ = ∑ i ∈ Finset.univ.erase k,
            ((-1 : ℝ) ^ (k.1 + i.1 + 1) * (D i / D k)) * A r i := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
  · intro i _
    have hpow_sq : (-1 : ℝ) ^ (k.1 + i.1 + 1) * (-1 : ℝ) ^ (k.1 + i.1 + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hquot : D i / D k = ((ε (d + 1) : ℝ) * D i) / ((ε (d + 1) : ℝ) * D k) :=
      (mul_div_mul_left (D i) (D k) hε_ne).symm
    rw [← mul_assoc, hpow_sq, one_mul, hquot]
    exact div_pos (hD_pos i) (hD_pos k)

/-- Every column `k` of a real `(n - 1) × n` strictly sign-regular matrix (`n ≥ 2`) can be written
as a linear combination of the remaining columns whose `i`-th scalar `x i` (`i ≠ k`) has strict
sign `(-1) ^ (i.1 + 1)` when `k.1 + 1` is odd and `(-1) ^ i.1` when `k.1 + 1` is even. -/
theorem exists_col_linear_combination_of_isStrictlySignRegularWith {n : ℕ} (hn : 2 ≤ n)
    {ε : ℕ → ℤˣ} {A : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularWith ε) (k : Fin n) :
    ∃ x : Fin n → ℝ,
      (∀ r : Fin (n - 1), A r k = ∑ i ∈ Finset.univ.erase k, x i * A r i) ∧
      ∀ i : Fin n, i ≠ k →
        0 < (if Odd (k.1 + 1) then (-1 : ℝ) ^ (i.1 + 1) else (-1 : ℝ) ^ i.1) * x i := by
  obtain ⟨x, hx_sum, hx_sign⟩ := exists_col_linear_combination_alt_sign hn hA k
  refine ⟨x, hx_sum, fun i hi ↦ ?_⟩
  rw [ite_odd_add_one_neg_one_pow]
  exact hx_sign i hi

/-- Pattern-free form of `exists_col_linear_combination_of_isStrictlySignRegularWith`. -/
theorem exists_col_linear_combination_of_isStrictlySignRegular {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegular) (k : Fin n) :
    ∃ x : Fin n → ℝ,
      (∀ r : Fin (n - 1), A r k = ∑ i ∈ Finset.univ.erase k, x i * A r i) ∧
      ∀ i : Fin n, i ≠ k →
        0 < (if Odd (k.1 + 1) then (-1 : ℝ) ^ (i.1 + 1) else (-1 : ℝ) ^ i.1) * x i :=
  let ⟨_, hε⟩ := hA
  exists_col_linear_combination_of_isStrictlySignRegularWith hn hε k

end ColRelation

/-! ### 4. Counterexample to the converse of the alternating column relation -/

section Counterexample

/-- Explicit `3 × 4` real matrix with rows `(10, 1, 3, 6)`, `(1, 1, 2, 1)`, and `(1, 2, 3, 1)`
whose columns satisfy the alternating linear combination relation and whose trailing `3 × 3`
submatrix is strictly sign-regular, while the full `3 × 4` matrix is not strictly sign-regular. -/
def counterexampleColRelationMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 10 | 0, 1 => 1 | 0, 2 => 3 | 0, _ => 6
    | 1, 0 => 1  | 1, 1 => 1 | 1, 2 => 2 | 1, _ => 1
    | _, 0 => 1  | _, 1 => 2 | _, 2 => 3 | _, _ => 1

theorem counterexampleColRelationMatrix_def :
    counterexampleColRelationMatrix = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 10 | 0, 1 => 1 | 0, 2 => 3 | 0, _ => 6
      | 1, 0 => 1  | 1, 1 => 1 | 1, 2 => 2 | 1, _ => 1
      | _, 0 => 1  | _, 1 => 2 | _, 2 => 3 | _, _ => 1 := rfl

private noncomputable def counterexampleCoeff (k i : Fin 4) : ℝ :=
  match k.1, i.1 with
  | 0, 1 => 1     | 0, 2 => -1    | 0, 3 => 2
  | 1, 0 => 1     | 1, 2 => 1     | 1, 3 => -2
  | 2, 0 => -1    | 2, 1 => 1     | 2, 3 => 2
  | 3, 0 => 1 / 2 | 3, 1 => -1 / 2 | 3, 2 => 1 / 2
  | _, _ => 0

/-- Every column of `counterexampleColRelationMatrix` is an alternating linear combination of its
remaining columns with the strict sign pattern of
`exists_col_linear_combination_of_isStrictlySignRegularWith`. -/
theorem counterexampleColRelationMatrix_col_relation (k : Fin 4) :
    ∃ x : Fin 4 → ℝ,
      (∀ r : Fin 3, counterexampleColRelationMatrix r k =
        ∑ i ∈ Finset.univ.erase k, x i * counterexampleColRelationMatrix r i) ∧
      ∀ i : Fin 4, i ≠ k →
        0 < (if Odd (k.1 + 1) then (-1 : ℝ) ^ (i.1 + 1) else (-1 : ℝ) ^ i.1) * x i := by
  refine ⟨counterexampleCoeff k, ?_, ?_⟩
  · intro r
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Fin.sum_univ_four]
    fin_cases k <;> fin_cases r <;>
      norm_num [counterexampleColRelationMatrix, counterexampleCoeff]
  · intro i hi
    rw [ite_odd_add_one_neg_one_pow]
    fin_cases k <;> fin_cases i <;> simp_all [counterexampleCoeff] <;> norm_num

/-- The trailing `3 × 3` submatrix of `counterexampleColRelationMatrix` is strictly sign-regular
with sign pattern `(1, -1, -1)`. -/
theorem counterexampleColRelationMatrix_submatrix_succ_isStrictlySignRegularWith :
    (counterexampleColRelationMatrix.submatrix id Fin.succ).IsStrictlySignRegularWith
      (fun k ↦ if k = 1 then 1 else -1) := by
  rw [Matrix.isStrictlySignRegularWith_iff_hasSignedContiguousMinorsWith]
  intro r hr1 i₀ j₀ hi hj
  match r with
  | 0 => omega
  | 1 =>
    rcases (by omega : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2) with rfl | rfl | rfl <;>
      · rw [Matrix.det_fin_one]
        norm_num [Matrix.contiguousSubmatrix_apply, counterexampleColRelationMatrix]
  | 2 =>
    rcases (by omega : i₀ = 0 ∨ i₀ = 1) with rfl | rfl <;>
      rcases (by omega : j₀ = 0 ∨ j₀ = 1) with rfl | rfl <;>
      · rw [Matrix.det_fin_two]
        norm_num [Matrix.contiguousSubmatrix_apply, counterexampleColRelationMatrix]
  | 3 =>
    have hi0 : i₀ = 0 := by omega
    have hj0 : j₀ = 0 := by omega
    subst hi0 hj0
    rw [Matrix.det_fin_three]
    norm_num [Matrix.contiguousSubmatrix_apply, counterexampleColRelationMatrix]
  | r + 4 => omega

/-- The trailing `3 × 3` submatrix of `counterexampleColRelationMatrix` is strictly
sign-regular. -/
theorem counterexampleColRelationMatrix_submatrix_succ_isStrictlySignRegular :
    (counterexampleColRelationMatrix.submatrix id Fin.succ).IsStrictlySignRegular :=
  counterexampleColRelationMatrix_submatrix_succ_isStrictlySignRegularWith.isStrictlySignRegular

/-- `counterexampleColRelationMatrix` is not strictly sign-regular, as its `(0, 1) × (0, 1)` minor
equals `9 > 0` while its `(0, 1) × (1, 2)` minor equals `-1 < 0`. -/
theorem not_isStrictlySignRegular_counterexampleColRelationMatrix :
    ¬ counterexampleColRelationMatrix.IsStrictlySignRegular := by
  rintro ⟨ε, hA⟩
  have h01 := hA.pairMinor_sign (show (0 : Fin 3) < 1 by decide) (show (0 : Fin 4) < 1 by decide)
  have h12 := hA.pairMinor_sign (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 4) < 2 by decide)
  norm_num [counterexampleColRelationMatrix] at h01 h12
  linarith

/-- Combined properties of `counterexampleColRelationMatrix`: every column satisfies the
alternating linear combination relation, the right `3 × 3` submatrix is strictly sign-regular, and
the full `3 × 4` matrix is not strictly sign-regular. -/
theorem counterexampleColRelationMatrix_props :
    (∀ k : Fin 4, ∃ x : Fin 4 → ℝ,
      (∀ r : Fin 3, counterexampleColRelationMatrix r k =
        ∑ i ∈ Finset.univ.erase k, x i * counterexampleColRelationMatrix r i) ∧
      ∀ i : Fin 4, i ≠ k →
        0 < (if Odd (k.1 + 1) then (-1 : ℝ) ^ (i.1 + 1) else (-1 : ℝ) ^ i.1) * x i) ∧
    (counterexampleColRelationMatrix.submatrix id Fin.succ).IsStrictlySignRegular ∧
    ¬ counterexampleColRelationMatrix.IsStrictlySignRegular :=
  ⟨counterexampleColRelationMatrix_col_relation,
   counterexampleColRelationMatrix_submatrix_succ_isStrictlySignRegular,
   not_isStrictlySignRegular_counterexampleColRelationMatrix⟩

/-- The converse of `exists_col_linear_combination_of_isStrictlySignRegularWith` fails: there
exists a `3 × 4` real matrix whose columns all satisfy the alternating linear combination relation
and whose trailing `3 × 3` submatrix is strictly sign-regular, yet the matrix itself is not
strictly sign-regular. -/
theorem exists_col_linear_combination_not_isStrictlySignRegular :
    ∃ A : Matrix (Fin 3) (Fin 4) ℝ,
      (∀ k : Fin 4, ∃ x : Fin 4 → ℝ,
        (∀ r : Fin 3, A r k = ∑ i ∈ Finset.univ.erase k, x i * A r i) ∧
        ∀ i : Fin 4, i ≠ k →
          0 < (if Odd (k.1 + 1) then (-1 : ℝ) ^ (i.1 + 1) else (-1 : ℝ) ^ i.1) * x i) ∧
      (A.submatrix id Fin.succ).IsStrictlySignRegular ∧
      ¬ A.IsStrictlySignRegular :=
  ⟨counterexampleColRelationMatrix, counterexampleColRelationMatrix_props⟩

end Counterexample

/-! ### 5. Karlin's contiguous-minor criterion -/

section Karlin

/-- **Karlin's contiguous-minor criterion (order-bounded form)**: a real `m × n` matrix `A` is
strictly sign-regular of order `p` with sign pattern `ε` if and only if every contiguous `k × k`
minor of `A` of order `1 ≤ k ≤ p` has strict sign `ε k`. -/
theorem karlin_isStrictlySignRegularOfOrderWith_iff {m n : ℕ} (p : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsStrictlySignRegularOfOrderWith p ε ↔ A.HasSignedContiguousMinorsOfOrderWith p ε :=
  Matrix.isStrictlySignRegularOfOrderWith_iff_hasSignedContiguousMinorsOfOrderWith p ε A

/-- **Karlin's contiguous-minor criterion**: a real `m × n` matrix `A` is strictly sign-regular
with sign pattern `ε` if and only if every nonempty contiguous `k × k` minor of `A` has strict
sign `ε k`. -/
theorem karlin_isStrictlySignRegularWith_iff {m n : ℕ} (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsStrictlySignRegularWith ε ↔ A.HasSignedContiguousMinorsWith ε :=
  Matrix.isStrictlySignRegularWith_iff_hasSignedContiguousMinorsWith ε A

end Karlin

end Papers.arxiv_2411_14287
