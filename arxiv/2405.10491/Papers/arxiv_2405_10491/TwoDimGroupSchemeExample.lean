module

public import Papers.arxiv_2405_10491.ElementaryAbelianGroupScheme

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Two-Dimensional Example $\mathcal{X}^{(2)}$, Classification, and Separation Witness

This module formalizes Example `\label{example}` (`main.tex:921–1261`) and the main separation
question of Kazumasa Nomura and Paul Terwilliger, *"Formal self-duality and numerical self-duality
for symmetric association schemes"* (arXiv:2405.10491):

1. **Lexicographic order and explicit $4 \times 4$ Kronecker matrices**: the lexicographical
   equivalence `(Fin 2 → ZMod 2) ≃ Fin 4` ($00 < 01 < 10 < 11$), Kronecker and explicit
   $4 \times 4$ forms of all associate matrices $A^{(2)}_x$, primitive idempotents $E^{(2)}_x$,
   and eigenmatrices $P^{(2)} = Q^{(2)}$.
2. **Exhaustive classification of pointed numerically self-dual orderings for $m = 2$**: proof
   that every bijection $\sigma : G^{(2)} \to G^{(2)}$ fixing $0$ is $\mathbb{Z}_2$-linear,
   producing exact `Fin 6` parametrization `elemAbelTwoPerm` of all $6$ pointed numerically
   self-dual orderings, with $4$ symmetric $S_\sigma$ (formally self-dual) and $2$ non-symmetric
   $S_\sigma$ (numerically self-dual but **not** formally self-dual).
3. **Explicit eigenmatrix tables and separation theorem**: explicit $4 \times 4$ first and second
   eigenmatrices for all $6$ orderings, exact cardinality theorems (`6`, `4`, `2`), and the main
   existential theorem `exists_isNumericallySelfDual_not_isFormallySelfDual` on finite index type
   `Fin (d + 1)` with `1 ≤ d`.
4. **Source erratum disproof and correction**: Lean disproof showing the printed second eigenmatrix
   in `main.tex:1184–1189` (row $3$, matrix entry $(01, 10)$ printed as `1` instead of `-1`)
   disagrees with the true second eigenmatrix and violates $P Q = 4 I$, alongside its correction.

## Main declarations

* `AssociationScheme.elemAbelTwoPair`, `AssociationScheme.elemAbelTwoEquivFinFour`,
  `AssociationScheme.elemAbelTwoLexPairEquiv`: lexicographical coordinate encodings
  $00 < 01 < 10 < 11$.
* `AssociationScheme.finFourVec`, `AssociationScheme.finFourOfRows`,
  `AssociationScheme.matTwoZModTwo`: total $4 \times 4$ and $2 \times 2$ explicit matrix
  constructors.
* `AssociationScheme.elemAbelAdj_two_eq_kronecker`,
  `AssociationScheme.elemAbelIdempotent_two_eq_kronecker`,
  `AssociationScheme.firstEigenmatrix_elemAbelTwo_eq`,
  `AssociationScheme.secondEigenmatrix_elemAbelTwo_eq`: explicit $4 \times 4$ evaluations for
  $\mathcal{X}^{(2)}$.
* `AssociationScheme.isLinearMap_of_apply_zero_fin_two`,
  `AssociationScheme.isNumericallySelfDual_elemAbelTwo_iff`,
  `AssociationScheme.elemAbelTwoMatrix`, `AssociationScheme.elemAbelTwoPerm`,
  `AssociationScheme.existsUnique_elemAbelTwoPerm_eq`: full $m = 2$ classification of pointed
  permutations and matrices $S_\sigma \in \mathrm{GL}_2(\mathbb{Z}_2)$.
* `AssociationScheme.card_numericallySelfDual_elemAbelTwo`,
  `AssociationScheme.card_formallySelfDual_elemAbelTwo`,
  `AssociationScheme.card_numericallySelfDual_not_formallySelfDual_elemAbelTwo`: exact counts $6$,
  $4$, and $2$.
* `AssociationScheme.exists_isNumericallySelfDual_not_isFormallySelfDual`: separation of numerical
  self-duality from formal self-duality.
* `AssociationScheme.elemAbelTwoRow3PrintedSecondEigenmatrix`,
  `AssociationScheme.elemAbelTwoRow3PrintedSecondEigenmatrix_ne`: formal erratum disproof for
  `main.tex:1186`.

## Source correspondence

Abstract, Introduction, and Example `\label{example}` (`main.tex:921–1261`) of
`main.tex`:
* Lexicographical order $00 < 01 < 10 < 11$: `elemAbelTwoEquivFinFour`,
  `elemAbelTwoEquivFinFour_lt_iff`.
* Explicit $A^{(2)}_x$, $E^{(2)}_x$, and $P^{(2)} = Q^{(2)}$: `elemAbelAdj_two_eq_kronecker`,
  `elemAbelTwoAdj_table`, `elemAbelIdempotent_two_eq_kronecker`, `elemAbelTwoIdempotent_table`,
  `firstEigenmatrix_elemAbelTwo_eq`, `secondEigenmatrix_elemAbelTwo_eq`.
* Enumeration of all $6$ numerically self-dual orderings ($4$ formally self-dual, $2$ not):
  `isNumericallySelfDual_elemAbelTwo_iff`, `elemAbelTwoPerm`, `existsUnique_elemAbelTwoPerm_eq`,
  `card_numericallySelfDual_elemAbelTwo`, `card_formallySelfDual_elemAbelTwo`,
  `card_numericallySelfDual_not_formallySelfDual_elemAbelTwo`,
  `elemAbelTwoPerm_eigenmatrix_table`.
* Negative answer to the self-duality equivalence question:
  `exists_isNumericallySelfDual_not_isFormallySelfDual`.
-/

@[expose] public section

open scoped Matrix Kronecker
open _root_.AssociationScheme

namespace Papers.arxiv_2405_10491

namespace AssociationScheme

section LexEncodingAndMatrixBuilders

/-- Pair constructor `(a, b) ↦ (Fin 2 → ZMod 2)` with bit `a` in coordinate `0` and `b` in
coordinate `1`. -/
def elemAbelTwoPair (a b : ZMod 2) : Fin 2 → ZMod 2
  | 0 => a
  | 1 => b

/-- Definitional unfolding of `AssociationScheme.elemAbelTwoPair`. -/
lemma elemAbelTwoPair_def (a b : ZMod 2) :
    elemAbelTwoPair a b = fun i : Fin 2 ↦ match i with | 0 => a | 1 => b := rfl

@[simp, grind =] lemma elemAbelTwoPair_zero (a b : ZMod 2) : elemAbelTwoPair a b 0 = a := rfl

@[simp, grind =] lemma elemAbelTwoPair_one (a b : ZMod 2) : elemAbelTwoPair a b 1 = b := rfl

@[simp] lemma elemAbelTwoPair_eta (x : Fin 2 → ZMod 2) :
    elemAbelTwoPair (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

/-- Four-entry tuple `Fin 4 → α`. -/
def finFourVec {α : Type*} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- Definitional unfolding of `AssociationScheme.finFourVec`. -/
lemma finFourVec_def {α : Type*} (a b c d : α) :
    finFourVec a b c d = fun i : Fin 4 ↦
      match i with | 0 => a | 1 => b | 2 => c | 3 => d := rfl

@[simp] lemma finFourVec_zero {α : Type*} (a b c d : α) : finFourVec a b c d 0 = a := rfl
@[simp] lemma finFourVec_one {α : Type*} (a b c d : α) : finFourVec a b c d 1 = b := rfl
@[simp] lemma finFourVec_two {α : Type*} (a b c d : α) : finFourVec a b c d 2 = c := rfl
@[simp] lemma finFourVec_three {α : Type*} (a b c d : α) : finFourVec a b c d 3 = d := rfl

/-- Construct a $4 \times 4$ matrix from its four rows `r₀, r₁, r₂, r₃ : Fin 4 → α`. -/
def finFourOfRows {α : Type*} (r₀ r₁ r₂ r₃ : Fin 4 → α) : Matrix (Fin 4) (Fin 4) α :=
  Matrix.of fun i j ↦
    match i with
    | 0 => r₀ j
    | 1 => r₁ j
    | 2 => r₂ j
    | 3 => r₃ j

/-- Definitional unfolding of `AssociationScheme.finFourOfRows`. -/
lemma finFourOfRows_def {α : Type*} (r₀ r₁ r₂ r₃ : Fin 4 → α) :
    finFourOfRows r₀ r₁ r₂ r₃ = Matrix.of fun i j ↦
      match i with | 0 => r₀ j | 1 => r₁ j | 2 => r₂ j | 3 => r₃ j := rfl

@[simp] lemma finFourOfRows_zero {α : Type*} (r₀ r₁ r₂ r₃ : Fin 4 → α) (j : Fin 4) :
    finFourOfRows r₀ r₁ r₂ r₃ 0 j = r₀ j := rfl

@[simp] lemma finFourOfRows_one {α : Type*} (r₀ r₁ r₂ r₃ : Fin 4 → α) (j : Fin 4) :
    finFourOfRows r₀ r₁ r₂ r₃ 1 j = r₁ j := rfl

@[simp] lemma finFourOfRows_two {α : Type*} (r₀ r₁ r₂ r₃ : Fin 4 → α) (j : Fin 4) :
    finFourOfRows r₀ r₁ r₂ r₃ 2 j = r₂ j := rfl

@[simp] lemma finFourOfRows_three {α : Type*} (r₀ r₁ r₂ r₃ : Fin 4 → α) (j : Fin 4) :
    finFourOfRows r₀ r₁ r₂ r₃ 3 j = r₃ j := rfl

/-- Construct a $2 \times 2$ matrix over `ZMod 2` from entries `(a, b)` on row `0` and `(c, d)` on
row `1`. -/
def matTwoZModTwo (a b c d : ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Definitional unfolding of `AssociationScheme.matTwoZModTwo`. -/
lemma matTwoZModTwo_def (a b c d : ZMod 2) :
    matTwoZModTwo a b c d = Matrix.of fun i j ↦
      match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := rfl

@[simp] lemma matTwoZModTwo_00 (a b c d : ZMod 2) : matTwoZModTwo a b c d 0 0 = a := rfl
@[simp] lemma matTwoZModTwo_01 (a b c d : ZMod 2) : matTwoZModTwo a b c d 0 1 = b := rfl
@[simp] lemma matTwoZModTwo_10 (a b c d : ZMod 2) : matTwoZModTwo a b c d 1 0 = c := rfl
@[simp] lemma matTwoZModTwo_11 (a b c d : ZMod 2) : matTwoZModTwo a b c d 1 1 = d := rfl

private lemma zmod_two_dichotomy (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Lexicographical bijection `(Fin 2 → ZMod 2) ≃ Fin 4` sending $00 < 01 < 10 < 11$ to
`0 < 1 < 2 < 3`. -/
def elemAbelTwoEquivFinFour : (Fin 2 → ZMod 2) ≃ Fin 4 where
  toFun x := ⟨2 * (x 0).val + (x 1).val, by have := (x 0).val_lt; have := (x 1).val_lt; omega⟩
  invFun k :=
    elemAbelTwoPair ((k.val / 2 : ℕ) : ZMod 2) ((k.val % 2 : ℕ) : ZMod 2)
  left_inv x := by
    have haux : ∀ a b : ZMod 2,
        elemAbelTwoPair (((2 * a.val + b.val) / 2 : ℕ) : ZMod 2)
          (((2 * a.val + b.val) % 2 : ℕ) : ZMod 2) = elemAbelTwoPair a b := by
      intro a b
      fin_cases a <;> fin_cases b <;> ext i <;> fin_cases i <;> decide
    exact (haux (x 0) (x 1)).trans (elemAbelTwoPair_eta x)
  right_inv k := by fin_cases k <;> rfl

/-- Definitional unfolding of `AssociationScheme.elemAbelTwoEquivFinFour`. -/
lemma elemAbelTwoEquivFinFour_def (x : Fin 2 → ZMod 2) :
    (elemAbelTwoEquivFinFour x).val = 2 * (x 0).val + (x 1).val := rfl

@[simp, grind =] lemma elemAbelTwoEquivFinFour_apply (x : Fin 2 → ZMod 2) :
    elemAbelTwoEquivFinFour x =
      ⟨2 * (x 0).val + (x 1).val, by have := (x 0).val_lt; have := (x 1).val_lt; omega⟩ := rfl

@[simp] lemma elemAbelTwoEquivFinFour_symm_zero :
    elemAbelTwoEquivFinFour.symm 0 = elemAbelTwoPair 0 0 := rfl

@[simp] lemma elemAbelTwoEquivFinFour_symm_one :
    elemAbelTwoEquivFinFour.symm 1 = elemAbelTwoPair 0 1 := rfl

@[simp] lemma elemAbelTwoEquivFinFour_symm_two :
    elemAbelTwoEquivFinFour.symm 2 = elemAbelTwoPair 1 0 := rfl

@[simp] lemma elemAbelTwoEquivFinFour_symm_three :
    elemAbelTwoEquivFinFour.symm 3 = elemAbelTwoPair 1 1 := rfl

/-- `elemAbelTwoEquivFinFour` preserves strict lexicographical order $00 < 01 < 10 < 11$. -/
theorem elemAbelTwoEquivFinFour_lt_iff (x y : Fin 2 → ZMod 2) :
    elemAbelTwoEquivFinFour x < elemAbelTwoEquivFinFour y ↔
      (x 0).val < (y 0).val ∨ (x 0 = y 0 ∧ (x 1).val < (y 1).val) := by
  have hx0 := (x 0).val_lt
  have hx1 := (x 1).val_lt
  have hy0 := (y 0).val_lt
  have hy1 := (y 1).val_lt
  have heq : x 0 = y 0 ↔ (x 0).val = (y 0).val :=
    ⟨congr_arg ZMod.val, fun h ↦ ZMod.val_injective 2 h⟩
  rw [Fin.lt_def, elemAbelTwoEquivFinFour_def, elemAbelTwoEquivFinFour_def, heq]
  omega

/-- Lexicographical bijection `(ZMod 2) × (ZMod 2) ≃ Fin 4` matching Kronecker-product indexing
$M \otimes N$. -/
def elemAbelTwoLexPairEquiv : ZMod 2 × ZMod 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.val + p.2.val, by have := p.1.val_lt; have := p.2.val_lt; omega⟩
  invFun k := (((k.val / 2 : ℕ) : ZMod 2), ((k.val % 2 : ℕ) : ZMod 2))
  left_inv p := by
    rcases p with ⟨a, b⟩
    rcases zmod_two_dichotomy a with rfl | rfl <;>
      rcases zmod_two_dichotomy b with rfl | rfl <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Definitional unfolding of `AssociationScheme.elemAbelTwoLexPairEquiv`. -/
lemma elemAbelTwoLexPairEquiv_def (p : ZMod 2 × ZMod 2) :
    (elemAbelTwoLexPairEquiv p).val = 2 * p.1.val + p.2.val := rfl

end LexEncodingAndMatrixBuilders

section ExplicitTwoDimMatrices

/-- Kronecker-product identification of each associate matrix $A^{(2)}_{a b}$ with
$A^{(1)}_a \otimes A^{(1)}_b$ in lexicographical order $00 < 01 < 10 < 11$. -/
theorem elemAbelAdj_two_eq_kronecker (a b : ZMod 2) :
    (elemAbelAdj 2 (elemAbelTwoPair a b)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour =
      (elemAbelAdjOne a ⊗ₖ elemAbelAdjOne b).reindex elemAbelTwoLexPairEquiv
        elemAbelTwoLexPairEquiv := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    elemAbelAdj_apply_eq_prod, Fin.prod_univ_two, Matrix.kroneckerMap_apply]
  rfl

/-- Kronecker-product identification of each primitive idempotent $E^{(2)}_{a b}$ with
$E^{(1)}_a \otimes E^{(1)}_b$ in lexicographical order $00 < 01 < 10 < 11$. -/
theorem elemAbelIdempotent_two_eq_kronecker (a b : ZMod 2) :
    (elemAbelIdempotent 2 (elemAbelTwoPair a b)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour =
      (elemAbelIdempotentOne a ⊗ₖ elemAbelIdempotentOne b).reindex elemAbelTwoLexPairEquiv
        elemAbelTwoLexPairEquiv := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    elemAbelIdempotent_apply_eq_prod, Fin.prod_univ_two, Matrix.kroneckerMap_apply]
  rfl

private lemma reindex_elemAbelAdj_two_eq_int (a b : ZMod 2) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hM : ∀ i j : Fin 4,
      (if (elemAbelTwoEquivFinFour.symm i) 0 + a = (elemAbelTwoEquivFinFour.symm j) 0 ∧
          (elemAbelTwoEquivFinFour.symm i) 1 + b = (elemAbelTwoEquivFinFour.symm j) 1
        then (1 : ℤ) else 0) = M i j) :
    (elemAbelAdj 2 (elemAbelTwoPair a b)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour = M.map Int.cast := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, elemAbelAdj_apply, Matrix.map_apply, ← hM i j]
  have hiff : elemAbelTwoEquivFinFour.symm i + elemAbelTwoPair a b =
      elemAbelTwoEquivFinFour.symm j ↔
      (elemAbelTwoEquivFinFour.symm i) 0 + a = (elemAbelTwoEquivFinFour.symm j) 0 ∧
      (elemAbelTwoEquivFinFour.symm i) 1 + b = (elemAbelTwoEquivFinFour.symm j) 1 := by
    constructor
    · intro h; exact ⟨congr_fun h 0, congr_fun h 1⟩
    · rintro ⟨h0, h1⟩; ext k; fin_cases k <;> simp [elemAbelTwoPair, h0, h1]
  by_cases h : elemAbelTwoEquivFinFour.symm i + elemAbelTwoPair a b =
      elemAbelTwoEquivFinFour.symm j
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), Int.cast_one]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), Int.cast_zero]

private lemma reindex_elemAbelAdj_two_table (a b : ZMod 2)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (N : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : ∀ i j : Fin 4,
      (if (elemAbelTwoEquivFinFour.symm i) 0 + a = (elemAbelTwoEquivFinFour.symm j) 0 ∧
          (elemAbelTwoEquivFinFour.symm i) 1 + b = (elemAbelTwoEquivFinFour.symm j) 1
        then (1 : ℤ) else 0) = M i j)
    (hN : ∀ i j : Fin 4, (M i j : ℂ) = N i j) :
    (elemAbelAdj 2 (elemAbelTwoPair a b)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour = N :=
  (reindex_elemAbelAdj_two_eq_int a b M hM).trans (Matrix.ext hN)

/-- Explicit $4 \times 4$ matrices $A^{(2)}_{00}, A^{(2)}_{01}, A^{(2)}_{10}, A^{(2)}_{11}$ in
lexicographical order $00 < 01 < 10 < 11$. -/
theorem elemAbelTwoAdj_table :
    (elemAbelAdj 2 (elemAbelTwoPair 0 0)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour =
      finFourOfRows (finFourVec 1 0 0 0) (finFourVec 0 1 0 0)
        (finFourVec 0 0 1 0) (finFourVec 0 0 0 1) ∧
    (elemAbelAdj 2 (elemAbelTwoPair 0 1)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour =
      finFourOfRows (finFourVec 0 1 0 0) (finFourVec 1 0 0 0)
        (finFourVec 0 0 0 1) (finFourVec 0 0 1 0) ∧
    (elemAbelAdj 2 (elemAbelTwoPair 1 0)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour =
      finFourOfRows (finFourVec 0 0 1 0) (finFourVec 0 0 0 1)
        (finFourVec 1 0 0 0) (finFourVec 0 1 0 0) ∧
    (elemAbelAdj 2 (elemAbelTwoPair 1 1)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour =
      finFourOfRows (finFourVec 0 0 0 1) (finFourVec 0 0 1 0)
        (finFourVec 0 1 0 0) (finFourVec 1 0 0 0) :=
  ⟨reindex_elemAbelAdj_two_table 0 0
      (finFourOfRows (finFourVec 1 0 0 0) (finFourVec 0 1 0 0)
        (finFourVec 0 0 1 0) (finFourVec 0 0 0 1)) _
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [finFourOfRows, finFourVec]),
   reindex_elemAbelAdj_two_table 0 1
      (finFourOfRows (finFourVec 0 1 0 0) (finFourVec 1 0 0 0)
        (finFourVec 0 0 0 1) (finFourVec 0 0 1 0)) _
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [finFourOfRows, finFourVec]),
   reindex_elemAbelAdj_two_table 1 0
      (finFourOfRows (finFourVec 0 0 1 0) (finFourVec 0 0 0 1)
        (finFourVec 1 0 0 0) (finFourVec 0 1 0 0)) _
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [finFourOfRows, finFourVec]),
   reindex_elemAbelAdj_two_table 1 1
      (finFourOfRows (finFourVec 0 0 0 1) (finFourVec 0 0 1 0)
        (finFourVec 0 1 0 0) (finFourVec 1 0 0 0)) _
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [finFourOfRows, finFourVec])⟩

private def zmodSignInt (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private lemma neg_one_pow_zmod_eq_intCast (a : ZMod 2) :
    (-1 : ℂ) ^ a.val = (zmodSignInt a : ℂ) := by
  rcases zmod_two_dichotomy a with rfl | rfl
  · rw [ZMod.val_zero]; simp [zmodSignInt]
  · rw [ZMod.val_one]; simp [zmodSignInt]

private lemma reindex_elemAbelIdempotent_two_entry (a b : ZMod 2)
    (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hM : ∀ i j : Fin 4,
      zmodSignInt (a * ((elemAbelTwoEquivFinFour.symm i 0) +
          (elemAbelTwoEquivFinFour.symm j 0)) +
        b * ((elemAbelTwoEquivFinFour.symm i 1) +
          (elemAbelTwoEquivFinFour.symm j 1))) = M i j) :
    (elemAbelIdempotent 2 (elemAbelTwoPair a b)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour = ((4 : ℂ)⁻¹) • M.map Int.cast := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, elemAbelIdempotent_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, elemAbelChar_def, elemAbelBilin_apply, Fin.sum_univ_two,
    Pi.add_apply, Pi.add_apply, elemAbelTwoPair_zero, elemAbelTwoPair_one,
    neg_one_pow_zmod_eq_intCast, hM i j]
  norm_num

/-- Explicit $4 \times 4$ matrices $E^{(2)}_{00}, E^{(2)}_{01}, E^{(2)}_{10}, E^{(2)}_{11}$ in
lexicographical order $00 < 01 < 10 < 11$. -/
theorem elemAbelTwoIdempotent_table :
    (elemAbelIdempotent 2 (elemAbelTwoPair 0 0)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour = ((4 : ℂ)⁻¹) •
      (finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 1 1 1)
        (finFourVec 1 1 1 1) (finFourVec 1 1 1 1)).map Int.cast ∧
    (elemAbelIdempotent 2 (elemAbelTwoPair 0 1)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour = ((4 : ℂ)⁻¹) •
      (finFourOfRows (finFourVec 1 (-1) 1 (-1)) (finFourVec (-1) 1 (-1) 1)
        (finFourVec 1 (-1) 1 (-1)) (finFourVec (-1) 1 (-1) 1)).map Int.cast ∧
    (elemAbelIdempotent 2 (elemAbelTwoPair 1 0)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour = ((4 : ℂ)⁻¹) •
      (finFourOfRows (finFourVec 1 1 (-1) (-1)) (finFourVec 1 1 (-1) (-1))
        (finFourVec (-1) (-1) 1 1) (finFourVec (-1) (-1) 1 1)).map Int.cast ∧
    (elemAbelIdempotent 2 (elemAbelTwoPair 1 1)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour = ((4 : ℂ)⁻¹) •
      (finFourOfRows (finFourVec 1 (-1) (-1) 1) (finFourVec (-1) 1 1 (-1))
        (finFourVec (-1) 1 1 (-1)) (finFourVec 1 (-1) (-1) 1)).map Int.cast :=
  ⟨reindex_elemAbelIdempotent_two_entry 0 0 _ (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide),
   reindex_elemAbelIdempotent_two_entry 0 1 _ (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide),
   reindex_elemAbelIdempotent_two_entry 1 0 _ (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide),
   reindex_elemAbelIdempotent_two_entry 1 1 _
     (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)⟩

/-- Standard $4 \times 4$ Hadamard eigenmatrix $P^{(2)} = Q^{(2)}$ of $\mathcal{X}^{(2)}$ in
lexicographical order $00 < 01 < 10 < 11$. -/
def elemAbelTwoStdEigenmatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  (finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
    (finFourVec 1 1 (-1) (-1)) (finFourVec 1 (-1) (-1) 1)).map Int.cast

/-- Definitional unfolding of `AssociationScheme.elemAbelTwoStdEigenmatrix`. -/
lemma elemAbelTwoStdEigenmatrix_def :
    elemAbelTwoStdEigenmatrix =
      (finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
        (finFourVec 1 1 (-1) (-1)) (finFourVec 1 (-1) (-1) 1)).map Int.cast := rfl

private lemma char_elemAbelTwo_entry (x y : Fin 2 → ZMod 2) :
    elemAbelChar 2 x y = (zmodSignInt (x 0 * y 0 + x 1 * y 1) : ℂ) := by
  rw [elemAbelChar_def, elemAbelBilin_apply, Fin.sum_univ_two, neg_one_pow_zmod_eq_intCast]

/-- Explicit $4 \times 4$ first eigenmatrix $P^{(2)}$ of $\mathcal{X}^{(2)}$ in lexicographical
order $00 < 01 < 10 < 11$. -/
theorem firstEigenmatrix_elemAbelTwo_eq :
    (firstEigenmatrix (elemAbelAdj 2) (elemAbelIdempotent 2)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour = elemAbelTwoStdEigenmatrix := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, firstEigenmatrix_elemAbel_apply,
    char_elemAbelTwo_entry, elemAbelTwoStdEigenmatrix_def, Matrix.map_apply]
  have hdec : ∀ i j : Fin 4,
      zmodSignInt (elemAbelTwoEquivFinFour.symm i 0 * elemAbelTwoEquivFinFour.symm j 0 +
        elemAbelTwoEquivFinFour.symm i 1 * elemAbelTwoEquivFinFour.symm j 1) =
      finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
        (finFourVec 1 1 (-1) (-1)) (finFourVec 1 (-1) (-1) 1) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  exact congr_arg Int.cast (hdec i j)

/-- Explicit $4 \times 4$ second eigenmatrix $Q^{(2)} = P^{(2)}$ of $\mathcal{X}^{(2)}$ in
lexicographical order $00 < 01 < 10 < 11$. -/
theorem secondEigenmatrix_elemAbelTwo_eq :
    (secondEigenmatrix (elemAbelAdj 2) (elemAbelIdempotent 2)).reindex elemAbelTwoEquivFinFour
        elemAbelTwoEquivFinFour = elemAbelTwoStdEigenmatrix := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, secondEigenmatrix_elemAbel_apply,
    char_elemAbelTwo_entry, elemAbelTwoStdEigenmatrix_def, Matrix.map_apply]
  have hdec : ∀ i j : Fin 4,
      zmodSignInt (elemAbelTwoEquivFinFour.symm i 0 * elemAbelTwoEquivFinFour.symm j 0 +
        elemAbelTwoEquivFinFour.symm i 1 * elemAbelTwoEquivFinFour.symm j 1) =
      finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
        (finFourVec 1 1 (-1) (-1)) (finFourVec 1 (-1) (-1) 1) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  exact congr_arg Int.cast (hdec i j)

end ExplicitTwoDimMatrices

section ClassificationOfSixOrderings

/-- Over $G^{(2)} = (\mathbb{Z}/2\mathbb{Z})^2$, every bijection $\sigma$ fixing $0$ is
automatically $\mathbb{Z}_2$-linear. -/
theorem isLinearMap_of_apply_zero_fin_two (σ : Equiv.Perm (Fin 2 → ZMod 2))
    (hσ₀ : σ 0 = 0) : IsLinearMap (ZMod 2) σ := by
  rw [isLinearMap_zmod_two_iff_add]
  have hfour : ∀ u v w : Fin 2 → ZMod 2,
      u ≠ 0 → v ≠ 0 → u ≠ v → w ≠ 0 → w ≠ u → w ≠ v → w = u + v := by decide
  intro x y
  by_cases hx : x = 0
  · subst hx; simp [hσ₀]
  by_cases hy : y = 0
  · subst hy; simp [hσ₀]
  by_cases hxy : x = y
  · subst hxy
    simp [elemAbel_add_self, hσ₀]
  have hx0 : σ x ≠ 0 := fun h ↦ hx (σ.injective (h.trans hσ₀.symm))
  have hy0 : σ y ≠ 0 := fun h ↦ hy (σ.injective (h.trans hσ₀.symm))
  have hxy0 : σ x ≠ σ y := fun h ↦ hxy (σ.injective h)
  have hadd0 : σ (x + y) ≠ 0 := fun h ↦ by
    have h0 := σ.injective (h.trans hσ₀.symm)
    exact hxy (by rw [← add_zero x, ← h0, ← add_assoc, elemAbel_add_self, zero_add])
  have haddx : σ (x + y) ≠ σ x := fun h ↦ hy (by
    have h0 := σ.injective h
    have := congr_arg (x + ·) h0
    simpa [elemAbel_add_self, ← add_assoc] using this)
  have haddy : σ (x + y) ≠ σ y := fun h ↦ hx (by
    have h0 := σ.injective h
    have := congr_arg (· + y) h0
    simpa [elemAbel_add_self, add_assoc] using this)
  exact hfour (σ x) (σ y) (σ (x + y)) hx0 hy0 hxy0 hadd0 haddx haddy
where
  elemAbel_add_self (z : Fin 2 → ZMod 2) : z + z = 0 := funext fun i ↦ by
    rw [Pi.add_apply, Pi.zero_apply]
    rcases zmod_two_dichotomy (z i) with h | h <;> rw [h] <;> decide

/-- Over $G^{(2)}$, a bijection $\sigma$ gives a numerically self-dual pointed ordering of the
primitive idempotents of $\mathcal{X}^{(2)}$ if and only if $\sigma(0) = 0$. -/
theorem isNumericallySelfDual_elemAbelTwo_iff (σ : Equiv.Perm (Fin 2 → ZMod 2)) :
    (∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsNumericallySelfDual) ↔
      σ 0 = 0 :=
  ⟨fun ⟨hσ₀, _⟩ ↦ hσ₀,
   fun hσ₀ ↦ (isNumericallySelfDual_elemAbel_reindex_iff 2 σ).mpr
     (isLinearMap_of_apply_zero_fin_two σ hσ₀)⟩

/-- The six invertible matrices $S_\sigma \in \mathrm{GL}_2(\mathbb{Z}_2)$ listed in
Example `\label{example}` (`main.tex:1134–1256`): indices `0, 1, 2, 3` are symmetric and
indices `4, 5` are non-symmetric. -/
def elemAbelTwoMatrix : Fin 6 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => matTwoZModTwo 1 0 0 1
  | 1 => matTwoZModTwo 0 1 1 0
  | 2 => matTwoZModTwo 0 1 1 1
  | 3 => matTwoZModTwo 1 1 1 0
  | 4 => matTwoZModTwo 1 0 1 1
  | 5 => matTwoZModTwo 1 1 0 1

@[simp] lemma elemAbelTwoMatrix_zero : elemAbelTwoMatrix 0 = matTwoZModTwo 1 0 0 1 := rfl
@[simp] lemma elemAbelTwoMatrix_one : elemAbelTwoMatrix 1 = matTwoZModTwo 0 1 1 0 := rfl
@[simp] lemma elemAbelTwoMatrix_two : elemAbelTwoMatrix 2 = matTwoZModTwo 0 1 1 1 := rfl
@[simp] lemma elemAbelTwoMatrix_three : elemAbelTwoMatrix 3 = matTwoZModTwo 1 1 1 0 := rfl
@[simp] lemma elemAbelTwoMatrix_four : elemAbelTwoMatrix 4 = matTwoZModTwo 1 0 1 1 := rfl
@[simp] lemma elemAbelTwoMatrix_five : elemAbelTwoMatrix 5 = matTwoZModTwo 1 1 0 1 := rfl

private lemma elemAbelTwoMatrix_inv_mul (k : Fin 6) :
    elemAbelTwoMatrix (if k = 2 then 3 else if k = 3 then 2 else k) *
      elemAbelTwoMatrix k = 1 ∧
    elemAbelTwoMatrix k *
      elemAbelTwoMatrix (if k = 2 then 3 else if k = 3 then 2 else k) = 1 := by
  fin_cases k <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- Explicit `Fin 6`-indexed family of all $6$ $\mathbb{Z}_2$-linear permutations of $G^{(2)}$:
$\sigma_k(x) = S_k x$ matching rows `0..5` of the classification tables in `main.tex:1134–1256`. -/
def elemAbelTwoPerm (k : Fin 6) : Equiv.Perm (Fin 2 → ZMod 2) where
  toFun := (elemAbelTwoMatrix k).mulVec
  invFun := (elemAbelTwoMatrix (if k = 2 then 3 else if k = 3 then 2 else k)).mulVec
  left_inv x := by
    rw [Matrix.mulVec_mulVec, (elemAbelTwoMatrix_inv_mul k).1, Matrix.one_mulVec]
  right_inv x := by
    rw [Matrix.mulVec_mulVec, (elemAbelTwoMatrix_inv_mul k).2, Matrix.one_mulVec]

/-- Definitional unfolding of `AssociationScheme.elemAbelTwoPerm`. -/
lemma elemAbelTwoPerm_def (k : Fin 6) (x : Fin 2 → ZMod 2) :
    elemAbelTwoPerm k x = (elemAbelTwoMatrix k).mulVec x := rfl

@[simp] lemma elemAbelTwoPerm_zero_val (k : Fin 6) : elemAbelTwoPerm k 0 = 0 := by
  rw [elemAbelTwoPerm_def, Matrix.mulVec_zero]

/-- Explicit action of each $\sigma_k$ on $00, 01, 10, 11$ matching `main.tex:1134–1256`. -/
theorem elemAbelTwoPerm_values :
    (elemAbelTwoPerm 0 (elemAbelTwoPair 0 1) = elemAbelTwoPair 0 1 ∧
      elemAbelTwoPerm 0 (elemAbelTwoPair 1 0) = elemAbelTwoPair 1 0 ∧
      elemAbelTwoPerm 0 (elemAbelTwoPair 1 1) = elemAbelTwoPair 1 1) ∧
    (elemAbelTwoPerm 1 (elemAbelTwoPair 0 1) = elemAbelTwoPair 1 0 ∧
      elemAbelTwoPerm 1 (elemAbelTwoPair 1 0) = elemAbelTwoPair 0 1 ∧
      elemAbelTwoPerm 1 (elemAbelTwoPair 1 1) = elemAbelTwoPair 1 1) ∧
    (elemAbelTwoPerm 2 (elemAbelTwoPair 0 1) = elemAbelTwoPair 1 1 ∧
      elemAbelTwoPerm 2 (elemAbelTwoPair 1 0) = elemAbelTwoPair 0 1 ∧
      elemAbelTwoPerm 2 (elemAbelTwoPair 1 1) = elemAbelTwoPair 1 0) ∧
    (elemAbelTwoPerm 3 (elemAbelTwoPair 0 1) = elemAbelTwoPair 1 0 ∧
      elemAbelTwoPerm 3 (elemAbelTwoPair 1 0) = elemAbelTwoPair 1 1 ∧
      elemAbelTwoPerm 3 (elemAbelTwoPair 1 1) = elemAbelTwoPair 0 1) ∧
    (elemAbelTwoPerm 4 (elemAbelTwoPair 0 1) = elemAbelTwoPair 0 1 ∧
      elemAbelTwoPerm 4 (elemAbelTwoPair 1 0) = elemAbelTwoPair 1 1 ∧
      elemAbelTwoPerm 4 (elemAbelTwoPair 1 1) = elemAbelTwoPair 1 0) ∧
    (elemAbelTwoPerm 5 (elemAbelTwoPair 0 1) = elemAbelTwoPair 1 1 ∧
      elemAbelTwoPerm 5 (elemAbelTwoPair 1 0) = elemAbelTwoPair 1 0 ∧
      elemAbelTwoPerm 5 (elemAbelTwoPair 1 1) = elemAbelTwoPair 0 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  · ext i; fin_cases i <;> decide

/-- Injectivity of `elemAbelTwoPerm : Fin 6 → Equiv.Perm (Fin 2 → ZMod 2)`. -/
theorem elemAbelTwoPerm_injective : Function.Injective elemAbelTwoPerm := by
  intro j k hjk
  have hm : elemAbelTwoMatrix j = elemAbelTwoMatrix k := Matrix.ext fun a b ↦ by
    have h := congr_fun (DFunLike.congr_fun hjk (Pi.single b 1)) a
    simpa [elemAbelTwoPerm_def, Matrix.mulVec_single] using h
  fin_cases j <;> fin_cases k
  all_goals first | rfl | exact absurd hm (by decide)

/-- Linearity and matrix representation of `elemAbelTwoPerm k`: its standard-basis matrix equals
`elemAbelTwoMatrix k`. -/
theorem elemAbelTwoPerm_isLinearMap (k : Fin 6) :
    ∃ hlin : IsLinearMap (ZMod 2) (elemAbelTwoPerm k),
      LinearMap.toMatrix' (hlin.mk' (elemAbelTwoPerm k)) = elemAbelTwoMatrix k := by
  have hlin : IsLinearMap (ZMod 2) (elemAbelTwoPerm k) :=
    isLinearMap_of_apply_zero_fin_two (elemAbelTwoPerm k) (elemAbelTwoPerm_zero_val k)
  refine ⟨hlin, Matrix.ext fun i j ↦ ?_⟩
  rw [LinearMap.toMatrix'_apply, IsLinearMap.mk'_apply, elemAbelTwoPerm_def]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

/-- Every pointed permutation $\sigma \in \mathrm{Perm}(G^{(2)})$ fixing $0$ equals a unique
`elemAbelTwoPerm k` ($0 \le k \le 5$). -/
theorem existsUnique_elemAbelTwoPerm_eq (σ : Equiv.Perm (Fin 2 → ZMod 2)) (hσ₀ : σ 0 = 0) :
    ∃! k : Fin 6, elemAbelTwoPerm k = σ := by
  have hlin := isLinearMap_of_apply_zero_fin_two σ hσ₀
  have hadd := isLinearMap_zmod_two_iff_add.mp hlin
  let e₀ : Fin 2 → ZMod 2 := elemAbelTwoPair 1 0
  let e₁ : Fin 2 → ZMod 2 := elemAbelTwoPair 0 1
  have he : ∀ x : Fin 2 → ZMod 2,
      (x = 0 ∨ x = e₁ ∨ x = e₀ ∨ x = elemAbelTwoPair 1 1) := by decide
  have he11 : elemAbelTwoPair (1 : ZMod 2) 1 = e₀ + e₁ := by decide
  have hσe1_0 : σ e₁ ≠ 0 := fun h ↦ by
    have := σ.injective (h.trans hσ₀.symm); revert this; decide
  have hσe0_0 : σ e₀ ≠ 0 := fun h ↦ by
    have := σ.injective (h.trans hσ₀.symm); revert this; decide
  have hσne : σ e₁ ≠ σ e₀ := fun h ↦ by
    have := σ.injective h; revert this; decide
  have hmatch : ∀ k : Fin 6,
      elemAbelTwoPerm k e₁ = σ e₁ → elemAbelTwoPerm k e₀ = σ e₀ → elemAbelTwoPerm k = σ := by
    intro k hk1 hk0
    ext x i
    rcases he x with rfl | rfl | rfl | rfl
    · simp [hσ₀]
    · exact congr_fun hk1 i
    · exact congr_fun hk0 i
    · rw [he11, (isLinearMap_zmod_two_iff_add.mp (elemAbelTwoPerm_isLinearMap k).1) e₀ e₁,
        hadd e₀ e₁, Pi.add_apply, Pi.add_apply, hk0, hk1]
  obtain ⟨⟨h01, h00, _⟩, ⟨h11, h10, _⟩, ⟨h21, h20, _⟩,
      ⟨h31, h30, _⟩, ⟨h41, h40, _⟩, ⟨h51, h50, _⟩⟩ := elemAbelTwoPerm_values
  have hfind : ∃ k : Fin 6, elemAbelTwoPerm k = σ := by
    rcases he (σ e₁) with h1 | h1 | h1 | h1 <;> rcases he (σ e₀) with h0 | h0 | h0 | h0
    all_goals try exact absurd h1 hσe1_0
    all_goals try exact absurd h0 hσe0_0
    all_goals try exact absurd (h1.trans h0.symm) hσne
    · exact ⟨0, hmatch 0 (h01.trans h1.symm) (h00.trans h0.symm)⟩
    · exact ⟨4, hmatch 4 (h41.trans h1.symm) (h40.trans h0.symm)⟩
    · exact ⟨1, hmatch 1 (h11.trans h1.symm) (h10.trans h0.symm)⟩
    · exact ⟨3, hmatch 3 (h31.trans h1.symm) (h30.trans h0.symm)⟩
    · exact ⟨2, hmatch 2 (h21.trans h1.symm) (h20.trans h0.symm)⟩
    · exact ⟨5, hmatch 5 (h51.trans h1.symm) (h50.trans h0.symm)⟩
  rcases hfind with ⟨k, hk⟩
  exact ⟨k, hk, fun j hj ↦ elemAbelTwoPerm_injective (hj.trans hk.symm)⟩

end ClassificationOfSixOrderings

section SelfDualityClassificationAndTables

/-- Every `elemAbelTwoPerm k` ($0 \le k \le 5$) yields a numerically self-dual idempotent ordering
of $\mathcal{X}^{(2)}$, and it is formally self-dual if and only if $k < 4$ ($S_k$ symmetric). -/
theorem elemAbelTwoPerm_selfDuality (k : Fin 6) :
    ((isPrimitiveIdempotentBasis_elemAbel 2).reindex (elemAbelTwoPerm k)
        (elemAbelTwoPerm_zero_val k)).IsNumericallySelfDual ∧
      (((isPrimitiveIdempotentBasis_elemAbel 2).reindex (elemAbelTwoPerm k)
        (elemAbelTwoPerm_zero_val k)).IsFormallySelfDual ↔ k.val < 4) := by
  obtain ⟨hlin, hmat⟩ := elemAbelTwoPerm_isLinearMap k
  obtain ⟨hσ₀, hnsd, hfsd_iff⟩ := elemAbel_reindex_selfDuality_of_linear 2 (elemAbelTwoPerm k) hlin
  have hsym_iff : (elemAbelTwoMatrix k).IsSymm ↔ k.val < 4 := by fin_cases k <;> decide
  exact ⟨hnsd, hfsd_iff.trans (by simpa [hmat] using hsym_iff)⟩

/-- Total number of pointed permutations giving a numerically self-dual ordering of the primitive
idempotents of $\mathcal{X}^{(2)}$ is `6`. -/
theorem card_numericallySelfDual_elemAbelTwo :
    Nat.card {σ : Equiv.Perm (Fin 2 → ZMod 2) // ∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsNumericallySelfDual} = 6 := by
  let e : Fin 6 ≃ {σ : Equiv.Perm (Fin 2 → ZMod 2) // ∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsNumericallySelfDual} :=
    { toFun := fun k ↦
        ⟨elemAbelTwoPerm k, elemAbelTwoPerm_zero_val k, (elemAbelTwoPerm_selfDuality k).1⟩
      invFun := fun s ↦ (existsUnique_elemAbelTwoPerm_eq s.1 s.2.choose).choose
      left_inv := fun k ↦
        elemAbelTwoPerm_injective
          ((existsUnique_elemAbelTwoPerm_eq (elemAbelTwoPerm k)
            (elemAbelTwoPerm_zero_val k)).choose_spec.1)
      right_inv := fun s ↦
        Subtype.ext (existsUnique_elemAbelTwoPerm_eq s.1 s.2.choose).choose_spec.1 }
  exact (Nat.card_congr e.symm).trans (Nat.card_fin 6)

/-- Total number of pointed permutations giving a formally self-dual ordering of the primitive
idempotents of $\mathcal{X}^{(2)}$ is `4`. -/
theorem card_formallySelfDual_elemAbelTwo :
    Nat.card {σ : Equiv.Perm (Fin 2 → ZMod 2) // ∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsFormallySelfDual} = 4 := by
  let e : Fin 4 ≃ {σ : Equiv.Perm (Fin 2 → ZMod 2) // ∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsFormallySelfDual} :=
    { toFun := fun j ↦
        let k : Fin 6 := j.castLE (by omega)
        ⟨elemAbelTwoPerm k, elemAbelTwoPerm_zero_val k,
          (elemAbelTwoPerm_selfDuality k).2.mpr j.isLt⟩
      invFun := fun s ↦
        let hk := existsUnique_elemAbelTwoPerm_eq s.1 s.2.choose
        have hlt : hk.choose.val < 4 := (elemAbelTwoPerm_selfDuality hk.choose).2.mp (by
          simpa [hk.choose_spec.1] using s.2.choose_spec)
        ⟨hk.choose.val, hlt⟩
      left_inv := fun j ↦ by
        let k : Fin 6 := j.castLE (by omega)
        have h : (existsUnique_elemAbelTwoPerm_eq (elemAbelTwoPerm k)
            (elemAbelTwoPerm_zero_val k)).choose = k :=
          (existsUnique_elemAbelTwoPerm_eq (elemAbelTwoPerm k)
            (elemAbelTwoPerm_zero_val k)).unique
            ((existsUnique_elemAbelTwoPerm_eq (elemAbelTwoPerm k)
              (elemAbelTwoPerm_zero_val k)).choose_spec.1) rfl
        have hv : ((existsUnique_elemAbelTwoPerm_eq (elemAbelTwoPerm k)
            (elemAbelTwoPerm_zero_val k)).choose).val = j.val :=
          congrArg Fin.val h
        apply Fin.ext
        dsimp only
        exact hv
      right_inv := fun s ↦ by
        apply Subtype.ext
        have h := (existsUnique_elemAbelTwoPerm_eq s.1 s.2.choose).choose_spec.1
        simpa [Fin.castLE] using h }
  exact (Nat.card_congr e.symm).trans (Nat.card_fin 4)

/-- Total number of pointed permutations giving a numerically self-dual but **not** formally
self-dual ordering of the primitive idempotents of $\mathcal{X}^{(2)}$ is `2`. -/
theorem card_numericallySelfDual_not_formallySelfDual_elemAbelTwo :
    Nat.card {σ : Equiv.Perm (Fin 2 → ZMod 2) // ∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsNumericallySelfDual ∧
      ¬ ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsFormallySelfDual} = 2 := by
  let e : Fin 2 ≃ {σ : Equiv.Perm (Fin 2 → ZMod 2) // ∃ hσ₀ : σ 0 = 0,
      ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsNumericallySelfDual ∧
      ¬ ((isPrimitiveIdempotentBasis_elemAbel 2).reindex σ hσ₀).IsFormallySelfDual} :=
    { toFun := fun j ↦
        let k : Fin 6 := ⟨j.val + 4, by omega⟩
        ⟨elemAbelTwoPerm k, elemAbelTwoPerm_zero_val k, (elemAbelTwoPerm_selfDuality k).1,
          mt (elemAbelTwoPerm_selfDuality k).2.mp (by dsimp [k]; omega)⟩
      invFun := fun s ↦
        let hk := existsUnique_elemAbelTwoPerm_eq s.1 s.2.choose
        have hge : 4 ≤ hk.choose.val := by
          by_contra hlt
          have hlt4 : hk.choose.val < 4 := Nat.lt_of_not_ge hlt
          exact s.2.choose_spec.2 (by
            simpa [hk.choose_spec.1] using (elemAbelTwoPerm_selfDuality hk.choose).2.mpr hlt4)
        ⟨hk.choose.val - 4, by omega⟩
      left_inv := fun j ↦ by
        let k : Fin 6 := ⟨j.val + 4, by omega⟩
        have h : (existsUnique_elemAbelTwoPerm_eq (elemAbelTwoPerm k)
            (elemAbelTwoPerm_zero_val k)).choose = k :=
          (existsUnique_elemAbelTwoPerm_eq (elemAbelTwoPerm k)
            (elemAbelTwoPerm_zero_val k)).unique
            ((existsUnique_elemAbelTwoPerm_eq (elemAbelTwoPerm k)
              (elemAbelTwoPerm_zero_val k)).choose_spec.1) rfl
        have hv : ((existsUnique_elemAbelTwoPerm_eq (elemAbelTwoPerm k)
            (elemAbelTwoPerm_zero_val k)).choose).val = j.val + 4 := by
          have := congrArg Fin.val h
          dsimp [k] at this
          exact this
        apply Fin.ext
        dsimp only
        omega
      right_inv := fun s ↦ by
        apply Subtype.ext
        have hk := existsUnique_elemAbelTwoPerm_eq s.1 s.2.choose
        have hge : 4 ≤ hk.choose.val := by
          by_contra hlt
          have hlt4 : hk.choose.val < 4 := Nat.lt_of_not_ge hlt
          exact s.2.choose_spec.2 (by
            simpa [hk.choose_spec.1] using (elemAbelTwoPerm_selfDuality hk.choose).2.mpr hlt4)
        have hfin : (⟨hk.choose.val - 4 + 4, by omega⟩ : Fin 6) = hk.choose :=
          Fin.ext (Nat.sub_add_cancel hge)
        simpa [hfin] using hk.choose_spec.1 }
  exact (Nat.card_congr e.symm).trans (Nat.card_fin 2)

/-- Integer $4 \times 4$ tables representing the first eigenmatrix of `elemAbelTwoPerm k`
($0 \le k \le 5$) in lexicographical order $00 < 01 < 10 < 11$. -/
def elemAbelTwoFirstInt : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
      (finFourVec 1 1 (-1) (-1)) (finFourVec 1 (-1) (-1) 1)
  | 1 => finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 1 (-1) (-1))
      (finFourVec 1 (-1) 1 (-1)) (finFourVec 1 (-1) (-1) 1)
  | 2 => finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) (-1) 1)
      (finFourVec 1 (-1) 1 (-1)) (finFourVec 1 1 (-1) (-1))
  | 3 => finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 1 (-1) (-1))
      (finFourVec 1 (-1) (-1) 1) (finFourVec 1 (-1) 1 (-1))
  | 4 => finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
      (finFourVec 1 (-1) (-1) 1) (finFourVec 1 1 (-1) (-1))
  | 5 => finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) (-1) 1)
      (finFourVec 1 1 (-1) (-1)) (finFourVec 1 (-1) 1 (-1))

@[simp] lemma elemAbelTwoFirstInt_zero :
    elemAbelTwoFirstInt 0 = finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
      (finFourVec 1 1 (-1) (-1)) (finFourVec 1 (-1) (-1) 1) := rfl

@[simp] lemma elemAbelTwoFirstInt_one :
    elemAbelTwoFirstInt 1 = finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 1 (-1) (-1))
      (finFourVec 1 (-1) 1 (-1)) (finFourVec 1 (-1) (-1) 1) := rfl

@[simp] lemma elemAbelTwoFirstInt_two :
    elemAbelTwoFirstInt 2 = finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) (-1) 1)
      (finFourVec 1 (-1) 1 (-1)) (finFourVec 1 1 (-1) (-1)) := rfl

@[simp] lemma elemAbelTwoFirstInt_three :
    elemAbelTwoFirstInt 3 = finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 1 (-1) (-1))
      (finFourVec 1 (-1) (-1) 1) (finFourVec 1 (-1) 1 (-1)) := rfl

@[simp] lemma elemAbelTwoFirstInt_four :
    elemAbelTwoFirstInt 4 = finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
      (finFourVec 1 (-1) (-1) 1) (finFourVec 1 1 (-1) (-1)) := rfl

@[simp] lemma elemAbelTwoFirstInt_five :
    elemAbelTwoFirstInt 5 = finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) (-1) 1)
      (finFourVec 1 1 (-1) (-1)) (finFourVec 1 (-1) 1 (-1)) := rfl

/-- Integer $4 \times 4$ tables representing the second eigenmatrix of `elemAbelTwoPerm k`
($0 \le k \le 5$), with row $01$ of the third symmetric table (`k = 2`) corrected from
`main.tex:1186`. -/
def elemAbelTwoSecondInt : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => elemAbelTwoFirstInt 0
  | 1 => elemAbelTwoFirstInt 1
  | 2 => elemAbelTwoFirstInt 2
  | 3 => elemAbelTwoFirstInt 3
  | 4 => finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) (-1) 1)
      (finFourVec 1 1 (-1) (-1)) (finFourVec 1 (-1) 1 (-1))
  | 5 => finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
      (finFourVec 1 (-1) (-1) 1) (finFourVec 1 1 (-1) (-1))

@[simp] lemma elemAbelTwoSecondInt_zero :
    elemAbelTwoSecondInt 0 = elemAbelTwoFirstInt 0 := rfl

@[simp] lemma elemAbelTwoSecondInt_one :
    elemAbelTwoSecondInt 1 = elemAbelTwoFirstInt 1 := rfl

@[simp] lemma elemAbelTwoSecondInt_two :
    elemAbelTwoSecondInt 2 = elemAbelTwoFirstInt 2 := rfl

@[simp] lemma elemAbelTwoSecondInt_three :
    elemAbelTwoSecondInt 3 = elemAbelTwoFirstInt 3 := rfl

@[simp] lemma elemAbelTwoSecondInt_four :
    elemAbelTwoSecondInt 4 = finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) (-1) 1)
      (finFourVec 1 1 (-1) (-1)) (finFourVec 1 (-1) 1 (-1)) := rfl

@[simp] lemma elemAbelTwoSecondInt_five :
    elemAbelTwoSecondInt 5 = finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
      (finFourVec 1 (-1) (-1) 1) (finFourVec 1 1 (-1) (-1)) := rfl

/-- Explicit $4 \times 4$ first eigenmatrix for each of the six orderings `elemAbelTwoPerm k`
($0 \le k \le 5$), matching the tables in `main.tex:1139–1255` in lexicographical order. -/
def elemAbelTwoPermFirstEigen (k : Fin 6) : Matrix (Fin 4) (Fin 4) ℂ :=
  (elemAbelTwoFirstInt k).map Int.cast

/-- Definitional unfolding of `AssociationScheme.elemAbelTwoPermFirstEigen`. -/
lemma elemAbelTwoPermFirstEigen_def (k : Fin 6) :
    elemAbelTwoPermFirstEigen k = (elemAbelTwoFirstInt k).map Int.cast := rfl

/-- Explicit $4 \times 4$ second eigenmatrix for each of the six orderings `elemAbelTwoPerm k`
($0 \le k \le 5$), with row $01$ of the third symmetric table (`k = 2`) corrected from
`main.tex:1186`. -/
def elemAbelTwoPermSecondEigen (k : Fin 6) : Matrix (Fin 4) (Fin 4) ℂ :=
  (elemAbelTwoSecondInt k).map Int.cast

/-- Definitional unfolding of `AssociationScheme.elemAbelTwoPermSecondEigen`. -/
lemma elemAbelTwoPermSecondEigen_def (k : Fin 6) :
    elemAbelTwoPermSecondEigen k = (elemAbelTwoSecondInt k).map Int.cast := rfl

/-- Explicit $4 \times 4$ first and second eigenmatrices for all $6$ numerically self-dual
orderings `elemAbelTwoPerm k` ($0 \le k \le 5$) in lexicographical order $00 < 01 < 10 < 11$. -/
theorem elemAbelTwoPerm_eigenmatrix_table (k : Fin 6) :
    (firstEigenmatrix (elemAbelAdj 2) (elemAbelIdempotent 2 ∘ elemAbelTwoPerm k)).reindex
        elemAbelTwoEquivFinFour elemAbelTwoEquivFinFour =
      elemAbelTwoPermFirstEigen k ∧
    (secondEigenmatrix (elemAbelAdj 2) (elemAbelIdempotent 2 ∘ elemAbelTwoPerm k)).reindex
        elemAbelTwoEquivFinFour elemAbelTwoEquivFinFour =
      elemAbelTwoPermSecondEigen k := by
  have hP1 : ∀ i j : Fin 4,
      (firstEigenmatrix (elemAbelAdj 2) (elemAbelIdempotent 2 ∘ elemAbelTwoPerm k)).reindex
          elemAbelTwoEquivFinFour elemAbelTwoEquivFinFour i j =
        (zmodSignInt (elemAbelTwoPerm k (elemAbelTwoEquivFinFour.symm i) 0 *
            elemAbelTwoEquivFinFour.symm j 0 +
          elemAbelTwoPerm k (elemAbelTwoEquivFinFour.symm i) 1 *
            elemAbelTwoEquivFinFour.symm j 1) : ℂ) := fun i j ↦ by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, firstEigenmatrix_reindex,
      firstEigenmatrix_elemAbel_apply, char_elemAbelTwo_entry]
  have hQ1 : ∀ i j : Fin 4,
      (secondEigenmatrix (elemAbelAdj 2) (elemAbelIdempotent 2 ∘ elemAbelTwoPerm k)).reindex
          elemAbelTwoEquivFinFour elemAbelTwoEquivFinFour i j =
        (zmodSignInt (elemAbelTwoEquivFinFour.symm i 0 *
            elemAbelTwoPerm k (elemAbelTwoEquivFinFour.symm j) 0 +
          elemAbelTwoEquivFinFour.symm i 1 *
            elemAbelTwoPerm k (elemAbelTwoEquivFinFour.symm j) 1) : ℂ) := fun i j ↦ by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, secondEigenmatrix_reindex,
      secondEigenmatrix_elemAbel_apply, char_elemAbelTwo_entry]
  have hPInt : ∀ (k : Fin 6) (i j : Fin 4),
      zmodSignInt (elemAbelTwoPerm k (elemAbelTwoEquivFinFour.symm i) 0 *
          elemAbelTwoEquivFinFour.symm j 0 +
        elemAbelTwoPerm k (elemAbelTwoEquivFinFour.symm i) 1 *
          elemAbelTwoEquivFinFour.symm j 1) = elemAbelTwoFirstInt k i j := fun k i j ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  have hQInt : ∀ (k : Fin 6) (i j : Fin 4),
      zmodSignInt (elemAbelTwoEquivFinFour.symm i 0 *
          elemAbelTwoPerm k (elemAbelTwoEquivFinFour.symm j) 0 +
        elemAbelTwoEquivFinFour.symm i 1 *
          elemAbelTwoPerm k (elemAbelTwoEquivFinFour.symm j) 1) =
        elemAbelTwoSecondInt k i j := fun k i j ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · rw [hP1 i j, hPInt k i j, elemAbelTwoPermFirstEigen_def, Matrix.map_apply]
  · rw [hQ1 i j, hQInt k i j, elemAbelTwoPermSecondEigen_def, Matrix.map_apply]

private lemma boseMesnerSubmodule_comp_equiv {X I K : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] [Fintype K] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A)
    {k₀ : K} (e : K ≃ I) (he : e k₀ = i₀) :
    (hA.reindex e he).boseMesnerSubmodule = hA.boseMesnerSubmodule := by
  ext M
  rw [(hA.reindex e he).mem_boseMesnerSubmodule_iff, hA.mem_boseMesnerSubmodule_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c ∘ e.symm, ?_⟩
    calc ∑ k, c k • (A ∘ e) k
        = ∑ k, (c ∘ e.symm) (e k) • A (e k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [Function.comp_apply]
            rw [Equiv.symm_apply_apply]
      _ = ∑ i, (c ∘ e.symm) i • A i :=
          Equiv.sum_comp e fun i ↦ (c ∘ e.symm) i • A i
  · rintro ⟨c, rfl⟩
    refine ⟨c ∘ e, (Equiv.sum_comp e fun i ↦ c i • A i).symm⟩

private lemma isPrimitiveIdempotentBasis_reindex_scheme {X I K : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] {i₀ : I} {A E : I → Matrix X X ℂ}
    {hA : IsAssociationScheme i₀ A} (hE : hA.IsPrimitiveIdempotentBasis i₀ E)
    {k₀ : K} (e : K ≃ I) (he : e k₀ = i₀) :
    (hA.reindex e he).IsPrimitiveIdempotentBasis k₀ (E ∘ e) := by
  classical
  have hsub := boseMesnerSubmodule_comp_equiv hA e he
  have hE' := hE.reindex e he
  refine ⟨fun k ↦ hsub ▸ hE'.mem_boseMesner k, hE'.span_eq.trans hsub.symm, hE'.ne_zero,
    hE'.isHermitian, hE'.mul_eq, hE'.sum_eq_one, hE'.apply_j₀⟩

/-- Main separation theorem (answering the central question of arXiv:2405.10491): there exists a
symmetric association scheme of class number $d \ge 1$ and an ordering of its primitive
idempotents with respect to which the scheme is numerically self-dual but **not** formally
self-dual (witnessed by $\mathcal{X}^{(2)}$ and the non-symmetric ordering `elemAbelTwoPerm 4`,
$S_\sigma = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, $d = 3$). -/
theorem exists_isNumericallySelfDual_not_isFormallySelfDual :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (d : ℕ) (_ : 1 ≤ d) (i₀ : Fin (d + 1))
      (A E : Fin (d + 1) → Matrix X X ℂ)
      (hsym : IsSymmAssociationScheme i₀ A)
      (hE : hsym.1.IsPrimitiveIdempotentBasis i₀ E),
      hE.IsNumericallySelfDual ∧ ¬ hE.IsFormallySelfDual := by
  let e : Fin 4 ≃ (Fin 2 → ZMod 2) := elemAbelTwoEquivFinFour.symm
  have he0 : e 0 = 0 := by ext i; fin_cases i <;> rfl
  let A4 : Fin 4 → Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ := elemAbelAdj 2 ∘ e
  let E2 : (Fin 2 → ZMod 2) → Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
    elemAbelIdempotent 2 ∘ elemAbelTwoPerm 4
  let E4 : Fin 4 → Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ := E2 ∘ e
  have hsym4 : IsSymmAssociationScheme (0 : Fin 4) A4 :=
    (isSymmAssociationScheme_elemAbelAdj 2).reindex e he0
  have hE2 : (isSymmAssociationScheme_elemAbelAdj 2).1.IsPrimitiveIdempotentBasis 0 E2 :=
    (isPrimitiveIdempotentBasis_elemAbel 2).reindex (elemAbelTwoPerm 4)
      (elemAbelTwoPerm_zero_val 4)
  have hE4 : hsym4.1.IsPrimitiveIdempotentBasis (0 : Fin 4) E4 :=
    isPrimitiveIdempotentBasis_reindex_scheme hE2 e he0
  have hsd2 := elemAbelTwoPerm_selfDuality 4
  have hp_eq : ∀ i j h : Fin 4,
      intersectionNumber A4 i j h = intersectionNumber (elemAbelAdj 2) (e i) (e j) (e h) :=
    fun i j h ↦ by
      have hmul := (isSymmAssociationScheme_elemAbelAdj 2).1.mul_eq_sum_intersectionNumber
        (e i) (e j)
      have hsum : A4 i * A4 j =
          ∑ r : Fin 4, (intersectionNumber (elemAbelAdj 2) (e i) (e j) (e r) : ℂ) • A4 r :=
        hmul.trans (Equiv.sum_comp e fun x ↦
          (intersectionNumber (elemAbelAdj 2) (e i) (e j) x : ℂ) • elemAbelAdj 2 x).symm
      exact Nat.cast_injective (hsym4.1.eq_intersectionNumber_of_mul_eq_sum hsum h).symm
  have hP_eq : ∀ i j : Fin 4,
      firstEigenmatrix A4 E4 i j = firstEigenmatrix (elemAbelAdj 2) E2 (e i) (e j) :=
    fun i j ↦ by
      have hsum : A4 j = ∑ r : Fin 4, firstEigenmatrix (elemAbelAdj 2) E2 (e r) (e j) • E4 r :=
        (hE2.adj_eq_sum_firstEigenmatrix (e j)).trans (Equiv.sum_comp e fun x ↦
          firstEigenmatrix (elemAbelAdj 2) E2 x (e j) • E2 x).symm
      exact (IsAssociationScheme.IsPrimitiveIdempotentBasis.eq_firstEigenmatrix_of_adj_eq_sum
        hE4 hsum i).symm
  have hQ_eq : ∀ i j : Fin 4,
      secondEigenmatrix A4 E4 i j = secondEigenmatrix (elemAbelAdj 2) E2 (e i) (e j) :=
    fun i j ↦ by
      have hsum : E4 j = ((Fintype.card (Fin 2 → ZMod 2) : ℂ)⁻¹) •
          ∑ r : Fin 4, secondEigenmatrix (elemAbelAdj 2) E2 (e r) (e j) • A4 r := by
        dsimp only [E4, Function.comp_apply]
        rw [hE2.idempotent_eq_sum_secondEigenmatrix (e j)]
        congr 1
        exact (Equiv.sum_comp e fun x ↦
          secondEigenmatrix (elemAbelAdj 2) E2 x (e j) • elemAbelAdj 2 x).symm
      exact
        (IsAssociationScheme.IsPrimitiveIdempotentBasis.eq_secondEigenmatrix_of_idempotent_eq_sum
          hE4 hsum i).symm
  refine ⟨Fin 2 → ZMod 2, inferInstance, inferInstance, inferInstance, 3, by omega, 0,
    A4, E4, hsym4, hE4, ?_, ?_⟩
  · intro h i j
    rw [hp_eq, show kreinParam E4 i j h = kreinParam E2 (e i) (e j) (e h) from rfl]
    exact hsd2.1 (e h) (e i) (e j)
  · intro hfsd
    refine absurd (hsd2.2.mp ?_) (by decide)
    rw [hE2.isFormallySelfDual_iff]
    ext x y
    have h4 := congr_fun (congr_fun (hE4.isFormallySelfDual_iff.mp hfsd)
      (elemAbelTwoEquivFinFour x)) (elemAbelTwoEquivFinFour y)
    rw [hP_eq, hQ_eq] at h4
    dsimp only [e] at h4
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h4
    exact h4

end SelfDualityClassificationAndTables

section ExampleErratum

private lemma mat_intCast_mul_apply (A B : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) :
    (A.map Int.cast * B.map Int.cast : Matrix (Fin 4) (Fin 4) ℂ) i j =
      (((A * B) i j : ℤ) : ℂ) := by
  simp [Matrix.mul_apply]

/-- Integer $4 \times 4$ table for the printed second eigenmatrix of the third symmetric row
(`elemAbelTwoPerm 2`, `main.tex:1184–1189`), containing the misprint `1` at `(1, 2)`. -/
def elemAbelTwoRow3PrintedInt : Matrix (Fin 4) (Fin 4) ℤ :=
  finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
    (finFourVec 1 (-1) 1 (-1)) (finFourVec 1 1 (-1) (-1))

/-- Definitional unfolding of `AssociationScheme.elemAbelTwoRow3PrintedInt`. -/
lemma elemAbelTwoRow3PrintedInt_def :
    elemAbelTwoRow3PrintedInt =
      finFourOfRows (finFourVec 1 1 1 1) (finFourVec 1 (-1) 1 (-1))
        (finFourVec 1 (-1) 1 (-1)) (finFourVec 1 1 (-1) (-1)) := rfl

/-- Printed second eigenmatrix for the third symmetric row ($S_\sigma = \begin{pmatrix} 0 & 1 \\
1 & 1 \end{pmatrix}$, $\sigma(00, 01, 10, 11) = (00, 11, 01, 10)$) in `main.tex:1184–1189`:
row $01$ is misprinted as `[1, -1, 1, -1]` instead of `[1, -1, -1, 1]`. -/
def elemAbelTwoRow3PrintedSecondEigenmatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  elemAbelTwoRow3PrintedInt.map Int.cast

/-- Definitional unfolding of `AssociationScheme.elemAbelTwoRow3PrintedSecondEigenmatrix`. -/
lemma elemAbelTwoRow3PrintedSecondEigenmatrix_def :
    elemAbelTwoRow3PrintedSecondEigenmatrix = elemAbelTwoRow3PrintedInt.map Int.cast := rfl

/-- Erratum disproof (first check): the printed second eigenmatrix in `main.tex:1184–1189` differs
from the true second eigenmatrix for `elemAbelTwoPerm 2` at entry `(1, 2)` (`1 ≠ -1`). -/
theorem elemAbelTwoRow3PrintedSecondEigenmatrix_ne :
    elemAbelTwoRow3PrintedSecondEigenmatrix ≠
      (secondEigenmatrix (elemAbelAdj 2) (elemAbelIdempotent 2 ∘ elemAbelTwoPerm 2)).reindex
        elemAbelTwoEquivFinFour elemAbelTwoEquivFinFour := by
  intro heq
  rw [(elemAbelTwoPerm_eigenmatrix_table 2).2, elemAbelTwoRow3PrintedSecondEigenmatrix_def,
    elemAbelTwoPermSecondEigen_def] at heq
  have h12 := congr_fun (congr_fun heq 1) 2
  rw [Matrix.map_apply, Matrix.map_apply] at h12
  exact absurd (Int.cast_injective h12) (by decide)

/-- Erratum disproof (second check): multiplying the true first eigenmatrix for `elemAbelTwoPerm 2`
by the printed second eigenmatrix violates $P Q = 4 I$ at entry `(1, 2)` (`-2 ≠ 0`). -/
theorem elemAbelTwoRow3_mul_printed_ne :
    elemAbelTwoPermFirstEigen 2 * elemAbelTwoRow3PrintedSecondEigenmatrix ≠ (4 : ℂ) • 1 := by
  intro heq
  have h12 := congr_fun (congr_fun heq 1) 2
  rw [elemAbelTwoPermFirstEigen_def, elemAbelTwoRow3PrintedSecondEigenmatrix_def,
    mat_intCast_mul_apply] at h12
  have hmul : (elemAbelTwoFirstInt 2 * elemAbelTwoRow3PrintedInt) 1 2 = -2 := by decide
  rw [hmul] at h12
  norm_num at h12

/-- Erratum repair: with row $01$ corrected to `[1, -1, -1, 1]`, the third symmetric ordering
`elemAbelTwoPerm 2` satisfies $P = Q$ and $P Q = 4 I$. -/
theorem elemAbelTwoRow3_mul_corrected_eq :
    elemAbelTwoPermFirstEigen 2 = elemAbelTwoPermSecondEigen 2 ∧
      elemAbelTwoPermFirstEigen 2 * elemAbelTwoPermSecondEigen 2 = (4 : ℂ) • 1 := by
  refine ⟨rfl, ?_⟩
  ext i j
  rw [elemAbelTwoPermFirstEigen_def, elemAbelTwoPermSecondEigen_def, mat_intCast_mul_apply]
  have hmul : ∀ i j : Fin 4,
      (elemAbelTwoFirstInt 2 * elemAbelTwoSecondInt 2) i j = if i = j then (4 : ℤ) else 0 :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  rw [hmul i j]
  by_cases hij : i = j <;> simp [hij]

end ExampleErratum

end AssociationScheme

end Papers.arxiv_2405_10491
