module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnauld Mesinga Mwafise, Gi-Sang Cheon,
   Hong Joon Choi, Samuele Giraudo, "Operad Structure of Poset Matrices", arXiv:2401.06814,
   https://arxiv.org/abs/2401.06814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.Minimal
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.FinCases

/-!
# Poset Matrices, Natural Partial Orders, and Operad Foundations

Foundational definitions and structural equivalences for nonsymmetric set operads, natural partial
orders, and poset matrices from *Operad Structure of Poset Matrices* (`arXiv:2401.06814`),
proved under standard Lean axioms. Natural partial orders on $X$ correspond bijectively to
$(0, 1)$ unit lower-triangular transitive *poset matrices* on $X$, equivalently avoiding
$\bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr)$ with upper-right entry on the
main diagonal; finite posets correspond up to isomorphism to permutation-equivalence classes of
poset matrices.

## Main declarations

* `Papers.arxiv_2401_06814.SetOperad`, `Papers.arxiv_2401_06814.IsNaturalPartialOrder`,
  `Papers.arxiv_2401_06814.IsPosetMatrix`,
  `Papers.arxiv_2401_06814.isPosetMatrix_iff_no_forbiddenDiagCorner`.
* `Papers.arxiv_2401_06814.PosetMatrix`, `Papers.arxiv_2401_06814.PosetMatrix.Poset`,
  `Papers.arxiv_2401_06814.naturalPartialOrderEquivPosetMatrix`,
  `Papers.arxiv_2401_06814.exists_orderIso_posetMatrix`,
  `Papers.arxiv_2401_06814.IsPermEquivalent`,
  `Papers.arxiv_2401_06814.isPermEquivalent_iff_nonempty_orderIso`.
* `Papers.arxiv_2401_06814.PosetMatrix.subposet`, `Papers.arxiv_2401_06814.IsSubposetMatrix`,
  `Papers.arxiv_2401_06814.IsDisconnectedPosetMatrix`,
  `Papers.arxiv_2401_06814.IsConnectedPosetMatrix`,
  `Papers.arxiv_2401_06814.IsTotallyConnected`,
  `Papers.arxiv_2401_06814.IsTotallyDisconnected`.
* `Papers.arxiv_2401_06814.blockTL`, `Papers.arxiv_2401_06814.blockBR`,
  `Papers.arxiv_2401_06814.blockBL`, `Papers.arxiv_2401_06814.rowLeft`,
  `Papers.arxiv_2401_06814.colBelow`, `Papers.arxiv_2401_06814.repRowLeft`,
  `Papers.arxiv_2401_06814.repColBelow`, `Papers.arxiv_2401_06814.IsMinimalElem`,
  `Papers.arxiv_2401_06814.IsMaximalElem`, `Papers.arxiv_2401_06814.example25Matrix`.

## Source correspondence

* Section 1, `\label{operad}` (lines 243–252): `SetOperad`.
* Section 1 (lines 256–260): `IsNaturalPartialOrder`, `IsPosetMatrix`,
  `isPosetMatrix_iff_no_forbiddenDiagCorner`, `naturalPartialOrderEquivPosetMatrix`,
  `exists_orderIso_posetMatrix`, `IsPermMatrix`, `IsPermEquivalent`,
  `isPermEquivalent_iff_exists_perm`, `isPermEquivalent_iff_nonempty_orderIso`.
* Section 1, Definition 1.1 `\label{disconnectMAT}` (lines 261–263) & Section 2 (lines 271–273,
  1684–1690): `submatrixFinset`, `PosetMatrix.subposet`, `PosetMatrix.subposetFinset`,
  `IsSubposetMatrix`, `IsDisconnectedPosetMatrix`, `IsConnectedPosetMatrix`, `IsTotallyConnected`,
  `IsTotallyDisconnected`, `PosetMatrix.idOne`, `PosetMatrix.chain`, `PosetMatrix.antichain`.
* Section 2, `\label{e:notation}`–`\label{e:UV}` (lines 274–310), Lemma 2.4 `\label{minmax}` &
  Example 2.5 (lines 465–504): `blockTL`, `blockBR`, `blockBL`, `rowLeft`, `colBelow`, `onesVec`,
  `onesMat`, `repRowLeft`, `repColBelow`, `IsMinimalElem`, `IsMaximalElem`,
  `isMinimalElem_iff_zero_or_rowLeft_eq_zero`, `isMaximalElem_iff_last_or_colBelow_eq_zero`,
  `example25Matrix`.

## Source notes

* In Definition 1.1 (`\label{disconnectMAT}`, line 262), the separation subset $\alpha \subseteq
  [n]$ is implicitly proper ($\alpha \ne [n]$) as well as nonempty, matching connectedness of the
  Hasse diagram.
* In Definition 2.16 (line 1685), the printed inequality $i \le j$ reverses lower triangularity
  ($a_{i,j} = 0$ for $i < j$; see `not_forall_apply_eq_one_of_le`); `IsTotallyConnected` uses the
  intended condition $j \le i \implies a_{i,j} = 1$.
-/

public section

namespace Papers.arxiv_2401_06814

open scoped Matrix
universe u

/-! ### 1. Nonsymmetric Set Operads -/

/-- A nonsymmetric unital set operad with operations `Op n` (`1 ≤ n`), identity `unit : Op 1`, and
partial compositions `∘_i` satisfying sequential/parallel associativity and two-sided unitality. -/
structure SetOperad : Type (u + 1) where
  /-- Operations of arity `n` (meaningful for `1 ≤ n`). -/
  Op : ℕ → Type u
  /-- Identity element in arity `1`. -/
  unit : Op 1
  /-- Partial composition `∘_i : Op n → Op m → Op (n + m - 1)` for `1 ≤ m` and `i : Fin n`. -/
  partialComp : ∀ {n m : ℕ}, 1 ≤ m → Fin n → Op n → Op m → Op (n + m - 1)
  /-- Sequential (nested) associativity: `(x ∘_i y) ∘_{i+j-1} z = x ∘_i (y ∘_j z)`. -/
  partialComp_assoc : ∀ {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (i : Fin n) (j : Fin m)
    (x : Op n) (y : Op m) (z : Op k),
    partialComp hk ⟨i.1 + j.1, by omega⟩ (partialComp hm i x y) z ≍
      partialComp (by omega : 1 ≤ m + k - 1) i x (partialComp hk j y z)
  /-- Parallel associativity: `(x ∘_i y) ∘_{j+m-1} z = (x ∘_j z) ∘_i y` for `i < j`. -/
  partialComp_comm : ∀ {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (i j : Fin n), i < j →
    ∀ (x : Op n) (y : Op m) (z : Op k),
    partialComp hk ⟨j.1 + m - 1, by omega⟩ (partialComp hm i x y) z ≍
      partialComp hm ⟨i.1, by omega⟩ (partialComp hk j x z) y
  /-- Left unitality: `id ∘_1 x = x`. -/
  unit_partialComp : ∀ {n : ℕ} (hn : 1 ≤ n) (x : Op n),
    partialComp hn ⟨0, Nat.one_pos⟩ unit x ≍ x
  /-- Right unitality: `x ∘_i id = x`. -/
  partialComp_unit : ∀ {n : ℕ} (i : Fin n) (x : Op n),
    partialComp le_rfl i x unit = x

/-- The terminal one-point set operad with a single operation in every arity. -/
def SetOperad.terminal : SetOperad.{u} where
  Op _ := PUnit.{u + 1}
  unit := PUnit.unit
  partialComp _ _ _ _ := PUnit.unit
  partialComp_assoc _ _ _ _ _ _ _ := HEq.rfl
  partialComp_comm _ _ _ _ _ _ _ _ := HEq.rfl
  unit_partialComp := fun {_} _ x ↦ by cases x; exact HEq.rfl
  partialComp_unit := fun {_} _ x ↦ by cases x; rfl

instance : Inhabited SetOperad.{u} := ⟨SetOperad.terminal⟩

/-! ### 2. Natural Partial Orders and Poset Matrices -/

/-- A partial order `P` on a linearly ordered type `X` is *natural* if `P.le x y` implies `x ≤ y`
in the ambient linear order on `X`. -/
@[expose] def IsNaturalPartialOrder {X : Type*} [inst : LinearOrder X] (P : PartialOrder X) :
    Prop := ∀ ⦃x y : X⦄, P.le x y → inst.le x y

theorem isNaturalPartialOrder_def {X : Type*} [inst : LinearOrder X] (P : PartialOrder X) :
    IsNaturalPartialOrder P = ∀ ⦃x y : X⦄, P.le x y → inst.le x y := rfl
@[simp, grind =] theorem isNaturalPartialOrder_iff {X : Type*} [inst : LinearOrder X]
    {P : PartialOrder X} : IsNaturalPartialOrder P ↔ ∀ ⦃x y : X⦄, P.le x y → inst.le x y := Iff.rfl

/-- A matrix `A : Matrix X X ℕ` over a linear order `X` is a *poset matrix* if it is
`(0, 1)`-valued, lower triangular (`i < j → A i j = 0`), has ones on the main diagonal, and
satisfies entrywise transitivity (`A i j = 1 → A j k = 1 → A i k = 1`). -/
@[expose] def IsPosetMatrix {X : Type*} [LinearOrder X] (A : Matrix X X ℕ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A.IsLowerTriangular ∧
    (∀ i, A i i = 1) ∧ ∀ i j k, A i j = 1 → A j k = 1 → A i k = 1

theorem isPosetMatrix_def {X : Type*} [LinearOrder X] (A : Matrix X X ℕ) :
    IsPosetMatrix A = ((∀ i j, A i j = 0 ∨ A i j = 1) ∧ A.IsLowerTriangular ∧
      (∀ i, A i i = 1) ∧ ∀ i j k, A i j = 1 → A j k = 1 → A i k = 1) := rfl
@[grind =] theorem isPosetMatrix_iff {X : Type*} [LinearOrder X] {A : Matrix X X ℕ} :
    IsPosetMatrix A ↔ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ A.IsLowerTriangular ∧
      (∀ i, A i i = 1) ∧ ∀ i j k, A i j = 1 → A j k = 1 → A i k = 1 := Iff.rfl

instance instDecidableIsPosetMatrix {X : Type*} [LinearOrder X] [Fintype X]
    (A : Matrix X X ℕ) : Decidable (IsPosetMatrix A) :=
  decidable_of_iff
    ((∀ p : X × X, A p.1 p.2 = 0 ∨ A p.1 p.2 = 1) ∧
      (∀ p : X × X, p.1 < p.2 → A p.1 p.2 = 0) ∧ (∀ i : X, A i i = 1) ∧
      ∀ t : X × X × X, A t.1 t.2.1 = 1 → A t.2.1 t.2.2 = 1 → A t.1 t.2.2 = 1)
    (by simp only [IsPosetMatrix, Matrix.IsLowerTriangular, Matrix.BlockTriangular,
      OrderDual.toDual_lt_toDual, Prod.forall])

namespace IsPosetMatrix
variable {X : Type*} [LinearOrder X] {A : Matrix X X ℕ}

theorem apply_eq_zero_or_one (hA : IsPosetMatrix A) (i j : X) : A i j = 0 ∨ A i j = 1 := hA.1 i j
theorem isLowerTriangular (hA : IsPosetMatrix A) : A.IsLowerTriangular := hA.2.1
theorem apply_le_one (hA : IsPosetMatrix A) (i j : X) : A i j ≤ 1 := by
  rcases hA.apply_eq_zero_or_one i j with h | h <;> omega
theorem apply_eq_zero_of_lt (hA : IsPosetMatrix A) {i j : X} (hij : i < j) : A i j = 0 :=
  hA.2.1 (OrderDual.toDual_lt_toDual.mpr hij)
theorem apply_diag (hA : IsPosetMatrix A) (i : X) : A i i = 1 := hA.2.2.1 i
theorem trans (hA : IsPosetMatrix A) {i j k : X} (hij : A i j = 1) (hjk : A j k = 1) :
    A i k = 1 := hA.2.2.2 i j k hij hjk
theorem le_of_apply_ne_zero (hA : IsPosetMatrix A) {i j : X} (h : A i j ≠ 0) : j ≤ i := by
  by_contra hij; exact h (hA.apply_eq_zero_of_lt (lt_of_not_ge hij))
theorem le_of_apply_eq_one (hA : IsPosetMatrix A) {i j : X} (h : A i j = 1) : j ≤ i :=
  hA.le_of_apply_ne_zero (by omega)
theorem apply_eq_one_iff_ne_zero (hA : IsPosetMatrix A) (i j : X) : A i j = 1 ↔ A i j ≠ 0 := by
  rcases hA.apply_eq_zero_or_one i j with h | h <;> simp [h]
theorem apply_eq_zero_of_apply_eq_one_of_ne (hA : IsPosetMatrix A) {i j : X}
    (hij : A i j = 1) (hne : i ≠ j) : A j i = 0 :=
  hA.apply_eq_zero_of_lt (lt_of_le_of_ne (hA.le_of_apply_eq_one hij) hne.symm)

/-- Restricting a poset matrix along an order embedding yields a poset matrix. -/
theorem submatrix_orderEmbedding {Y : Type*} [LinearOrder Y] (hA : IsPosetMatrix A)
    (e : Y ↪o X) : IsPosetMatrix (A.submatrix e e) :=
  ⟨fun i j ↦ hA.apply_eq_zero_or_one (e i) (e j),
    fun _ _ hij ↦ hA.apply_eq_zero_of_lt (e.strictMono (OrderDual.toDual_lt_toDual.mp hij)),
    fun i ↦ hA.apply_diag (e i), fun _ _ _ hij hjk ↦ hA.trans hij hjk⟩
end IsPosetMatrix

/-- Infinite chain poset matrix over `ℕ`, witnessing `IsPosetMatrix` on infinite index sets. -/
theorem isPosetMatrix_natChain :
    IsPosetMatrix (Matrix.of fun i j : ℕ ↦ if j ≤ i then 1 else 0) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ by simp, fun i j k hij hjk ↦ ?_⟩
  · dsimp; split_ifs <;> simp
  · dsimp; exact ite_eq_right_iff.mpr fun hji ↦
      absurd hji (not_le_of_gt (OrderDual.toDual_lt_toDual.mp hij))
  · dsimp at hij hjk ⊢; split_ifs at hij hjk with hji hkj
    exact ite_eq_left_iff.mpr fun hki ↦ absurd (le_trans hkj hji) hki

/-- Forbidden diagonal-corner submatrix characterization: a `(0, 1)` unit lower-triangular matrix
is a poset matrix iff it contains no `2 × 2` submatrix `((1, 1), (0, 1))` with `r₁ < r₂`,
`c₁ < c₂`, and upper-right entry on the main diagonal (`r₁ = c₂`). -/
theorem isPosetMatrix_iff_no_forbiddenDiagCorner {X : Type*} [LinearOrder X]
    {A : Matrix X X ℕ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (htri : A.IsLowerTriangular) (hdiag : ∀ i, A i i = 1) :
    IsPosetMatrix A ↔ ¬ ∃ r₁ r₂ c₁ c₂ : X, r₁ < r₂ ∧ c₁ < c₂ ∧ r₁ = c₂ ∧
      A r₁ c₁ = 1 ∧ A r₁ c₂ = 1 ∧ A r₂ c₁ = 0 ∧ A r₂ c₂ = 1 := by
  refine ⟨fun hA ⟨r₁, r₂, c₁, _, _, _, rfl, hr₁c₁, _, hr₂c₁, hr₂r₁⟩ ↦ by
    have := hA.trans hr₂r₁ hr₁c₁; omega, fun hno ↦ ⟨h01, htri, hdiag, fun i j k hij hjk ↦ ?_⟩⟩
  refine (h01 i k).elim (fun hik0 ↦ False.elim ?_) id
  have hji : j ≤ i := by
    by_contra hlt; have := htri (OrderDual.toDual_lt_toDual.mpr (lt_of_not_ge hlt)); omega
  have hkj : k ≤ j := by
    by_contra hlt; have := htri (OrderDual.toDual_lt_toDual.mpr (lt_of_not_ge hlt)); omega
  exact hno ⟨j, i, k, j, lt_of_le_of_ne hji (by rintro rfl; omega),
    lt_of_le_of_ne hkj (by rintro rfl; omega), rfl, hjk, hdiag j, hik0, hij⟩

/-- Simplified three-index form of the forbidden diagonal-corner submatrix characterization. -/
theorem isPosetMatrix_iff_no_forbiddenTriple {X : Type*} [LinearOrder X]
    {A : Matrix X X ℕ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (htri : A.IsLowerTriangular) (hdiag : ∀ i, A i i = 1) :
    IsPosetMatrix A ↔
      ¬ ∃ c₁ r₁ r₂ : X, c₁ < r₁ ∧ r₁ < r₂ ∧ A r₁ c₁ = 1 ∧ A r₂ c₁ = 0 ∧ A r₂ r₁ = 1 := by
  rw [isPosetMatrix_iff_no_forbiddenDiagCorner h01 htri hdiag]
  exact ⟨fun h ⟨c₁, r₁, r₂, hc₁, hr₁, h1, h0, h2⟩ ↦
    h ⟨r₁, r₂, c₁, r₁, hr₁, hc₁, rfl, h1, hdiag r₁, h0, h2⟩,
    fun h ⟨r₁, r₂, c₁, _, hr₁, hc₁, rfl, h1, _, h0, h2⟩ ↦ h ⟨c₁, r₁, r₂, hc₁, hr₁, h1, h0, h2⟩⟩

/-- An `n × n` poset matrix (`\mathcal{PM}(n)`): a `(0, 1)`-valued unit lower-triangular
transitive matrix over `ℕ` indexed by `Fin n`. -/
structure PosetMatrix (n : ℕ) where
  /-- Underlying `n × n` matrix over `ℕ`. -/
  toMatrix : Matrix (Fin n) (Fin n) ℕ
  /-- Proof that `toMatrix` satisfies the poset-matrix axioms. -/
  isPosetMatrix : IsPosetMatrix toMatrix

namespace PosetMatrix

instance instCoeFun (n : ℕ) : CoeFun (PosetMatrix n) (fun _ ↦ Fin n → Fin n → ℕ) :=
  ⟨PosetMatrix.toMatrix⟩
@[simp] theorem mk_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (hM : IsPosetMatrix M)
    (i j : Fin n) : (⟨M, hM⟩ : PosetMatrix n) i j = M i j := rfl
@[ext] theorem ext {n : ℕ} {A B : PosetMatrix n} (h : ∀ i j, A i j = B i j) : A = B := by
  cases A; cases B; congr 1; ext i j; exact h i j
theorem toMatrix_injective {n : ℕ} :
    Function.Injective (PosetMatrix.toMatrix : PosetMatrix n → Matrix (Fin n) (Fin n) ℕ) :=
  fun _ _ h ↦ ext fun i j ↦ congr_fun (congr_fun h i) j
@[simp] theorem toMatrix_inj {n : ℕ} {A B : PosetMatrix n} : A.toMatrix = B.toMatrix ↔ A = B :=
  toMatrix_injective.eq_iff
instance instDecidableEq (n : ℕ) : DecidableEq (PosetMatrix n) :=
  fun A B ↦ decidable_of_iff (A.toMatrix = B.toMatrix) toMatrix_inj

/-- Equivalence between `PosetMatrix n` and valid `Fin 2`-valued matrices. -/
def equivFin2Subtype (n : ℕ) :
    PosetMatrix n ≃ { B : Matrix (Fin n) (Fin n) (Fin 2) // IsPosetMatrix (B.map Fin.val) } where
  toFun A :=
    ⟨Matrix.of fun i j ↦ ⟨A i j, Nat.lt_succ_of_le (A.isPosetMatrix.apply_le_one i j)⟩, by
      have hEq :
          (Matrix.of fun i j ↦
            (⟨A i j, Nat.lt_succ_of_le (A.isPosetMatrix.apply_le_one i j)⟩ : Fin 2)).map Fin.val =
            A.toMatrix := by ext i j; rfl
      exact hEq.symm ▸ A.isPosetMatrix⟩
  invFun B := ⟨B.1.map Fin.val, B.2⟩
  left_inv _ := by ext i j; rfl
  right_inv _ := by apply Subtype.ext; ext i j; rfl

instance instFintype (n : ℕ) : Fintype (PosetMatrix n) :=
  Fintype.ofEquiv _ (equivFin2Subtype n).symm

variable {n : ℕ}

@[simp, grind =] theorem apply_diag (A : PosetMatrix n) (i : Fin n) : A i i = 1 :=
  A.isPosetMatrix.apply_diag i
theorem apply_eq_zero_or_one (A : PosetMatrix n) (i j : Fin n) : A i j = 0 ∨ A i j = 1 :=
  A.isPosetMatrix.apply_eq_zero_or_one i j
theorem apply_le_one (A : PosetMatrix n) (i j : Fin n) : A i j ≤ 1 :=
  A.isPosetMatrix.apply_le_one i j
theorem isLowerTriangular (A : PosetMatrix n) : A.toMatrix.IsLowerTriangular :=
  A.isPosetMatrix.isLowerTriangular
theorem apply_eq_zero_of_lt (A : PosetMatrix n) {i j : Fin n} (hij : i < j) : A i j = 0 :=
  A.isPosetMatrix.apply_eq_zero_of_lt hij
theorem le_of_apply_ne_zero (A : PosetMatrix n) {i j : Fin n} (h : A i j ≠ 0) : j ≤ i :=
  A.isPosetMatrix.le_of_apply_ne_zero h
theorem le_of_apply_eq_one (A : PosetMatrix n) {i j : Fin n} (h : A i j = 1) : j ≤ i :=
  A.isPosetMatrix.le_of_apply_eq_one h
theorem apply_eq_one_iff_ne_zero (A : PosetMatrix n) (i j : Fin n) : A i j = 1 ↔ A i j ≠ 0 :=
  A.isPosetMatrix.apply_eq_one_iff_ne_zero i j
theorem trans (A : PosetMatrix n) {i j k : Fin n} (hij : A i j = 1) (hjk : A j k = 1) :
    A i k = 1 := A.isPosetMatrix.trans hij hjk
theorem apply_eq_zero_of_apply_eq_one_of_ne (A : PosetMatrix n) {i j : Fin n}
    (hij : A i j = 1) (hne : i ≠ j) : A j i = 0 :=
  A.isPosetMatrix.apply_eq_zero_of_apply_eq_one_of_ne hij hne

/-- Heterogeneous equality criterion for poset matrices of propositionally equal sizes. -/
theorem heq_of_forall_apply {n₁ n₂ : ℕ} {A : PosetMatrix n₁} {B : PosetMatrix n₂}
    (hn : n₁ = n₂)
    (h : ∀ (r c : ℕ) (hr : r < n₁) (hc : c < n₁),
      A ⟨r, hr⟩ ⟨c, hc⟩ = B ⟨r, hn ▸ hr⟩ ⟨c, hn ▸ hc⟩) : A ≍ B := by
  subst hn; exact heq_of_eq (ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ h r c hr hc)

/-- The finite poset canonically associated with `A : PosetMatrix n`, with elements `Fin n`
ordered by `x ≤ y ↔ A y x = 1`. -/
@[expose] def Poset (_ : PosetMatrix n) : Type := Fin n
/-- View an element of `A.Poset` in the ambient index type `Fin n`. -/
@[expose] def Poset.toFin {A : PosetMatrix n} : A.Poset ≃ Fin n := Equiv.refl _
/-- View an index in `Fin n` as an element of `A.Poset`. -/
@[expose] def Poset.ofFin {A : PosetMatrix n} : Fin n ≃ A.Poset := Equiv.refl _
@[simp] theorem Poset.toFin_ofFin {A : PosetMatrix n} (i : Fin n) :
    Poset.toFin (Poset.ofFin (A := A) i) = i := rfl
@[simp] theorem Poset.ofFin_toFin {A : PosetMatrix n} (x : A.Poset) :
    Poset.ofFin (Poset.toFin x) = x := rfl

instance instFintypePoset (A : PosetMatrix n) : Fintype A.Poset := inferInstanceAs (Fintype (Fin n))
instance instDecidableEqPoset (A : PosetMatrix n) : DecidableEq A.Poset :=
  inferInstanceAs (DecidableEq (Fin n))

instance instPartialOrderPoset (A : PosetMatrix n) : PartialOrder A.Poset where
  le x y := A (Poset.toFin y) (Poset.toFin x) = 1
  lt x y := A (Poset.toFin y) (Poset.toFin x) = 1 ∧ ¬ A (Poset.toFin x) (Poset.toFin y) = 1
  le_refl x := A.apply_diag (Poset.toFin x)
  le_trans _ _ _ hxy hyz := A.trans hyz hxy
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hxy hyx :=
    Poset.toFin.injective (le_antisymm (A.le_of_apply_eq_one hxy) (A.le_of_apply_eq_one hyx))

instance instDecidableLEPoset (A : PosetMatrix n) :
    DecidableRel ((· ≤ ·) : A.Poset → A.Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (A (Poset.toFin y) (Poset.toFin x) = 1))
instance instDecidableLTPoset (A : PosetMatrix n) :
    DecidableRel ((· < ·) : A.Poset → A.Poset → Prop) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

@[simp, grind =] theorem Poset.le_iff {A : PosetMatrix n} (x y : A.Poset) :
    x ≤ y ↔ A (Poset.toFin y) (Poset.toFin x) = 1 := Iff.rfl
theorem Poset.lt_iff {A : PosetMatrix n} (x y : A.Poset) :
    x < y ↔ A (Poset.toFin y) (Poset.toFin x) = 1 ∧ x ≠ y := by
  rw [lt_iff_le_not_ge]
  exact ⟨fun ⟨hxy, hnyx⟩ ↦ ⟨hxy, fun h ↦ hnyx (h ▸ le_refl x)⟩,
    fun ⟨hxy, hne⟩ ↦ ⟨hxy, fun hyx ↦ hne (le_antisymm hxy hyx)⟩⟩
@[simp] theorem Poset.card (A : PosetMatrix n) : Fintype.card A.Poset = n := Fintype.card_fin n
end PosetMatrix

/-- Incidence `(0, 1)`-matrix of a partial order `P` on `X` (`(i, j)`-entry `1` iff `P.le j i`). -/
noncomputable def matrixOfPartialOrder {X : Type*} (P : PartialOrder X) : Matrix X X ℕ :=
  Matrix.of fun i j ↦ @ite ℕ (P.le j i) (Classical.propDecidable _) 1 0

@[simp] theorem matrixOfPartialOrder_apply_eq_one_iff {X : Type*} (P : PartialOrder X) (i j : X) :
    matrixOfPartialOrder P i j = 1 ↔ P.le j i := by classical simp [matrixOfPartialOrder]
@[simp] theorem matrixOfPartialOrder_apply_eq_zero_iff {X : Type*} (P : PartialOrder X) (i j : X) :
    matrixOfPartialOrder P i j = 0 ↔ ¬ P.le j i := by classical simp [matrixOfPartialOrder]

theorem isPosetMatrix_matrixOfPartialOrder {X : Type*} [inst : LinearOrder X]
    {P : PartialOrder X} (hP : IsNaturalPartialOrder P) :
    @IsPosetMatrix X inst (matrixOfPartialOrder P) := by
  classical
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, fun i j k hij hjk ↦ ?_⟩
  · by_cases h : P.le j i <;> simp [matrixOfPartialOrder, h]
  · rw [matrixOfPartialOrder_apply_eq_zero_iff]
    exact fun hji ↦ @not_le_of_gt X inst.toPreorder i j
      ((@OrderDual.toDual_lt_toDual X inst.toLT j i).mp hij) (hP hji)
  · exact (matrixOfPartialOrder_apply_eq_one_iff P i i).mpr (P.le_refl i)
  · rw [matrixOfPartialOrder_apply_eq_one_iff] at hij hjk ⊢; exact P.le_trans k j i hjk hij

/-- Natural partial order on `X` recovered from a poset matrix `A` (`x ≼ y ↔ A y x = 1`). -/
@[instance_reducible] def partialOrderOfPosetMatrix {X : Type*} [inst : LinearOrder X]
    (A : Matrix X X ℕ) (hA : IsPosetMatrix A) : PartialOrder X where
  le x y := A y x = 1
  lt x y := A y x = 1 ∧ ¬ A x y = 1
  le_refl x := hA.apply_diag x
  le_trans _ _ _ hxy hyz := hA.trans hyz hxy
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hxy hyx :=
    @le_antisymm X inst.toPartialOrder _ _ (hA.le_of_apply_eq_one hxy) (hA.le_of_apply_eq_one hyx)

theorem partialOrderOfPosetMatrix_le_iff {X : Type*} [LinearOrder X]
    (A : Matrix X X ℕ) (hA : IsPosetMatrix A) (x y : X) :
    (partialOrderOfPosetMatrix A hA).le x y ↔ A y x = 1 := Iff.rfl
theorem isNaturalPartialOrder_partialOrderOfPosetMatrix {X : Type*} [LinearOrder X]
    (A : Matrix X X ℕ) (hA : IsPosetMatrix A) :
    IsNaturalPartialOrder (partialOrderOfPosetMatrix A hA) :=
  fun _ _ hxy ↦ hA.le_of_apply_eq_one hxy

/-- Canonical bijection between natural partial orders on `X` and poset matrices indexed by `X`. -/
noncomputable def naturalPartialOrderEquivPosetMatrix (X : Type*) [LinearOrder X] :
    { P : PartialOrder X // IsNaturalPartialOrder P } ≃
      { A : Matrix X X ℕ // IsPosetMatrix A } where
  toFun P := ⟨matrixOfPartialOrder P.1, isPosetMatrix_matrixOfPartialOrder P.2⟩
  invFun A :=
    ⟨partialOrderOfPosetMatrix A.1 A.2, isNaturalPartialOrder_partialOrderOfPosetMatrix A.1 A.2⟩
  left_inv P := Subtype.ext <| PartialOrder.ext fun x y ↦
    matrixOfPartialOrder_apply_eq_one_iff P.1 y x
  right_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    rcases A.2.apply_eq_zero_or_one i j with h0 | h1
    · rw [h0]; exact (matrixOfPartialOrder_apply_eq_zero_iff
        (partialOrderOfPosetMatrix A.1 A.2) i j).mpr (by
          rw [partialOrderOfPosetMatrix_le_iff]; omega)
    · rw [h1]; exact (matrixOfPartialOrder_apply_eq_one_iff
        (partialOrderOfPosetMatrix A.1 A.2) i j).mpr h1

@[simp] theorem naturalPartialOrderEquivPosetMatrix_apply {X : Type*} [LinearOrder X]
    (P : { P : PartialOrder X // IsNaturalPartialOrder P }) :
    (naturalPartialOrderEquivPosetMatrix X P).1 = matrixOfPartialOrder P.1 := by rfl
theorem naturalPartialOrderEquivPosetMatrix_apply_eq_one_iff {X : Type*} [LinearOrder X]
    (P : { P : PartialOrder X // IsNaturalPartialOrder P }) (i j : X) :
    (naturalPartialOrderEquivPosetMatrix X P).1 i j = 1 ↔ P.1.le j i :=
  matrixOfPartialOrder_apply_eq_one_iff P.1 i j
@[simp] theorem naturalPartialOrderEquivPosetMatrix_symm_apply {X : Type*} [LinearOrder X]
    (A : { A : Matrix X X ℕ // IsPosetMatrix A }) :
    ((naturalPartialOrderEquivPosetMatrix X).symm A).1 = partialOrderOfPosetMatrix A.1 A.2 := by rfl
@[simp] theorem naturalPartialOrderEquivPosetMatrix_symm_apply_le_iff {X : Type*} [LinearOrder X]
    (A : { A : Matrix X X ℕ // IsPosetMatrix A }) (x y : X) :
    ((naturalPartialOrderEquivPosetMatrix X).symm A).1.le x y ↔ A.1 y x = 1 := by
  rw [naturalPartialOrderEquivPosetMatrix_symm_apply]; rfl

/-- Bijection between `PosetMatrix n` and natural partial orders on `Fin n`. -/
noncomputable def posetMatrixEquivNaturalPartialOrder (n : ℕ) :
    PosetMatrix n ≃ { P : PartialOrder (Fin n) // IsNaturalPartialOrder P } :=
  Equiv.trans ⟨fun A ↦ ⟨A.toMatrix, A.isPosetMatrix⟩, fun A ↦ ⟨A.1, A.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ (naturalPartialOrderEquivPosetMatrix (Fin n)).symm

/-- Every finite partially ordered set `P` is order-isomorphic to the poset associated with an
`n × n` poset matrix for `n = Fintype.card P` (finite Szpilrajn / Dean–Keller representation). -/
theorem exists_orderIso_posetMatrix (P : Type*) [Fintype P] [PartialOrder P] :
    ∃ A : PosetMatrix (Fintype.card P), Nonempty (P ≃o A.Poset) := by
  classical
  let instFinExt : Fintype (LinearExtension P) := inferInstanceAs (Fintype P)
  let isoFin : Fin (Fintype.card P) ≃o LinearExtension P :=
    @Fintype.orderIsoFinOfCardEq (LinearExtension P) _ instFinExt (Fintype.card P) rfl
  let e : Fin (Fintype.card P) ≃ P := isoFin.toEquiv
  have he_mono : ∀ {i j : Fin (Fintype.card P)}, e j ≤ e i → j ≤ i := fun hle ↦
    isoFin.le_iff_le.mp ((@toLinearExtension P _).monotone hle)
  let M : Matrix (Fin (Fintype.card P)) (Fin (Fintype.card P)) ℕ :=
    Matrix.of fun i j ↦ if e j ≤ e i then 1 else 0
  have hM : IsPosetMatrix M := by
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, fun i j k hij hjk ↦ ?_⟩
    · dsimp [M]; split_ifs <;> simp
    · dsimp [M]; exact ite_eq_right_iff.mpr fun hle ↦
        absurd (he_mono hle) (not_le_of_gt (OrderDual.toDual_lt_toDual.mp hij))
    · dsimp [M]; exact ite_eq_left_iff.mpr fun h ↦ absurd (le_refl _) h
    · dsimp [M] at hij hjk ⊢; split_ifs at hij hjk with hji hkj
      exact ite_eq_left_iff.mpr fun hki ↦ absurd (le_trans hkj hji) hki
  refine ⟨⟨M, hM⟩, ⟨⟨e.symm.trans PosetMatrix.Poset.ofFin, fun {x y} ↦ ?_⟩⟩⟩
  change (⟨M, hM⟩ : PosetMatrix _) (e.symm y) (e.symm x) = 1 ↔ x ≤ y
  dsimp [M]; simp [e.apply_symm_apply]

/-! ### 3. Permutation Matrices and Permutation Equivalence -/

/-- A matrix `Q : Matrix (Fin n) (Fin n) ℕ` is a *permutation matrix* if `Q = 1.submatrix σ id`
for some permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose] def IsPermMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), Q = (1 : Matrix (Fin n) (Fin n) ℕ).submatrix σ id
theorem isPermMatrix_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℕ) :
    IsPermMatrix Q = ∃ σ : Equiv.Perm (Fin n), Q = (1 : Matrix (Fin n) (Fin n) ℕ).submatrix σ id :=
  rfl

/-- Conjugating `B` by `1.submatrix σ id` reindexes both rows and columns by `σ.symm`. -/
theorem permMatrix_transpose_mul_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ((1 : Matrix (Fin n) (Fin n) ℕ).submatrix σ id)ᵀ * B *
        ((1 : Matrix (Fin n) (Fin n) ℕ).submatrix σ id) = B.submatrix σ.symm σ.symm := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  have hL (s : Fin n) : (∑ r : Fin n, (if σ r = i then 1 else 0) * B r s) = B (σ.symm i) s := by
    rw [Finset.sum_eq_single (σ.symm i)]; · simp
    · intro r _ hne; simp [show σ r ≠ i from fun h ↦ hne (σ.symm_apply_eq.mpr h.symm).symm]
    · simp
  simp_rw [hL]; rw [Finset.sum_eq_single (σ.symm j)]; · simp
  · intro s _ hne; simp [show σ s ≠ j from fun h ↦ hne (σ.symm_apply_eq.mpr h.symm).symm]
  · simp

/-- Two `n × n` poset matrices `A` and `B` are *permutation equivalent* if `A = Qᵀ * B * Q` for
some `n × n` permutation matrix `Q`. -/
@[expose] def IsPermEquivalent {n : ℕ} (A B : PosetMatrix n) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) ℕ, IsPermMatrix Q ∧ A.toMatrix = Qᵀ * B.toMatrix * Q
theorem isPermEquivalent_def {n : ℕ} (A B : PosetMatrix n) :
    IsPermEquivalent A B =
      ∃ Q : Matrix (Fin n) (Fin n) ℕ, IsPermMatrix Q ∧ A.toMatrix = Qᵀ * B.toMatrix * Q := rfl

/-- Permutation equivalence holds iff `A` is obtained by simultaneously permuting rows and columns
of `B` via a single permutation `σ : Equiv.Perm (Fin n)`. -/
theorem isPermEquivalent_iff_exists_perm {n : ℕ} {A B : PosetMatrix n} :
    IsPermEquivalent A B ↔ ∃ σ : Equiv.Perm (Fin n), A.toMatrix = B.toMatrix.submatrix σ σ :=
  ⟨fun ⟨_, ⟨σ, rfl⟩, hA⟩ ↦ ⟨σ.symm, hA.trans (permMatrix_transpose_mul_mul B.toMatrix σ)⟩,
    fun ⟨σ, hA⟩ ↦ ⟨(1 : Matrix (Fin n) (Fin n) ℕ).submatrix σ.symm id, ⟨σ.symm, rfl⟩,
      by rw [permMatrix_transpose_mul_mul, Equiv.symm_symm, hA]⟩⟩

theorem IsPermEquivalent.refl {n : ℕ} (A : PosetMatrix n) : IsPermEquivalent A A :=
  isPermEquivalent_iff_exists_perm.mpr ⟨Equiv.refl _, rfl⟩
theorem IsPermEquivalent.symm {n : ℕ} {A B : PosetMatrix n} (h : IsPermEquivalent A B) :
    IsPermEquivalent B A := by
  obtain ⟨σ, hσ⟩ := isPermEquivalent_iff_exists_perm.mp h
  refine isPermEquivalent_iff_exists_perm.mpr ⟨σ.symm, Matrix.ext fun i j ↦ ?_⟩
  simpa using (congr_fun (congr_fun hσ (σ.symm i)) (σ.symm j)).symm
theorem IsPermEquivalent.trans {n : ℕ} {A B C : PosetMatrix n}
    (hAB : IsPermEquivalent A B) (hBC : IsPermEquivalent B C) : IsPermEquivalent A C := by
  obtain ⟨σ, hσ⟩ := isPermEquivalent_iff_exists_perm.mp hAB
  obtain ⟨τ, hτ⟩ := isPermEquivalent_iff_exists_perm.mp hBC
  exact isPermEquivalent_iff_exists_perm.mpr ⟨σ.trans τ, by rw [hσ, hτ]; rfl⟩

/-- Permutation equivalence is an equivalence relation on `PosetMatrix n`. -/
theorem instEquivalenceIsPermEquivalent (n : ℕ) : Equivalence (@IsPermEquivalent n) :=
  ⟨IsPermEquivalent.refl, IsPermEquivalent.symm, IsPermEquivalent.trans⟩
/-- Setoid of `n × n` poset matrices modulo permutation equivalence. -/
def posetMatrixPermSetoid (n : ℕ) : Setoid (PosetMatrix n) :=
  ⟨IsPermEquivalent, instEquivalenceIsPermEquivalent n⟩

/-- Two `n × n` poset matrices are permutation equivalent iff their associated posets are
order-isomorphic. -/
theorem isPermEquivalent_iff_nonempty_orderIso {n : ℕ} {A B : PosetMatrix n} :
    IsPermEquivalent A B ↔ Nonempty (A.Poset ≃o B.Poset) := by
  rw [isPermEquivalent_iff_exists_perm]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨{
    toEquiv := PosetMatrix.Poset.toFin.trans (σ.trans PosetMatrix.Poset.ofFin)
    map_rel_iff' := fun {x y} ↦ by
      simp only [PosetMatrix.Poset.le_iff, Equiv.trans_apply, PosetMatrix.Poset.toFin_ofFin]
      exact (congr_fun (congr_fun hσ (PosetMatrix.Poset.toFin y))
        (PosetMatrix.Poset.toFin x)).symm ▸ Iff.rfl }⟩, fun ⟨e⟩ ↦ ?_⟩
  let σ : Equiv.Perm (Fin n) :=
    PosetMatrix.Poset.ofFin.trans (e.toEquiv.trans PosetMatrix.Poset.toFin)
  refine ⟨σ, Matrix.ext fun i j ↦ ?_⟩
  have hiff : A i j = 1 ↔ B (σ i) (σ j) = 1 :=
    (e.map_rel_iff (a := PosetMatrix.Poset.ofFin j) (b := PosetMatrix.Poset.ofFin i)).symm
  rcases A.apply_eq_zero_or_one i j with hA0 | hA1 <;>
    rcases B.apply_eq_zero_or_one (σ i) (σ j) with hB0 | hB1
  · exact hA0.trans hB0.symm
  · exfalso; have := hiff.mpr hB1; omega
  · exfalso; have := hiff.mp hA1; omega
  · exact hA1.trans hB1.symm

/-! ### 4. Submatrices, Subposets, Connectivity, and Total (Dis)connectivity -/

/-- Order-preserving submatrix `M[α | β]` indexed by `Fin α.card` and `Fin β.card`. -/
@[expose] def submatrixFinset {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (α β : Finset (Fin n)) :
    Matrix (Fin α.card) (Fin β.card) ℕ := M.submatrix (α.orderEmbOfFin rfl) (β.orderEmbOfFin rfl)
theorem submatrixFinset_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (α β : Finset (Fin n)) :
    submatrixFinset M α β = M.submatrix (α.orderEmbOfFin rfl) (β.orderEmbOfFin rfl) := rfl
@[simp, grind =] theorem submatrixFinset_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (α β : Finset (Fin n)) (r : Fin α.card) (c : Fin β.card) :
    submatrixFinset M α β r c = M (α.orderEmbOfFin rfl r) (β.orderEmbOfFin rfl c) := rfl

/-- Principal subposet matrix `A.subposet e : PosetMatrix k` along `e : Fin k ↪o Fin n`. -/
@[expose] def PosetMatrix.subposet {n k : ℕ} (A : PosetMatrix n) (e : Fin k ↪o Fin n) :
    PosetMatrix k := ⟨A.toMatrix.submatrix e e, by exact A.isPosetMatrix.submatrix_orderEmbedding e⟩
@[simp] theorem PosetMatrix.subposet_toMatrix {n k : ℕ} (A : PosetMatrix n) (e : Fin k ↪o Fin n) :
    (A.subposet e).toMatrix = A.toMatrix.submatrix e e := rfl
@[simp, grind =] theorem PosetMatrix.subposet_apply {n k : ℕ} (A : PosetMatrix n)
    (e : Fin k ↪o Fin n) (i j : Fin k) : A.subposet e i j = A (e i) (e j) := rfl

/-- Principal subposet matrix `A[α] : PosetMatrix α.card` determined by `α : Finset (Fin n)`. -/
@[expose] def PosetMatrix.subposetFinset {n : ℕ} (A : PosetMatrix n) (α : Finset (Fin n)) :
    PosetMatrix α.card := A.subposet (α.orderEmbOfFin rfl)
@[simp] theorem PosetMatrix.subposetFinset_toMatrix {n : ℕ} (A : PosetMatrix n)
    (α : Finset (Fin n)) : (A.subposetFinset α).toMatrix = submatrixFinset A.toMatrix α α := rfl
@[simp, grind =] theorem PosetMatrix.subposetFinset_apply {n : ℕ} (A : PosetMatrix n)
    (α : Finset (Fin n)) (i j : Fin α.card) :
    A.subposetFinset α i j = A (α.orderEmbOfFin rfl i) (α.orderEmbOfFin rfl j) := rfl

/-- `B : PosetMatrix k` is a subposet matrix of `C : PosetMatrix n` via an order embedding. -/
@[expose] def IsSubposetMatrix {k n : ℕ} (B : PosetMatrix k) (C : PosetMatrix n) : Prop :=
  ∃ e : Fin k ↪o Fin n, C.subposet e = B
theorem isSubposetMatrix_def {k n : ℕ} (B : PosetMatrix k) (C : PosetMatrix n) :
    IsSubposetMatrix B C = ∃ e : Fin k ↪o Fin n, C.subposet e = B := rfl

private theorem orderEmbOfFin_apply_cast {n m₁ m₂ : ℕ} (α : Finset (Fin n))
    (h₁ : α.card = m₁) (h₂ : α.card = m₂) (hm : m₁ = m₂) (r : ℕ) (hr : r < m₁) :
    α.orderEmbOfFin h₁ ⟨r, hr⟩ = α.orderEmbOfFin h₂ ⟨r, hm ▸ hr⟩ := by
  subst hm; cases Subsingleton.elim h₁ h₂; rfl

/-- `IsSubposetMatrix B C` holds iff `B` is heterogeneously equal to `C.subposetFinset α` for some
subset `α : Finset (Fin n)` of cardinality `k`. -/
theorem isSubposetMatrix_iff_exists_finset {k n : ℕ} {B : PosetMatrix k} {C : PosetMatrix n} :
    IsSubposetMatrix B C ↔ ∃ α : Finset (Fin n), ∃ _ : α.card = k, C.subposetFinset α ≍ B := by
  refine ⟨fun ⟨e, hB⟩ ↦ ?_, fun ⟨α, h, hB⟩ ↦ by subst h; exact ⟨α.orderEmbOfFin rfl, eq_of_heq hB⟩⟩
  subst hB
  let α : Finset (Fin n) := Finset.univ.map e.toEmbedding
  have hcard : α.card = k := by simp [α]
  have he : e = α.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard (fun x ↦ Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  refine ⟨α, hcard, PosetMatrix.heq_of_forall_apply hcard fun r c hr hc ↦ ?_⟩
  simp only [PosetMatrix.subposetFinset_apply, PosetMatrix.subposet_apply, he]
  rw [orderEmbOfFin_apply_cast α rfl hcard hcard r hr,
    orderEmbOfFin_apply_cast α rfl hcard hcard c hc]

/-- `A : PosetMatrix n` is *disconnected* if some proper nonempty `α ⊂ Fin n` has zero entries
between `α` and `αᶜ` (`A i k = 0` and `A k i = 0` for `k ∈ α`, `i ∉ α`). -/
@[expose] def IsDisconnectedPosetMatrix {n : ℕ} (A : PosetMatrix n) : Prop :=
  ∃ α : Finset (Fin n), α.Nonempty ∧ α ≠ Finset.univ ∧ ∀ k ∈ α, ∀ i ∉ α, A i k = 0 ∧ A k i = 0
theorem isDisconnectedPosetMatrix_def {n : ℕ} (A : PosetMatrix n) :
    IsDisconnectedPosetMatrix A = ∃ α : Finset (Fin n), α.Nonempty ∧ α ≠ Finset.univ ∧
      ∀ k ∈ α, ∀ i ∉ α, A i k = 0 ∧ A k i = 0 := rfl

/-- Two-index formulation of `IsDisconnectedPosetMatrix` quantifying over `i, j ∉ α`. -/
theorem isDisconnectedPosetMatrix_iff_two_compl {n : ℕ} {A : PosetMatrix n} :
    IsDisconnectedPosetMatrix A ↔ ∃ α : Finset (Fin n), α.Nonempty ∧ α ≠ Finset.univ ∧
      ∀ k ∈ α, ∀ i ∉ α, ∀ j ∉ α, A i k = 0 ∧ A k j = 0 := by
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ and_congr_right fun hα ↦ ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ ∉ α := by
    by_contra! hall; exact hα (Finset.eq_univ_iff_forall.mpr hall)
  exact ⟨fun h k hk i hi j hj ↦ ⟨(h k hk i hi).1, (h k hk j hj).2⟩,
    fun h k hk i hi ↦ ⟨(h k hk i hi i₀ hi₀).1, (h k hk i₀ hi₀ i hi).2⟩⟩

instance instDecidableIsDisconnectedPosetMatrix {n : ℕ} (A : PosetMatrix n) :
    Decidable (IsDisconnectedPosetMatrix A) :=
  decidable_of_iff
    (∃ α : Finset (Fin n), α.Nonempty ∧ α ≠ Finset.univ ∧
      ∀ p : Fin n × Fin n, p.1 ∈ α → p.2 ∉ α → A p.2 p.1 = 0 ∧ A p.1 p.2 = 0)
    (exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h k hk i hi ↦ h (k, i) hk hi, fun h ⟨k, i⟩ hk hi ↦ h k hk i hi⟩)

/-- An `n × n` poset matrix `A` is *connected* if it is not disconnected. -/
@[expose] def IsConnectedPosetMatrix {n : ℕ} (A : PosetMatrix n) : Prop :=
  ¬ IsDisconnectedPosetMatrix A
theorem isConnectedPosetMatrix_def {n : ℕ} (A : PosetMatrix n) :
    IsConnectedPosetMatrix A = ¬ IsDisconnectedPosetMatrix A := rfl
@[simp, grind =] theorem not_isDisconnectedPosetMatrix_iff {n : ℕ} {A : PosetMatrix n} :
    ¬ IsDisconnectedPosetMatrix A ↔ IsConnectedPosetMatrix A := Iff.rfl
instance instDecidableIsConnectedPosetMatrix {n : ℕ} (A : PosetMatrix n) :
    Decidable (IsConnectedPosetMatrix A) :=
  inferInstanceAs (Decidable (¬ IsDisconnectedPosetMatrix A))
theorem isConnectedPosetMatrix_of_le_one {n : ℕ} (hn : n ≤ 1) (A : PosetMatrix n) :
    IsConnectedPosetMatrix A := fun ⟨α, ⟨k, hk⟩, hne, _⟩ ↦
  hne (Finset.eq_univ_iff_forall.mpr fun i ↦ (by omega : i = k) ▸ hk)

/-- `A : PosetMatrix n` is *totally connected* if `A i j = 1` for all `j ≤ i`. -/
@[expose] def IsTotallyConnected {n : ℕ} (A : PosetMatrix n) : Prop :=
  ∀ i j : Fin n, j ≤ i → A i j = 1
theorem isTotallyConnected_def {n : ℕ} (A : PosetMatrix n) :
    IsTotallyConnected A = ∀ i j : Fin n, j ≤ i → A i j = 1 := rfl
@[simp, grind =] theorem isTotallyConnected_iff {n : ℕ} {A : PosetMatrix n} :
    IsTotallyConnected A ↔ ∀ i j : Fin n, j ≤ i → A i j = 1 := Iff.rfl
instance instDecidableIsTotallyConnected {n : ℕ} (A : PosetMatrix n) :
    Decidable (IsTotallyConnected A) :=
  decidable_of_iff (∀ p : Fin n × Fin n, p.2 ≤ p.1 → A p.1 p.2 = 1)
    (by simp only [IsTotallyConnected, Prod.forall])

/-- For `2 ≤ n`, no `A : PosetMatrix n` satisfies `∀ i j, i ≤ j → A i j = 1`. -/
theorem not_forall_apply_eq_one_of_le {n : ℕ} (hn : 2 ≤ n) (A : PosetMatrix n) :
    ¬ ∀ i j : Fin n, i ≤ j → A i j = 1 := fun h ↦ by
  have h01 := h ⟨0, by omega⟩ ⟨1, by omega⟩ (by rw [Fin.le_def]; dsimp; omega)
  have h00 := A.apply_eq_zero_of_lt (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by rw [Fin.lt_def]; dsimp; omega)
  omega

/-- `A : PosetMatrix n` is *totally disconnected* if `A i j = 0` for all `i ≠ j`. -/
@[expose] def IsTotallyDisconnected {n : ℕ} (A : PosetMatrix n) : Prop :=
  ∀ i j : Fin n, i ≠ j → A i j = 0
theorem isTotallyDisconnected_def {n : ℕ} (A : PosetMatrix n) :
    IsTotallyDisconnected A = ∀ i j : Fin n, i ≠ j → A i j = 0 := rfl
@[simp, grind =] theorem isTotallyDisconnected_iff {n : ℕ} {A : PosetMatrix n} :
    IsTotallyDisconnected A ↔ ∀ i j : Fin n, i ≠ j → A i j = 0 := Iff.rfl
instance instDecidableIsTotallyDisconnected {n : ℕ} (A : PosetMatrix n) :
    Decidable (IsTotallyDisconnected A) :=
  decidable_of_iff (∀ p : Fin n × Fin n, p.1 ≠ p.2 → A p.1 p.2 = 0)
    (by simp only [IsTotallyDisconnected, Prod.forall])

/-- The unique `1 × 1` poset matrix `[1]`. -/
@[expose] def PosetMatrix.idOne : PosetMatrix 1 where
  toMatrix := Matrix.of fun _ _ ↦ 1
  isPosetMatrix := ⟨fun _ _ ↦ Or.inr rfl,
    fun i j hij ↦ by have : i < j := OrderDual.toDual_lt_toDual.mp hij; omega,
    fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
@[simp, grind =] theorem PosetMatrix.idOne_apply (i j : Fin 1) : PosetMatrix.idOne i j = 1 := rfl
instance : Subsingleton (PosetMatrix 1) where
  allEq A B := PosetMatrix.ext fun i j ↦ by
    cases Subsingleton.elim i j; rw [A.apply_diag, B.apply_diag]
instance : Unique (PosetMatrix 1) := ⟨⟨PosetMatrix.idOne⟩, fun A ↦ Subsingleton.elim A _⟩

/-- The `n × n` chain poset matrix `C_n` with `1`s on and below the main diagonal. -/
@[expose] def PosetMatrix.chain (n : ℕ) : PosetMatrix n where
  toMatrix := Matrix.of fun i j ↦ if j ≤ i then 1 else 0
  isPosetMatrix := by
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ by simp, fun i j k hij hjk ↦ ?_⟩
    · dsimp; split_ifs <;> simp
    · dsimp; exact ite_eq_right_iff.mpr fun hji ↦
        absurd hji (not_le_of_gt (OrderDual.toDual_lt_toDual.mp hij))
    · dsimp at hij hjk ⊢; split_ifs at hij hjk with hji hkj
      exact ite_eq_left_iff.mpr fun hki ↦ absurd (le_trans hkj hji) hki
@[simp, grind =] theorem PosetMatrix.chain_apply (n : ℕ) (i j : Fin n) :
    PosetMatrix.chain n i j = if j ≤ i then 1 else 0 := rfl
@[simp] theorem PosetMatrix.chain_one : PosetMatrix.chain 1 = PosetMatrix.idOne :=
  Subsingleton.elim _ _
theorem isTotallyConnected_chain (n : ℕ) : IsTotallyConnected (PosetMatrix.chain n) :=
  fun _ _ hji ↦ by simp [hji]

/-- `A = PosetMatrix.chain n` iff `A` is totally connected. -/
theorem eq_chain_iff_isTotallyConnected {n : ℕ} {A : PosetMatrix n} :
    A = PosetMatrix.chain n ↔ IsTotallyConnected A := by
  refine ⟨fun h ↦ h ▸ isTotallyConnected_chain n, fun hA ↦ PosetMatrix.ext fun i j ↦ ?_⟩
  by_cases hji : j ≤ i <;>
    [simp [hji, hA i j hji]; simp [hji, A.apply_eq_zero_of_lt (lt_of_not_ge hji)]]

/-- Every chain poset matrix `PosetMatrix.chain n` is connected. -/
theorem isConnectedPosetMatrix_chain (n : ℕ) : IsConnectedPosetMatrix (PosetMatrix.chain n) := by
  rintro ⟨α, ⟨k, hk⟩, hne, hsep⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ α := by
    by_contra! hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨hik, hki⟩ := hsep k hk i hi
  rcases le_total k i with hle | hle <;> [simp [hle] at hik; simp [hle] at hki]
theorem isConnectedPosetMatrix_idOne : IsConnectedPosetMatrix PosetMatrix.idOne :=
  PosetMatrix.chain_one ▸ isConnectedPosetMatrix_chain 1

/-- The `n × n` antichain poset matrix `I_n` (the `n × n` identity matrix). -/
@[expose] def PosetMatrix.antichain (n : ℕ) : PosetMatrix n where
  toMatrix := 1
  isPosetMatrix := by
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ by simp, fun i j k hij hjk ↦ ?_⟩
    · simp only [Matrix.one_apply]; split_ifs <;> simp
    · simp [ne_of_lt (OrderDual.toDual_lt_toDual.mp hij)]
    · simp only [Matrix.one_apply] at hij hjk ⊢
      split_ifs at hij hjk with h1 h2; subst h1 h2; simp
@[simp] theorem PosetMatrix.antichain_toMatrix (n : ℕ) :
    (PosetMatrix.antichain n).toMatrix = 1 := rfl
@[simp, grind =] theorem PosetMatrix.antichain_apply (n : ℕ) (i j : Fin n) :
    PosetMatrix.antichain n i j = if i = j then 1 else 0 := Matrix.one_apply
@[simp] theorem PosetMatrix.antichain_one : PosetMatrix.antichain 1 = PosetMatrix.idOne :=
  Subsingleton.elim _ _
theorem isTotallyDisconnected_antichain (n : ℕ) :
    IsTotallyDisconnected (PosetMatrix.antichain n) := fun _ _ hne ↦ by simp [hne]

/-- `A = PosetMatrix.antichain n` iff `A` is totally disconnected. -/
theorem eq_antichain_iff_isTotallyDisconnected {n : ℕ} {A : PosetMatrix n} :
    A = PosetMatrix.antichain n ↔ IsTotallyDisconnected A := by
  refine ⟨fun h ↦ h ▸ isTotallyDisconnected_antichain n, fun hA ↦ PosetMatrix.ext fun i j ↦ ?_⟩
  by_cases hij : i = j <;> [simp [hij]; simp [hij, hA i j hij]]

/-- For `2 ≤ n`, the antichain poset matrix `PosetMatrix.antichain n` is disconnected. -/
theorem isDisconnectedPosetMatrix_antichain {n : ℕ} (hn : 2 ≤ n) :
    IsDisconnectedPosetMatrix (PosetMatrix.antichain n) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  refine ⟨{i₀}, Finset.singleton_nonempty i₀, fun huniv ↦ ?_, fun k hk i hi ↦ ?_⟩
  · have hmem : i₁ ∈ ({i₀} : Finset (Fin n)) := huniv ▸ Finset.mem_univ i₁
    simp [i₀, i₁] at hmem
  · rw [Finset.mem_singleton] at hk hi; subst hk; exact ⟨by simp [hi], by simp [Ne.symm hi]⟩

/-! ### 5. Block Slices, Kronecker Replications, and Minimal/Maximal Elements -/

/-- Order embedding of the prefix `Fin i.1` into `Fin n` (`{0, …, i - 1}`). -/
@[expose] def prefixOrderEmb {n : ℕ} (i : Fin n) : Fin i.1 ↪o Fin n where
  toFun r := ⟨r.1, Nat.lt_trans r.2 i.2⟩
  inj' _ _ h := Fin.ext (by simpa using congr_arg Fin.val h)
  map_rel_iff' := Iff.rfl
@[simp, grind =] theorem prefixOrderEmb_apply {n : ℕ} (i : Fin n) (r : Fin i.1) :
    prefixOrderEmb i r = ⟨r.1, Nat.lt_trans r.2 i.2⟩ := rfl

/-- Order embedding of the suffix `Fin (n - 1 - i.1)` into `Fin n` (`{i + 1, …, n - 1}`). -/
@[expose] def suffixOrderEmb {n : ℕ} (i : Fin n) : Fin (n - 1 - i.1) ↪o Fin n where
  toFun r := ⟨i.1 + 1 + r.1, by omega⟩
  inj' r₁ r₂ h := Fin.ext (by
    have hval : i.1 + 1 + r₁.1 = i.1 + 1 + r₂.1 := congr_arg Fin.val h; omega)
  map_rel_iff' := fun {r₁ r₂} ↦ by
    change i.1 + 1 + r₁.1 ≤ i.1 + 1 + r₂.1 ↔ r₁.1 ≤ r₂.1; omega
@[simp, grind =] theorem suffixOrderEmb_apply {n : ℕ} (i : Fin n) (r : Fin (n - 1 - i.1)) :
    suffixOrderEmb i r = ⟨i.1 + 1 + r.1, by omega⟩ := rfl

/-- Top-left principal block `A_{11} = A[α_i] : PosetMatrix i.1`. -/
@[expose] def blockTL {n : ℕ} (A : PosetMatrix n) (i : Fin n) : PosetMatrix i.1 :=
  A.subposet (prefixOrderEmb i)
@[simp, grind =] theorem blockTL_apply {n : ℕ} (A : PosetMatrix n) (i : Fin n) (r c : Fin i.1) :
    blockTL A i r c = A ⟨r.1, Nat.lt_trans r.2 i.2⟩ ⟨c.1, Nat.lt_trans c.2 i.2⟩ := rfl

/-- Bottom-right principal block `A_{22} = A[β_{n-i}] : PosetMatrix (n - 1 - i.1)`. -/
@[expose] def blockBR {n : ℕ} (A : PosetMatrix n) (i : Fin n) : PosetMatrix (n - 1 - i.1) :=
  A.subposet (suffixOrderEmb i)
@[simp, grind =] theorem blockBR_apply {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    (r c : Fin (n - 1 - i.1)) :
    blockBR A i r c = A ⟨i.1 + 1 + r.1, by omega⟩ ⟨i.1 + 1 + c.1, by omega⟩ := rfl

/-- Bottom-left submatrix `A_{21} = A[β_{n-i} | α_i]` of size `(n - 1 - i.1) × i.1`. -/
@[expose] def blockBL {n : ℕ} (A : PosetMatrix n) (i : Fin n) :
    Matrix (Fin (n - 1 - i.1)) (Fin i.1) ℕ :=
  Matrix.of fun r c ↦ A ⟨i.1 + 1 + r.1, by omega⟩ ⟨c.1, Nat.lt_trans c.2 i.2⟩
@[simp, grind =] theorem blockBL_apply {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    (r : Fin (n - 1 - i.1)) (c : Fin i.1) :
    blockBL A i r c = A ⟨i.1 + 1 + r.1, by omega⟩ ⟨c.1, Nat.lt_trans c.2 i.2⟩ := rfl
theorem blockBL_apply_eq_zero_or_one {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    (r : Fin (n - 1 - i.1)) (c : Fin i.1) :
    blockBL A i r c = 0 ∨ blockBL A i r c = 1 := A.apply_eq_zero_or_one _ _

/-- Horizontal row slice `A_{(i)} = A[i | α_i]` of size `1 × i.1` strictly left of `(i, i)`. -/
@[expose] def rowLeft {n : ℕ} (A : PosetMatrix n) (i : Fin n) : Matrix (Fin 1) (Fin i.1) ℕ :=
  Matrix.of fun _ c ↦ A i ⟨c.1, Nat.lt_trans c.2 i.2⟩
@[simp, grind =] theorem rowLeft_apply {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    (r : Fin 1) (c : Fin i.1) : rowLeft A i r c = A i ⟨c.1, Nat.lt_trans c.2 i.2⟩ := rfl
theorem rowLeft_apply_eq_zero_or_one {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    (r : Fin 1) (c : Fin i.1) : rowLeft A i r c = 0 ∨ rowLeft A i r c = 1 :=
  A.apply_eq_zero_or_one _ _

/-- Vertical column slice `A^{(i)} = A[β_{n-i} | i]` of size `(n - 1 - i.1) × 1` below `(i, i)`. -/
@[expose] def colBelow {n : ℕ} (A : PosetMatrix n) (i : Fin n) :
    Matrix (Fin (n - 1 - i.1)) (Fin 1) ℕ := Matrix.of fun r _ ↦ A ⟨i.1 + 1 + r.1, by omega⟩ i
@[simp, grind =] theorem colBelow_apply {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    (r : Fin (n - 1 - i.1)) (c : Fin 1) : colBelow A i r c = A ⟨i.1 + 1 + r.1, by omega⟩ i := rfl
theorem colBelow_apply_eq_zero_or_one {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    (r : Fin (n - 1 - i.1)) (c : Fin 1) : colBelow A i r c = 0 ∨ colBelow A i r c = 1 :=
  A.apply_eq_zero_or_one _ _

theorem rowLeft_trans_blockTL {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    {c c' : Fin i.1} (h₁ : rowLeft A i 0 c = 1) (h₂ : blockTL A i c c' = 1) :
    rowLeft A i 0 c' = 1 := A.trans h₁ h₂
theorem blockBL_eq_one_of_colBelow_of_rowLeft {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    {r : Fin (n - 1 - i.1)} {c : Fin i.1}
    (h₁ : colBelow A i r 0 = 1) (h₂ : rowLeft A i 0 c = 1) : blockBL A i r c = 1 := A.trans h₁ h₂
theorem blockBR_trans_colBelow {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    {r r' : Fin (n - 1 - i.1)} (h₁ : blockBR A i r r' = 1) (h₂ : colBelow A i r' 0 = 1) :
    colBelow A i r 0 = 1 := A.trans h₁ h₂
theorem blockBR_trans_blockBL {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    {r r' : Fin (n - 1 - i.1)} {c : Fin i.1}
    (h₁ : blockBR A i r r' = 1) (h₂ : blockBL A i r' c = 1) : blockBL A i r c = 1 := A.trans h₁ h₂
theorem blockBL_trans_blockTL {n : ℕ} (A : PosetMatrix n) (i : Fin n)
    {r : Fin (n - 1 - i.1)} {c c' : Fin i.1}
    (h₁ : blockBL A i r c = 1) (h₂ : blockTL A i c c' = 1) : blockBL A i r c' = 1 := A.trans h₁ h₂

/-- All-ones row vector `\mathbbm{1}_m` and all-ones matrix `\mathbb{J}_{s,t}`. -/
@[expose] def onesVec (m : ℕ) : Matrix (Fin 1) (Fin m) ℕ := Matrix.of fun _ _ ↦ 1
@[simp, grind =] theorem onesVec_apply (m : ℕ) (r : Fin 1) (c : Fin m) : onesVec m r c = 1 := rfl
/-- All-ones matrix `\mathbb{J}_{s,t} : Matrix (Fin s) (Fin t) ℕ`. -/
@[expose] def onesMat (s t : ℕ) : Matrix (Fin s) (Fin t) ℕ := Matrix.of fun _ _ ↦ 1
@[simp, grind =] theorem onesMat_apply (s t : ℕ) (r : Fin s) (c : Fin t) :
    onesMat s t r c = 1 := rfl
theorem onesVec_eq_onesMat (m : ℕ) : onesVec m = onesMat 1 m := rfl

/-- `m`-fold vertical replication of `rowLeft A i` (`\mathbbm{1}_mᵀ ⊗ A_{(i)}`). -/
@[expose] def repRowLeft {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n) :
    Matrix (Fin m) (Fin i.1) ℕ := Matrix.of fun _ c ↦ rowLeft A i 0 c
@[simp, grind =] theorem repRowLeft_apply {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n)
    (r : Fin m) (c : Fin i.1) : repRowLeft m A i r c = A i ⟨c.1, Nat.lt_trans c.2 i.2⟩ := rfl
theorem repRowLeft_apply_eq_rowLeft {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n)
    (r : Fin m) (c : Fin i.1) : repRowLeft m A i r c = rowLeft A i 0 c := rfl

/-- `m`-fold horizontal replication of `colBelow A i` (`\mathbbm{1}_m ⊗ A^{(i)}`). -/
@[expose] def repColBelow {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n) :
    Matrix (Fin (n - 1 - i.1)) (Fin m) ℕ := Matrix.of fun r _ ↦ colBelow A i r 0
@[simp, grind =] theorem repColBelow_apply {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n)
    (r : Fin (n - 1 - i.1)) (c : Fin m) :
    repColBelow m A i r c = A ⟨i.1 + 1 + r.1, by omega⟩ i := rfl
theorem repColBelow_apply_eq_colBelow {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n)
    (r : Fin (n - 1 - i.1)) (c : Fin m) : repColBelow m A i r c = colBelow A i r 0 := rfl

section Kronecker
open scoped Kronecker
/-- `repRowLeft m A i` coincides with `(onesVec m)ᵀ ⊗ₖ rowLeft A i` up to singleton projections. -/
theorem repRowLeft_eq_kronecker_submatrix {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n) :
    repRowLeft m A i =
      ((onesVec m)ᵀ ⊗ₖ rowLeft A i).submatrix (fun r ↦ (r, 0)) (fun c ↦ (0, c)) := by
  ext r c; simp [Matrix.kroneckerMap_apply]
/-- `(onesVec m)ᵀ ⊗ₖ rowLeft A i` is `repRowLeft m A i` reindexed along `Prod.fst`, `Prod.snd`. -/
theorem kronecker_onesVec_transpose_rowLeft {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n) :
    (onesVec m)ᵀ ⊗ₖ rowLeft A i = (repRowLeft m A i).submatrix Prod.fst Prod.snd := by
  ext ⟨r, u⟩ ⟨v, c⟩; fin_cases u; fin_cases v; simp [Matrix.kroneckerMap_apply]
/-- `repColBelow m A i` coincides with `onesVec m ⊗ₖ colBelow A i` up to singleton projections. -/
theorem repColBelow_eq_kronecker_submatrix {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n) :
    repColBelow m A i =
      (onesVec m ⊗ₖ colBelow A i).submatrix (fun r ↦ (0, r)) (fun c ↦ (c, 0)) := by
  ext r c; simp [Matrix.kroneckerMap_apply]
/-- `onesVec m ⊗ₖ colBelow A i` is `repColBelow m A i` reindexed along `Prod.snd`, `Prod.fst`. -/
theorem kronecker_onesVec_colBelow {n : ℕ} (m : ℕ) (A : PosetMatrix n) (i : Fin n) :
    onesVec m ⊗ₖ colBelow A i = (repColBelow m A i).submatrix Prod.snd Prod.fst := by
  ext ⟨u, r⟩ ⟨c, v⟩; fin_cases u; fin_cases v; simp [Matrix.kroneckerMap_apply]
end Kronecker

/-- Element `i : Fin n` is minimal in the poset associated with `A : PosetMatrix n`. -/
@[expose] def IsMinimalElem {n : ℕ} (A : PosetMatrix n) (i : Fin n) : Prop :=
  Minimal (fun _ : A.Poset ↦ True) i
/-- Element `i : Fin n` is maximal in the poset associated with `A : PosetMatrix n`. -/
@[expose] def IsMaximalElem {n : ℕ} (A : PosetMatrix n) (i : Fin n) : Prop :=
  Maximal (fun _ : A.Poset ↦ True) i
theorem isMinimalElem_def {n : ℕ} (A : PosetMatrix n) (i : Fin n) :
    IsMinimalElem A i = Minimal (fun _ : A.Poset ↦ True) i := rfl
theorem isMaximalElem_def {n : ℕ} (A : PosetMatrix n) (i : Fin n) :
    IsMaximalElem A i = Maximal (fun _ : A.Poset ↦ True) i := rfl

/-- An element `i` is minimal in `A.Poset` iff `A i j = 0` for every `j < i`. -/
theorem isMinimalElem_iff_forall_lt {n : ℕ} {A : PosetMatrix n} {i : Fin n} :
    IsMinimalElem A i ↔ ∀ j : Fin n, j < i → A i j = 0 := by
  simp only [IsMinimalElem, Minimal, true_and, forall_const]
  refine ⟨fun h j hji ↦ (A.apply_eq_zero_or_one i j).elim id fun h1 ↦
    absurd (A.le_of_apply_eq_one (h (y := PosetMatrix.Poset.ofFin j) h1)) (not_le_of_gt hji),
    fun h y hyi ↦ ?_⟩
  let j : Fin n := PosetMatrix.Poset.toFin y
  have hij : A i j = 1 := hyi
  rcases eq_or_lt_of_le (A.le_of_apply_eq_one hij) with heq | hlt
  · change A j i = 1; rw [heq]; exact A.apply_diag i
  · have := h j hlt; omega

/-- An element `i` is maximal in `A.Poset` iff `A j i = 0` for every `j > i`. -/
theorem isMaximalElem_iff_forall_gt {n : ℕ} {A : PosetMatrix n} {i : Fin n} :
    IsMaximalElem A i ↔ ∀ j : Fin n, i < j → A j i = 0 := by
  simp only [IsMaximalElem, Maximal, true_and, forall_const]
  refine ⟨fun h j hij ↦ (A.apply_eq_zero_or_one j i).elim id fun h1 ↦
    absurd (A.le_of_apply_eq_one (h (y := PosetMatrix.Poset.ofFin j) h1)) (not_le_of_gt hij),
    fun h y hiy ↦ ?_⟩
  let j : Fin n := PosetMatrix.Poset.toFin y
  have hji : A j i = 1 := hiy
  rcases eq_or_lt_of_le (A.le_of_apply_eq_one hji) with heq | hlt
  · change A i j = 1; rw [← heq]; exact A.apply_diag i
  · have := h j hlt; omega

instance instDecidablePredIsMinimalElem {n : ℕ} (A : PosetMatrix n) :
    DecidablePred (IsMinimalElem A) := fun _ ↦ decidable_of_iff _ isMinimalElem_iff_forall_lt.symm
instance instDecidablePredIsMaximalElem {n : ℕ} (A : PosetMatrix n) :
    DecidablePred (IsMaximalElem A) := fun _ ↦ decidable_of_iff _ isMaximalElem_iff_forall_gt.symm

theorem isMinimalElem_iff_rowLeft_eq_zero {n : ℕ} {A : PosetMatrix n} {i : Fin n} :
    IsMinimalElem A i ↔ rowLeft A i = 0 := by
  rw [isMinimalElem_iff_forall_lt]
  exact ⟨fun h ↦ Matrix.ext fun _ c ↦ h ⟨c.1, Nat.lt_trans c.2 i.2⟩ c.2,
    fun h j hji ↦ by simpa using congr_fun (congr_fun h 0) ⟨j.1, hji⟩⟩

theorem isMaximalElem_iff_colBelow_eq_zero {n : ℕ} {A : PosetMatrix n} {i : Fin n} :
    IsMaximalElem A i ↔ colBelow A i = 0 := by
  rw [isMaximalElem_iff_forall_gt]
  refine ⟨fun h ↦ Matrix.ext fun r _ ↦
    h ⟨i.1 + 1 + r.1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega), fun h j hij ↦ ?_⟩
  have hij' : i.1 < j.1 := hij
  have hr := congr_fun (congr_fun h ⟨j.1 - (i.1 + 1), by omega⟩) 0
  simp only [colBelow_apply, Matrix.zero_apply] at hr
  convert hr using 2; apply Fin.ext; dsimp; omega

/-- An element `i` in `A.Poset` is minimal iff `i.1 = 0` or `rowLeft A i = 0`. -/
theorem isMinimalElem_iff_zero_or_rowLeft_eq_zero {n : ℕ} {A : PosetMatrix n} {i : Fin n} :
    IsMinimalElem A i ↔ i.1 = 0 ∨ rowLeft A i = 0 := by
  rw [isMinimalElem_iff_rowLeft_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.elim (fun hi ↦ Matrix.ext fun _ c ↦ by have := c.2; omega) id⟩

/-- An element `i` in `A.Poset` is maximal iff `i.1 + 1 = n` or `colBelow A i = 0`. -/
theorem isMaximalElem_iff_last_or_colBelow_eq_zero {n : ℕ} {A : PosetMatrix n} {i : Fin n} :
    IsMaximalElem A i ↔ i.1 + 1 = n ∨ colBelow A i = 0 := by
  rw [isMaximalElem_iff_colBelow_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.elim (fun hi ↦ Matrix.ext fun r _ ↦ by have := r.2; omega) id⟩

theorem isMinimalElem_zero {n : ℕ} (hn : 1 ≤ n) (A : PosetMatrix n) :
    IsMinimalElem A ⟨0, hn⟩ := isMinimalElem_iff_zero_or_rowLeft_eq_zero.mpr (Or.inl rfl)
theorem isMaximalElem_last {n : ℕ} (hn : 1 ≤ n) (A : PosetMatrix n) :
    IsMaximalElem A ⟨n - 1, by omega⟩ :=
  isMaximalElem_iff_last_or_colBelow_eq_zero.mpr (Or.inl (by dsimp; omega))

/-- The `4 × 4` poset matrix `1 0 0 0; 1 1 0 0; 0 0 1 0; 1 0 1 1`, whose associated poset on
`Fin 4` has minimal elements `{0, 2}` (1-indexed `{1, 3}`) and maximal elements `{1, 3}`
(1-indexed `{2, 4}`). -/
@[expose] def example25Matrix : PosetMatrix 4 where
  toMatrix := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 | 1, 0 | 1, 1 | 2, 2 | 3, 0 | 3, 2 | 3, 3 => 1
    | _, _ => 0
  isPosetMatrix := by decide

theorem rowLeft_example25Matrix_two : rowLeft example25Matrix 2 = 0 := by decide
theorem colBelow_example25Matrix_one : colBelow example25Matrix 1 = 0 := by decide
theorem filter_isMinimalElem_example25Matrix :
    Finset.univ.filter (IsMinimalElem example25Matrix) = ({0, 2} : Finset (Fin 4)) := by decide
theorem isMinimalElem_example25Matrix_iff (i : Fin 4) :
    IsMinimalElem example25Matrix i ↔ i = 0 ∨ i = 2 := by fin_cases i <;> decide
theorem filter_isMaximalElem_example25Matrix :
    Finset.univ.filter (IsMaximalElem example25Matrix) = ({1, 3} : Finset (Fin 4)) := by decide
theorem isMaximalElem_example25Matrix_iff (i : Fin 4) :
    IsMaximalElem example25Matrix i ↔ i = 1 ∨ i = 3 := by fin_cases i <;> decide
theorem isConnectedPosetMatrix_example25Matrix : IsConnectedPosetMatrix example25Matrix := by
  decide

end Papers.arxiv_2401_06814
end
