module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Dhar, "Classification of Certain
   Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy", arXiv:2406.17833,
   https://arxiv.org/abs/2406.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17833.ActionRanks
import Mathlib.Data.Finset.Sort

/-!
# Enumeration and Cardinalities of 2-Dimensional Standard Regular Subalgebras

This module enumerates all 2-dimensional standard regular upper-triangular Lie subalgebras of
$\mathfrak{sl}(n, \mathbb C)$ into the 9 families ($A_1, A_2, A_3, B_1, B_2, B_3, B_4, C_1, C_2$)
and 11 finite subfamilies, computes their exact cardinalities, and establishes pairwise
non-conjugacy between the $A$-, $B$-, and $C$-types via `nilpotentDim`.

## Main declarations

* `algA1`, `algA2`, `algA3`, `algB`, `algC`: explicit generators for the three $A$-families,
  six $B$-subfamilies (grouped into $B_1, B_2, B_3, B_4$), and two $C$-families.
* `classA1`, `classA2`, `classA3`, `classB1`, `classB2`, `classB3`, `classB4`, `classC1`,
  `classC2`, and `finsetA1`–`finsetC2`: the 9 families and 11 explicit finite subfamilies.
* `isStdRegular_dim_two_iff`, `coe_finsetA1`–`coe_finsetC2`, `card_finsetA1`–`card_finsetC2`:
  complete enumeration and exact cardinalities of 2-dimensional standard regular subalgebras.
* `nilpotentDim_of_mem_typeA`, `nilpotentDim_of_mem_typeB`, `nilpotentDim_of_mem_typeC`,
  `not_isSLConjugate_typeA_typeB`, `not_isSLConjugate_typeA_typeC`,
  `not_isSLConjugate_typeB_typeC`: separation of $A$-, $B$-, and $C$-types.

## Source correspondence

Corresponds to Section 4.3 (`Classification of 2 Dimensional regular Algebras`: Theorem 1 and
Definition 1) of `arXiv:2406.17833`. The fine conjugacy classification within each type is proved
in `Papers.arxiv_2406_17833.DimTwoClass`.

## Formalization notes

* In `arXiv:2406.17833` Section 4.3, the formula $(n^4 - 2n^3 - n^2 + 2n)/8$ (which equals
  $\binom{\binom{n}{2}}{2}$) is stated for the count of $A_1$-type subalgebras; the exact count is
  $3 \binom{n}{4} = n(n-1)(n-2)(n-3)/8$.
* In the Definition of $A_1, \dots, C_2$ in Section 4.3, upper bounds for matrix indices are
  written as $n - 1$ instead of $n$ (and $l \neq k + 1$ is omitted in $C_1$); we use the exact
  upper-triangular index ranges matching the preceding enumeration theorem.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-! ### Part 1: The 9 families and 11 subfamilies -/

lemma isTransClosed_A1 {n : ℕ} {i j k l : Fin n} (hij : i < j) (hkl : k < l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    IsTransClosed ({(i, j), (k, l)} : Finset (Fin n × Fin n)) := by
  rw [isTransClosed_def]
  intro a b c hab hbc
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab hbc
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbc with ⟨hb1, _⟩ | ⟨hb1, _⟩
  · exact absurd hb1 (ne_of_lt hij).symm
  · exact absurd hb1 hjk
  · exact absurd hb1 hil.symm
  · exact absurd hb1 (ne_of_lt hkl).symm

lemma isTransClosed_A2 {n : ℕ} {i j l : Fin n} (hij : i < j) (hjl : j < l) :
    IsTransClosed ({(i, j), (i, l)} : Finset (Fin n × Fin n)) := by
  rw [isTransClosed_def]
  intro a b c hab hbc
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab hbc
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbc with ⟨hb1, _⟩ | ⟨hb1, _⟩
  · exact absurd hb1 (ne_of_lt hij).symm
  · exact absurd hb1 (ne_of_lt hij).symm
  · exact absurd hb1 (ne_of_lt (lt_trans hij hjl)).symm
  · exact absurd hb1 (ne_of_lt (lt_trans hij hjl)).symm

lemma isTransClosed_A3 {n : ℕ} {i k j : Fin n} (hik : i < k) (hkj : k < j) :
    IsTransClosed ({(i, j), (k, j)} : Finset (Fin n × Fin n)) := by
  rw [isTransClosed_def]
  intro a b c hab hbc
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab hbc
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbc with ⟨hb1, _⟩ | ⟨hb1, _⟩
  · exact absurd hb1 (ne_of_lt (lt_trans hik hkj)).symm
  · exact absurd hb1 (ne_of_lt hkj).symm
  · exact absurd hb1 (ne_of_lt (lt_trans hik hkj)).symm
  · exact absurd hb1 (ne_of_lt hkj).symm

lemma isTransClosed_singleton {n : ℕ} {i j : Fin n} (hij : i < j) :
    IsTransClosed ({(i, j)} : Finset (Fin n × Fin n)) := by
  rw [isTransClosed_def]
  intro a b c hab hbc
  simp only [Finset.mem_singleton, Prod.mk.injEq] at hab hbc
  exact absurd (hab.2.symm.trans hbc.1) (ne_of_lt hij).symm

lemma isTransClosed_empty (n : ℕ) :
    IsTransClosed (∅ : Finset (Fin n × Fin n)) := by
  rw [isTransClosed_def]
  intro _ _ _ h _
  simp at h

/-- Type $A_1$ subalgebra $\mathrm{span}\{E_{ij}, E_{kl}\}$ with $i < j$, $k < l$, and
`{i, j} ∩ {k, l} = ∅`. -/
def algA1 {n : ℕ} (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular {(i, j), (k, l)} (isTransClosed_A1 hij hkl hik hil hjk hjl) ∅

lemma algA1_def {n : ℕ} (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    algA1 i j k l hij hkl hik hil hjk hjl =
      mkStdRegular {(i, j), (k, l)} (isTransClosed_A1 hij hkl hik hil hjk hjl) ∅ := by rfl

/-- Type $A_2$ subalgebra $\mathrm{span}\{E_{ij}, E_{il}\}$ with $i < j < l$. -/
def algA2 {n : ℕ} (i j l : Fin n) (hij : i < j) (hjl : j < l) :
    LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular {(i, j), (i, l)} (isTransClosed_A2 hij hjl) ∅

lemma algA2_def {n : ℕ} (i j l : Fin n) (hij : i < j) (hjl : j < l) :
    algA2 i j l hij hjl = mkStdRegular {(i, j), (i, l)} (isTransClosed_A2 hij hjl) ∅ := by rfl

/-- Type $A_3$ subalgebra $\mathrm{span}\{E_{ij}, E_{kj}\}$ with $i < k < j$. -/
def algA3 {n : ℕ} (i k j : Fin n) (hik : i < k) (hkj : k < j) :
    LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular {(i, j), (k, j)} (isTransClosed_A3 hik hkj) ∅

lemma algA3_def {n : ℕ} (i k j : Fin n) (hik : i < k) (hkj : k < j) :
    algA3 i k j hik hkj = mkStdRegular {(i, j), (k, j)} (isTransClosed_A3 hik hkj) ∅ := by rfl

/-- Mixed type $B$ subalgebra $\mathrm{span}\{E_{ij}, H_k\}$ with $i < j$. -/
def algB {n : ℕ} (i j : Fin n) (hij : i < j) (k : Fin (n - 1)) :
    LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular {(i, j)} (isTransClosed_singleton hij) {k}

lemma algB_def {n : ℕ} (i j : Fin n) (hij : i < j) (k : Fin (n - 1)) :
    algB i j hij k = mkStdRegular {(i, j)} (isTransClosed_singleton hij) {k} := by rfl

/-- Purely diagonal type $C$ subalgebra $\mathrm{span}\{H_k, H_l\}$. -/
def algC {n : ℕ} (k l : Fin (n - 1)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular ∅ (isTransClosed_empty n) {k, l}

lemma algC_def {n : ℕ} (k l : Fin (n - 1)) :
    algC k l = mkStdRegular ∅ (isTransClosed_empty n) {k, l} := by rfl

lemma algA1_subset {n : ℕ} {i j k l : Fin n} (hij : i < j) (hkl : k < l) :
    ({(i, j), (k, l)} : Finset (Fin n × Fin n)) ⊆ upperPairs n := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> simp [hij, hkl]

lemma algA2_subset {n : ℕ} {i j l : Fin n} (hij : i < j) (hjl : j < l) :
    ({(i, j), (i, l)} : Finset (Fin n × Fin n)) ⊆ upperPairs n := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> simp [hij, lt_trans hij hjl]

lemma algA3_subset {n : ℕ} {i k j : Fin n} (hik : i < k) (hkj : k < j) :
    ({(i, j), (k, j)} : Finset (Fin n × Fin n)) ⊆ upperPairs n := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> simp [lt_trans hik hkj, hkj]

lemma algB_subset {n : ℕ} {i j : Fin n} (hij : i < j) :
    ({(i, j)} : Finset (Fin n × Fin n)) ⊆ upperPairs n := by
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp; simp [hij]

private lemma card_pair_of_ne {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ({a, b} : Finset α).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]

/-- Class $A_1$: $\mathrm{span}\{E_{ij}, E_{kl}\}$ with $i < j$, $k < l$, and four distinct
indices. -/
def classA1 (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ (i j k l : Fin n) (hij : i < j) (hkl : k < l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l),
    L = algA1 i j k l hij hkl hik hil hjk hjl}

@[simp]
lemma mem_classA1_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classA1 n ↔ ∃ (i j k l : Fin n) (hij : i < j) (hkl : k < l)
      (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l),
      L = algA1 i j k l hij hkl hik hil hjk hjl := by rfl

/-- Class $A_2$: $\mathrm{span}\{E_{ij}, E_{il}\}$ with $i < j < l$. -/
def classA2 (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ (i j l : Fin n) (hij : i < j) (hjl : j < l), L = algA2 i j l hij hjl}

@[simp]
lemma mem_classA2_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classA2 n ↔ ∃ (i j l : Fin n) (hij : i < j) (hjl : j < l),
      L = algA2 i j l hij hjl := by rfl

/-- Class $A_3$: $\mathrm{span}\{E_{ij}, E_{kj}\}$ with $i < k < j$. -/
def classA3 (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ (i k j : Fin n) (hik : i < k) (hkj : k < j), L = algA3 i k j hik hkj}

@[simp]
lemma mem_classA3_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classA3 n ↔ ∃ (i k j : Fin n) (hik : i < k) (hkj : k < j),
      L = algA3 i k j hik hkj := by rfl

/-- Class $B_1$: $\mathrm{span}\{E_{ij}, H_k\}$ with $i < j$ and $i, j \notin \{k, k + 1\}$. -/
def classB1 (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ (i j : Fin n) (hij : i < j) (k : Fin (n - 1)),
    i ≠ idxCast k ∧ i ≠ idxSucc k ∧ j ≠ idxCast k ∧ j ≠ idxSucc k ∧ L = algB i j hij k}

@[simp]
lemma mem_classB1_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classB1 n ↔ ∃ (i j : Fin n) (hij : i < j) (k : Fin (n - 1)),
      i ≠ idxCast k ∧ i ≠ idxSucc k ∧ j ≠ idxCast k ∧ j ≠ idxSucc k ∧
        L = algB i j hij k := by rfl

/-- Subfamily $B_{2a}$: $\mathrm{span}\{E_{i, j}, H_i\}$ with $i + 1 < j$. -/
def classB2a (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ (k : Fin (n - 1)) (j : Fin n) (hkj : idxSucc k < j),
    L = algB (idxCast k) j (lt_trans (idxCast_lt_idxSucc k) hkj) k}

@[simp]
lemma mem_classB2a_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classB2a n ↔ ∃ (k : Fin (n - 1)) (j : Fin n) (hkj : idxSucc k < j),
      L = algB (idxCast k) j (lt_trans (idxCast_lt_idxSucc k) hkj) k := by rfl

/-- Subfamily $B_{2b}$: $\mathrm{span}\{E_{i+1, j}, H_i\}$ with $i + 1 < j$. -/
def classB2b (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ (k : Fin (n - 1)) (j : Fin n) (hkj : idxSucc k < j),
    L = algB (idxSucc k) j hkj k}

@[simp]
lemma mem_classB2b_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classB2b n ↔ ∃ (k : Fin (n - 1)) (j : Fin n) (hkj : idxSucc k < j),
      L = algB (idxSucc k) j hkj k := by rfl

/-- Class $B_2 = B_{2a} \cup B_{2b}$. -/
def classB2 (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  classB2a n ∪ classB2b n

@[simp]
lemma mem_classB2_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classB2 n ↔ L ∈ classB2a n ∨ L ∈ classB2b n := by rfl

lemma classB2_eq_union (n : ℕ) : classB2 n = classB2a n ∪ classB2b n := by rfl

/-- Class $B_3$: $\mathrm{span}\{E_{i, i+1}, H_i\}$. -/
def classB3 (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ k : Fin (n - 1), L = algB (idxCast k) (idxSucc k) (idxCast_lt_idxSucc k) k}

@[simp]
lemma mem_classB3_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classB3 n ↔
      ∃ k : Fin (n - 1), L = algB (idxCast k) (idxSucc k) (idxCast_lt_idxSucc k) k := by rfl

/-- Subfamily $B_{4a}$: $\mathrm{span}\{E_{i, k}, H_k\}$ with $i < k$. -/
def classB4a (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ (i : Fin n) (k : Fin (n - 1)) (hik : i < idxCast k),
    L = algB i (idxCast k) hik k}

@[simp]
lemma mem_classB4a_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classB4a n ↔ ∃ (i : Fin n) (k : Fin (n - 1)) (hik : i < idxCast k),
      L = algB i (idxCast k) hik k := by rfl

/-- Subfamily $B_{4b}$: $\mathrm{span}\{E_{i, k+1}, H_k\}$ with $i < k$. -/
def classB4b (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ (i : Fin n) (k : Fin (n - 1)) (hik : i < idxCast k),
    L = algB i (idxSucc k) (lt_trans hik (idxCast_lt_idxSucc k)) k}

@[simp]
lemma mem_classB4b_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classB4b n ↔ ∃ (i : Fin n) (k : Fin (n - 1)) (hik : i < idxCast k),
      L = algB i (idxSucc k) (lt_trans hik (idxCast_lt_idxSucc k)) k := by rfl

/-- Class $B_4 = B_{4a} \cup B_{4b}$. -/
def classB4 (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  classB4a n ∪ classB4b n

@[simp]
lemma mem_classB4_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classB4 n ↔ L ∈ classB4a n ∨ L ∈ classB4b n := by rfl

lemma classB4_eq_union (n : ℕ) : classB4 n = classB4a n ∪ classB4b n := by rfl

/-- Class $C_1$: $\mathrm{span}\{H_k, H_l\}$ with non-adjacent indices $k + 1 < l$. -/
def classC1 (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ k l : Fin (n - 1), k.val + 1 < l.val ∧ L = algC k l}

@[simp]
lemma mem_classC1_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classC1 n ↔ ∃ k l : Fin (n - 1), k.val + 1 < l.val ∧ L = algC k l := by rfl

/-- Class $C_2$: $\mathrm{span}\{H_k, H_{k+1}\}$ with adjacent indices. -/
def classC2 (n : ℕ) : Set (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
  {L | ∃ k l : Fin (n - 1), l.val = k.val + 1 ∧ L = algC k l}

@[simp]
lemma mem_classC2_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ classC2 n ↔ ∃ k l : Fin (n - 1), l.val = k.val + 1 ∧ L = algC k l := by rfl

/-! ### Part 2: Complete enumeration and exact Finset counts -/

private lemma isStdRegular_and_finrank_algB {n : ℕ} {i j : Fin n} (hij : i < j) (k : Fin (n - 1)) :
    IsStdRegular (algB i j hij k) ∧ Module.finrank ℂ (algB i j hij k) = 2 := by
  have hsub := algB_subset hij
  rw [isStdRegular_def]
  refine ⟨⟨{(i, j)}, hsub, isTransClosed_singleton hij, {k}, rfl⟩, ?_⟩
  rw [algB_def, finrank_mkStdRegular _ hsub _ {k}, Finset.card_singleton, Finset.card_singleton]

private lemma isStdRegular_and_finrank_algC {n : ℕ} {k l : Fin (n - 1)} (hne : k ≠ l) :
    IsStdRegular (algC k l) ∧ Module.finrank ℂ (algC k l) = 2 := by
  rw [isStdRegular_def]
  refine ⟨⟨∅, Finset.empty_subset _, isTransClosed_empty n, {k, l}, rfl⟩, ?_⟩
  rw [algC_def, finrank_mkStdRegular ∅ (Finset.empty_subset _) _ {k, l},
    Finset.card_empty, zero_add, card_pair_of_ne hne]

private lemma isStdRegular_and_finrank_two_of_mem {n : ℕ}
    {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n ∪ classA2 n ∪ classA3 n ∪ classB1 n ∪ classB2 n ∪ classB3 n ∪
      classB4 n ∪ classC1 n ∪ classC2 n) :
    IsStdRegular L ∧ Module.finrank ℂ L = 2 := by
  rcases hL with (((((((h | h) | h) | h) | (h | h)) | h) | (h | h)) | h) | h
  · obtain ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl, rfl⟩ := h
    have hsub := algA1_subset hij hkl
    have hne : (i, j) ≠ (k, l) := fun heq ↦ hik (congrArg Prod.fst heq)
    rw [isStdRegular_def]
    refine ⟨⟨{(i, j), (k, l)}, hsub, isTransClosed_A1 hij hkl hik hil hjk hjl, ∅, rfl⟩, ?_⟩
    rw [algA1_def, finrank_mkStdRegular _ hsub _ ∅, card_pair_of_ne hne, Finset.card_empty]
  · obtain ⟨i, j, l, hij, hjl, rfl⟩ := h
    have hsub := algA2_subset hij hjl
    have hne : (i, j) ≠ (i, l) := fun heq ↦ (ne_of_lt hjl) (congrArg Prod.snd heq)
    rw [isStdRegular_def]
    refine ⟨⟨{(i, j), (i, l)}, hsub, isTransClosed_A2 hij hjl, ∅, rfl⟩, ?_⟩
    rw [algA2_def, finrank_mkStdRegular _ hsub _ ∅, card_pair_of_ne hne, Finset.card_empty]
  · obtain ⟨i, k, j, hik, hkj, rfl⟩ := h
    have hsub := algA3_subset hik hkj
    have hne : (i, j) ≠ (k, j) := fun heq ↦ (ne_of_lt hik) (congrArg Prod.fst heq)
    rw [isStdRegular_def]
    refine ⟨⟨{(i, j), (k, j)}, hsub, isTransClosed_A3 hik hkj, ∅, rfl⟩, ?_⟩
    rw [algA3_def, finrank_mkStdRegular _ hsub _ ∅, card_pair_of_ne hne, Finset.card_empty]
  · obtain ⟨_, _, hij, k, _, _, _, _, rfl⟩ := h; exact isStdRegular_and_finrank_algB hij k
  · obtain ⟨k, _, _, rfl⟩ := h; exact isStdRegular_and_finrank_algB _ k
  · obtain ⟨k, _, hkj, rfl⟩ := h; exact isStdRegular_and_finrank_algB hkj k
  · obtain ⟨k, rfl⟩ := h; exact isStdRegular_and_finrank_algB _ k
  · obtain ⟨_, k, hik, rfl⟩ := h; exact isStdRegular_and_finrank_algB hik k
  · obtain ⟨_, k, _, rfl⟩ := h; exact isStdRegular_and_finrank_algB _ k
  · obtain ⟨_, _, hkl, rfl⟩ := h
    exact isStdRegular_and_finrank_algC (by intro h; rw [h] at hkl; omega)
  · obtain ⟨_, _, hkl, rfl⟩ := h
    exact isStdRegular_and_finrank_algC (by intro h; rw [h] at hkl; omega)

/-- Complete enumeration (Theorem 1 of Section 4.3): a standard regular subalgebra has dimension
2 if and only if it belongs to one of the 9 families `classA1`–`classC2`. -/
theorem isStdRegular_dim_two_iff {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    IsStdRegular L ∧ Module.finrank ℂ L = 2 ↔
      L ∈ classA1 n ∪ classA2 n ∪ classA3 n ∪ classB1 n ∪ classB2 n ∪ classB3 n ∪
        classB4 n ∪ classC1 n ∪ classC2 n := by
  constructor
  · rintro ⟨hreg, hdim⟩
    rw [isStdRegular_def] at hreg
    obtain ⟨SE, hSE, hc, SH, rfl⟩ := hreg
    rw [finrank_mkStdRegular SE hSE hc SH] at hdim
    have hsplit : (SE.card = 2 ∧ SH.card = 0) ∨ (SE.card = 1 ∧ SH.card = 1) ∨
        (SE.card = 0 ∧ SH.card = 2) := by omega
    rcases hsplit with ⟨hSEc, hSHc⟩ | ⟨hSEc, hSHc⟩ | ⟨hSEc, hSHc⟩
    · rw [Finset.card_eq_zero] at hSHc
      subst hSHc
      obtain ⟨⟨i, j⟩, ⟨k, l⟩, hne, hSEeq⟩ := Finset.card_eq_two.mp hSEc
      subst hSEeq
      have hij : i < j := mem_upperPairs_iff.mp (hSE (Finset.mem_insert_self _ _))
      have hkl : k < l :=
        mem_upperPairs_iff.mp (hSE (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hjk : j ≠ k := by
        intro heq; subst heq
        have hmem := (isTransClosed_def _).mp hc i j l
          (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, hjl⟩ | ⟨hij', _⟩
        · exact (ne_of_lt hkl) hjl.symm
        · exact (ne_of_lt hij) hij'
      have hil : i ≠ l := by
        intro heq; subst heq
        have hmem := (isTransClosed_def _).mp hc k i j
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _)
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨hki, _⟩ | ⟨_, hij'⟩
        · exact (ne_of_lt hkl) hki
        · exact (ne_of_lt hij) hij'.symm
      by_cases hik : i = k
      · subst hik
        have hjl : j ≠ l := fun h ↦ hne (Prod.ext rfl h)
        rcases lt_or_gt_of_ne hjl with hlt | hlt
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
            ⟨i, j, l, hij, hlt, rfl⟩
        · refine Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
            ⟨i, l, j, hkl, hlt, ?_⟩
          rw [algA2_def]
          exact (mkStdRegular_eq_iff hSE (algA2_subset hkl hlt)).mpr
            ⟨Finset.pair_comm _ _, rfl⟩
      · by_cases hjl : j = l
        · subst hjl
          rcases lt_or_gt_of_ne hik with hlt | hlt
          · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
              ⟨i, k, j, hlt, hkl, rfl⟩
          · refine Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
              ⟨k, i, j, hlt, hij, ?_⟩
            rw [algA3_def]
            exact (mkStdRegular_eq_iff hSE (algA3_subset hlt hij)).mpr
              ⟨Finset.pair_comm _ _, rfl⟩
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl
            ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl, rfl⟩
    · obtain ⟨⟨i, j⟩, hSEeq⟩ := Finset.card_eq_one.mp hSEc
      obtain ⟨k, hSHeq⟩ := Finset.card_eq_one.mp hSHc
      subst hSEeq hSHeq
      have hij : i < j := mem_upperPairs_iff.mp (hSE (Finset.mem_singleton_self _))
      by_cases hic : i = idxCast k
      · subst hic
        by_cases hjs : j = idxSucc k
        · subst hjs
          exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨k, rfl⟩
        · have hsucc_lt : idxSucc k < j := by
            rw [Fin.lt_def] at hij ⊢
            simp only [idxCast_val, idxSucc_val] at hij ⊢
            have hne : j.val ≠ k.val + 1 := fun h ↦ hjs (Fin.ext (by simp [h]))
            omega
          exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inl ⟨k, j, hsucc_lt, rfl⟩
      · by_cases his : i = idxSucc k
        · subst his
          exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr ⟨k, j, hij, rfl⟩
        · by_cases hjc : j = idxCast k
          · subst hjc
            exact Or.inl <| Or.inl <| Or.inr <| Or.inl ⟨i, k, hij, rfl⟩
          · by_cases hjs : j = idxSucc k
            · subst hjs
              have hlt_cast : i < idxCast k := by
                rw [Fin.lt_def] at hij ⊢
                simp only [idxCast_val, idxSucc_val] at hij ⊢
                have hne : i.val ≠ k.val := fun h ↦ hic (Fin.ext (by simp [h]))
                omega
              exact Or.inl <| Or.inl <| Or.inr <| Or.inr ⟨i, k, hlt_cast, rfl⟩
            · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
                ⟨i, j, hij, k, hic, his, hjc, hjs, rfl⟩
    · rw [Finset.card_eq_zero] at hSEc
      subst hSEc
      obtain ⟨k, l, hne, hSHeq⟩ := Finset.card_eq_two.mp hSHc
      subst hSHeq
      rcases lt_or_gt_of_ne hne with hkl | hlk
      · have hval : k.val < l.val := hkl
        by_cases hstep : k.val + 1 < l.val
        · exact Or.inl <| Or.inr ⟨k, l, hstep, rfl⟩
        · have hadj : l.val = k.val + 1 := by omega
          exact Or.inr ⟨k, l, hadj, rfl⟩
      · have hval : l.val < k.val := hlk
        have hpair : ({k, l} : Finset (Fin (n - 1))) = {l, k} := Finset.pair_comm k l
        by_cases hstep : l.val + 1 < k.val
        · refine Or.inl <| Or.inr ⟨l, k, hstep, ?_⟩
          rw [algC_def]
          exact (mkStdRegular_eq_iff (Finset.empty_subset _) (Finset.empty_subset _)).mpr
            ⟨rfl, hpair⟩
        · have hadj : k.val = l.val + 1 := by omega
          refine Or.inr ⟨l, k, hadj, ?_⟩
          rw [algC_def]
          exact (mkStdRegular_eq_iff (Finset.empty_subset _) (Finset.empty_subset _)).mpr
            ⟨rfl, hpair⟩
  · exact isStdRegular_and_finrank_two_of_mem

/-! ### Exact finite sets and cardinality formulas (Theorem 1 of Section 4.3) -/

private lemma finset_pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h1, _⟩
    rcases h1 (Or.inl rfl) with rfl | rfl
    · rcases h1 (Or.inr rfl) with hba | rfl
      · exact absurd hba.symm hab
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases h1 (Or.inr rfl) with rfl | hbd
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd hbd hab.symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
    · refine ⟨?_, ?_⟩ <;> rintro x (rfl | rfl) <;> simp

private lemma algA1_eq_iff {n : ℕ} {i j k l : Fin n} (hij : i < j) (hkl : k < l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    {i' j' k' l' : Fin n} (hij' : i' < j') (hkl' : k' < l')
    (hik' : i' ≠ k') (hil' : i' ≠ l') (hjk' : j' ≠ k') (hjl' : j' ≠ l') :
    algA1 i j k l hij hkl hik hil hjk hjl =
      algA1 i' j' k' l' hij' hkl' hik' hil' hjk' hjl' ↔
      ((i = i' ∧ j = j' ∧ k = k' ∧ l = l') ∨ (i = k' ∧ j = l' ∧ k = i' ∧ l = j')) := by
  have h1 : (i, j) ≠ (k, l) := fun h ↦ hik (congrArg Prod.fst h)
  have h2 : (i', j') ≠ (k', l') := fun h ↦ hik' (congrArg Prod.fst h)
  rw [algA1_def, algA1_def, mkStdRegular_eq_iff (algA1_subset hij hkl) (algA1_subset hij' hkl'),
    finset_pair_eq_pair_iff h1 h2]
  simp only [Prod.mk.injEq, and_true, and_assoc]

private lemma algA2_eq_iff {n : ℕ} {i j l i' j' l' : Fin n}
    (hij : i < j) (hjl : j < l) (hij' : i' < j') (hjl' : j' < l') :
    algA2 i j l hij hjl = algA2 i' j' l' hij' hjl' ↔ (i = i' ∧ j = j' ∧ l = l') := by
  have h1 : (i, j) ≠ (i, l) := fun h ↦ hjl.ne (congrArg Prod.snd h)
  have h2 : (i', j') ≠ (i', l') := fun h ↦ hjl'.ne (congrArg Prod.snd h)
  rw [algA2_def, algA2_def, mkStdRegular_eq_iff (algA2_subset hij hjl) (algA2_subset hij' hjl'),
    finset_pair_eq_pair_iff h1 h2]
  simp only [Prod.mk.injEq, and_true]
  constructor
  · rintro (⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩)
    · exact ⟨rfl, rfl, rfl⟩
    · exact absurd (lt_trans hjl hjl') (lt_irrefl _)
  · rintro ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private lemma algA3_eq_iff {n : ℕ} {i k j i' k' j' : Fin n}
    (hik : i < k) (hkj : k < j) (hik' : i' < k') (hkj' : k' < j') :
    algA3 i k j hik hkj = algA3 i' k' j' hik' hkj' ↔ (i = i' ∧ k = k' ∧ j = j') := by
  have h1 : (i, j) ≠ (k, j) := fun h ↦ hik.ne (congrArg Prod.fst h)
  have h2 : (i', j') ≠ (k', j') := fun h ↦ hik'.ne (congrArg Prod.fst h)
  rw [algA3_def, algA3_def, mkStdRegular_eq_iff (algA3_subset hik hkj) (algA3_subset hik' hkj'),
    finset_pair_eq_pair_iff h1 h2]
  simp only [Prod.mk.injEq, and_true]
  constructor
  · rintro (⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩)
    · exact ⟨rfl, rfl, rfl⟩
    · exact absurd (lt_trans hik hik') (lt_irrefl _)
  · rintro ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private lemma algB_eq_iff {n : ℕ} {i j i' j' : Fin n} (hij : i < j) (hij' : i' < j')
    {k k' : Fin (n - 1)} :
    algB i j hij k = algB i' j' hij' k' ↔ (i = i' ∧ j = j' ∧ k = k') := by
  rw [algB_def, algB_def, mkStdRegular_eq_iff (algB_subset hij) (algB_subset hij')]
  simp only [Finset.singleton_inj, Prod.mk.injEq, and_assoc]

private lemma algC_eq_iff {n : ℕ} {k l k' l' : Fin (n - 1)} (hkl : k < l) (hkl' : k' < l') :
    algC k l = algC k' l' ↔ (k = k' ∧ l = l') := by
  rw [algC_def, algC_def, mkStdRegular_eq_iff (Finset.empty_subset _) (Finset.empty_subset _),
    finset_pair_eq_pair_iff hkl.ne hkl'.ne]
  simp only [true_and]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd (lt_trans hkl hkl') (lt_irrefl _)
  · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩

private lemma mem_iff_exists_orderEmbOfFin {m k : ℕ} {s : Finset (Fin m)} (hc : s.card = k)
    (x : Fin m) : x ∈ s ↔ ∃ t : Fin k, s.orderEmbOfFin hc t = x := by
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin s hc, Set.mem_range]

private lemma finset_eq_of_orderEmbOfFin_two {m : ℕ} {s : Finset (Fin m)} (hc : s.card = 2) :
    s = {s.orderEmbOfFin hc 0, s.orderEmbOfFin hc 1} := by
  ext x; rw [mem_iff_exists_orderEmbOfFin hc]
  simp only [Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton, eq_comm]

private lemma finset_eq_of_orderEmbOfFin_three {m : ℕ} {s : Finset (Fin m)} (hc : s.card = 3) :
    s = {s.orderEmbOfFin hc 0, s.orderEmbOfFin hc 1, s.orderEmbOfFin hc 2} := by
  ext x; rw [mem_iff_exists_orderEmbOfFin hc]
  constructor
  · rintro ⟨t, rfl⟩; fin_cases t <;> simp
  · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private lemma finset_eq_of_orderEmbOfFin_four {m : ℕ} {s : Finset (Fin m)} (hc : s.card = 4) :
    s = {s.orderEmbOfFin hc 0, s.orderEmbOfFin hc 1, s.orderEmbOfFin hc 2,
      s.orderEmbOfFin hc 3} := by
  ext x; rw [mem_iff_exists_orderEmbOfFin hc]
  constructor
  · rintro ⟨t, rfl⟩; fin_cases t <;> simp
  · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private lemma orderEmbOfFin_two_eq {m : ℕ} {s : Finset (Fin m)} {a b : Fin m}
    (hab : a < b) (hs : s = {a, b}) (hc : s.card = 2) :
    s.orderEmbOfFin hc 0 = a ∧ s.orderEmbOfFin hc 1 = b := by
  let f := s.orderEmbOfFin hc
  have hlt : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 2) < 1)
  have h0 : f 0 ∈ ({a, b} : Finset (Fin m)) := hs ▸ Finset.orderEmbOfFin_mem s hc 0
  have h1 : f 1 ∈ ({a, b} : Finset (Fin m)) := hs ▸ Finset.orderEmbOfFin_mem s hc 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact ⟨h0, by omega⟩
  · exact ⟨h0, h1⟩
  · omega
  · omega

private lemma orderEmbOfFin_three_eq {m : ℕ} {s : Finset (Fin m)} {a b c : Fin m}
    (hab : a < b) (hbc : b < c) (hs : s = {a, b, c}) (hc : s.card = 3) :
    s.orderEmbOfFin hc 0 = a ∧ s.orderEmbOfFin hc 1 = b ∧ s.orderEmbOfFin hc 2 = c := by
  let f := s.orderEmbOfFin hc
  have h01 : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : f 1 < f 2 := f.strictMono (by decide : (1 : Fin 3) < 2)
  have h0 : f 0 ∈ ({a, b, c} : Finset (Fin m)) := hs ▸ Finset.orderEmbOfFin_mem s hc 0
  have h1 : f 1 ∈ ({a, b, c} : Finset (Fin m)) := hs ▸ Finset.orderEmbOfFin_mem s hc 1
  have h2 : f 2 ∈ ({a, b, c} : Finset (Fin m)) := hs ▸ Finset.orderEmbOfFin_mem s hc 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    first | exact ⟨h0, h1, h2⟩ | omega

private lemma card_filter_lt_idxCast {n : ℕ} (k : Fin (n - 1)) :
    ((Finset.univ : Finset (Fin n)).filter fun i ↦ i < idxCast k).card = k.val := by
  have hbij :
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ i < idxCast k).card =
        (Finset.range k.val).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, idxCast_val] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [Fin.lt_def, idxCast_val]
      exact hm
  rw [hbij, Finset.card_range]

private lemma card_filter_idxSucc_lt {n : ℕ} (k : Fin (n - 1)) :
    ((Finset.univ : Finset (Fin n)).filter fun j ↦ idxSucc k < j).card = n - 2 - k.val := by
  have hbij :
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ idxSucc k < j).card =
        (Finset.range (n - 2 - k.val)).card := by
    refine Finset.card_bij (fun j _ ↦ j.val - (k.val + 2)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, idxSucc_val] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, idxSucc_val] at hj₁ hj₂
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m + k.val + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by dsimp; omega⟩
      rw [Fin.lt_def, idxSucc_val]
      dsimp
      omega
  rw [hbij, Finset.card_range]

private lemma sum_fin_val (m : ℕ) : (∑ k : Fin m, k.val) = m.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ x), Finset.sum_range_id, Nat.choose_two_right]

private lemma sum_fin_rev_val (n : ℕ) :
    (∑ k : Fin (n - 1), (n - 2 - k.val)) = (n - 1).choose 2 := by
  have hterm : ∀ k : Fin (n - 1), n - 2 - k.val = (Fin.rev k).val := by
    intro k
    rw [Fin.val_rev]
    omega
  simp_rw [hterm]
  have hcomp : (∑ k : Fin (n - 1), (Fin.rev k).val) = ∑ k : Fin (n - 1), k.val :=
    Equiv.sum_comp Fin.revPerm (fun k : Fin (n - 1) ↦ k.val)
  rw [hcomp, sum_fin_val]

private def mkAlgA1 {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 4) (t : Fin 3) :
    LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  let f := s.orderEmbOfFin hs
  let a := f 0; let b := f 1; let c := f 2; let d := f 3
  have hab : a < b := f.strictMono (by decide : (0 : Fin 4) < 1)
  have hac : a < c := f.strictMono (by decide : (0 : Fin 4) < 2)
  have had : a < d := f.strictMono (by decide : (0 : Fin 4) < 3)
  have hbc : b < c := f.strictMono (by decide : (1 : Fin 4) < 2)
  have hbd : b < d := f.strictMono (by decide : (1 : Fin 4) < 3)
  have hcd : c < d := f.strictMono (by decide : (2 : Fin 4) < 3)
  match t with
  | 0 => algA1 a b c d hab hcd hac.ne had.ne hbc.ne hbd.ne
  | 1 => algA1 a c b d hac hbd hab.ne had.ne hbc.ne.symm hcd.ne
  | 2 => algA1 a d b c had hbc hab.ne hac.ne hbd.ne.symm hcd.ne.symm

/-- Explicit `Finset` of all $A_1$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetA1 (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (((Finset.univ : Finset (Fin n)).powersetCard 4).attach ×ˢ
      (Finset.univ : Finset (Fin 3))).image fun p ↦
    mkAlgA1 p.1.1 (Finset.mem_powersetCard.mp p.1.2).2 p.2

/-- Explicit `Finset` of all $A_2$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetA2 (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (((Finset.univ : Finset (Fin n)).powersetCard 3).attach).image fun ⟨s, hs⟩ ↦
    let f := s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2
    algA2 (f 0) (f 1) (f 2)
      (f.strictMono (by decide : (0 : Fin 3) < 1))
      (f.strictMono (by decide : (1 : Fin 3) < 2))

/-- Explicit `Finset` of all $A_3$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetA3 (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (((Finset.univ : Finset (Fin n)).powersetCard 3).attach).image fun ⟨s, hs⟩ ↦
    let f := s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2
    algA3 (f 0) (f 1) (f 2)
      (f.strictMono (by decide : (0 : Fin 3) < 1))
      (f.strictMono (by decide : (1 : Fin 3) < 2))

/-- Explicit `Finset` of all $B_1$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetB1 (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (Finset.univ : Finset (Fin (n - 1))).biUnion fun k ↦
    (((Finset.univ : Finset (Fin n)) \ {idxCast k, idxSucc k}).powersetCard 2).attach.image
      fun ⟨s, hs⟩ ↦
        let f := s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2
        algB (f 0) (f 1) (f.strictMono (by decide : (0 : Fin 2) < 1)) k

/-- Explicit `Finset` of all $B_{2a}$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetB2a (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (Finset.univ : Finset (Fin (n - 1))).biUnion fun k ↦
    ((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ idxSucc k < j).attach.image
      fun ⟨j, hj⟩ ↦
        have hj' : idxSucc k < j :=
          (Finset.mem_filter (p := fun x : Fin n ↦ idxSucc k < x).mp hj).2
        algB (idxCast k) j (lt_trans (idxCast_lt_idxSucc k) hj') k

/-- Explicit `Finset` of all $B_{2b}$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetB2b (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (Finset.univ : Finset (Fin (n - 1))).biUnion fun k ↦
    ((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ idxSucc k < j).attach.image
      fun ⟨j, hj⟩ ↦
        have hj' : idxSucc k < j :=
          (Finset.mem_filter (p := fun x : Fin n ↦ idxSucc k < x).mp hj).2
        algB (idxSucc k) j hj' k

/-- Explicit `Finset` of all $B_2$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetB2 (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact finsetB2a n ∪ finsetB2b n

/-- Explicit `Finset` of all $B_3$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetB3 (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (Finset.univ : Finset (Fin (n - 1))).image fun k ↦
    algB (idxCast k) (idxSucc k) (idxCast_lt_idxSucc k) k

/-- Explicit `Finset` of all $B_{4a}$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetB4a (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (Finset.univ : Finset (Fin (n - 1))).biUnion fun k ↦
    ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ i < idxCast k).attach.image
      fun ⟨i, hi⟩ ↦
        have hi' : i < idxCast k :=
          (Finset.mem_filter (p := fun x : Fin n ↦ x < idxCast k).mp hi).2
        algB i (idxCast k) hi' k

/-- Explicit `Finset` of all $B_{4b}$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetB4b (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (Finset.univ : Finset (Fin (n - 1))).biUnion fun k ↦
    ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ i < idxCast k).attach.image
      fun ⟨i, hi⟩ ↦
        have hi' : i < idxCast k :=
          (Finset.mem_filter (p := fun x : Fin n ↦ x < idxCast k).mp hi).2
        algB i (idxSucc k) (lt_trans hi' (idxCast_lt_idxSucc k)) k

/-- Explicit `Finset` of all $B_4$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetB4 (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact finsetB4a n ∪ finsetB4b n

/-- Explicit `Finset` of all $C_1$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetC1 (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact ((Finset.univ : Finset (Fin (n - 2))).powersetCard 2).attach.image fun ⟨s, hs⟩ ↦
    let f := s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2
    let k : Fin (n - 1) := ⟨(f 0).val, by omega⟩
    let l : Fin (n - 1) := ⟨(f 1).val + 1, by omega⟩
    algC k l

/-- Explicit `Finset` of all $C_2$-type 2-dimensional subalgebras in
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetC2 (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (Finset.univ : Finset (Fin (n - 2))).image fun k ↦
    let k' : Fin (n - 1) := ⟨k.val, by omega⟩
    let l' : Fin (n - 1) := ⟨k.val + 1, by omega⟩
    algC k' l'

private lemma algA1_match_ordered {n : ℕ} {i j k l : Fin n} (hij : i < j) (hkl : k < l)
    (hik : i < k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ∃ (s : Finset (Fin n)) (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard 4) (t : Fin 3),
      mkAlgA1 s (Finset.mem_powersetCard.mp hs).2 t =
        algA1 i j k l hij hkl hik.ne hil hjk hjl := by
  let s : Finset (Fin n) := {i, j, k, l}
  have hs4 : s.card = 4 := by
    have h1 : i ∉ ({j, k, l} : Finset (Fin n)) := by simp [hij.ne, hik.ne, hil]
    have h2 : j ∉ ({k, l} : Finset (Fin n)) := by simp [hjk, hjl]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, card_pair_of_ne hkl.ne]
  have hs_mem : s ∈ (Finset.univ : Finset (Fin n)).powersetCard 4 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs4⟩
  let f := s.orderEmbOfFin hs4
  let a := f 0; let b := f 1; let c := f 2; let d := f 3
  have hab : a < b := f.strictMono (by decide : (0 : Fin 4) < 1)
  have hbc : b < c := f.strictMono (by decide : (1 : Fin 4) < 2)
  have hcd : c < d := f.strictMono (by decide : (2 : Fin 4) < 3)
  have hs_eq : s = {a, b, c, d} := finset_eq_of_orderEmbOfFin_four hs4
  have hmem : ∀ x : Fin n, x ∈ s → x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x hx; rw [hs_eq] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have ha_mem : a ∈ s := Finset.orderEmbOfFin_mem s hs4 0
  have ha_eq : a = i := by
    have hi_mem := hmem i (by simp [s])
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ha_mem
    rcases hi_mem with h | h | h | h <;> rcases ha_mem with h' | h' | h' | h' <;> omega
  have hj_mem := hmem j (by simp [s])
  have hk_mem := hmem k (by simp [s])
  have hl_mem := hmem l (by simp [s])
  rcases hj_mem with hj | hj | hj | hj
  · omega
  · have hkc : k = c ∧ l = d := by
      rcases hk_mem with hk | hk | hk | hk <;> rcases hl_mem with hl | hl | hl | hl <;>
        first | exact ⟨hk, hl⟩ | omega
    refine ⟨s, hs_mem, 0, ?_⟩
    dsimp only [mkAlgA1]
    exact (algA1_eq_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr
      (Or.inl ⟨ha_eq, hj.symm, hkc.1.symm, hkc.2.symm⟩)
  · have hkb : k = b ∧ l = d := by
      rcases hk_mem with hk | hk | hk | hk <;> rcases hl_mem with hl | hl | hl | hl <;>
        first | exact ⟨hk, hl⟩ | omega
    refine ⟨s, hs_mem, 1, ?_⟩
    dsimp only [mkAlgA1]
    exact (algA1_eq_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr
      (Or.inl ⟨ha_eq, hj.symm, hkb.1.symm, hkb.2.symm⟩)
  · have hkb : k = b ∧ l = c := by
      rcases hk_mem with hk | hk | hk | hk <;> rcases hl_mem with hl | hl | hl | hl <;>
        first | exact ⟨hk, hl⟩ | omega
    refine ⟨s, hs_mem, 2, ?_⟩
    dsimp only [mkAlgA1]
    exact (algA1_eq_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr
      (Or.inl ⟨ha_eq, hj.symm, hkb.1.symm, hkb.2.symm⟩)

@[simp]
lemma coe_finsetA1 (n : ℕ) : (finsetA1 n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classA1 n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetA1, Finset.mem_image, Finset.mem_product, Finset.mem_attach,
    Finset.mem_univ, and_self, true_and, mem_classA1_iff, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨s, hs, t, rfl⟩
    fin_cases t <;> dsimp only [mkAlgA1]
    · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  · rintro ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl, rfl⟩
    rcases lt_or_gt_of_ne hik with hik' | hki'
    · exact algA1_match_ordered hij hkl hik' hil hjk hjl
    · obtain ⟨s, hs, t, ht⟩ := algA1_match_ordered hkl hij hki' hjk.symm hil.symm hjl.symm
      refine ⟨s, hs, t, ht.trans ?_⟩
      exact (algA1_eq_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

@[simp]
lemma coe_finsetA2 (n : ℕ) : (finsetA2 n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classA2 n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetA2, Finset.mem_image, Finset.mem_attach, true_and,
    mem_classA2_iff, Subtype.exists]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, _, _, _, _, rfl⟩
  · rintro ⟨i, j, l, hij, hjl, rfl⟩
    let s : Finset (Fin n) := {i, j, l}
    have hs3 : s.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij.ne, (lt_trans hij hjl).ne]),
        card_pair_of_ne hjl.ne]
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs3⟩, ?_⟩
    obtain ⟨h0, h1, h2⟩ := orderEmbOfFin_three_eq hij hjl rfl hs3
    exact (algA2_eq_iff _ _ _ _).mpr ⟨h0, h1, h2⟩

@[simp]
lemma coe_finsetA3 (n : ℕ) : (finsetA3 n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classA3 n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetA3, Finset.mem_image, Finset.mem_attach, true_and,
    mem_classA3_iff, Subtype.exists]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, _, _, _, _, rfl⟩
  · rintro ⟨i, k, j, hik, hkj, rfl⟩
    let s : Finset (Fin n) := {i, k, j}
    have hs3 : s.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hik.ne, (lt_trans hik hkj).ne]),
        card_pair_of_ne hkj.ne]
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs3⟩, ?_⟩
    obtain ⟨h0, h1, h2⟩ := orderEmbOfFin_three_eq hik hkj rfl hs3
    exact (algA3_eq_iff _ _ _ _).mpr ⟨h0, h1, h2⟩

@[simp]
lemma coe_finsetB1 (n : ℕ) : (finsetB1 n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classB1 n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetB1, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_attach, mem_classB1_iff, Subtype.exists]
  constructor
  · rintro ⟨k, s, hs, rfl⟩
    have hc : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    have hsub := (Finset.mem_powersetCard.mp hs).1
    have h0 := hsub (Finset.orderEmbOfFin_mem s hc 0)
    have h1 := hsub (Finset.orderEmbOfFin_mem s hc 1)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at h0 h1
    exact ⟨_, _, _, k, h0.1, h0.2, h1.1, h1.2, rfl⟩
  · rintro ⟨i, j, hij, k, hic, his, hjc, hjs, rfl⟩
    let s : Finset (Fin n) := {i, j}
    have hs2 : s.card = 2 := card_pair_of_ne hij.ne
    have hsub : s ⊆ (Finset.univ : Finset (Fin n)) \ {idxCast k, idxSucc k} := by
      intro x hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      rcases hx with rfl | rfl
      · exact ⟨hic, his⟩
      · exact ⟨hjc, hjs⟩
    refine ⟨k, s, Finset.mem_powersetCard.mpr ⟨hsub, hs2⟩, ?_⟩
    obtain ⟨h0, h1⟩ := orderEmbOfFin_two_eq hij rfl hs2
    exact (algB_eq_iff _ _).mpr ⟨h0, h1, rfl⟩

@[simp]
lemma coe_finsetB2a (n : ℕ) :
    (finsetB2a n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classB2a n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetB2a, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_attach, mem_classB2a_iff, Subtype.exists]
  constructor
  · rintro ⟨k, j, hj, rfl⟩
    exact ⟨k, j, (Finset.mem_filter (p := fun x : Fin n ↦ idxSucc k < x).mp hj).2, rfl⟩
  · rintro ⟨k, j, hkj, rfl⟩
    exact ⟨k, j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩

@[simp]
lemma coe_finsetB2b (n : ℕ) :
    (finsetB2b n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classB2b n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetB2b, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_attach, mem_classB2b_iff, Subtype.exists]
  constructor
  · rintro ⟨k, j, hj, rfl⟩
    exact ⟨k, j, (Finset.mem_filter (p := fun x : Fin n ↦ idxSucc k < x).mp hj).2, rfl⟩
  · rintro ⟨k, j, hkj, rfl⟩
    exact ⟨k, j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩

@[simp]
lemma coe_finsetB2 (n : ℕ) : (finsetB2 n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classB2 n := by
  classical
  rw [finsetB2, Finset.coe_union, coe_finsetB2a, coe_finsetB2b, classB2_eq_union]

@[simp]
lemma coe_finsetB3 (n : ℕ) : (finsetB3 n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classB3 n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetB3, Finset.mem_image, Finset.mem_univ, true_and,
    mem_classB3_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

@[simp]
lemma coe_finsetB4a (n : ℕ) :
    (finsetB4a n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classB4a n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetB4a, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_attach, mem_classB4a_iff, Subtype.exists]
  constructor
  · rintro ⟨k, i, hi, rfl⟩
    exact ⟨i, k, (Finset.mem_filter (p := fun x : Fin n ↦ x < idxCast k).mp hi).2, rfl⟩
  · rintro ⟨i, k, hik, rfl⟩
    exact ⟨k, i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩

@[simp]
lemma coe_finsetB4b (n : ℕ) :
    (finsetB4b n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classB4b n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetB4b, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_attach, mem_classB4b_iff, Subtype.exists]
  constructor
  · rintro ⟨k, i, hi, rfl⟩
    exact ⟨i, k, (Finset.mem_filter (p := fun x : Fin n ↦ x < idxCast k).mp hi).2, rfl⟩
  · rintro ⟨i, k, hik, rfl⟩
    exact ⟨k, i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩

@[simp]
lemma coe_finsetB4 (n : ℕ) : (finsetB4 n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classB4 n := by
  classical
  rw [finsetB4, Finset.coe_union, coe_finsetB4a, coe_finsetB4b, classB4_eq_union]

@[simp]
lemma coe_finsetC1 (n : ℕ) : (finsetC1 n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classC1 n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetC1, Finset.mem_image, Finset.mem_attach, true_and,
    mem_classC1_iff, Subtype.exists]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hlt := (s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2).strictMono
      (by decide : (0 : Fin 2) < 1)
    exact ⟨_, _, by rw [Fin.lt_def] at hlt; dsimp; omega, rfl⟩
  · rintro ⟨k, l, hkl, rfl⟩
    let a : Fin (n - 2) := ⟨k.val, by omega⟩
    let b : Fin (n - 2) := ⟨l.val - 1, by omega⟩
    have hab : a < b := by rw [Fin.lt_def]; dsimp [a, b]; omega
    let s : Finset (Fin (n - 2)) := {a, b}
    have hs2 : s.card = 2 := card_pair_of_ne hab.ne
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs2⟩, ?_⟩
    obtain ⟨h0, h1⟩ := orderEmbOfFin_two_eq hab rfl hs2
    have h0' : s.orderEmbOfFin hs2 0 = a := h0
    have h1' : s.orderEmbOfFin hs2 1 = b := h1
    have hk : (⟨(s.orderEmbOfFin hs2 0).val, by omega⟩ : Fin (n - 1)) = k := by
      apply Fin.ext; dsimp; rw [h0']
    have hl : (⟨(s.orderEmbOfFin hs2 1).val + 1, by omega⟩ : Fin (n - 1)) = l := by
      apply Fin.ext; dsimp; rw [h1']; dsimp [b]; omega
    rw [hk, hl]

@[simp]
lemma coe_finsetC2 (n : ℕ) : (finsetC2 n : Set (LieSubalgebra ℂ (sl (Fin n) ℂ))) = classC2 n := by
  classical
  ext L
  simp only [Finset.mem_coe, finsetC2, Finset.mem_image, Finset.mem_univ, true_and,
    mem_classC2_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩, rfl, rfl⟩
  · rintro ⟨k, l, hkl, rfl⟩
    refine ⟨⟨k.val, by omega⟩, ?_⟩
    have hk : (⟨k.val, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
    have hl : (⟨k.val + 1, by omega⟩ : Fin (n - 1)) = l := Fin.ext hkl.symm
    rw [hk, hl]

private lemma algA1_eq_of_lt {n : ℕ} {i j k l : Fin n} (hij : i < j) (hkl : k < l)
    (hik : i < k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    {i' j' k' l' : Fin n} (hij' : i' < j') (hkl' : k' < l')
    (hik' : i' < k') (hil' : i' ≠ l') (hjk' : j' ≠ k') (hjl' : j' ≠ l')
    (heq : algA1 i j k l hij hkl hik.ne hil hjk hjl =
      algA1 i' j' k' l' hij' hkl' hik'.ne hil' hjk' hjl') :
    i = i' ∧ j = j' ∧ k = k' ∧ l = l' := by
  rcases (algA1_eq_iff hij hkl hik.ne hil hjk hjl hij' hkl' hik'.ne hil' hjk' hjl').mp heq with
    h | ⟨rfl, rfl, rfl, rfl⟩
  · exact h
  · exact absurd (lt_trans hik hik') (lt_irrefl _)

private lemma four_perm1 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, c, b, d} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma four_perm2 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, d, b, c} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma mkAlgA1_inj {n : ℕ} {s₁ s₂ : Finset (Fin n)} (hc₁ : s₁.card = 4) (hc₂ : s₂.card = 4)
    {t₁ t₂ : Fin 3} (heq : mkAlgA1 s₁ hc₁ t₁ = mkAlgA1 s₂ hc₂ t₂) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  let f₁ := s₁.orderEmbOfFin hc₁
  let f₂ := s₂.orderEmbOfFin hc₂
  have h12 : f₁ 1 < f₁ 2 := f₁.strictMono (by decide : (1 : Fin 4) < 2)
  have h13 : f₁ 1 < f₁ 3 := f₁.strictMono (by decide : (1 : Fin 4) < 3)
  have h23 : f₁ 2 < f₁ 3 := f₁.strictMono (by decide : (2 : Fin 4) < 3)
  have h101 : f₁ 0 < f₁ 1 := f₁.strictMono (by decide : (0 : Fin 4) < 1)
  have h102 : f₁ 0 < f₁ 2 := f₁.strictMono (by decide : (0 : Fin 4) < 2)
  have h201 : f₂ 0 < f₂ 1 := f₂.strictMono (by decide : (0 : Fin 4) < 1)
  have h202 : f₂ 0 < f₂ 2 := f₂.strictMono (by decide : (0 : Fin 4) < 2)
  have hs1 : s₁ = {f₁ 0, f₁ 1, f₁ 2, f₁ 3} := finset_eq_of_orderEmbOfFin_four hc₁
  have hs2 : s₂ = {f₂ 0, f₂ 1, f₂ 2, f₂ 3} := finset_eq_of_orderEmbOfFin_four hc₂
  fin_cases t₁ <;> fin_cases t₂ <;> dsimp only [mkAlgA1] at heq
  · obtain ⟨h0, h1, h2, h3⟩ := algA1_eq_of_lt _ _ h102 _ _ _ _ _ h202 _ _ _ heq
    exact ⟨by rw [hs1, hs2, h0, h1, h2, h3], rfl⟩
  · obtain ⟨h0, h1, h2, h3⟩ := algA1_eq_of_lt _ _ h102 _ _ _ _ _ h201 _ _ _ heq
    have hs : s₁ = s₂ := by rw [hs1, hs2, ← four_perm1 (f₂ 0), h0, h1, h2, h3]
    subst hs; exact absurd h1 h12.ne
  · obtain ⟨h0, h1, h2, h3⟩ := algA1_eq_of_lt _ _ h102 _ _ _ _ _ h201 _ _ _ heq
    have hs : s₁ = s₂ := by rw [hs1, hs2, ← four_perm2 (f₂ 0), h0, h1, h2, h3]
    subst hs; exact absurd h1 h13.ne
  · obtain ⟨h0, h1, h2, h3⟩ := algA1_eq_of_lt _ _ h101 _ _ _ _ _ h202 _ _ _ heq
    have hs : s₁ = s₂ := by rw [hs1, ← four_perm1 (f₁ 0), hs2, h0, h1, h2, h3]
    subst hs; exact absurd h1 h12.ne.symm
  · obtain ⟨h0, h1, h2, h3⟩ := algA1_eq_of_lt _ _ h101 _ _ _ _ _ h201 _ _ _ heq
    exact ⟨by rw [hs1, ← four_perm1 (f₁ 0), hs2, ← four_perm1 (f₂ 0), h0, h1, h2, h3], rfl⟩
  · obtain ⟨h0, h1, h2, h3⟩ := algA1_eq_of_lt _ _ h101 _ _ _ _ _ h201 _ _ _ heq
    have hs : s₁ = s₂ := by
      rw [hs1, ← four_perm1 (f₁ 0), hs2, ← four_perm2 (f₂ 0), h0, h1, h2, h3]
    subst hs; exact absurd h1 h23.ne
  · obtain ⟨h0, h1, h2, h3⟩ := algA1_eq_of_lt _ _ h101 _ _ _ _ _ h202 _ _ _ heq
    have hs : s₁ = s₂ := by rw [hs1, ← four_perm2 (f₁ 0), hs2, h0, h1, h2, h3]
    subst hs; exact absurd h1 h13.ne.symm
  · obtain ⟨h0, h1, h2, h3⟩ := algA1_eq_of_lt _ _ h101 _ _ _ _ _ h201 _ _ _ heq
    have hs : s₁ = s₂ := by
      rw [hs1, ← four_perm2 (f₁ 0), hs2, ← four_perm1 (f₂ 0), h0, h1, h2, h3]
    subst hs; exact absurd h1 h23.ne.symm
  · obtain ⟨h0, h1, h2, h3⟩ := algA1_eq_of_lt _ _ h101 _ _ _ _ _ h201 _ _ _ heq
    exact ⟨by rw [hs1, ← four_perm2 (f₁ 0), hs2, ← four_perm2 (f₂ 0), h0, h1, h2, h3], rfl⟩

/-- Exact cardinality of $A_1$-type 2-dimensional subalgebras: $3 \binom{n}{4}$.
Note: Section 4.3 of `arXiv:2406.17833` states $(n^4 - 2n^3 - n^2 + 2n)/8 = \binom{\binom{n}{2}}{2}$
instead of $3 \binom{n}{4} = n(n-1)(n-2)(n-3)/8$. -/
theorem card_finsetA1 (n : ℕ) : (finsetA1 n).card = 3 * n.choose 4 := by
  classical
  rw [finsetA1, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_attach, Finset.card_powersetCard, Finset.card_fin,
      Finset.card_fin, mul_comm]
  · rintro ⟨⟨s₁, hs₁⟩, t₁⟩ _ ⟨⟨s₂, hs₂⟩, t₂⟩ _ heq
    obtain ⟨hs, ht⟩ := mkAlgA1_inj _ _ heq
    exact Prod.ext (Subtype.ext hs) ht

/-- Polynomial form of the $A_1$ cardinality: $8 |A_1| = n(n-1)(n-2)(n-3)$. -/
theorem card_finsetA1_mul_eight (n : ℕ) :
    8 * (finsetA1 n).card = n * (n - 1) * (n - 2) * (n - 3) := by
  rw [card_finsetA1]
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.factorial] at hdesc
  calc 8 * (3 * n.choose 4)
      = 4 * (3 * (2 * (1 * 1))) * n.choose 4 := by ring
    _ = (n - 3) * ((n - 2) * ((n - 1) * (n * 1))) := hdesc.symm
    _ = n * (n - 1) * (n - 2) * (n - 3) := by ring

/-- Exact cardinality of $A_2$-type 2-dimensional subalgebras: $\binom{n}{3}$. -/
theorem card_finsetA2 (n : ℕ) : (finsetA2 n).card = n.choose 3 := by
  classical
  rw [finsetA2, Finset.card_image_of_injOn]
  · rw [Finset.card_attach, Finset.card_powersetCard, Finset.card_fin]
  · rintro ⟨s₁, hs₁⟩ _ ⟨s₂, hs₂⟩ _ heq
    obtain ⟨h0, h1, h2⟩ := (algA2_eq_iff _ _ _ _).mp heq
    apply Subtype.ext
    dsimp only
    rw [finset_eq_of_orderEmbOfFin_three (Finset.mem_powersetCard.mp hs₁).2,
      finset_eq_of_orderEmbOfFin_three (Finset.mem_powersetCard.mp hs₂).2, h0, h1, h2]

/-- Exact cardinality of $A_3$-type 2-dimensional subalgebras: $\binom{n}{3}$. -/
theorem card_finsetA3 (n : ℕ) : (finsetA3 n).card = n.choose 3 := by
  classical
  rw [finsetA3, Finset.card_image_of_injOn]
  · rw [Finset.card_attach, Finset.card_powersetCard, Finset.card_fin]
  · rintro ⟨s₁, hs₁⟩ _ ⟨s₂, hs₂⟩ _ heq
    obtain ⟨h0, h1, h2⟩ := (algA3_eq_iff _ _ _ _).mp heq
    apply Subtype.ext
    dsimp only
    rw [finset_eq_of_orderEmbOfFin_three (Finset.mem_powersetCard.mp hs₁).2,
      finset_eq_of_orderEmbOfFin_three (Finset.mem_powersetCard.mp hs₂).2, h0, h1, h2]

private lemma disjoint_algB_image {n : ℕ} {α : Type*} {s₁ s₂ : Finset α}
    {f₁ : {x // x ∈ s₁} → Fin n} {g₁ : {x // x ∈ s₁} → Fin n}
    {h₁ : ∀ x, f₁ x < g₁ x}
    {f₂ : {x // x ∈ s₂} → Fin n} {g₂ : {x // x ∈ s₂} → Fin n}
    {h₂ : ∀ x, f₂ x < g₂ x}
    {k₁ k₂ : Fin (n - 1)} (hne : k₁ ≠ k₂)
    [DecidableEq (LieSubalgebra ℂ (sl (Fin n) ℂ))] :
    Disjoint (s₁.attach.image fun x ↦ algB (f₁ x) (g₁ x) (h₁ x) k₁)
      (s₂.attach.image fun x ↦ algB (f₂ x) (g₂ x) (h₂ x) k₂) := by
  refine Finset.disjoint_left.mpr fun L hL1 hL2 ↦ ?_
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hL1 hL2
  obtain ⟨_, _, rfl⟩ := hL1
  obtain ⟨_, _, heq⟩ := hL2
  exact hne ((algB_eq_iff _ _).mp heq).2.2.symm

/-- Exact cardinality of $B_1$-type 2-dimensional subalgebras: $(n - 1)\binom{n - 2}{2}$. -/
theorem card_finsetB1 (n : ℕ) : (finsetB1 n).card = (n - 1) * (n - 2).choose 2 := by
  classical
  rw [finsetB1, Finset.card_biUnion]
  · trans ∑ _k : Fin (n - 1), (n - 2).choose 2
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_attach, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
          card_pair_of_ne (idxCast_ne_idxSucc k)]
      · rintro ⟨s₁, hs₁⟩ _ ⟨s₂, hs₂⟩ _ heq
        obtain ⟨h0, h1, _⟩ := (algB_eq_iff _ _).mp heq
        apply Subtype.ext
        dsimp only
        rw [finset_eq_of_orderEmbOfFin_two (Finset.mem_powersetCard.mp hs₁).2,
          finset_eq_of_orderEmbOfFin_two (Finset.mem_powersetCard.mp hs₂).2, h0, h1]
    · rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  · intro _ _ _ _ hne; exact disjoint_algB_image hne

private lemma card_finsetB_biUnion_filter {n : ℕ}
    (p : Fin (n - 1) → Fin n → Prop) [∀ k, DecidablePred (p k)]
    (f g : ∀ k : Fin (n - 1), {x : Fin n // x ∈ (Finset.univ : Finset (Fin n)).filter (p k)} →
      Fin n)
    (hfg : ∀ k x, f k x < g k x)
    (hinj : ∀ k x y, f k x = f k y → g k x = g k y → x = y)
    (hsum : (∑ k : Fin (n - 1), ((Finset.univ : Finset (Fin n)).filter (p k)).card) =
      (n - 1).choose 2) :
    (by
      classical
      exact ((Finset.univ : Finset (Fin (n - 1))).biUnion fun k ↦
        ((Finset.univ : Finset (Fin n)).filter (p k)).attach.image fun x ↦
          algB (f k x) (g k x) (hfg k x) k).card) = (n - 1).choose 2 := by
  classical
  rw [Finset.card_biUnion]
  · rw [← hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    rintro x _ y _ heq
    obtain ⟨hf, hg, _⟩ := (algB_eq_iff _ _).mp heq
    exact hinj k x y hf hg
  · intro _ _ _ _ hne; exact disjoint_algB_image hne

/-- Exact cardinality of $B_{2a}$-type 2-dimensional subalgebras: $\binom{n - 1}{2}$. -/
theorem card_finsetB2a (n : ℕ) : (finsetB2a n).card = (n - 1).choose 2 := by
  refine card_finsetB_biUnion_filter (fun k j ↦ idxSucc k < j)
    (fun k _ ↦ idxCast k) (fun _ j ↦ j.1)
    (fun k j ↦ lt_trans (idxCast_lt_idxSucc k) (Finset.mem_filter.mp j.2).2)
    (fun _ _ _ _ hj ↦ Subtype.ext hj) ?_
  simp_rw [card_filter_idxSucc_lt]; exact sum_fin_rev_val n

/-- Exact cardinality of $B_{2b}$-type 2-dimensional subalgebras: $\binom{n - 1}{2}$. -/
theorem card_finsetB2b (n : ℕ) : (finsetB2b n).card = (n - 1).choose 2 := by
  refine card_finsetB_biUnion_filter (fun k j ↦ idxSucc k < j)
    (fun k _ ↦ idxSucc k) (fun _ j ↦ j.1)
    (fun k j ↦ (Finset.mem_filter.mp j.2).2)
    (fun _ _ _ _ hj ↦ Subtype.ext hj) ?_
  simp_rw [card_filter_idxSucc_lt]; exact sum_fin_rev_val n

/-- Exact cardinality of $B_2$-type 2-dimensional subalgebras: $2\binom{n - 1}{2}$. -/
theorem card_finsetB2 (n : ℕ) : (finsetB2 n).card = 2 * (n - 1).choose 2 := by
  classical
  have hdisj : Disjoint (finsetB2a n) (finsetB2b n) := by
    refine Finset.disjoint_left.mpr fun L hL1 hL2 ↦ ?_
    have h1 : L ∈ classB2a n := by rw [← coe_finsetB2a]; exact hL1
    have h2 : L ∈ classB2b n := by rw [← coe_finsetB2b]; exact hL2
    obtain ⟨k₁, _, _, rfl⟩ := h1; obtain ⟨_, _, _, heq⟩ := h2
    obtain ⟨hi, _, rfl⟩ := (algB_eq_iff _ _).mp heq
    exact idxCast_ne_idxSucc k₁ hi
  rw [finsetB2, Finset.card_union_of_disjoint hdisj, card_finsetB2a, card_finsetB2b, two_mul]

/-- Exact cardinality of $B_3$-type 2-dimensional subalgebras: $n - 1$. -/
theorem card_finsetB3 (n : ℕ) : (finsetB3 n).card = n - 1 := by
  classical
  rw [finsetB3, Finset.card_image_of_injOn]
  · exact Finset.card_fin (n - 1)
  · intro _ _ _ _ heq; exact ((algB_eq_iff _ _).mp heq).2.2

/-- Exact cardinality of $B_{4a}$-type 2-dimensional subalgebras: $\binom{n - 1}{2}$. -/
theorem card_finsetB4a (n : ℕ) : (finsetB4a n).card = (n - 1).choose 2 := by
  refine card_finsetB_biUnion_filter (fun k i ↦ i < idxCast k)
    (fun _ i ↦ i.1) (fun k _ ↦ idxCast k)
    (fun k i ↦ (Finset.mem_filter.mp i.2).2)
    (fun _ _ _ hi _ ↦ Subtype.ext hi) ?_
  simp_rw [card_filter_lt_idxCast]; exact sum_fin_val (n - 1)

/-- Exact cardinality of $B_{4b}$-type 2-dimensional subalgebras: $\binom{n - 1}{2}$. -/
theorem card_finsetB4b (n : ℕ) : (finsetB4b n).card = (n - 1).choose 2 := by
  refine card_finsetB_biUnion_filter (fun k i ↦ i < idxCast k)
    (fun _ i ↦ i.1) (fun k _ ↦ idxSucc k)
    (fun k i ↦ lt_trans (Finset.mem_filter.mp i.2).2 (idxCast_lt_idxSucc k))
    (fun _ _ _ hi _ ↦ Subtype.ext hi) ?_
  simp_rw [card_filter_lt_idxCast]; exact sum_fin_val (n - 1)

/-- Exact cardinality of $B_4$-type 2-dimensional subalgebras: $2\binom{n - 1}{2}$. -/
theorem card_finsetB4 (n : ℕ) : (finsetB4 n).card = 2 * (n - 1).choose 2 := by
  classical
  have hdisj : Disjoint (finsetB4a n) (finsetB4b n) := by
    refine Finset.disjoint_left.mpr fun L hL1 hL2 ↦ ?_
    have h1 : L ∈ classB4a n := by rw [← coe_finsetB4a]; exact hL1
    have h2 : L ∈ classB4b n := by rw [← coe_finsetB4b]; exact hL2
    obtain ⟨_, k₁, _, rfl⟩ := h1; obtain ⟨_, _, _, heq⟩ := h2
    obtain ⟨_, hj, rfl⟩ := (algB_eq_iff _ _).mp heq
    exact idxCast_ne_idxSucc k₁ hj
  rw [finsetB4, Finset.card_union_of_disjoint hdisj, card_finsetB4a, card_finsetB4b, two_mul]

/-- Exact cardinality of $C_1$-type 2-dimensional subalgebras: $\binom{n - 2}{2}$. -/
theorem card_finsetC1 (n : ℕ) : (finsetC1 n).card = (n - 2).choose 2 := by
  classical
  rw [finsetC1, Finset.card_image_of_injOn]
  · rw [Finset.card_attach, Finset.card_powersetCard, Finset.card_fin]
  · rintro ⟨s₁, hs₁⟩ _ ⟨s₂, hs₂⟩ _ heq
    have hc₁ : s₁.card = 2 := (Finset.mem_powersetCard.mp hs₁).2
    have hc₂ : s₂.card = 2 := (Finset.mem_powersetCard.mp hs₂).2
    have hlt₁ : (⟨(s₁.orderEmbOfFin hc₁ 0).val, by omega⟩ : Fin (n - 1)) <
        ⟨(s₁.orderEmbOfFin hc₁ 1).val + 1, by omega⟩ := by
      have h := (s₁.orderEmbOfFin hc₁).strictMono (by decide : (0 : Fin 2) < 1)
      rw [Fin.lt_def] at h ⊢; dsimp; omega
    have hlt₂ : (⟨(s₂.orderEmbOfFin hc₂ 0).val, by omega⟩ : Fin (n - 1)) <
        ⟨(s₂.orderEmbOfFin hc₂ 1).val + 1, by omega⟩ := by
      have h := (s₂.orderEmbOfFin hc₂).strictMono (by decide : (0 : Fin 2) < 1)
      rw [Fin.lt_def] at h ⊢; dsimp; omega
    obtain ⟨h0, h1⟩ := (algC_eq_iff hlt₁ hlt₂).mp heq
    have hf0 : s₁.orderEmbOfFin hc₁ 0 = s₂.orderEmbOfFin hc₂ 0 :=
      Fin.ext (Fin.mk.inj h0)
    have hf1 : s₁.orderEmbOfFin hc₁ 1 = s₂.orderEmbOfFin hc₂ 1 := by
      apply Fin.ext
      have hval := Fin.mk.inj h1
      omega
    apply Subtype.ext
    dsimp only
    rw [finset_eq_of_orderEmbOfFin_two hc₁, finset_eq_of_orderEmbOfFin_two hc₂, hf0, hf1]

/-- Exact cardinality of $C_2$-type 2-dimensional subalgebras: $n - 2$. -/
theorem card_finsetC2 (n : ℕ) : (finsetC2 n).card = n - 2 := by
  classical
  rw [finsetC2, Finset.card_image_of_injOn]
  · exact Finset.card_fin (n - 2)
  · intro k₁ _ k₂ _ heq
    have hlt₁ : (⟨k₁.val, by omega⟩ : Fin (n - 1)) < ⟨k₁.val + 1, by omega⟩ := by
      rw [Fin.lt_def]; simp
    have hlt₂ : (⟨k₂.val, by omega⟩ : Fin (n - 1)) < ⟨k₂.val + 1, by omega⟩ := by
      rw [Fin.lt_def]; simp
    obtain ⟨h0, _⟩ := (algC_eq_iff hlt₁ hlt₂).mp heq
    exact Fin.ext (Fin.mk.inj h0)

/-! ### Part 3: Nilpotent dimension and separation of A-, B-, and C-types -/

lemma le_upperSL_of_isStdRegular {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : IsStdRegular L) : L ≤ upperSL n := by
  rw [isStdRegular_def] at hL
  obtain ⟨SE, _, hc, SH, rfl⟩ := hL
  exact fun _ hX ↦ (mem_mkStdRegular_iff.mp hX).1

/-- Every $A_1$-type subalgebra has nilpotent dimension `2`. -/
theorem nilpotentDim_of_mem_classA1 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n) : nilpotentDim L = 2 := by
  obtain ⟨_, _, _, _, hij, hkl, hik, _, _, _, rfl⟩ := hL
  rw [algA1_def, nilpotentDim_mkStdRegular _ (algA1_subset hij hkl),
    card_pair_of_ne fun h ↦ hik (congrArg Prod.fst h)]

/-- Every $A_2$-type subalgebra has nilpotent dimension `2`. -/
theorem nilpotentDim_of_mem_classA2 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA2 n) : nilpotentDim L = 2 := by
  obtain ⟨_, _, _, hij, hjl, rfl⟩ := hL
  rw [algA2_def, nilpotentDim_mkStdRegular _ (algA2_subset hij hjl),
    card_pair_of_ne fun h ↦ hjl.ne (congrArg Prod.snd h)]

/-- Every $A_3$-type subalgebra has nilpotent dimension `2`. -/
theorem nilpotentDim_of_mem_classA3 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA3 n) : nilpotentDim L = 2 := by
  obtain ⟨_, _, _, hik, hkj, rfl⟩ := hL
  rw [algA3_def, nilpotentDim_mkStdRegular _ (algA3_subset hik hkj),
    card_pair_of_ne fun h ↦ hik.ne (congrArg Prod.fst h)]

/-- Every $B$-type subalgebra `algB i j hij k` has nilpotent dimension `1`. -/
theorem nilpotentDim_algB {n : ℕ} {i j : Fin n} (hij : i < j) (k : Fin (n - 1)) :
    nilpotentDim (algB i j hij k) = 1 := by
  rw [algB_def, nilpotentDim_mkStdRegular _ (algB_subset hij), Finset.card_singleton]

/-- Every $C$-type subalgebra `algC k l` has nilpotent dimension `0`. -/
theorem nilpotentDim_algC {n : ℕ} (k l : Fin (n - 1)) : nilpotentDim (algC k l) = 0 := by
  rw [algC_def, nilpotentDim_mkStdRegular ∅ (Finset.empty_subset _), Finset.card_empty]

/-- Every $A$-type 2-dimensional subalgebra ($A_1 \cup A_2 \cup A_3$) has nilpotent
dimension `2`. -/
theorem nilpotentDim_of_mem_typeA {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n ∪ classA2 n ∪ classA3 n) : nilpotentDim L = 2 := by
  rcases hL with (h | h) | h
  · exact nilpotentDim_of_mem_classA1 h
  · exact nilpotentDim_of_mem_classA2 h
  · exact nilpotentDim_of_mem_classA3 h

/-- Every $B$-type 2-dimensional subalgebra ($B_1 \cup B_2 \cup B_3 \cup B_4$) has nilpotent
dimension `1`. -/
theorem nilpotentDim_of_mem_typeB {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB1 n ∪ classB2 n ∪ classB3 n ∪ classB4 n) : nilpotentDim L = 1 := by
  rcases hL with ((h | (h | h)) | h) | (h | h)
  · obtain ⟨_, _, hij, k, _, _, _, _, rfl⟩ := h; exact nilpotentDim_algB hij k
  · obtain ⟨k, _, _, rfl⟩ := h; exact nilpotentDim_algB _ k
  · obtain ⟨k, _, hkj, rfl⟩ := h; exact nilpotentDim_algB hkj k
  · obtain ⟨k, rfl⟩ := h; exact nilpotentDim_algB _ k
  · obtain ⟨_, k, hik, rfl⟩ := h; exact nilpotentDim_algB hik k
  · obtain ⟨_, k, _, rfl⟩ := h; exact nilpotentDim_algB _ k

/-- Every $C$-type 2-dimensional subalgebra ($C_1 \cup C_2$) has nilpotent dimension `0`. -/
theorem nilpotentDim_of_mem_typeC {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC1 n ∪ classC2 n) : nilpotentDim L = 0 := by
  rcases hL with ⟨k, l, _, rfl⟩ | ⟨k, l, _, rfl⟩ <;> exact nilpotentDim_algC k l

private lemma not_isSLConjugate_of_nilpotentDim_ne {n : ℕ}
    {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)} (hL : IsStdRegular L) (hM : IsStdRegular M)
    (hne : nilpotentDim L ≠ nilpotentDim M) : ¬ IsSLConjugate L M := fun h ↦
  hne (h.nilpotentDim_eq (le_upperSL_of_isStdRegular hL) (le_upperSL_of_isStdRegular hM))

private lemma isStdRegular_of_mem_typeA {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n ∪ classA2 n ∪ classA3 n) : IsStdRegular L :=
  ((isStdRegular_dim_two_iff L).mpr <| by rcases hL with (h | h) | h <;> simp [h]).1

private lemma isStdRegular_of_mem_typeB {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB1 n ∪ classB2 n ∪ classB3 n ∪ classB4 n) : IsStdRegular L :=
  ((isStdRegular_dim_two_iff L).mpr <| by rcases hL with ((h | h) | h) | h <;> simp [h]).1

private lemma isStdRegular_of_mem_typeC {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC1 n ∪ classC2 n) : IsStdRegular L :=
  ((isStdRegular_dim_two_iff L).mpr <| by rcases hL with h | h <;> simp [h]).1

/-- Theorem 1 of Section 4.3 (non-conjugacy part): no $A$-type subalgebra is conjugate to any
$B$-type subalgebra. -/
theorem not_isSLConjugate_typeA_typeB {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n ∪ classA2 n ∪ classA3 n)
    (hM : M ∈ classB1 n ∪ classB2 n ∪ classB3 n ∪ classB4 n) :
    ¬ IsSLConjugate L M :=
  not_isSLConjugate_of_nilpotentDim_ne (isStdRegular_of_mem_typeA hL) (isStdRegular_of_mem_typeB hM)
    (by rw [nilpotentDim_of_mem_typeA hL, nilpotentDim_of_mem_typeB hM]; decide)

/-- Theorem 1 of Section 4.3 (non-conjugacy part): no $A$-type subalgebra is conjugate to any
$C$-type subalgebra. -/
theorem not_isSLConjugate_typeA_typeC {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n ∪ classA2 n ∪ classA3 n)
    (hM : M ∈ classC1 n ∪ classC2 n) :
    ¬ IsSLConjugate L M :=
  not_isSLConjugate_of_nilpotentDim_ne (isStdRegular_of_mem_typeA hL) (isStdRegular_of_mem_typeC hM)
    (by rw [nilpotentDim_of_mem_typeA hL, nilpotentDim_of_mem_typeC hM]; decide)

/-- Theorem 1 of Section 4.3 (non-conjugacy part): no $B$-type subalgebra is conjugate to any
$C$-type subalgebra. -/
theorem not_isSLConjugate_typeB_typeC {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB1 n ∪ classB2 n ∪ classB3 n ∪ classB4 n)
    (hM : M ∈ classC1 n ∪ classC2 n) :
    ¬ IsSLConjugate L M :=
  not_isSLConjugate_of_nilpotentDim_ne (isStdRegular_of_mem_typeB hL) (isStdRegular_of_mem_typeC hM)
    (by rw [nilpotentDim_of_mem_typeB hL, nilpotentDim_of_mem_typeC hM]; decide)

end

end Papers.arxiv_2406_17833
