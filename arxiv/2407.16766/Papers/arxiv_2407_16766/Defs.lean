module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Data.Finset.Image
public import Mathlib.Probability.Distributions.Uniform

/-!
# Deficient Sets, Uniform Groupoid Measures, and Cayley-Table Types

Foundational definitions and structural lemmas for random finite groupoids (magmas) and deficient
subsets from `anotedef.tex` (`arXiv:2407.16766v1`, 2024-07-23).

## Main declarations

- `Papers.arxiv_2407_16766.prodSet`, `Papers.arxiv_2407_16766.IsDeficient`,
  `Papers.arxiv_2407_16766.exceedance`, `Papers.arxiv_2407_16766.HasExceedance`:
  deficient subsets and exceedance $|X \cdot X| - |X|$ on arbitrary magmas (`[Mul A]`).
- `Papers.arxiv_2407_16766.opImage`, `Papers.arxiv_2407_16766.IsDeficientOp`,
  `Papers.arxiv_2407_16766.opExceedance`, `Papers.arxiv_2407_16766.aryImage`,
  `Papers.arxiv_2407_16766.IsDeficientAry`: explicit binary and $d$-ary Cayley-table image and
  deficiency predicates.
- `Papers.arxiv_2407_16766.uniformGroupoidMeasure`,
  `Papers.arxiv_2407_16766.uniformAryOpMeasure`,
  `Papers.arxiv_2407_16766.card_binaryOpFin`, `Papers.arxiv_2407_16766.card_aryOpFin`:
  uniform probability measures on labelled binary groupoids `Fin n → Fin n → Fin n` and $d$-ary
  operations `(Fin d → Fin n) → Fin n`.
- `Papers.arxiv_2407_16766.twoTypePattern`, `Papers.arxiv_2407_16766.properTypePattern`,
  `Papers.arxiv_2407_16766.HasPairType`, `Papers.arxiv_2407_16766.HasTwoSetType`,
  `Papers.arxiv_2407_16766.HasProperType`,
  `Papers.arxiv_2407_16766.isDeficientOp_two_iff_existsUnique_type`:
  types $T_0, \dots, T_7$ for 2-element subsets and uniqueness of the type decomposition.
- `Papers.arxiv_2407_16766.countTwoSetType`, `Papers.arxiv_2407_16766.countProperType`,
  `Papers.arxiv_2407_16766.countDeficientTwo`,
  `Papers.arxiv_2407_16766.countDeficientTwo_eq_sum_countTwoSetType`: random variables $X_{t, n}$
  ($t = 0, \dots, 7$) and total deficient 2-set count $X_n = \sum_{t=0}^7 X_{t, n}$.

## Source correspondence

Source file: `anotedef.tex` (`arXiv:2407.16766v1`):
- Section 1, abstract / line 108: `prodSet`, `IsDeficient`.
- Section 1, Definition 1.1 (lines 128--138): `twoTypePattern`, `properTypePattern`, `HasPairType`,
  `HasTwoSetType`, `HasProperType`.
- Section 1, line 141: `hasTwoSetType_unique`, `isDeficientOp_two_iff_existsUnique_type`.
- Section 1, lines 141--145: `uniformGroupoidMeasure`, `countTwoSetType`, `countProperType`,
  `countDeficientTwo`, `countDeficientTwo_eq_sum_countTwoSetType`.
- Section 3, lines 321--327: `aryImage`, `IsDeficientAry`, `uniformAryOpMeasure`, `exceedance`,
  `HasExceedance`, `opExceedance`.

## Formalization Notes

None for the foundational definitions and Section 1 type decomposition in this module.
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Filter Finset MeasureTheory ProbabilityTheory Topology

/-! ### Deficient subsets and exceedance on general magmas and $d$-ary operations -/

section GeneralMagma

variable {A : Type*} [DecidableEq A]

/-- The product set $X \cdot X = \{x \cdot y \mid x, y \in X\}$ of a finite subset $X$ of a
groupoid (magma) $A$. -/
def prodSet [Mul A] (X : Finset A) : Finset A :=
  X.image₂ (· * ·) X

/-- Unfolding identity for `prodSet`. -/
theorem prodSet_def [Mul A] (X : Finset A) : prodSet X = X.image₂ (· * ·) X :=
  rfl

/-- Membership characterization for `prodSet`. -/
@[simp, grind =]
theorem mem_prodSet_iff [Mul A] {X : Finset A} {z : A} :
    z ∈ prodSet X ↔ ∃ x ∈ X, ∃ y ∈ X, x * y = z := by
  simp [prodSet_def]

/-- A finite subset $X$ of a groupoid $A$ is *deficient* if $|X \cdot X| \le |X|$. -/
def IsDeficient [Mul A] (X : Finset A) : Prop :=
  (prodSet X).card ≤ X.card

/-- Unfolding identity for `IsDeficient`. -/
theorem isDeficient_iff [Mul A] {X : Finset A} :
    IsDeficient X ↔ (prodSet X).card ≤ X.card :=
  Iff.rfl

/-- The *exceedance* $\varepsilon = |X \cdot X| - |X| \in \mathbb{Z}$ of a finite subset $X$ of a
groupoid. -/
def exceedance [Mul A] (X : Finset A) : ℤ :=
  ((prodSet X).card : ℤ) - (X.card : ℤ)

/-- Unfolding identity for `exceedance`. -/
theorem exceedance_def [Mul A] (X : Finset A) :
    exceedance X = ((prodSet X).card : ℤ) - (X.card : ℤ) :=
  rfl

/-- A subset $X$ has exceedance $\varepsilon$ if $|X \cdot X| = |X| + \varepsilon$. -/
def HasExceedance [Mul A] (X : Finset A) (ε : ℤ) : Prop :=
  ((prodSet X).card : ℤ) = (X.card : ℤ) + ε

/-- A subset $X$ has exceedance $\varepsilon$ iff `exceedance X = ε`. -/
@[simp, grind =]
theorem hasExceedance_iff_exceedance_eq [Mul A] {X : Finset A} {ε : ℤ} :
    HasExceedance X ε ↔ exceedance X = ε := by
  rw [HasExceedance, exceedance_def]
  omega

/-- A subset $X$ is deficient iff its exceedance is nonpositive ($\varepsilon \le 0$). -/
@[simp, grind =]
theorem isDeficient_iff_exceedance_nonpos [Mul A] {X : Finset A} :
    IsDeficient X ↔ exceedance X ≤ 0 := by
  rw [isDeficient_iff, exceedance_def]
  omega

/-- Product image $X \cdot X$ under an explicit binary operation `op : A → A → A`. -/
def opImage (op : A → A → A) (X : Finset A) : Finset A :=
  X.image₂ op X

/-- Unfolding identity for `opImage`. -/
theorem opImage_def (op : A → A → A) (X : Finset A) :
    opImage op X = X.image₂ op X :=
  rfl

/-- Membership characterization for `opImage`. -/
@[simp, grind =]
theorem mem_opImage_iff (op : A → A → A) {X : Finset A} {z : A} :
    z ∈ opImage op X ↔ ∃ x ∈ X, ∃ y ∈ X, op x y = z := by
  simp [opImage_def]

/-- Deficient-set predicate with respect to an explicit binary operation `op`. -/
def IsDeficientOp (op : A → A → A) (X : Finset A) : Prop :=
  (opImage op X).card ≤ X.card

/-- Unfolding identity for `IsDeficientOp`. -/
theorem isDeficientOp_iff (op : A → A → A) {X : Finset A} :
    IsDeficientOp op X ↔ (opImage op X).card ≤ X.card :=
  Iff.rfl

/-- Exceedance with respect to an explicit binary operation `op`. -/
def opExceedance (op : A → A → A) (X : Finset A) : ℤ :=
  ((opImage op X).card : ℤ) - (X.card : ℤ)

/-- Unfolding identity for `opExceedance`. -/
theorem opExceedance_def (op : A → A → A) (X : Finset A) :
    opExceedance op X = ((opImage op X).card : ℤ) - (X.card : ℤ) :=
  rfl

/-- Bridge between `prodSet` for a magma instance and `opImage` for its multiplication map. -/
theorem prodSet_eq_opImage [m : Mul A] (X : Finset A) :
    prodSet X = opImage m.mul X :=
  rfl

/-- Bridge between `IsDeficient` for a magma instance and `IsDeficientOp` for its multiplication
map. -/
theorem isDeficient_iff_isDeficientOp [m : Mul A] {X : Finset A} :
    IsDeficient X ↔ IsDeficientOp m.mul X :=
  Iff.rfl

/-- Bridge between `exceedance` for a magma instance and `opExceedance` for its multiplication
map. -/
theorem exceedance_eq_opExceedance [m : Mul A] (X : Finset A) :
    exceedance X = opExceedance m.mul X :=
  rfl

/-- Image $f(X, \dots, X)$ of a $d$-ary operation `f : (Fin d → A) → A` on a finite subset `X`. -/
def aryImage {d : ℕ} (f : (Fin d → A) → A) (X : Finset A) : Finset A :=
  (Fintype.piFinset fun _ : Fin d ↦ X).image f

/-- Unfolding identity for `aryImage`. -/
theorem aryImage_def {d : ℕ} (f : (Fin d → A) → A) (X : Finset A) :
    aryImage f X = (Fintype.piFinset fun _ : Fin d ↦ X).image f :=
  rfl

/-- Membership characterization for `aryImage`. -/
@[simp, grind =]
theorem mem_aryImage_iff {d : ℕ} (f : (Fin d → A) → A) {X : Finset A} {z : A} :
    z ∈ aryImage f X ↔ ∃ x : Fin d → A, (∀ i, x i ∈ X) ∧ f x = z := by
  simp [aryImage_def]

/-- A finite subset `X` is deficient for a $d$-ary operation `f` if $|f(X, \dots, X)| \le |X|$. -/
def IsDeficientAry {d : ℕ} (f : (Fin d → A) → A) (X : Finset A) : Prop :=
  (aryImage f X).card ≤ X.card

/-- Unfolding identity for `IsDeficientAry`. -/
theorem isDeficientAry_iff {d : ℕ} (f : (Fin d → A) → A) {X : Finset A} :
    IsDeficientAry f X ↔ (aryImage f X).card ≤ X.card :=
  Iff.rfl

end GeneralMagma

/-! ### Uniform probability spaces of labelled finite groupoids and $d$-ary algebras -/

section UniformMeasures

/-- Nonemptiness of the space of binary operations on `Fin n` for every `n : ℕ`. -/
private local instance instNonemptyBinaryOpFin (n : ℕ) : Nonempty (Fin n → Fin n → Fin n) :=
  match n with
  | 0 => ⟨fun x ↦ x.elim0⟩
  | _ + 1 => ⟨fun _ _ ↦ 0⟩

/-- Nonemptiness of the space of $d$-ary operations on `Fin n` whenever `NeZero n`. -/
private local instance instNonemptyAryOpFin (d n : ℕ) [NeZero n] :
    Nonempty ((Fin d → Fin n) → Fin n) :=
  ⟨fun _ ↦ 0⟩

/-- Cardinality of the space of labelled groupoids of order `n`: `n ^ (n ^ 2)`. -/
theorem card_binaryOpFin (n : ℕ) :
    Fintype.card (Fin n → Fin n → Fin n) = n ^ (n ^ 2) := by
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, sq]

/-- Cardinality of the space of labelled $d$-ary operations on `Fin n`: `n ^ (n ^ d)`. -/
theorem card_aryOpFin (d n : ℕ) :
    Fintype.card ((Fin d → Fin n) → Fin n) = n ^ (n ^ d) := by
  simp only [Fintype.card_fun, Fintype.card_fin]

/-- The uniform probability measure on the $n^{n^2}$ labelled groupoids of order $n$. -/
noncomputable def uniformGroupoidMeasure (n : ℕ) : Measure (Fin n → Fin n → Fin n) :=
  Measure.uniformOfFinset Finset.univ

/-- `uniformGroupoidMeasure n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasureUniformGroupoid (n : ℕ) :
    IsProbabilityMeasure (uniformGroupoidMeasure n) where
  measure_univ := by
    rw [uniformGroupoidMeasure, Measure.uniformOfFinset_apply]
    have hcard : (#(Finset.univ : Finset (Fin n → Fin n → Fin n)) : ENNReal) ≠ 0 := by
      rw [Finset.card_univ]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hne : (#(Finset.univ : Finset (Fin n → Fin n → Fin n)) : ENNReal) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    simpa [Set.mem_univ] using ENNReal.div_self hcard hne

/-- The real probability of any predicate on labelled groupoids of order `n` equals the counting
fraction `#{op | op ∈ S} / n ^ (n ^ 2)`. -/
theorem uniformGroupoidMeasure_real_apply (n : ℕ) (S : Set (Fin n → Fin n → Fin n))
    [DecidablePred (· ∈ S)] :
    (uniformGroupoidMeasure n).real S =
      (#(Finset.univ.filter (· ∈ S)) : ℝ) / ((n ^ (n ^ 2) : ℕ) : ℝ) := by
  classical
  rw [uniformGroupoidMeasure, Measure.real, Measure.uniformOfFinset_apply]
  have hcard : #(Finset.univ : Finset (Fin n → Fin n → Fin n)) = n ^ (n ^ 2) := by
    rw [Finset.card_univ, card_binaryOpFin]
  rw [hcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1
  rw [Nat.cast_inj]
  exact congrArg Finset.card (Finset.ext fun _ ↦ by simp)

/-- The uniform probability measure on the $n^{n^d}$ labelled $d$-ary operations on `Fin n`. -/
noncomputable def uniformAryOpMeasure (d n : ℕ) : Measure ((Fin d → Fin n) → Fin n) :=
  Measure.uniformOfFinset Finset.univ

/-- `uniformAryOpMeasure d n` is a probability measure whenever `NeZero n`. -/
instance instIsProbabilityMeasureUniformAryOp (d n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformAryOpMeasure d n) where
  measure_univ := by
    rw [uniformAryOpMeasure, Measure.uniformOfFinset_apply]
    have hcard : (#(Finset.univ : Finset ((Fin d → Fin n) → Fin n)) : ENNReal) ≠ 0 := by
      rw [Finset.card_univ]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hne : (#(Finset.univ : Finset ((Fin d → Fin n) → Fin n)) : ENNReal) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    simpa [Set.mem_univ] using ENNReal.div_self hcard hne

/-- The real probability of any set of labelled $d$-ary operations on `Fin n` equals the counting
fraction `#{f | f ∈ S} / n ^ (n ^ d)`. -/
theorem uniformAryOpMeasure_real_apply (d n : ℕ) (S : Set ((Fin d → Fin n) → Fin n))
    [DecidablePred (· ∈ S)] :
    (uniformAryOpMeasure d n).real S =
      (#(Finset.univ.filter (· ∈ S)) : ℝ) / ((n ^ (n ^ d) : ℕ) : ℝ) := by
  classical
  rw [uniformAryOpMeasure, Measure.real, Measure.uniformOfFinset_apply]
  have hcard : #(Finset.univ : Finset ((Fin d → Fin n) → Fin n)) = n ^ (n ^ d) := by
    rw [Finset.card_univ, card_aryOpFin]
  rw [hcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1
  rw [Nat.cast_inj]
  exact congrArg Finset.card (Finset.ext fun _ ↦ by simp)

end UniformMeasures

/-! ### Cayley-table types $T_0, \dots, T_7$ for 2-element sets -/

section TwoSetTypes

/-- The $2 \times 2$ Cayley-table pattern associated to each type $T_0, \dots, T_7$:
`twoTypePattern t a b` gives the block index (`0` or `1`) of entry `(a, b) ∈ Fin 2 × Fin 2` in
type $T_t$. -/
def twoTypePattern (t : Fin 8) (a b : Fin 2) : Fin 2 :=
  match t.val, a.val, b.val with
  | 0, _, _ => 0
  | 1, 0, 0 => 0
  | 1, _, _ => 1
  | 2, 0, 1 => 0
  | 2, _, _ => 1
  | 3, 1, 0 => 0
  | 3, _, _ => 1
  | 4, 1, 1 => 0
  | 4, _, _ => 1
  | 5, 0, _ => 0
  | 5, _, _ => 1
  | 6, _, 0 => 0
  | 6, _, _ => 1
  | _, 0, 0 => 0
  | _, 1, 1 => 0
  | _, _, _ => 1

/-- Unfolding identity for `twoTypePattern`. -/
theorem twoTypePattern_def (t : Fin 8) (a b : Fin 2) :
    twoTypePattern t a b =
      match t.val, a.val, b.val with
      | 0, _, _ => 0
      | 1, 0, 0 => 0
      | 1, _, _ => 1
      | 2, 0, 1 => 0
      | 2, _, _ => 1
      | 3, 1, 0 => 0
      | 3, _, _ => 1
      | 4, 1, 1 => 0
      | 4, _, _ => 1
      | 5, 0, _ => 0
      | 5, _, _ => 1
      | 6, _, 0 => 0
      | 6, _, _ => 1
      | _, 0, 0 => 0
      | _, 1, 1 => 0
      | _, _, _ => 1 :=
  rfl

/-- The proper-type pattern `properTypePattern t = twoTypePattern t.succ` for types
$T_1, \dots, T_7$ indexed by `t : Fin 7`. -/
def properTypePattern (t : Fin 7) (a b : Fin 2) : Fin 2 :=
  twoTypePattern t.succ a b

/-- Unfolding identity for `properTypePattern`. -/
@[simp, grind =]
theorem properTypePattern_def (t : Fin 7) (a b : Fin 2) :
    properTypePattern t a b = twoTypePattern t.succ a b :=
  rfl

/-- An ordered pair `(i, j)` has type `t : Fin 8` under `op : A → A → A` when the $2 \times 2$
Cayley table on `(i, j)` matches `twoTypePattern t` (with distinct parameter values for `t ≠ 0`). -/
def HasPairType {A : Type*} (op : A → A → A) (i j : A) (t : Fin 8) : Prop :=
  ∃ x y : A, (t ≠ 0 → x ≠ y) ∧
    let f : Fin 2 → A := fun k ↦ if k = 0 then x else y
    op i i = f (twoTypePattern t 0 0) ∧ op i j = f (twoTypePattern t 0 1) ∧
      op j i = f (twoTypePattern t 1 0) ∧ op j j = f (twoTypePattern t 1 1)

/-- Unfolding identity for `HasPairType`. -/
theorem hasPairType_iff {A : Type*} (op : A → A → A) (i j : A) (t : Fin 8) :
    HasPairType op i j t ↔
      ∃ x y : A, (t ≠ 0 → x ≠ y) ∧
        let f : Fin 2 → A := fun k ↦ if k = 0 then x else y
        op i i = f (twoTypePattern t 0 0) ∧ op i j = f (twoTypePattern t 0 1) ∧
          op j i = f (twoTypePattern t 1 0) ∧ op j j = f (twoTypePattern t 1 1) :=
  Iff.rfl

/-- A 2-element subset `X` of a linearly ordered groupoid `(A, op)` has type `t : Fin 8` if
`X = {i, j}` with `i < j` and `(i, j)` has pair type `t`. -/
def HasTwoSetType {A : Type*} [LinearOrder A] (op : A → A → A) (X : Finset A) (t : Fin 8) :
    Prop :=
  ∃ i j : A, i < j ∧ X = {i, j} ∧ HasPairType op i j t

/-- Unfolding identity for `HasTwoSetType`. -/
theorem hasTwoSetType_iff {A : Type*} [LinearOrder A] (op : A → A → A) (X : Finset A)
    (t : Fin 8) :
    HasTwoSetType op X t ↔ ∃ i j : A, i < j ∧ X = {i, j} ∧ HasPairType op i j t :=
  Iff.rfl

/-- A 2-element subset `X` has proper type `t : Fin 7` (i.e. $T_{t+1} \in \{T_1, \dots, T_7\}$). -/
def HasProperType {A : Type*} [LinearOrder A] (op : A → A → A) (X : Finset A) (t : Fin 7) :
    Prop :=
  HasTwoSetType op X t.succ

/-- Unfolding identity for `HasProperType`. -/
@[simp, grind =]
theorem hasProperType_iff {A : Type*} [LinearOrder A] (op : A → A → A) (X : Finset A)
    (t : Fin 7) :
    HasProperType op X t ↔ HasTwoSetType op X t.succ :=
  Iff.rfl

section PairTypeMatrices

variable {A : Type*} (op : A → A → A) (i j : A)

/-- Matrix characterization of type $T_0$: $\begin{pmatrix} x & x \\ x & x \end{pmatrix}$. -/
@[simp]
theorem hasPairType_zero_iff :
    HasPairType op i j 0 ↔
      ∃ x : A, op i i = x ∧ op i j = x ∧ op j i = x ∧ op j j = x := by
  dsimp only [HasPairType, twoTypePattern]
  constructor
  · rintro ⟨x, _, _, h⟩
    exact ⟨x, h⟩
  · rintro ⟨x, h⟩
    exact ⟨x, x, fun h0 ↦ absurd rfl h0, h⟩

/-- Matrix characterization of type $T_1$: $\begin{pmatrix} x & y \\ y & y \end{pmatrix}$ with
$x \ne y$. -/
@[simp]
theorem hasPairType_one_iff :
    HasPairType op i j 1 ↔
      ∃ x y : A, x ≠ y ∧ op i i = x ∧ op i j = y ∧ op j i = y ∧ op j j = y := by
  simp [HasPairType, twoTypePattern]

/-- Matrix characterization of type $T_2$: $\begin{pmatrix} y & x \\ y & y \end{pmatrix}$ with
$x \ne y$. -/
@[simp]
theorem hasPairType_two_iff :
    HasPairType op i j 2 ↔
      ∃ x y : A, x ≠ y ∧ op i i = y ∧ op i j = x ∧ op j i = y ∧ op j j = y := by
  simp [HasPairType, twoTypePattern]

/-- Matrix characterization of type $T_3$: $\begin{pmatrix} y & y \\ x & y \end{pmatrix}$ with
$x \ne y$. -/
@[simp]
theorem hasPairType_three_iff :
    HasPairType op i j 3 ↔
      ∃ x y : A, x ≠ y ∧ op i i = y ∧ op i j = y ∧ op j i = x ∧ op j j = y := by
  simp [HasPairType, twoTypePattern]

/-- Matrix characterization of type $T_4$: $\begin{pmatrix} y & y \\ y & x \end{pmatrix}$ with
$x \ne y$. -/
@[simp]
theorem hasPairType_four_iff :
    HasPairType op i j 4 ↔
      ∃ x y : A, x ≠ y ∧ op i i = y ∧ op i j = y ∧ op j i = y ∧ op j j = x := by
  simp [HasPairType, twoTypePattern]

/-- Matrix characterization of type $T_5$: $\begin{pmatrix} x & x \\ y & y \end{pmatrix}$ with
$x \ne y$. -/
@[simp]
theorem hasPairType_five_iff :
    HasPairType op i j 5 ↔
      ∃ x y : A, x ≠ y ∧ op i i = x ∧ op i j = x ∧ op j i = y ∧ op j j = y := by
  simp [HasPairType, twoTypePattern]

/-- Matrix characterization of type $T_6$: $\begin{pmatrix} x & y \\ x & y \end{pmatrix}$ with
$x \ne y$. -/
@[simp]
theorem hasPairType_six_iff :
    HasPairType op i j 6 ↔
      ∃ x y : A, x ≠ y ∧ op i i = x ∧ op i j = y ∧ op j i = x ∧ op j j = y := by
  simp [HasPairType, twoTypePattern]

/-- Matrix characterization of type $T_7$: $\begin{pmatrix} x & y \\ y & x \end{pmatrix}$ with
$x \ne y$. -/
@[simp]
theorem hasPairType_seven_iff :
    HasPairType op i j 7 ↔
      ∃ x y : A, x ≠ y ∧ op i i = x ∧ op i j = y ∧ op j i = y ∧ op j j = x := by
  simp [HasPairType, twoTypePattern]

end PairTypeMatrices

private lemma eq_of_pair_eq_of_lt {A : Type*} [LinearOrder A] {i₁ j₁ i₂ j₂ : A}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (heq : ({i₁, j₁} : Finset A) = {i₂, j₂}) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi₁ : i₁ ∈ ({i₂, j₂} : Finset A) := heq ▸ Finset.mem_insert_self i₁ {j₁}
  have hj₁ : j₁ ∈ ({i₂, j₂} : Finset A) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
  have hi₂ : i₂ ∈ ({i₁, j₁} : Finset A) := heq.symm ▸ Finset.mem_insert_self i₂ {j₂}
  have hj₂ : j₂ ∈ ({i₁, j₁} : Finset A) :=
    heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hj₁ hi₂ hj₂
  rcases hi₁ with rfl | rfl <;> rcases hi₂ with h | h <;> rcases hj₁ with h' | h' <;>
    rcases hj₂ with h'' | h'' <;> exact ⟨by order, by order⟩

/-- For ordered endpoints `i < j`, `HasTwoSetType op {i, j} t` reduces to `HasPairType op i j t`. -/
@[simp]
theorem hasTwoSetType_pair_iff {A : Type*} [LinearOrder A] (op : A → A → A) {i j : A}
    (hij : i < j) (t : Fin 8) :
    HasTwoSetType op {i, j} t ↔ HasPairType op i j t := by
  rw [hasTwoSetType_iff]
  constructor
  · rintro ⟨i', j', hij', heq, hp⟩
    obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_lt hij hij' heq
    exact hp
  · intro hp
    exact ⟨i, j, hij, rfl, hp⟩

/-- For ordered endpoints `i < j`, `HasProperType op {i, j} t` reduces to
`HasPairType op i j t.succ`. -/
theorem hasProperType_pair_iff {A : Type*} [LinearOrder A] (op : A → A → A) {i j : A}
    (hij : i < j) (t : Fin 7) :
    HasProperType op {i, j} t ↔ HasPairType op i j t.succ := by
  rw [hasProperType_iff, hasTwoSetType_pair_iff op hij]

private lemma pattern_neq_of_ne {t₁ t₂ : Fin 8} (hne : t₁ ≠ t₂) :
    ∃ a b c d : Fin 2,
      (twoTypePattern t₁ a b = twoTypePattern t₁ c d ∧
        twoTypePattern t₂ a b ≠ twoTypePattern t₂ c d) ∨
      (twoTypePattern t₂ a b = twoTypePattern t₂ c d ∧
        twoTypePattern t₁ a b ≠ twoTypePattern t₁ c d) := by
  revert t₁ t₂ hne
  decide

/-- For a fixed pair `(i, j)`, `HasPairType op i j t` determines `t` uniquely. -/
theorem hasPairType_unique {A : Type*} {op : A → A → A} {i j : A}
    {t₁ t₂ : Fin 8} (h₁ : HasPairType op i j t₁)
    (h₂ : HasPairType op i j t₂) : t₁ = t₂ := by
  by_contra hne
  obtain ⟨x₁, y₁, hxy₁, h1_00, h1_01, h1_10, h1_11⟩ := h₁
  obtain ⟨x₂, y₂, hxy₂, h2_00, h2_01, h2_10, h2_11⟩ := h₂
  let val : Fin 2 → Fin 2 → A := fun a b ↦
    match a.val, b.val with
    | 0, 0 => op i i
    | 0, 1 => op i j
    | 1, 0 => op j i
    | _, _ => op j j
  have hv₁ (a b : Fin 2) :
      val a b = if twoTypePattern t₁ a b = 0 then x₁ else y₁ := by
    fin_cases a <;> fin_cases b <;> simp [val, h1_00, h1_01, h1_10, h1_11]
  have hv₂ (a b : Fin 2) :
      val a b = if twoTypePattern t₂ a b = 0 then x₂ else y₂ := by
    fin_cases a <;> fin_cases b <;> simp [val, h2_00, h2_01, h2_10, h2_11]
  have hdiff₁ {a b c d : Fin 2} (hpat : twoTypePattern t₁ a b ≠ twoTypePattern t₁ c d) :
      val a b ≠ val c d := by
    have ht1 : t₁ ≠ 0 := by
      intro hz; subst hz; simp [twoTypePattern] at hpat
    have hp1 : twoTypePattern t₁ a b = 0 ∧ twoTypePattern t₁ c d = 1 ∨
        twoTypePattern t₁ a b = 1 ∧ twoTypePattern t₁ c d = 0 := by omega
    rcases hp1 with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;> simp [hv₁, ha, hc, hxy₁ ht1, (hxy₁ ht1).symm]
  have hdiff₂ {a b c d : Fin 2} (hpat : twoTypePattern t₂ a b ≠ twoTypePattern t₂ c d) :
      val a b ≠ val c d := by
    have ht2 : t₂ ≠ 0 := by
      intro hz; subst hz; simp [twoTypePattern] at hpat
    have hp2 : twoTypePattern t₂ a b = 0 ∧ twoTypePattern t₂ c d = 1 ∨
        twoTypePattern t₂ a b = 1 ∧ twoTypePattern t₂ c d = 0 := by omega
    rcases hp2 with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;> simp [hv₂, ha, hc, hxy₂ ht2, (hxy₂ ht2).symm]
  obtain ⟨a, b, c, d, ⟨heq, hne'⟩ | ⟨heq, hne'⟩⟩ := pattern_neq_of_ne hne
  · exact hdiff₂ hne' (by simp [hv₁, heq])
  · exact hdiff₁ hne' (by simp [hv₂, heq])

/-- A 2-element set has at most one type among $T_0, \dots, T_7$. -/
theorem hasTwoSetType_unique {A : Type*} [LinearOrder A] {op : A → A → A} {X : Finset A}
    {t₁ t₂ : Fin 8} (h₁ : HasTwoSetType op X t₁) (h₂ : HasTwoSetType op X t₂) : t₁ = t₂ := by
  obtain ⟨i₁, j₁, hij₁, rfl, hp₁⟩ := h₁
  obtain ⟨i₂, j₂, hij₂, heq, hp₂⟩ := h₂
  obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_lt hij₁ hij₂ heq
  exact hasPairType_unique hp₁ hp₂

/-- Any 2-element subset of a linearly ordered set has a unique decomposition `{i, j}` with
`i < j`. -/
theorem exists_pair_lt_of_card_eq_two {A : Type*} [LinearOrder A] {X : Finset A}
    (hX : X.card = 2) : ∃ i j : A, i < j ∧ X = {i, j} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, rfl⟩
  · exact ⟨b, a, hgt, Finset.pair_comm a b⟩

private lemma absurd_of_three_distinct_mem_four {A : Type*} [DecidableEq A] {a b c u v w z : A}
    (hcard : ({u, v, w, z} : Finset A).card ≤ 2)
    (ha : a ∈ ({u, v, w, z} : Finset A)) (hb : b ∈ ({u, v, w, z} : Finset A))
    (hc : c ∈ ({u, v, w, z} : Finset A)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hsub : ({a, b, c} : Finset A) ⊆ {u, v, w, z} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc3 : ({a, b, c} : Finset A).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have := (Finset.card_le_card hsub).trans hcard
  omega

/-- Every deficient 2-element set belongs to one, and only one, of the eight types
$T_0, \dots, T_7$. -/
theorem isDeficientOp_two_iff_existsUnique_type {A : Type*} [LinearOrder A] (op : A → A → A)
    {X : Finset A} (hX : X.card = 2) :
    IsDeficientOp op X ↔ ∃! t : Fin 8, HasTwoSetType op X t := by
  obtain ⟨i, j, hij, rfl⟩ := exists_pair_lt_of_card_eq_two hX
  have him : opImage op {i, j} = {op i i, op i j, op j i, op j j} := by
    ext z
    simp only [opImage_def, Finset.mem_image₂, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨i, Or.inl rfl, i, Or.inl rfl, rfl⟩
      · exact ⟨i, Or.inl rfl, j, Or.inr rfl, rfl⟩
      · exact ⟨j, Or.inr rfl, i, Or.inl rfl, rfl⟩
      · exact ⟨j, Or.inr rfl, j, Or.inr rfl, rfl⟩
  constructor
  · intro hdef
    have hcard : ({op i i, op i j, op j i, op j j} : Finset A).card ≤ 2 := by
      rw [← him]; exact hdef.trans hX.le
    have hcases : ∃ t : Fin 8, HasPairType op i j t := by
      by_cases h12 : op i j = op i i <;> by_cases h13 : op j i = op i i <;>
        by_cases h14 : op j j = op i i
      · exact ⟨0, (hasPairType_zero_iff op i j).mpr ⟨op i i, rfl, h12, h13, h14⟩⟩
      · exact ⟨4, (hasPairType_four_iff op i j).mpr ⟨op j j, op i i, h14, rfl, h12, h13, rfl⟩⟩
      · exact ⟨3, (hasPairType_three_iff op i j).mpr ⟨op j i, op i i, h13, rfl, h12, rfl, h14⟩⟩
      · by_cases h34 : op j j = op j i
        · exact ⟨5, (hasPairType_five_iff op i j).mpr
            ⟨op i i, op j i, Ne.symm h13, rfl, h12, rfl, h34⟩⟩
        · exact False.elim (absurd_of_three_distinct_mem_four hcard
            (by simp) (by simp) (by simp) (Ne.symm h13) (Ne.symm h14) (Ne.symm h34))
      · exact ⟨2, (hasPairType_two_iff op i j).mpr ⟨op i j, op i i, h12, rfl, rfl, h13, h14⟩⟩
      · by_cases h24 : op j j = op i j
        · exact ⟨6, (hasPairType_six_iff op i j).mpr
            ⟨op i i, op i j, Ne.symm h12, rfl, rfl, h13, h24⟩⟩
        · exact False.elim (absurd_of_three_distinct_mem_four hcard
            (by simp) (by simp) (by simp) (Ne.symm h12) (Ne.symm h14) (Ne.symm h24))
      · by_cases h23 : op j i = op i j
        · exact ⟨7, (hasPairType_seven_iff op i j).mpr
            ⟨op i i, op i j, Ne.symm h12, rfl, rfl, h23, h14⟩⟩
        · exact False.elim (absurd_of_three_distinct_mem_four hcard
            (by simp) (by simp) (by simp) (Ne.symm h12) (Ne.symm h13) (Ne.symm h23))
      · by_cases h23 : op j i = op i j <;> by_cases h24 : op j j = op i j
        · exact ⟨1, (hasPairType_one_iff op i j).mpr
            ⟨op i i, op i j, Ne.symm h12, rfl, rfl, h23, h24⟩⟩
        · exact False.elim (absurd_of_three_distinct_mem_four hcard
            (by simp) (by simp) (by simp) (Ne.symm h12) (Ne.symm h14) (Ne.symm h24))
        · exact False.elim (absurd_of_three_distinct_mem_four hcard
            (by simp) (by simp) (by simp) (Ne.symm h12) (Ne.symm h13) (Ne.symm h23))
        · exact False.elim (absurd_of_three_distinct_mem_four hcard
            (by simp) (by simp) (by simp) (Ne.symm h12) (Ne.symm h13) (Ne.symm h23))
    obtain ⟨t, ht⟩ := hcases
    refine ⟨t, ⟨i, j, hij, rfl, ht⟩, fun t' ht' ↦ hasTwoSetType_unique ht' ⟨i, j, hij, rfl, ht⟩⟩
  · rintro ⟨t, ⟨i', j', hij', heq, hp⟩, -⟩
    obtain ⟨rfl, rfl⟩ := eq_of_pair_eq_of_lt hij hij' heq
    rw [isDeficientOp_iff, hX, him]
    obtain ⟨x, y, -, hii, hij'', hji, hjj⟩ := hp
    have hsub : ({op i i, op i j, op j i, op j j} : Finset A) ⊆ {x, y} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · simp only [hii]; split_ifs <;> tauto
      · simp only [hij'']; split_ifs <;> tauto
      · simp only [hji]; split_ifs <;> tauto
      · simp only [hjj]; split_ifs <;> tauto
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- A 2-element set is deficient iff it has type $T_0$ or one of the seven proper types
$T_1, \dots, T_7$. -/
theorem isDeficientOp_two_iff_typeZero_or_proper {A : Type*} [LinearOrder A] (op : A → A → A)
    {X : Finset A} (hX : X.card = 2) :
    IsDeficientOp op X ↔ HasTwoSetType op X 0 ∨ ∃ t : Fin 7, HasProperType op X t := by
  rw [isDeficientOp_two_iff_existsUnique_type op hX]
  constructor
  · rintro ⟨t, ht, -⟩
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨s, rfl⟩
    · exact Or.inl ht
    · exact Or.inr ⟨s, ht⟩
  · rintro (h0 | ⟨s, hs⟩)
    · exact ⟨0, h0, fun t' ht' ↦ hasTwoSetType_unique ht' h0⟩
    · exact ⟨s.succ, hs, fun t' ht' ↦ hasTwoSetType_unique ht' hs⟩

end TwoSetTypes

/-! ### Random variables counting deficient 2-element subsets -/

section RandomVariables

/-- The random variable $X_{t, n}$ counting 2-element subsets of type $t \in \{0, \dots, 7\}$ in
a labelled groupoid on `Fin n`. -/
noncomputable def countTwoSetType (n : ℕ) (op : Fin n → Fin n → Fin n) (t : Fin 8) : ℕ := by
  classical
  exact #(((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun X ↦ HasTwoSetType op X t)

/-- Filter-cardinality characterization of `countTwoSetType` for any `DecidablePred`. -/
theorem countTwoSetType_eq_card_filter (n : ℕ) (op : Fin n → Fin n → Fin n) (t : Fin 8)
    [DecidablePred (fun X : Finset (Fin n) ↦ HasTwoSetType op X t)] :
    countTwoSetType n op t =
      #(((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun X ↦ HasTwoSetType op X t) := by
  classical
  rw [countTwoSetType]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Positivity characterization for `countTwoSetType`. -/
theorem countTwoSetType_pos_iff {n : ℕ} {op : Fin n → Fin n → Fin n} {t : Fin 8} :
    1 ≤ countTwoSetType n op t ↔
      ∃ X ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, HasTwoSetType op X t := by
  classical
  rw [countTwoSetType_eq_card_filter, Nat.succ_le_iff, Finset.card_pos,
    Finset.filter_nonempty_iff]

/-- The random variable $X_{t+1, n}$ counting 2-element subsets of proper type
`t : Fin 7` ($T_1, \dots, T_7$). -/
noncomputable def countProperType (n : ℕ) (op : Fin n → Fin n → Fin n) (t : Fin 7) : ℕ :=
  countTwoSetType n op t.succ

/-- Unfolding identity for `countProperType`. -/
@[simp, grind =]
theorem countProperType_def (n : ℕ) (op : Fin n → Fin n → Fin n) (t : Fin 7) :
    countProperType n op t = countTwoSetType n op t.succ :=
  rfl

/-- Filter-cardinality characterization of `countProperType` for any `DecidablePred`. -/
theorem countProperType_eq_card_filter (n : ℕ) (op : Fin n → Fin n → Fin n) (t : Fin 7)
    [inst : DecidablePred (fun X : Finset (Fin n) ↦ HasProperType op X t)] :
    countProperType n op t =
      #(((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun X ↦ HasProperType op X t) :=
  @countTwoSetType_eq_card_filter n op t.succ inst

/-- Positivity characterization for `countProperType`. -/
theorem countProperType_pos_iff {n : ℕ} {op : Fin n → Fin n → Fin n} {t : Fin 7} :
    1 ≤ countProperType n op t ↔
      ∃ X ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, HasProperType op X t :=
  countTwoSetType_pos_iff

/-- The total deficient 2-set random variable $X_n = \sum_{t=0}^7 X_{t, n}$ counting all
deficient 2-element subsets in a labelled groupoid on `Fin n`. -/
noncomputable def countDeficientTwo (n : ℕ) (op : Fin n → Fin n → Fin n) : ℕ := by
  classical
  exact #(((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun X ↦ IsDeficientOp op X)

/-- Filter-cardinality characterization of `countDeficientTwo` for any `DecidablePred`. -/
theorem countDeficientTwo_eq_card_filter (n : ℕ) (op : Fin n → Fin n → Fin n)
    [DecidablePred (fun X : Finset (Fin n) ↦ IsDeficientOp op X)] :
    countDeficientTwo n op =
      #(((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun X ↦ IsDeficientOp op X) := by
  classical
  rw [countDeficientTwo]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Positivity characterization for `countDeficientTwo`. -/
theorem countDeficientTwo_pos_iff {n : ℕ} {op : Fin n → Fin n → Fin n} :
    1 ≤ countDeficientTwo n op ↔
      ∃ X : Finset (Fin n), X.card = 2 ∧ IsDeficientOp op X := by
  classical
  rw [countDeficientTwo_eq_card_filter, Nat.succ_le_iff, Finset.card_pos,
    Finset.filter_nonempty_iff]
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- Partition identity $X_n = \sum_{t=0}^7 X_{t, n}$: the total number of deficient 2-element
subsets equals the sum of the counts across types $T_0, \dots, T_7$. -/
theorem countDeficientTwo_eq_sum_countTwoSetType (n : ℕ) (op : Fin n → Fin n → Fin n) :
    countDeficientTwo n op = ∑ t : Fin 8, countTwoSetType n op t := by
  classical
  let s : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  rw [countDeficientTwo_eq_card_filter]
  simp_rw [countTwoSetType_eq_card_filter]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hterm : ∀ X ∈ s,
      (if IsDeficientOp op X then 1 else 0) =
        ∑ t : Fin 8, if HasTwoSetType op X t then 1 else 0 := by
    intro X hX
    have hXc : X.card = 2 := (Finset.mem_powersetCard.mp hX).2
    by_cases hdef : IsDeficientOp op X
    · simp only [hdef, ↓reduceIte]
      obtain ⟨t, ht, huniq⟩ := (isDeficientOp_two_iff_existsUnique_type op hXc).mp hdef
      rw [Finset.sum_eq_single t]
      · simp only [ht, ↓reduceIte]
      · intro t' _ hne
        have hnt' : ¬ HasTwoSetType op X t' := fun ht' ↦ hne (huniq t' ht')
        simp only [hnt', ↓reduceIte]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ t))
    · simp only [hdef, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hnt : ¬ HasTwoSetType op X t := fun ht ↦ hdef
        ((isDeficientOp_two_iff_existsUnique_type op hXc).mpr
          ⟨t, ht, fun t' ht' ↦ hasTwoSetType_unique ht' ht⟩)
      simp only [hnt, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Decomposition $X_n = X_{0, n} + \sum_{t=0}^6 X_{t+1, n}$ separating type $T_0$ from the seven
proper types $T_1, \dots, T_7$. -/
theorem countDeficientTwo_eq_typeZero_add_sum_proper (n : ℕ) (op : Fin n → Fin n → Fin n) :
    countDeficientTwo n op = countTwoSetType n op 0 + ∑ t : Fin 7, countProperType n op t := by
  rw [countDeficientTwo_eq_sum_countTwoSetType, Fin.sum_univ_succ]
  rfl

/-- Positivity of $\sum_{t=0}^6 X_{t+1, n}$ iff some 2-element subset has a proper type
$T_1, \dots, T_7$. -/
theorem sum_countProperType_pos_iff {n : ℕ} {op : Fin n → Fin n → Fin n} :
    1 ≤ ∑ t : Fin 7, countProperType n op t ↔
      ∃ X : Finset (Fin n), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : ∑ t : Fin 7, countProperType n op t = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_contra hne
      have h1 : 1 ≤ countProperType n op t := Nat.one_le_iff_ne_zero.mpr hne
      obtain ⟨X, hXmem, ht⟩ := countProperType_pos_iff.mp h1
      exact hno X (Finset.mem_powersetCard.mp hXmem).2 t ht
    omega
  · rintro ⟨X, hXc, t, ht⟩
    have h1 : 1 ≤ countProperType n op t :=
      countProperType_pos_iff.mpr ⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXc⟩, ht⟩
    have hle : countProperType n op t ≤ ∑ s : Fin 7, countProperType n op s :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
    exact h1.trans hle

end RandomVariables

end Papers.arxiv_2407_16766
