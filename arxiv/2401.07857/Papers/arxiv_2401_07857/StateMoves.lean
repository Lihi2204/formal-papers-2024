module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07857.Defs

/-!
# Elementary State Moves, Admissibility, Validity, and $\mathbb{Z}^{8,2}$ Examples

The six elementary moves $T_1, \dots, T_6$ on ordered integer-tuple states (using 0-indexed
tuple and position coordinates), their admissibility, validity, and invalidity predicates,
tuple-size and $\mathbb{Z}^{n,p}$ preservation APIs, and the Section 3 $\mathbb{Z}^{8,2}$ benchmark
examples from Borobia and Canogar (`arXiv:2401.07857v1`).

## Main declarations

* `Papers.arxiv_2401_07857.StateMove`
* `Papers.arxiv_2401_07857.StateMove.isType1`, `Papers.arxiv_2401_07857.StateMove.isType2`,
  `Papers.arxiv_2401_07857.StateMove.isType3`, `Papers.arxiv_2401_07857.StateMove.isType1To3`,
  `Papers.arxiv_2401_07857.StateMove.isType1236`
* `Papers.arxiv_2401_07857.StateMove.mergeTuplesAt`,
  `Papers.arxiv_2401_07857.StateMove.mergeSizes`,
  `Papers.arxiv_2401_07857.StateMove.apply`,
  `Papers.arxiv_2401_07857.StateMove.IsAdmissible`,
  `Papers.arxiv_2401_07857.StateMove.IsValid`,
  `Papers.arxiv_2401_07857.StateMove.IsInvalid`
* `Papers.arxiv_2401_07857.StateMove.inZnp_apply`
* `Papers.arxiv_2401_07857.exampleState8`, `Papers.arxiv_2401_07857.exampleState8_moves`

## Source correspondence

* Section 3 (, Definition 14 and $\mathbb{Z}^{8,2}$ examples):
  `StateMove`, `StateMove.apply`, `StateMove.IsAdmissible`, `StateMove.IsValid`,
  `StateMove.IsInvalid`, `exampleState8`, `exampleState8_moves`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07857

/-- The six types of elementary state moves, using 0-indexed tuple and global position indices:
`type1 d` concatenates component tuples `d` and `d + 1`; `type2 i` through `type6 i j` act on
0-indexed global positions `< Φ.totalLen`. -/
inductive StateMove : Type
  /-- $T_1^{(d)^\frown(d+1)}$: concatenate 0-indexed consecutive tuples `d` and `d + 1`. -/
  | type1 (d : ℕ)
  /-- $T_2^i$: increment 0-indexed position `i` by `1`. -/
  | type2 (i : ℕ)
  /-- $T_3^{ij}$: increment `i` by `1` and decrement `j` by `1` (valid on `Φ.entry j ≤ 0`). -/
  | type3 (i j : ℕ)
  /-- $T_4^{ij}$: increment `i` by `1` and decrement `j` by `1` (valid on `0 < Φ.entry j`). -/
  | type4 (i j : ℕ)
  /-- $T_5^{ij}$: increment both `i` and `j` by `1` (valid on `Φ.entry j < 0`). -/
  | type5 (i j : ℕ)
  /-- $T_6^{ij}$: increment both `i` and `j` by `1` (valid on `0 ≤ Φ.entry j`). -/
  | type6 (i j : ℕ)
  deriving DecidableEq, Repr

namespace StateMove

/-- Predicate recognizing moves of type 1. -/
@[expose, simp] def isType1 : StateMove → Prop | type1 _ => True | _ => False

/-- Predicate recognizing moves of type 2. -/
@[expose, simp] def isType2 : StateMove → Prop | type2 _ => True | _ => False

/-- Predicate recognizing moves of type 3. -/
@[expose, simp] def isType3 : StateMove → Prop | type3 _ _ => True | _ => False

/-- Predicate recognizing moves of types 1, 2, or 3. -/
@[expose, simp] def isType1To3 : StateMove → Prop
  | type1 _ | type2 _ | type3 _ _ => True
  | _ => False

/-- Predicate recognizing moves of types 1, 2, 3, or 6 (for the increasing-decreasing law). -/
@[expose, simp] def isType1236 : StateMove → Prop
  | type1 _ | type2 _ | type3 _ _ | type6 _ _ => True
  | _ => False

/-- Decidability of `isType1`. -/
instance instDecidableIsType1 : (M : StateMove) → Decidable M.isType1
  | type1 _ => isTrue trivial
  | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => isFalse id

/-- Decidability of `isType2`. -/
instance instDecidableIsType2 : (M : StateMove) → Decidable M.isType2
  | type2 _ => isTrue trivial
  | type1 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => isFalse id

/-- Decidability of `isType3`. -/
instance instDecidableIsType3 : (M : StateMove) → Decidable M.isType3
  | type3 _ _ => isTrue trivial
  | type1 _ | type2 _ | type4 _ _ | type5 _ _ | type6 _ _ => isFalse id

/-- Decidability of `isType1To3`. -/
instance instDecidableIsType1To3 : (M : StateMove) → Decidable M.isType1To3
  | type1 _ | type2 _ | type3 _ _ => isTrue trivial
  | type4 _ _ | type5 _ _ | type6 _ _ => isFalse id

/-- Decidability of `isType1236`. -/
instance instDecidableIsType1236 : (M : StateMove) → Decidable M.isType1236
  | type1 _ | type2 _ | type3 _ _ | type6 _ _ => isTrue trivial
  | type4 _ _ | type5 _ _ => isFalse id

theorem isType1To3_iff (M : StateMove) :
    M.isType1To3 ↔ M.isType1 ∨ M.isType2 ∨ M.isType3 := by
  cases M <;> simp

theorem isType1To3.isType1236 {M : StateMove} (h : M.isType1To3) : M.isType1236 := by
  cases M <;> simp at h ⊢

/-- Concatenate 0-indexed consecutive elements `d` and `d + 1` of a list of tuples (no-op out of
bounds). -/
@[expose] def mergeTuplesAt : List (List ℤ) → ℕ → List (List ℤ)
  | t₁ :: t₂ :: ts, 0 => (t₁ ++ t₂) :: ts
  | t :: ts, d + 1 => t :: mergeTuplesAt ts d
  | ts, _ => ts

/-- Merge 0-indexed consecutive entries `d` and `d + 1` of a size profile by addition (no-op out
of bounds). -/
@[expose] def mergeSizes : List ℕ → ℕ → List ℕ
  | s₁ :: s₂ :: ss, 0 => (s₁ + s₂) :: ss
  | s :: ss, d + 1 => s :: mergeSizes ss d
  | ss, _ => ss

private theorem map_length_mergeTuplesAt : ∀ (ts : List (List ℤ)) (d : ℕ),
    (mergeTuplesAt ts d).map List.length = mergeSizes (ts.map List.length) d
  | [], _ | [_], 0 | [_], _ + 1 => rfl
  | _ :: _ :: _, 0 => by simp [mergeTuplesAt, mergeSizes]
  | _ :: t₂ :: ts, d + 1 => by
    simp [mergeTuplesAt, mergeSizes, map_length_mergeTuplesAt (t₂ :: ts) d]

private theorem mergeTuplesAt_flatten :
    ∀ (ts : List (List ℤ)) (d : ℕ), (mergeTuplesAt ts d).flatten = ts.flatten
  | [], _ | [_], 0 | [_], _ + 1 => rfl
  | t₁ :: t₂ :: ts, 0 => by simp [mergeTuplesAt, List.append_assoc]
  | t₁ :: t₂ :: ts, d + 1 => by simp [mergeTuplesAt, mergeTuplesAt_flatten (t₂ :: ts) d]

private theorem mergeTuplesAt_of_le :
    ∀ (ts : List (List ℤ)) (d : ℕ), ts.length ≤ d + 1 → mergeTuplesAt ts d = ts
  | [], _, _ | [_], 0, _ | [_], _ + 1, _ => rfl
  | _ :: _ :: _, 0, h => by simp at h
  | t₁ :: t₂ :: ts, d + 1, h => by
    have hlen : (t₂ :: ts).length ≤ d + 1 := by simp only [List.length_cons] at h ⊢; omega
    simp [mergeTuplesAt, mergeTuplesAt_of_le (t₂ :: ts) d hlen]

private theorem mergeTuplesAt_eq_append :
    ∀ (ts : List (List ℤ)) (d : ℕ) (hd : d + 1 < ts.length),
      mergeTuplesAt ts d =
        ts.take d ++ [(ts[d]'(by omega)) ++ (ts[d + 1]'hd)] ++ ts.drop (d + 2)
  | [], _, hd | [_], _, hd => by simp at hd
  | t₁ :: t₂ :: ts, 0, _ => by simp [mergeTuplesAt]
  | t₁ :: t₂ :: ts, d + 1, hd => by
    have hd' : d + 1 < (t₂ :: ts).length := by simp only [List.length_cons] at hd ⊢; omega
    simp [mergeTuplesAt, mergeTuplesAt_eq_append (t₂ :: ts) d hd']

/-- Apply a move `M` to a state `Φ` (returning `Φ` unchanged when `M` is not admissible). -/
@[expose] def apply (M : StateMove) (Φ : IntTupleState) : IntTupleState :=
  match M with
  | type1 d => ⟨mergeTuplesAt Φ.tuples d⟩
  | type2 i => if i < Φ.totalLen then Φ.setEntry i (Φ.entry i + 1) else Φ
  | type3 i j | type4 i j =>
    if i < Φ.totalLen ∧ j < Φ.totalLen ∧ i ≠ j then
      (Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j - 1)
    else Φ
  | type5 i j | type6 i j =>
    if i < Φ.totalLen ∧ j < Φ.totalLen ∧ i ≠ j then
      (Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j + 1)
    else Φ

theorem apply_type4_eq_type3 (i j : ℕ) (Φ : IntTupleState) :
    (type4 i j).apply Φ = (type3 i j).apply Φ := by rfl

theorem apply_type6_eq_type5 (i j : ℕ) (Φ : IntTupleState) :
    (type6 i j).apply Φ = (type5 i j).apply Φ := by rfl

theorem tuples_apply_type1_of_lt {d : ℕ} {Φ : IntTupleState} (hd : d + 1 < Φ.numTuples) :
    ((type1 d).apply Φ).tuples = Φ.tuples.take d ++
      [(Φ.tuples[d]'(by rw [← IntTupleState.numTuples_def]; omega)) ++
        (Φ.tuples[d + 1]'hd)] ++ Φ.tuples.drop (d + 2) :=
  mergeTuplesAt_eq_append Φ.tuples d hd

theorem apply_type1_of_le {d : ℕ} {Φ : IntTupleState} (hd : Φ.numTuples ≤ d + 1) :
    (type1 d).apply Φ = Φ := by
  ext1; exact mergeTuplesAt_of_le Φ.tuples d hd

@[simp, grind =] theorem flatten_apply_type1 (d : ℕ) (Φ : IntTupleState) :
    ((type1 d).apply Φ).flatten = Φ.flatten :=
  mergeTuplesAt_flatten Φ.tuples d

@[simp, grind =] theorem entry_apply_type1 (d : ℕ) (Φ : IntTupleState) (k : ℕ) :
    ((type1 d).apply Φ).entry k = Φ.entry k :=
  IntTupleState.entry_eq_of_flatten_eq (flatten_apply_type1 d Φ) k

theorem sizes_apply_type1 (d : ℕ) (Φ : IntTupleState) :
    ((type1 d).apply Φ).sizes = mergeSizes Φ.sizes d := by
  rw [IntTupleState.sizes_def, IntTupleState.sizes_def]
  exact map_length_mergeTuplesAt Φ.tuples d

theorem sizes_apply_of_not_isType1 {M : StateMove} (hM : ¬ M.isType1) (Φ : IntTupleState) :
    (M.apply Φ).sizes = Φ.sizes := by
  cases M with
  | type1 d => exact absurd trivial hM
  | type2 i => dsimp [apply]; split_ifs <;> simp
  | type3 i j | type4 i j | type5 i j | type6 i j => dsimp [apply]; split_ifs <;> simp

@[simp, grind =] theorem sizes_apply (M : StateMove) (Φ : IntTupleState) :
    (M.apply Φ).sizes = match M with
      | type1 d => mergeSizes Φ.sizes d
      | _ => Φ.sizes := by
  cases M with
  | type1 d => exact sizes_apply_type1 d Φ
  | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ =>
    exact sizes_apply_of_not_isType1 id Φ

theorem numTuples_apply_type1 (d : ℕ) (Φ : IntTupleState) :
    ((type1 d).apply Φ).numTuples =
      if d + 1 < Φ.numTuples then Φ.numTuples - 1 else Φ.numTuples := by
  split_ifs with hd
  · have ht := tuples_apply_type1_of_lt hd
    simp only [IntTupleState.numTuples_def] at hd ⊢
    rw [ht]; simp [Nat.min_eq_left (by omega : d ≤ Φ.tuples.length)]; omega
  · rw [apply_type1_of_le (by omega)]

theorem numTuples_apply_of_not_isType1 {M : StateMove} (hM : ¬ M.isType1) (Φ : IntTupleState) :
    (M.apply Φ).numTuples = Φ.numTuples := by
  rw [← IntTupleState.sizes_length, sizes_apply_of_not_isType1 hM, IntTupleState.sizes_length]

@[simp, grind =] theorem numTuples_apply (M : StateMove) (Φ : IntTupleState) :
    (M.apply Φ).numTuples = match M with
      | type1 d => if d + 1 < Φ.numTuples then Φ.numTuples - 1 else Φ.numTuples
      | _ => Φ.numTuples := by
  cases M with
  | type1 d => exact numTuples_apply_type1 d Φ
  | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ =>
    exact numTuples_apply_of_not_isType1 id Φ

theorem numTuples_apply_le (M : StateMove) (Φ : IntTupleState) :
    (M.apply Φ).numTuples ≤ Φ.numTuples := by
  cases M <;> simp; split_ifs <;> omega

@[simp, grind =] theorem totalLen_apply (M : StateMove) (Φ : IntTupleState) :
    (M.apply Φ).totalLen = Φ.totalLen := by
  cases M with
  | type1 d => simp [IntTupleState.totalLen_def]
  | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ =>
    rw [← IntTupleState.sizes_sum, sizes_apply_of_not_isType1 id Φ, IntTupleState.sizes_sum]

theorem apply_type2_eq_setEntry {i : ℕ} {Φ : IntTupleState} (hi : i < Φ.totalLen) :
    (type2 i).apply Φ = Φ.setEntry i (Φ.entry i + 1) := by simp [apply, hi]

theorem apply_type2_of_le {i : ℕ} {Φ : IntTupleState} (hi : Φ.totalLen ≤ i) :
    (type2 i).apply Φ = Φ := by simp [apply, Nat.not_lt.mpr hi]

theorem apply_type3_eq_setEntry {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
    (type3 i j).apply Φ = (Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j - 1) := by
  simp [apply, hi, hj, hij]

theorem apply_type4_eq_setEntry {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
    (type4 i j).apply Φ = (Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j - 1) :=
  (apply_type4_eq_type3 i j Φ).trans (apply_type3_eq_setEntry hi hj hij)

theorem apply_type5_eq_setEntry {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
    (type5 i j).apply Φ = (Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j + 1) := by
  simp [apply, hi, hj, hij]

theorem apply_type6_eq_setEntry {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
    (type6 i j).apply Φ = (Φ.setEntry i (Φ.entry i + 1)).setEntry j (Φ.entry j + 1) :=
  (apply_type6_eq_type5 i j Φ).trans (apply_type5_eq_setEntry hi hj hij)

@[simp, grind =] theorem flatten_apply_type2 {i : ℕ} {Φ : IntTupleState} (hi : i < Φ.totalLen) :
    ((type2 i).apply Φ).flatten = Φ.flatten.set i (Φ.entry i + 1) := by
  rw [apply_type2_eq_setEntry hi, IntTupleState.flatten_setEntry]

@[simp, grind =] theorem flatten_apply_type3 {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
    ((type3 i j).apply Φ).flatten = (Φ.flatten.set i (Φ.entry i + 1)).set j (Φ.entry j - 1) := by
  rw [apply_type3_eq_setEntry hi hj hij]; simp

@[simp, grind =] theorem flatten_apply_type4 {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
    ((type4 i j).apply Φ).flatten = (Φ.flatten.set i (Φ.entry i + 1)).set j (Φ.entry j - 1) := by
  rw [apply_type4_eq_type3, flatten_apply_type3 hi hj hij]

@[simp, grind =] theorem flatten_apply_type5 {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
    ((type5 i j).apply Φ).flatten = (Φ.flatten.set i (Φ.entry i + 1)).set j (Φ.entry j + 1) := by
  rw [apply_type5_eq_setEntry hi hj hij]; simp

@[simp, grind =] theorem flatten_apply_type6 {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) :
    ((type6 i j).apply Φ).flatten = (Φ.flatten.set i (Φ.entry i + 1)).set j (Φ.entry j + 1) := by
  rw [apply_type6_eq_type5, flatten_apply_type5 hi hj hij]

@[simp, grind =] theorem entry_apply_type2 (i : ℕ) (Φ : IntTupleState) (k : ℕ) :
    ((type2 i).apply Φ).entry k =
      if k = i ∧ i < Φ.totalLen then Φ.entry i + 1 else Φ.entry k := by
  by_cases hi : i < Φ.totalLen
  · rw [apply_type2_eq_setEntry hi, IntTupleState.entry_setEntry]
  · rw [apply_type2_of_le (by omega)]; simp [hi]

theorem entry_apply_type2_self {i : ℕ} {Φ : IntTupleState} (hi : i < Φ.totalLen) :
    ((type2 i).apply Φ).entry i = Φ.entry i + 1 := by simp [hi]

theorem entry_apply_type2_of_ne {i k : ℕ} (Φ : IntTupleState) (hne : k ≠ i) :
    ((type2 i).apply Φ).entry k = Φ.entry k := by simp [hne]

theorem entry_setEntry_pair {Φ : IntTupleState} {i j : ℕ} (hi : i < Φ.totalLen)
    (hj : j < Φ.totalLen) (hij : i ≠ j) (u v : ℤ) (k : ℕ) :
    ((Φ.setEntry i u).setEntry j v).entry k =
      if k = i then u else if k = j then v else Φ.entry k := by
  rw [IntTupleState.entry_setEntry, IntTupleState.entry_setEntry, IntTupleState.totalLen_setEntry]
  by_cases hki : k = i
  · subst hki; simp [hi, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hj, hki]
    · simp [hki, hkj]

@[simp, grind =] theorem entry_apply_type3 {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) (k : ℕ) :
    ((type3 i j).apply Φ).entry k =
      if k = i then Φ.entry i + 1 else if k = j then Φ.entry j - 1 else Φ.entry k := by
  rw [apply_type3_eq_setEntry hi hj hij, entry_setEntry_pair hi hj hij]

@[simp, grind =] theorem entry_apply_type4 {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) (k : ℕ) :
    ((type4 i j).apply Φ).entry k =
      if k = i then Φ.entry i + 1 else if k = j then Φ.entry j - 1 else Φ.entry k := by
  rw [apply_type4_eq_type3, entry_apply_type3 hi hj hij]

@[simp, grind =] theorem entry_apply_type5 {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) (k : ℕ) :
    ((type5 i j).apply Φ).entry k =
      if k = i then Φ.entry i + 1 else if k = j then Φ.entry j + 1 else Φ.entry k := by
  rw [apply_type5_eq_setEntry hi hj hij, entry_setEntry_pair hi hj hij]

@[simp, grind =] theorem entry_apply_type6 {i j : ℕ} {Φ : IntTupleState}
    (hi : i < Φ.totalLen) (hj : j < Φ.totalLen) (hij : i ≠ j) (k : ℕ) :
    ((type6 i j).apply Φ).entry k =
      if k = i then Φ.entry i + 1 else if k = j then Φ.entry j + 1 else Φ.entry k := by
  rw [apply_type6_eq_type5, entry_apply_type5 hi hj hij]

/-- Admissibility of move `M` on `Φ`: 0-indexed indices are in bounds (and distinct for
two-index moves). -/
@[expose] def IsAdmissible (M : StateMove) (Φ : IntTupleState) : Prop :=
  match M with
  | type1 d => d + 1 < Φ.numTuples
  | type2 i => i < Φ.totalLen
  | type3 i j | type4 i j | type5 i j | type6 i j => i < Φ.totalLen ∧ j < Φ.totalLen ∧ i ≠ j

/-- Decidability of `IsAdmissible`. -/
instance instDecidableIsAdmissible : (M : StateMove) → (Φ : IntTupleState) →
    Decidable (M.IsAdmissible Φ)
  | type1 d, Φ => decidable_of_iff (d + 1 < Φ.numTuples) (by rfl)
  | type2 i, Φ => decidable_of_iff (i < Φ.totalLen) (by rfl)
  | type3 i j, Φ | type4 i j, Φ | type5 i j, Φ | type6 i j, Φ =>
    decidable_of_iff (i < Φ.totalLen ∧ j < Φ.totalLen ∧ i ≠ j) (by rfl)

@[simp, grind =] theorem isAdmissible_type1_iff {d : ℕ} {Φ : IntTupleState} :
    (type1 d).IsAdmissible Φ ↔ d + 1 < Φ.numTuples := by rfl

@[simp, grind =] theorem isAdmissible_type2_iff {i : ℕ} {Φ : IntTupleState} :
    (type2 i).IsAdmissible Φ ↔ i < Φ.totalLen := by rfl

@[simp, grind =] theorem isAdmissible_type3_iff {i j : ℕ} {Φ : IntTupleState} :
    (type3 i j).IsAdmissible Φ ↔ i < Φ.totalLen ∧ j < Φ.totalLen ∧ i ≠ j := by rfl

@[simp, grind =] theorem isAdmissible_type4_iff {i j : ℕ} {Φ : IntTupleState} :
    (type4 i j).IsAdmissible Φ ↔ i < Φ.totalLen ∧ j < Φ.totalLen ∧ i ≠ j := by rfl

@[simp, grind =] theorem isAdmissible_type5_iff {i j : ℕ} {Φ : IntTupleState} :
    (type5 i j).IsAdmissible Φ ↔ i < Φ.totalLen ∧ j < Φ.totalLen ∧ i ≠ j := by rfl

@[simp, grind =] theorem isAdmissible_type6_iff {i j : ℕ} {Φ : IntTupleState} :
    (type6 i j).IsAdmissible Φ ↔ i < Φ.totalLen ∧ j < Φ.totalLen ∧ i ≠ j := by rfl

theorem isAdmissible_of_sizes_eq {M : StateMove} {Φ₁ Φ₂ : IntTupleState}
    (hs : Φ₁.sizes = Φ₂.sizes) : M.IsAdmissible Φ₁ ↔ M.IsAdmissible Φ₂ := by
  have hn : Φ₁.numTuples = Φ₂.numTuples := by
    rw [← IntTupleState.sizes_length, ← IntTupleState.sizes_length, hs]
  have ht : Φ₁.totalLen = Φ₂.totalLen := by
    rw [← IntTupleState.sizes_sum, ← IntTupleState.sizes_sum, hs]
  cases M <;> simp [hn, ht]

/-- Validity of move `M` on `Φ` (using 0-indexed coordinates). -/
@[expose] def IsValid (M : StateMove) (Φ : IntTupleState) : Prop :=
  match M with
  | type1 d => d + 1 < Φ.numTuples
  | type2 i => Φ.IsDominantPos i
  | type3 i j => i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ Φ.entry j ≤ 0
  | type4 i j => i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ 0 < Φ.entry j
  | type5 i j => i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ Φ.entry j < 0
  | type6 i j => i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ 0 ≤ Φ.entry j

/-- Decidability of `IsValid`. -/
instance instDecidableIsValid : (M : StateMove) → (Φ : IntTupleState) → Decidable (M.IsValid Φ)
  | type1 d, Φ => decidable_of_iff (d + 1 < Φ.numTuples) (by rfl)
  | type2 i, Φ => decidable_of_iff (Φ.IsDominantPos i) (by rfl)
  | type3 i j, Φ =>
    decidable_of_iff (i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ Φ.entry j ≤ 0) (by rfl)
  | type4 i j, Φ =>
    decidable_of_iff (i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ 0 < Φ.entry j) (by rfl)
  | type5 i j, Φ =>
    decidable_of_iff (i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ Φ.entry j < 0) (by rfl)
  | type6 i j, Φ =>
    decidable_of_iff (i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ 0 ≤ Φ.entry j) (by rfl)

@[simp, grind =] theorem isValid_type1_iff {d : ℕ} {Φ : IntTupleState} :
    (type1 d).IsValid Φ ↔ d + 1 < Φ.numTuples := by rfl

@[simp, grind =] theorem isValid_type2_iff {i : ℕ} {Φ : IntTupleState} :
    (type2 i).IsValid Φ ↔ Φ.IsDominantPos i := by rfl

@[simp, grind =] theorem isValid_type3_iff {i j : ℕ} {Φ : IntTupleState} :
    (type3 i j).IsValid Φ ↔ i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ Φ.entry j ≤ 0 := by rfl

@[simp, grind =] theorem isValid_type4_iff {i j : ℕ} {Φ : IntTupleState} :
    (type4 i j).IsValid Φ ↔ i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ 0 < Φ.entry j := by rfl

@[simp, grind =] theorem isValid_type5_iff {i j : ℕ} {Φ : IntTupleState} :
    (type5 i j).IsValid Φ ↔ i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ Φ.entry j < 0 := by rfl

@[simp, grind =] theorem isValid_type6_iff {i j : ℕ} {Φ : IntTupleState} :
    (type6 i j).IsValid Φ ↔ i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i ∧ 0 ≤ Φ.entry j := by rfl

/-- Invalidity of an admissible move `M` on `Φ`: `M` is admissible for `Φ` but not valid. -/
@[expose] def IsInvalid (M : StateMove) (Φ : IntTupleState) : Prop :=
  M.IsAdmissible Φ ∧ ¬ M.IsValid Φ

theorem isInvalid_def (M : StateMove) (Φ : IntTupleState) :
    M.IsInvalid Φ ↔ M.IsAdmissible Φ ∧ ¬ M.IsValid Φ := by rfl

/-- Decidability of `IsInvalid`. -/
instance instDecidableIsInvalid (M : StateMove) (Φ : IntTupleState) : Decidable (M.IsInvalid Φ) :=
  decidable_of_iff (M.IsAdmissible Φ ∧ ¬ M.IsValid Φ) (isInvalid_def M Φ).symm

theorem IsValid.isAdmissible {M : StateMove} {Φ : IntTupleState} (h : M.IsValid Φ) :
    M.IsAdmissible Φ := by
  cases M with
  | type1 d => exact h
  | type2 i => exact h.lt
  | type3 i j | type4 i j | type5 i j | type6 i j => exact ⟨h.2.1.left_lt, h.2.1.right_lt, h.1⟩

theorem IsInvalid.isAdmissible {M : StateMove} {Φ : IntTupleState} (h : M.IsInvalid Φ) :
    M.IsAdmissible Φ := h.1

theorem IsInvalid.not_isValid {M : StateMove} {Φ : IntTupleState} (h : M.IsInvalid Φ) :
    ¬ M.IsValid Φ := h.2

@[simp] theorem not_isInvalid_type1 (d : ℕ) (Φ : IntTupleState) : ¬ (type1 d).IsInvalid Φ :=
  fun h ↦ h.2 h.1

theorem isValid_cases {M : StateMove} {Φ : IntTupleState} (hV : M.IsValid Φ) :
    (∃ d, M = type1 d ∧ d + 1 < Φ.numTuples) ∨ (∃ i, M = type2 i ∧ Φ.IsDominantPos i) ∨
    (∃ i j, M.apply Φ = (type3 i j).apply Φ ∧ i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i) ∨
    (∃ i j, M.apply Φ = (type5 i j).apply Φ ∧ i ≠ j ∧ Φ.SameTuple i j ∧ Φ.IsDominantPos i) := by
  cases M with
  | type1 d => exact Or.inl ⟨d, rfl, hV⟩
  | type2 i => exact Or.inr (Or.inl ⟨i, rfl, hV⟩)
  | type3 i j | type4 i j => exact Or.inr (Or.inr (Or.inl ⟨i, j, rfl, hV.1, hV.2.1, hV.2.2.1⟩))
  | type5 i j | type6 i j => exact Or.inr (Or.inr (Or.inr ⟨i, j, rfl, hV.1, hV.2.1, hV.2.2.1⟩))

theorem inZnp_apply_type1 {d n p : ℕ} {Φ : IntTupleState}
    (hd : (type1 d).IsAdmissible Φ) (hΦ : Φ.InZnp n p) :
    ((type1 d).apply Φ).InZnp n (p - 1) := by
  rw [isAdmissible_type1_iff] at hd; have hp : Φ.numTuples = p := hΦ.numTuples_eq
  refine ⟨by omega, by have := hΦ.le_n; omega, ?_, ?_, ?_⟩
  · rw [← IntTupleState.numTuples_def, numTuples_apply_type1, hp]; split_ifs with h <;> omega
  · intro t ht; rw [tuples_apply_type1_of_lt hd] at ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ((ht | rfl) | ht)
    · exact hΦ.tuples_ne_nil (List.mem_of_mem_take ht)
    · intro hnil; exact hΦ.tuples_ne_nil (List.getElem_mem _) (List.append_eq_nil_iff.mp hnil).1
    · exact hΦ.tuples_ne_nil (List.mem_of_mem_drop ht)
  · simpa [← IntTupleState.totalLen_def, ← IntTupleState.flatten_def] using hΦ.totalLen_eq

theorem inZnp_apply_of_not_isType1 {M : StateMove} (hM : ¬ M.isType1) (Φ : IntTupleState)
    (n p : ℕ) : (M.apply Φ).InZnp n p ↔ Φ.InZnp n p :=
  IntTupleState.inZnp_of_sizes_eq (sizes_apply_of_not_isType1 hM Φ)

/-- Applying an admissible move preserves membership in $\mathbb{Z}^{n, \cdot}$ (`p` decreases by
`1` on type 1 moves and is unchanged on types 2–6). -/
theorem inZnp_apply {M : StateMove} {Φ : IntTupleState} {n p : ℕ}
    (hM : M.IsAdmissible Φ) (hΦ : Φ.InZnp n p) :
    (M.apply Φ).InZnp n (if M.isType1 then p - 1 else p) := by
  by_cases h1 : M.isType1
  · cases M with
    | type1 d => simpa using inZnp_apply_type1 hM hΦ
    | type2 _ | type3 _ _ | type4 _ _ | type5 _ _ | type6 _ _ => exact absurd h1 id
  · simp only [h1, ↓reduceIte]; exact (inZnp_apply_of_not_isType1 h1 Φ n p).mpr hΦ

private theorem chunkIdx_mergeTuplesAt :
    ∀ (ts : List (List ℤ)) (d k : ℕ), d + 1 < ts.length → k < ts.flatten.length →
      IntTupleState.chunkIdx ((mergeTuplesAt ts d).map List.length) k =
        if IntTupleState.chunkIdx (ts.map List.length) k ≤ d then
          IntTupleState.chunkIdx (ts.map List.length) k
        else IntTupleState.chunkIdx (ts.map List.length) k - 1
  | [], _, _, hd, _ | [_], _, _, hd, _ => by simp at hd
  | t₁ :: t₂ :: ts, 0, k, _, _ => by
    simp only [mergeTuplesAt, List.map_cons, List.length_append, IntTupleState.chunkIdx]
    by_cases h1 : k < t₁.length
    · simp [h1, show k < t₁.length + t₂.length by omega]
    · by_cases h2 : k - t₁.length < t₂.length
      · simp [h1, h2, show k < t₁.length + t₂.length by omega]
      · simp [h1, h2, show ¬ k < t₁.length + t₂.length by omega,
          show k - t₁.length - t₂.length = k - (t₁.length + t₂.length) by omega]
  | t₁ :: t₂ :: ts, d + 1, k, hd, hk => by
    rw [mergeTuplesAt, List.map_cons, List.map_cons, IntTupleState.chunkIdx, IntTupleState.chunkIdx]
    by_cases h1 : k < t₁.length
    · simp [h1]
    · have hd' : d + 1 < (t₂ :: ts).length := by simp only [List.length_cons] at hd ⊢; omega
      have hk' : k - t₁.length < (t₂ :: ts).flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hk ⊢; omega
      rw [chunkIdx_mergeTuplesAt (t₂ :: ts) d (k - t₁.length) hd' hk']; simp only [h1, ↓reduceIte]
      generalize IntTupleState.chunkIdx ((t₂ :: ts).map List.length) (k - t₁.length) = c
      by_cases hcd : c ≤ d
      · simp [hcd]
      · simp [hcd]; omega

theorem tupleIdx_apply_type1 {d k : ℕ} {Φ : IntTupleState}
    (hd : (type1 d).IsAdmissible Φ) (hk : k < Φ.totalLen) :
    ((type1 d).apply Φ).tupleIdx k =
      if Φ.tupleIdx k ≤ d then Φ.tupleIdx k else Φ.tupleIdx k - 1 :=
  chunkIdx_mergeTuplesAt Φ.tuples d k hd hk

theorem sameTuple_apply_type1_iff {d i j : ℕ} {Φ : IntTupleState} (hd : (type1 d).IsAdmissible Φ) :
    ((type1 d).apply Φ).SameTuple i j ↔
      i < Φ.totalLen ∧ j < Φ.totalLen ∧
        (Φ.SameTuple i j ∨ (Φ.tupleIdx i = d ∧ Φ.tupleIdx j = d + 1) ∨
          (Φ.tupleIdx i = d + 1 ∧ Φ.tupleIdx j = d)) := by
  rw [IntTupleState.sameTuple_def, IntTupleState.sameTuple_def, totalLen_apply]
  by_cases hi : i < Φ.totalLen
  · by_cases hj : j < Φ.totalLen
    · rw [tupleIdx_apply_type1 hd hi, tupleIdx_apply_type1 hd hj]
      simp only [hi, hj, true_and]; split_ifs <;> omega
    · simp [hj]
  · simp [hi]

@[grind =] theorem sameTuple_apply_of_not_isType1 {M : StateMove} (hM : ¬ M.isType1)
    (Φ : IntTupleState) (i j : ℕ) : (M.apply Φ).SameTuple i j ↔ Φ.SameTuple i j :=
  IntTupleState.sameTuple_of_sizes_eq (sizes_apply_of_not_isType1 hM Φ) i j

end StateMove

/-- Concrete $\mathbb{Z}^{8, 2}$ benchmark state `((8, -2, -3, 1, -4), (5, -1, -2))`. -/
def exampleState8 : IntTupleState := ⟨[[8, -2, -3, 1, -4], [5, -1, -2]]⟩

/-- Verification of all Section 3 $\mathbb{Z}^{8, 2}$ benchmark moves, validities, and bounds. -/
theorem exampleState8_moves : exampleState8.InZnp 8 2 ∧
    (StateMove.type1 0).apply exampleState8 = ⟨[[8, -2, -3, 1, -4, 5, -1, -2]]⟩ ∧
    (StateMove.type2 5).apply exampleState8 = ⟨[[8, -2, -3, 1, -4], [6, -1, -2]]⟩ ∧
    (StateMove.type2 7).apply exampleState8 = ⟨[[8, -2, -3, 1, -4], [5, -1, -1]]⟩ ∧
    (StateMove.type3 5 7).apply exampleState8 = ⟨[[8, -2, -3, 1, -4], [6, -1, -3]]⟩ ∧
    (StateMove.type4 5 7).apply exampleState8 = ⟨[[8, -2, -3, 1, -4], [6, -1, -3]]⟩ ∧
    (StateMove.type3 0 3).apply exampleState8 = ⟨[[9, -2, -3, 0, -4], [5, -1, -2]]⟩ ∧
    (StateMove.type4 0 3).apply exampleState8 = ⟨[[9, -2, -3, 0, -4], [5, -1, -2]]⟩ ∧
    (StateMove.type3 0 7).apply exampleState8 = ⟨[[9, -2, -3, 1, -4], [5, -1, -3]]⟩ ∧
    (StateMove.type4 0 7).apply exampleState8 = ⟨[[9, -2, -3, 1, -4], [5, -1, -3]]⟩ ∧
    (StateMove.type5 5 7).apply exampleState8 = ⟨[[8, -2, -3, 1, -4], [6, -1, -1]]⟩ ∧
    (StateMove.type6 5 7).apply exampleState8 = ⟨[[8, -2, -3, 1, -4], [6, -1, -1]]⟩ ∧
    (StateMove.type5 0 3).apply exampleState8 = ⟨[[9, -2, -3, 2, -4], [5, -1, -2]]⟩ ∧
    (StateMove.type6 0 3).apply exampleState8 = ⟨[[9, -2, -3, 2, -4], [5, -1, -2]]⟩ ∧
    (StateMove.type5 0 7).apply exampleState8 = ⟨[[9, -2, -3, 1, -4], [5, -1, -1]]⟩ ∧
    (StateMove.type6 0 7).apply exampleState8 = ⟨[[9, -2, -3, 1, -4], [5, -1, -1]]⟩ ∧
    (StateMove.type1 0).IsValid exampleState8 ∧ (StateMove.type2 5).IsValid exampleState8 ∧
    (StateMove.type2 7).IsInvalid exampleState8 ∧
    (StateMove.type3 5 7).IsValid exampleState8 ∧ (StateMove.type4 5 7).IsInvalid exampleState8 ∧
    (StateMove.type3 0 3).IsInvalid exampleState8 ∧ (StateMove.type4 0 3).IsValid exampleState8 ∧
    (StateMove.type3 0 7).IsInvalid exampleState8 ∧ (StateMove.type4 0 7).IsInvalid exampleState8 ∧
    (StateMove.type5 5 7).IsValid exampleState8 ∧ (StateMove.type6 5 7).IsInvalid exampleState8 ∧
    (StateMove.type5 0 3).IsInvalid exampleState8 ∧ (StateMove.type6 0 3).IsValid exampleState8 ∧
    (StateMove.type5 0 7).IsInvalid exampleState8 ∧ (StateMove.type6 0 7).IsInvalid exampleState8 ∧
    ¬ (StateMove.type1 1).IsAdmissible exampleState8 ∧
    ¬ (StateMove.type2 9).IsAdmissible exampleState8 ∧
    ¬ (StateMove.type3 0 8).IsAdmissible exampleState8 ∧
    ¬ (StateMove.type4 10 11).IsAdmissible exampleState8 ∧
    ¬ (StateMove.type5 11 0).IsAdmissible exampleState8 ∧
    ¬ (StateMove.type6 0 12).IsAdmissible exampleState8 := by decide

end Papers.arxiv_2401_07857
