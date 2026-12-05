module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Petersen, Ibrahim Salama, "Arrival of
   information at a target set in a network", arXiv:2406.13033,
   https://arxiv.org/abs/2406.13033, DOI: https://doi.org/10.1007/s00605-025-02066-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace
public import Mathlib.Data.Finset.Max

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Regular Tree Shifts, Arrival Sets, and Completeness

Foundational definitions and Section 2 results from *Arrival of information at a target set in a
network* (`arXiv:2406.13033`, `Arrival2025_03_14.tex`): regular $k$-trees modeled on
`List (Fin k)`, nearest-neighbor transition shifts $X_A$, arrival sets
$\mathcal{A}(i, v_0, \mathcal{T})$, fairness $P(k, n)$ and completeness $P^*(k, n)$, row sums
$s_A$, preliminary observations (1)–(5), and the characterizations of $P^*(k, n)$
(Proposition 2.6) and $P^*(k)$ (Proposition 2.4).

## Main declarations

* `Papers.arxiv_2406_13033.treeLevel`, `Papers.arxiv_2406_13033.treeBall`,
  `Papers.arxiv_2406_13033.treeShift`, `Papers.arxiv_2406_13033.arrivalSet`,
  `Papers.arxiv_2406_13033.IsFairAt`, `Papers.arxiv_2406_13033.IsFair`,
  `Papers.arxiv_2406_13033.IsCompleteAt`, `Papers.arxiv_2406_13033.IsComplete`,
  `Papers.arxiv_2406_13033.IsEventuallyFair`,
  `Papers.arxiv_2406_13033.IsEventuallyComplete`.
* `Papers.arxiv_2406_13033.supportMatrix`, `Papers.arxiv_2406_13033.followerFinset`,
  `Papers.arxiv_2406_13033.rowSum`, `Papers.arxiv_2406_13033.maxRowSum`.
* `Papers.arxiv_2406_13033.exists_treeShift_of_root`,
  `Papers.arxiv_2406_13033.exists_treeShift_agree_on_treeBall`,
  `Papers.arxiv_2406_13033.exists_treeShift_of_path`.
* Observations (1)–(5): `isFair_of_isComplete`, `sinkColMatrix`,
  `erratum_obs2_sinkColMatrix_counterexample`, `pow_pos_of_isFair_of_essential_ring`,
  `isPrimitive_of_isFair_of_essential_ring`, `natPow_pos_of_isFair_of_essential`,
  `isPrimitiveNat_of_isFair_of_essential`, `isFair_of_isFair_succ_dim`,
  `isFair_succ_level_of_isFair`, `isComplete_succ_of_pow_pos_of_pos_row`,
  `isFair_succ_of_pow_pos_of_pos_row`, `isComplete_succ_of_natPow_pos_of_pos_row`,
  `isFair_succ_of_natPow_pos_of_pos_row`, `obs5Matrix`, `not_isFair_obs5Matrix`.
* Characterizations: `isComplete_iff_isFair_and_forall_common_pred` (Proposition 2.6),
  `isEventuallyComplete_iff_exists_pos_row` (Proposition 2.4).

## Source correspondence

* `Arrival2025_03_14.tex`, Section 2:
  - Basic definitions: `treeLevel`, `treeBall`, `treeShift`, `supportMatrix`, `followerFinset`,
    `rowSum`, `maxRowSum`.
  - Definition 2.1: `arrivalSet`.
  - Definition 2.2: `IsFairAt`.
  - Definition 2.3: `IsFair`, `IsComplete`, `IsEventuallyFair`, `IsEventuallyComplete`.
  - Observations (1)–(5): `isFair_of_isComplete`, `erratum_obs2_sinkColMatrix_counterexample`,
    `pow_pos_of_isFair_of_essential_ring`, `isPrimitive_of_isFair_of_essential_ring`,
    `natPow_pos_of_isFair_of_essential`, `isPrimitiveNat_of_isFair_of_essential`,
    `isFair_of_isFair_succ_dim`, `isFair_succ_level_of_isFair`,
    `isFair_succ_of_pow_pos_of_pos_row`, `isFair_succ_of_natPow_pos_of_pos_row`, `obs5Matrix`,
    `not_isFair_obs5Matrix`.
  - Proposition 2.4: `isEventuallyComplete_iff_exists_pos_row`.
  - Proposition 2.6: `isComplete_iff_isFair_and_forall_common_pred`.
-/

@[expose] public section

namespace Papers.«arxiv_2406_13033»

open Set

/-! ### Part 1: Regular trees, nearest-neighbor tree shifts, and arrival sets -/

section TreeDefs

/-- The $n$-th level $L_n$ of the regular $k$-tree, consisting of words of length $n$ in
`List (Fin k)`. -/
def treeLevel (k n : ℕ) : Set (List (Fin k)) := {x | x.length = n}

/-- Definitional expansion of `treeLevel`. -/
theorem treeLevel_def (k n : ℕ) : treeLevel k n = {x | x.length = n} := rfl

/-- Membership characterization for `treeLevel k n`. -/
@[simp, grind =]
theorem mem_treeLevel_iff {k n : ℕ} {x : List (Fin k)} :
    x ∈ treeLevel k n ↔ x.length = n := Iff.rfl

/-- The rooted subtree $\Delta_n$ of height $n$ of the regular $k$-tree, consisting of words of
length at most $n$ in `List (Fin k)`. -/
def treeBall (k n : ℕ) : Set (List (Fin k)) := {x | x.length ≤ n}

/-- Definitional expansion of `treeBall`. -/
theorem treeBall_def (k n : ℕ) : treeBall k n = {x | x.length ≤ n} := rfl

/-- Membership characterization for `treeBall k n`. -/
@[simp, grind =]
theorem mem_treeBall_iff {k n : ℕ} {x : List (Fin k)} :
    x ∈ treeBall k n ↔ x.length ≤ n := Iff.rfl

/-- Every vertex in `treeLevel k n` lies in `treeBall k n`. -/
theorem treeLevel_subset_treeBall (k n : ℕ) : treeLevel k n ⊆ treeBall k n :=
  fun _ hx ↦ le_of_eq hx

variable {D R : Type*}

/-- The tree shift $X_A$ of all valid labelings `List (Fin k) → D` satisfying `0 < A (lam x)
(lam (x ++ [g]))` along every directed edge `(x, x ++ [g])`. -/
def treeShift [Zero R] [LT R] (k : ℕ) (A : Matrix D D R) : Set (List (Fin k) → D) :=
  {lam | ∀ (x : List (Fin k)) (g : Fin k), 0 < A (lam x) (lam (x ++ [g]))}

/-- Definitional expansion of `treeShift`. -/
theorem treeShift_def [Zero R] [LT R] (k : ℕ) (A : Matrix D D R) :
    treeShift k A = {lam | ∀ (x : List (Fin k)) (g : Fin k), 0 < A (lam x) (lam (x ++ [g]))} :=
  rfl

/-- Membership characterization for `treeShift k A`. -/
@[simp, grind =]
theorem mem_treeShift_iff [Zero R] [LT R] {k : ℕ} {A : Matrix D D R} {lam : List (Fin k) → D} :
    lam ∈ treeShift k A ↔ ∀ (x : List (Fin k)) (g : Fin k), 0 < A (lam x) (lam (x ++ [g])) :=
  Iff.rfl

/-- The `{0, 1}` support matrix of `A`, with entry `1` iff `0 < A i j`. -/
noncomputable def supportMatrix [Zero R] [LT R] (A : Matrix D D R) : Matrix D D ℕ := by
  classical exact Matrix.of fun i j ↦ if 0 < A i j then 1 else 0

/-- Definitional expansion of `supportMatrix`. -/
theorem supportMatrix_def [Zero R] [LT R] (A : Matrix D D R) :
    supportMatrix A = Matrix.of fun i j ↦ by classical exact if 0 < A i j then 1 else 0 := rfl

/-- Entrywise evaluation of `supportMatrix A`. -/
@[grind =]
theorem supportMatrix_apply [Zero R] [LT R] (A : Matrix D D R) (i j : D) :
    supportMatrix A i j = by classical exact if 0 < A i j then 1 else 0 := rfl

/-- `0 < supportMatrix A i j` iff `0 < A i j`. -/
@[simp, grind =]
theorem supportMatrix_pos_iff [Zero R] [LT R] {A : Matrix D D R} {i j : D} :
    0 < supportMatrix A i j ↔ 0 < A i j := by
  classical
  rw [supportMatrix_apply]
  split_ifs with h <;> simp [h]

/-- `supportMatrix A i j = 1` iff `0 < A i j`. -/
@[simp, grind =]
theorem supportMatrix_eq_one_iff [Zero R] [LT R] {A : Matrix D D R} {i j : D} :
    supportMatrix A i j = 1 ↔ 0 < A i j := by
  classical
  rw [supportMatrix_apply]
  split_ifs with h <;> simp [h]

/-- Every `supportMatrix A` is a `{0, 1}`-matrix. -/
theorem isZeroOne_supportMatrix [Zero R] [LT R] (A : Matrix D D R) :
    (supportMatrix A).IsZeroOne := fun i j ↦ by
  classical
  rw [supportMatrix_apply]
  split_ifs <;> simp

/-- Replacing `A` by its `{0, 1}` support matrix preserves the tree shift $X_A$. -/
@[simp]
theorem treeShift_supportMatrix [Zero R] [LT R] (k : ℕ) (A : Matrix D D R) :
    treeShift k (supportMatrix A) = treeShift k A := by
  ext lam
  simp [mem_treeShift_iff]

/-- The arrival set $\mathcal{A}(i, v_0, \mathcal{T})$ of restrictions to $\mathcal{T}$ of valid
labelings in `treeShift k A` assigning symbol `i` to vertex `v₀`. -/
def arrivalSet [Zero R] [LT R] {k : ℕ} (A : Matrix D D R) (v₀ : List (Fin k))
    (T : Set (List (Fin k))) (i : D) : Set (T → D) :=
  {xi | ∃ lam ∈ treeShift k A, lam v₀ = i ∧ (fun x : T ↦ lam x.1) = xi}

/-- Definitional expansion of `arrivalSet`. -/
theorem arrivalSet_def [Zero R] [LT R] {k : ℕ} (A : Matrix D D R) (v₀ : List (Fin k))
    (T : Set (List (Fin k))) (i : D) :
    arrivalSet A v₀ T i = {xi | ∃ lam ∈ treeShift k A, lam v₀ = i ∧ (fun x : T ↦ lam x.1) = xi} :=
  rfl

/-- Membership characterization for `arrivalSet A v₀ T i`. -/
@[simp, grind =]
theorem mem_arrivalSet_iff [Zero R] [LT R] {k : ℕ} {A : Matrix D D R} {v₀ : List (Fin k)}
    {T : Set (List (Fin k))} {i : D} {xi : T → D} :
    xi ∈ arrivalSet A v₀ T i ↔
      ∃ lam ∈ treeShift k A, lam v₀ = i ∧ (fun x : T ↦ lam x.1) = xi := Iff.rfl

/-- `A` is $(v_0, \mathcal{T})$-fair if all starting symbols `i, j` yield the same arrival set at
$\mathcal{T}$ from `v₀`. -/
def IsFairAt [Zero R] [LT R] {k : ℕ} (A : Matrix D D R) (v₀ : List (Fin k))
    (T : Set (List (Fin k))) : Prop :=
  ∀ i j : D, arrivalSet A v₀ T i = arrivalSet A v₀ T j

/-- Definitional expansion of `IsFairAt`. -/
theorem isFairAt_def [Zero R] [LT R] {k : ℕ} (A : Matrix D D R) (v₀ : List (Fin k))
    (T : Set (List (Fin k))) :
    IsFairAt A v₀ T = ∀ i j : D, arrivalSet A v₀ T i = arrivalSet A v₀ T j := rfl

/-- Characterization of `IsFairAt A v₀ T` by equality of arrival sets across all symbol pairs. -/
@[simp, grind =]
theorem isFairAt_iff [Zero R] [LT R] {k : ℕ} {A : Matrix D D R} {v₀ : List (Fin k)}
    {T : Set (List (Fin k))} :
    IsFairAt A v₀ T ↔ ∀ i j : D, arrivalSet A v₀ T i = arrivalSet A v₀ T j := Iff.rfl

/-- `A` belongs to $P(k, n)$, i.e., is $(\epsilon, L_n)$-fair on the $k$-tree. -/
def IsFair [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) : Prop :=
  IsFairAt A [] (treeLevel k n)

/-- Definitional expansion of `IsFair`. -/
theorem isFair_def [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) :
    IsFair A k n = IsFairAt A [] (treeLevel k n) := rfl

/-- Characterization of `IsFair A k n` via equality of arrival sets on `treeLevel k n`. -/
@[simp, grind =]
theorem isFair_iff [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ} :
    IsFair A k n ↔
      ∀ i j : D, arrivalSet A [] (treeLevel k n) i = arrivalSet A [] (treeLevel k n) j :=
  Iff.rfl

/-- `A` is $(v_0, \mathcal{T})$-complete if every target configuration `T → D` is achievable from
every initial symbol `i` at `v₀`. -/
def IsCompleteAt [Zero R] [LT R] {k : ℕ} (A : Matrix D D R) (v₀ : List (Fin k))
    (T : Set (List (Fin k))) : Prop :=
  ∀ i : D, arrivalSet A v₀ T i = Set.univ

/-- Definitional expansion of `IsCompleteAt`. -/
theorem isCompleteAt_def [Zero R] [LT R] {k : ℕ} (A : Matrix D D R) (v₀ : List (Fin k))
    (T : Set (List (Fin k))) :
    IsCompleteAt A v₀ T = ∀ i : D, arrivalSet A v₀ T i = Set.univ := rfl

/-- Characterization of `IsCompleteAt A v₀ T`. -/
@[simp, grind =]
theorem isCompleteAt_iff [Zero R] [LT R] {k : ℕ} {A : Matrix D D R} {v₀ : List (Fin k)}
    {T : Set (List (Fin k))} :
    IsCompleteAt A v₀ T ↔ ∀ i : D, arrivalSet A v₀ T i = Set.univ := Iff.rfl

/-- `A` belongs to $P^*(k, n)$, i.e., is $(\epsilon, L_n)$-complete on the $k$-tree. -/
def IsComplete [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) : Prop :=
  IsCompleteAt A [] (treeLevel k n)

/-- Definitional expansion of `IsComplete`. -/
theorem isComplete_def [Zero R] [LT R] (A : Matrix D D R) (k n : ℕ) :
    IsComplete A k n = IsCompleteAt A [] (treeLevel k n) := rfl

/-- Characterization of `IsComplete A k n`. -/
@[simp, grind =]
theorem isComplete_iff [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ} :
    IsComplete A k n ↔ ∀ i : D, arrivalSet A [] (treeLevel k n) i = Set.univ := Iff.rfl

/-- `A` belongs to $P(k) = \bigcup_n P(k, n)$. -/
def IsEventuallyFair [Zero R] [LT R] (A : Matrix D D R) (k : ℕ) : Prop :=
  ∃ n : ℕ, IsFair A k n

/-- Definitional expansion of `IsEventuallyFair`. -/
theorem isEventuallyFair_def [Zero R] [LT R] (A : Matrix D D R) (k : ℕ) :
    IsEventuallyFair A k = ∃ n : ℕ, IsFair A k n := rfl

/-- Characterization of `IsEventuallyFair A k`. -/
@[simp, grind =]
theorem isEventuallyFair_iff [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} :
    IsEventuallyFair A k ↔ ∃ n : ℕ, IsFair A k n := Iff.rfl

/-- `A` belongs to $P^*(k) = \bigcup_n P^*(k, n)$. -/
def IsEventuallyComplete [Zero R] [LT R] (A : Matrix D D R) (k : ℕ) : Prop :=
  ∃ n : ℕ, IsComplete A k n

/-- Definitional expansion of `IsEventuallyComplete`. -/
theorem isEventuallyComplete_def [Zero R] [LT R] (A : Matrix D D R) (k : ℕ) :
    IsEventuallyComplete A k = ∃ n : ℕ, IsComplete A k n := rfl

/-- Characterization of `IsEventuallyComplete A k`. -/
@[simp, grind =]
theorem isEventuallyComplete_iff [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} :
    IsEventuallyComplete A k ↔ ∃ n : ℕ, IsComplete A k n := Iff.rfl

@[simp]
theorem arrivalSet_supportMatrix [Zero R] [LT R] {k : ℕ} (A : Matrix D D R) (v₀ : List (Fin k))
    (T : Set (List (Fin k))) (i : D) :
    arrivalSet (supportMatrix A) v₀ T i = arrivalSet A v₀ T i := by
  ext xi
  simp

theorem isFairAt_supportMatrix_iff [Zero R] [LT R] {A : Matrix D D R} {k : ℕ}
    {v₀ : List (Fin k)} {T : Set (List (Fin k))} :
    IsFairAt (supportMatrix A) v₀ T ↔ IsFairAt A v₀ T := by
  simp

theorem isFair_supportMatrix_iff [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ} :
    IsFair (supportMatrix A) k n ↔ IsFair A k n := by
  simp

theorem isCompleteAt_supportMatrix_iff [Zero R] [LT R] {A : Matrix D D R} {k : ℕ}
    {v₀ : List (Fin k)} {T : Set (List (Fin k))} :
    IsCompleteAt (supportMatrix A) v₀ T ↔ IsCompleteAt A v₀ T := by
  simp

theorem isComplete_supportMatrix_iff [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ} :
    IsComplete (supportMatrix A) k n ↔ IsComplete A k n := by
  simp

theorem isEventuallyFair_supportMatrix_iff [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} :
    IsEventuallyFair (supportMatrix A) k ↔ IsEventuallyFair A k := by
  simp [IsEventuallyFair]

theorem isEventuallyComplete_supportMatrix_iff [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} :
    IsEventuallyComplete (supportMatrix A) k ↔ IsEventuallyComplete A k := by
  simp [IsEventuallyComplete]

end TreeDefs

/-! ### Part 2: Followers, row sums, and finite-tree extensions -/

section FollowersAndRowSums

variable {D : Type*} [Fintype D]

/-- The set $S(i) = \{j \in D \mid A(i, j) = 1\}$ of allowed followers of $i$ for a
`ℕ`-matrix `A`. -/
def followerFinset (A : Matrix D D ℕ) (i : D) : Finset D := by
  classical exact Finset.univ.filter fun j ↦ A i j = 1

/-- Definitional expansion of `followerFinset`. -/
theorem followerFinset_def (A : Matrix D D ℕ) (i : D) :
    followerFinset A i = by classical exact Finset.univ.filter fun j ↦ A i j = 1 := rfl

/-- Membership characterization for `followerFinset A i`. -/
@[simp, grind =]
theorem mem_followerFinset_iff {A : Matrix D D ℕ} {i j : D} :
    j ∈ followerFinset A i ↔ A i j = 1 := by
  classical simp [followerFinset]

/-- Row sum $|A_i| = \sum_{j \in D} A(i, j)$ of row $i$. -/
def rowSum (A : Matrix D D ℕ) (i : D) : ℕ := ∑ j : D, A i j

/-- Definitional expansion of `rowSum`. -/
theorem rowSum_def (A : Matrix D D ℕ) (i : D) : rowSum A i = ∑ j : D, A i j := rfl

/-- Evaluation of `rowSum A i`. -/
@[simp, grind =]
theorem rowSum_apply (A : Matrix D D ℕ) (i : D) : rowSum A i = ∑ j : D, A i j := rfl

/-- For a `{0, 1}`-matrix `A`, the row sum `rowSum A i` equals `(followerFinset A i).card`. -/
theorem rowSum_eq_card_followerFinset {A : Matrix D D ℕ} (hA : A.IsZeroOne) (i : D) :
    rowSum A i = (followerFinset A i).card := by
  classical
  rw [rowSum_apply, followerFinset_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hA i j with h | h <;> simp [h]

/-- Maximum row sum $s_A = \max_{i \in D} |A_i|$ on a nonempty finite alphabet `D`. -/
def maxRowSum [Nonempty D] (A : Matrix D D ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (rowSum A)

/-- Definitional expansion of `maxRowSum`. -/
theorem maxRowSum_def [Nonempty D] (A : Matrix D D ℕ) :
    maxRowSum A = Finset.univ.sup' Finset.univ_nonempty (rowSum A) := rfl

/-- Every row sum is bounded above by `maxRowSum A`. -/
theorem rowSum_le_maxRowSum [Nonempty D] (A : Matrix D D ℕ) (i : D) :
    rowSum A i ≤ maxRowSum A :=
  Finset.le_sup' (rowSum A) (Finset.mem_univ i)

/-- `maxRowSum A ≤ m` iff every row sum is at most `m`. -/
theorem maxRowSum_le_iff [Nonempty D] {A : Matrix D D ℕ} {m : ℕ} :
    maxRowSum A ≤ m ↔ ∀ i : D, rowSum A i ≤ m := by
  simp [maxRowSum]

/-- `maxRowSum A` is attained at some symbol `i : D`. -/
theorem exists_rowSum_eq_maxRowSum [Nonempty D] (A : Matrix D D ℕ) :
    ∃ i : D, rowSum A i = maxRowSum A := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (rowSum A)
  exact ⟨i, hi.symm⟩

end FollowersAndRowSums

section ExtensionHelpers

private def prefixCount {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x = a then prefixCount a xs + 1 else 0

private theorem prefixCount_le_length {α : Type*} [DecidableEq α] (a : α) (xs : List α) :
    prefixCount a xs ≤ xs.length := by
  induction xs with
  | nil => simp [prefixCount]
  | cons x xs ih =>
    simp only [prefixCount]
    split_ifs
    · simp; omega
    · simp

private theorem prefixCount_replicate {α : Type*} [DecidableEq α] (a : α) (n : ℕ) :
    prefixCount a (List.replicate n a) = n := by
  induction n with
  | zero => simp [prefixCount]
  | succ n ih => simp [List.replicate_succ, prefixCount, ih]

private theorem prefixCount_eq_length_iff {α : Type*} [DecidableEq α] (a : α) (xs : List α) :
    prefixCount a xs = xs.length ↔ ∀ b ∈ xs, b = a := by
  induction xs with
  | nil => simp [prefixCount]
  | cons x xs ih =>
    simp only [prefixCount, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · simp [h, ih]
    · constructor
      · intro hlen; have := prefixCount_le_length a xs; simp at hlen
      · intro hmem; exact False.elim (h hmem.1)

private theorem prefixCount_append_singleton {α : Type*} [DecidableEq α] (a b : α)
    (xs : List α) :
    prefixCount a (xs ++ [b]) =
      if (∀ x ∈ xs, x = a) ∧ b = a then xs.length + 1 else prefixCount a xs := by
  induction xs with
  | nil =>
    simp only [List.nil_append, prefixCount, List.not_mem_nil, IsEmpty.forall_iff, true_and,
      implies_true]
    split_ifs <;> simp
  | cons x xs ih =>
    simp only [List.cons_append, prefixCount, List.mem_cons, forall_eq_or_imp]
    by_cases hx : x = a
    · subst hx
      rw [ite_eq_left rfl, ite_eq_left rfl, ih]
      by_cases h1 : ∀ y ∈ xs, y = x
      · by_cases h2 : b = x
        · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨⟨rfl, h1⟩, h2⟩]; rfl
        · rw [ite_eq_right fun h ↦ h2 h.2, ite_eq_right fun h ↦ h2 h.2]
      · rw [ite_eq_right fun h ↦ h1 h.1, ite_eq_right fun h ↦ h1 h.1.2]
    · rw [ite_eq_right hx, ite_eq_right hx]
      split_ifs with h
      · exact False.elim (hx h.1.1)
      · rfl

private theorem pow_apply_nonneg_of_nonneg {D R : Type*} [Fintype D] [DecidableEq D]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix D D R}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ (n : ℕ) (i j : D), 0 ≤ (A ^ n) i j
  | 0, i, j => by
    by_cases h : i = j <;> simp [h]
  | n + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (pow_apply_nonneg_of_nonneg hA n i c) (hA c j)

private theorem pow_pos_of_path {D R : Type*} [Fintype D] [DecidableEq D]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix D D R}
    (hA : ∀ i j, 0 ≤ A i j) {f : ℕ → D} : ∀ {n : ℕ},
    (∀ m < n, 0 < A (f m) (f (m + 1))) → 0 < (A ^ n) (f 0) (f n)
  | 0, _ => by simp
  | n + 1, hf => by
    have ih := pow_pos_of_path hA (f := f) (n := n) fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)
    rw [pow_succ, Matrix.mul_apply]
    refine lt_of_lt_of_le (mul_pos ih (hf n (Nat.lt_succ_self n))) ?_
    refine Finset.single_le_sum (f := fun c ↦ (A ^ n) (f 0) c * A c (f (n + 1))) ?_
      (Finset.mem_univ (f n))
    intro c _
    exact mul_nonneg (pow_apply_nonneg_of_nonneg hA n (f 0) c) (hA c (f (n + 1)))

private theorem natPow_pos_of_path {D : Type*} [Fintype D] {A : Matrix D D ℕ} {f : ℕ → D} :
    ∀ {n : ℕ}, (∀ m < n, 0 < A (f m) (f (m + 1))) → 0 < (A.natPow n) (f 0) (f n)
  | 0, _ => by classical simp
  | n + 1, hf => by
    have ih := natPow_pos_of_path (A := A) (f := f) (n := n) fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)
    rw [Matrix.natPow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (Nat.mul_pos ih (hf n (Nat.lt_succ_self n)))
      (Finset.single_le_sum (f := fun c ↦ (A.natPow n) (f 0) c * A c (f (n + 1)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (f n)))

private theorem exists_path_of_pow_pos {D R : Type*} [Fintype D] [DecidableEq D]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix D D R}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ {n : ℕ} {i j : D}, 0 < (A ^ n) i j →
      ∃ p : ℕ → D, p 0 = i ∧ p n = j ∧ ∀ m < n, 0 < A (p m) (p (m + 1))
  | 0, i, j, hpos => by
    have hij : i = j := by by_contra hne; simp [hne] at hpos
    exact ⟨fun _ ↦ i, rfl, hij, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
  | n + 1, i, j, hpos => by
    rw [pow_succ', Matrix.mul_apply] at hpos
    obtain ⟨c, hc⟩ : ∃ c : D, 0 < A i c * (A ^ n) c j := by
      by_contra hnone
      push Not at hnone
      exact absurd (lt_of_lt_of_le hpos (Finset.sum_nonpos fun c _ ↦ hnone c)) (lt_irrefl 0)
    have hAc : 0 < A i c := by
      by_contra hle
      have := le_antisymm (not_lt.mp hle) (hA i c)
      simp [this] at hc
    have hAn : 0 < (A ^ n) c j := by
      by_contra hle
      have := le_antisymm (not_lt.mp hle) (pow_apply_nonneg_of_nonneg hA n c j)
      simp [this] at hc
    obtain ⟨q, hq0, hqn, hq⟩ := exists_path_of_pow_pos hA hAn
    refine ⟨fun m ↦ match m with | 0 => i | r + 1 => q r, rfl, hqn, fun m hm ↦ ?_⟩
    cases m with
    | zero => simpa [hq0] using hAc
    | succ r => exact hq r (Nat.succ_lt_succ_iff.mp hm)

private theorem exists_path_of_natPow_pos {D : Type*} [Fintype D] {A : Matrix D D ℕ} :
    ∀ {n : ℕ} {i j : D}, 0 < (A.natPow n) i j →
      ∃ p : ℕ → D, p 0 = i ∧ p n = j ∧ ∀ m < n, 0 < A (p m) (p (m + 1))
  | 0, i, j, hpos => by
    classical
    have hij : i = j := by by_contra hne; simp [hne] at hpos
    exact ⟨fun _ ↦ i, rfl, hij, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
  | n + 1, i, j, hpos => by
    rw [Matrix.natPow_succ', Matrix.mul_apply] at hpos
    obtain ⟨c, _, hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hc : 0 < A i c * (A.natPow n) c j := Nat.pos_of_ne_zero hcne
    obtain ⟨q, hq0, hqn, hq⟩ := exists_path_of_natPow_pos (Nat.pos_of_mul_pos_left hc)
    refine ⟨fun m ↦ match m with | 0 => i | r + 1 => q r, rfl, hqn, fun m hm ↦ ?_⟩
    cases m with
    | zero => simpa [hq0] using Nat.pos_of_mul_pos_right hc
    | succ r => exact hq r (Nat.succ_lt_succ_iff.mp hm)

variable {D R : Type*} [Zero R] [LT R]

/-- Extends any symbol `i : D` to an infinite valid labeling in `treeShift k A` when `A` is
row-essential (`∀ a, ∃ b, 0 < A a b`). -/
theorem exists_treeShift_of_root {k : ℕ} {A : Matrix D D R} (hrow : ∀ a : D, ∃ b : D, 0 < A a b)
    (i : D) : ∃ lam ∈ treeShift k A, lam [] = i := by
  choose next hnext using hrow
  refine ⟨fun x ↦ next^[x.length] i, fun x g ↦ ?_, rfl⟩
  dsimp only
  rw [List.length_append, List.length_singleton, Function.iterate_succ_apply']
  exact hnext _

/-- Extends any valid labeling on `treeBall k n` to an infinite valid labeling in `treeShift k A`
agreeing on `treeBall k n`, under row-essentiality. -/
theorem exists_treeShift_agree_on_treeBall {k n : ℕ} {A : Matrix D D R}
    (hrow : ∀ a : D, ∃ b : D, 0 < A a b) (lam₀ : List (Fin k) → D)
    (hvalid : ∀ x : List (Fin k), x.length < n → ∀ g : Fin k, 0 < A (lam₀ x) (lam₀ (x ++ [g]))) :
    ∃ lam ∈ treeShift k A, ∀ x : List (Fin k), x.length ≤ n → lam x = lam₀ x := by
  choose next hnext using hrow
  let lam : List (Fin k) → D := fun x ↦
    if hx : x.length ≤ n then lam₀ x else next^[x.length - n] (lam₀ (x.take n))
  refine ⟨lam, fun x g ↦ ?_, fun x hx ↦ dite_eq_left hx⟩
  dsimp only [lam]
  by_cases hxlt : x.length < n
  · have hxle : x.length ≤ n := hxlt.le
    have hx1 : (x ++ [g]).length ≤ n := by simpa using hxlt
    rw [dite_eq_left hxle, dite_eq_left hx1]
    exact hvalid x hxlt g
  · by_cases hxeq : x.length = n
    · have hxle : x.length ≤ n := hxeq.le
      have hx1 : ¬ (x ++ [g]).length ≤ n := by simp [hxeq]
      rw [dite_eq_left hxle, dite_eq_right hx1, List.length_append, List.length_singleton, hxeq,
        Nat.add_sub_cancel_left, Function.iterate_one, List.take_append_of_le_length hxeq.ge,
        List.take_of_length_le hxle]
      exact hnext (lam₀ x)
    · have hgt : n < x.length := Nat.lt_of_le_of_ne (Nat.not_lt.mp hxlt) (Ne.symm hxeq)
      have hxle : ¬ x.length ≤ n := Nat.not_le.mpr hgt
      have hx1 : ¬ (x ++ [g]).length ≤ n := by simp; omega
      rw [dite_eq_right hxle, dite_eq_right hx1]
      have htake : (x ++ [g]).take n = x.take n := List.take_append_of_le_length hgt.le
      have hlen : (x ++ [g]).length - n = (x.length - n) + 1 := by simp; omega
      rw [htake, hlen, Function.iterate_succ_apply']
      exact hnext _

/-- Realizes a finite transition path `c 0, …, c n` along the leftmost ray `List.replicate n g₀`
inside an infinite valid labeling in `treeShift k A`, under `1 ≤ k` and row-essentiality. -/
theorem exists_treeShift_of_path {k n : ℕ} (hk : 1 ≤ k) {A : Matrix D D R}
    (hrow : ∀ a : D, ∃ b : D, 0 < A a b) (c : ℕ → D) (hc : ∀ m < n, 0 < A (c m) (c (m + 1))) :
    ∃ lam ∈ treeShift k A, lam [] = c 0 ∧ lam (List.replicate n ⟨0, hk⟩) = c n := by
  choose next hnext using hrow
  let g0 : Fin k := ⟨0, hk⟩
  let hit : List (Fin k) → ℕ := fun x ↦ min n (prefixCount g0 x)
  let lam : List (Fin k) → D := fun x ↦ next^[x.length - hit x] (c (hit x))
  refine ⟨lam, fun x g ↦ ?_, ?_, ?_⟩
  · have hle : hit x ≤ x.length := le_trans (min_le_right _ _) (prefixCount_le_length g0 x)
    dsimp only [lam]
    by_cases hray : (∀ y ∈ x, y = g0) ∧ g = g0 ∧ x.length < n
    · have hhit_x : hit x = x.length := by
        dsimp only [hit]
        rw [(prefixCount_eq_length_iff g0 x).mpr hray.1]
        exact min_eq_right hray.2.2.le
      have hhit_xg : hit (x ++ [g]) = x.length + 1 := by
        dsimp only [hit]
        rw [prefixCount_append_singleton, ite_eq_left ⟨hray.1, hray.2.1⟩]
        exact min_eq_right hray.2.2
      rw [hhit_x, hhit_xg, Nat.sub_self, List.length_append, List.length_singleton, Nat.sub_self,
        Function.iterate_zero_apply, Function.iterate_zero_apply]
      exact hc x.length hray.2.2
    · have hhit_eq : hit (x ++ [g]) = hit x := by
        dsimp only [hit]
        rw [prefixCount_append_singleton]
        by_cases h1 : (∀ y ∈ x, y = g0) ∧ g = g0
        · rw [ite_eq_left h1, (prefixCount_eq_length_iff g0 x).mpr h1.1]
          have hlen_n : n ≤ x.length := by
            by_contra hlt
            exact hray ⟨h1.1, h1.2, Nat.not_le.mp hlt⟩
          rw [min_eq_left hlen_n, min_eq_left (Nat.le_succ_of_le hlen_n)]
        · rw [ite_eq_right h1]
      rw [hhit_eq, List.length_append, List.length_singleton, show x.length + 1 - hit x =
        (x.length - hit x) + 1 by omega, Function.iterate_succ_apply']
      exact hnext _
  · dsimp only [lam, hit]
    simp [prefixCount]
  · dsimp only [lam, hit]
    rw [prefixCount_replicate, min_self, List.length_replicate, Nat.sub_self,
      Function.iterate_zero_apply]

/-- If `lam ∈ treeShift k A` and `1 ≤ k`, then `lam x` has at least one allowed follower. -/
theorem exists_follower_of_mem_treeShift {k : ℕ} (hk : 1 ≤ k) {A : Matrix D D R}
    {lam : List (Fin k) → D} (hlam : lam ∈ treeShift k A) (x : List (Fin k)) :
    ∃ b : D, 0 < A (lam x) b :=
  ⟨lam (x ++ [⟨0, hk⟩]), hlam x ⟨0, hk⟩⟩

end ExtensionHelpers

/-! ### Part 3: Preliminary Observations (1)–(5) -/

section Observations

/-- **Observation (1)**: For all $k, n$, $P^*(k, n) \subseteq P(k, n)$. -/
theorem isFair_of_isComplete {D R : Type*} [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    (hcomp : IsComplete A k n) : IsFair A k n := fun i j ↦ by
  rw [hcomp i, hcomp j]

/-- The $2 \times 2$ column-sink `{0, 1}`-matrix `[[1, 0], [1, 0]]`, which is row-essential and in
$P(k, n)$ for every $k, n \ge 1$, yet has column `1` identically zero and is not primitive. -/
def sinkColMatrix : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional expansion of `sinkColMatrix`. -/
theorem sinkColMatrix_def :
    sinkColMatrix = Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `sinkColMatrix`. -/
@[simp, grind =]
theorem sinkColMatrix_apply (i j : Fin 2) :
    sinkColMatrix i j = if j = 0 then 1 else 0 := rfl

/-- `sinkColMatrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_sinkColMatrix : sinkColMatrix.IsZeroOne := fun _ j ↦ by
  fin_cases j <;> simp

private theorem sinkColMatrix_pow_one_col_eq_zero :
    ∀ {m : ℕ}, 1 ≤ m → ∀ i : Fin 2, (sinkColMatrix ^ m) i 1 = 0 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro i; simp
  | succ m _ _ =>
    intro i
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp

/-- **Erratum 1 counterexample (Observation (2), line 175)**: Even a row-essential `{0, 1}`-matrix
with $X_A \ne \emptyset$ in $\bigcap_{k \ge 1, n \ge 1} P(k, n)$ need not satisfy $A^n > 0$ or
be primitive, because Observation (2) omits column-essentiality. -/
theorem erratum_obs2_sinkColMatrix_counterexample :
    sinkColMatrix.IsZeroOne ∧
    (∀ i : Fin 2, ∃ j : Fin 2, 0 < sinkColMatrix i j) ∧
    (∀ k ≥ 1, ∀ n ≥ 1, IsFair sinkColMatrix k n) ∧
    (∀ n ≥ 1, ¬ ∀ i j : Fin 2, 0 < (sinkColMatrix ^ n) i j) ∧
    ¬ sinkColMatrix.IsPrimitiveNat := by
  refine ⟨isZeroOne_sinkColMatrix, fun _ ↦ ⟨0, by simp⟩, fun k _ n hn ↦ ?_, ?_, ?_⟩
  · intro i j
    have harr : ∀ a : Fin 2, arrivalSet sinkColMatrix [] (treeLevel k n) a =
        {fun _ : treeLevel k n ↦ 0} := fun a ↦ by
      ext xi
      simp only [mem_arrivalSet_iff, mem_treeShift_iff, mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨lam, hlam, _, rfl⟩
        ext ⟨x, hx⟩
        obtain ⟨u, g, rfl⟩ : ∃ u : List (Fin k), ∃ g : Fin k, x = u ++ [g] := by
          have hne : x ≠ [] := fun h0 ↦ by simp [h0] at hx; omega
          exact ⟨x.dropLast, x.getLast hne, (List.dropLast_append_getLast hne).symm⟩
        have hpos := hlam u g
        generalize hval : lam (u ++ [g]) = v at hpos ⊢
        fin_cases v
        · rfl
        · simp at hpos
      · rintro rfl
        refine ⟨fun x ↦ if x = [] then a else 0, fun x g ↦ ?_, rfl, ?_⟩
        · have hxne : x ++ [g] ≠ [] := by simp
          simp only [hxne, ↓reduceIte]
          split_ifs <;> simp
        · ext ⟨x, hx⟩
          have hxne : x ≠ [] := fun h0 ↦ by simp [h0] at hx; omega
          simp [hxne]
    rw [harr i, harr j]
  · intro n hn hpos
    have h01 := hpos 0 1
    rw [sinkColMatrix_pow_one_col_eq_zero hn 0] at h01
    exact lt_irrefl 0 h01
  · rw [Matrix.isPrimitiveNat_iff_pow]
    rintro ⟨K, hK, hpos⟩
    have h01 := hpos 0 1
    rw [sinkColMatrix_pow_one_col_eq_zero hK 0] at h01
    exact lt_irrefl 0 h01

private theorem exists_path_of_isFair_of_essential {D R : Type*} [Zero R] [LT R]
    {A : Matrix D D R} (hrow : ∀ i : D, ∃ j : D, 0 < A i j) (hcol : ∀ j : D, ∃ i : D, 0 < A i j)
    {k n : ℕ} (hk : 1 ≤ k) (hfair : IsFair A k n) (i j : D) :
    ∃ f : ℕ → D, f 0 = i ∧ f n = j ∧ ∀ m < n, 0 < A (f m) (f (m + 1)) := by
  choose prev hprev using hcol
  let c : ℕ → D := fun m ↦ prev^[n - m] j
  have hc_step : ∀ m < n, 0 < A (c m) (c (m + 1)) := fun m hm ↦ by
    dsimp only [c]
    rw [show n - m = (n - (m + 1)) + 1 by omega, Function.iterate_succ_apply']
    exact hprev _
  obtain ⟨lam, hlam_shift, hlam_root, hlam_end⟩ := exists_treeShift_of_path hk hrow c hc_step
  have harr : (fun x : treeLevel k n ↦ lam x.1) ∈ arrivalSet A [] (treeLevel k n) (c 0) :=
    ⟨lam, hlam_shift, hlam_root, rfl⟩
  rw [hfair (c 0) i] at harr
  obtain ⟨lam', hlam'_shift, hlam'_root, hlam'_eq⟩ := harr
  let g0 : Fin k := ⟨0, hk⟩
  refine ⟨fun m ↦ lam' (List.replicate m g0), hlam'_root, ?_, fun m _ ↦ ?_⟩
  · have hmem : List.replicate n g0 ∈ treeLevel k n := by simp
    have hval := congrFun hlam'_eq ⟨List.replicate n g0, hmem⟩
    dsimp only at hval ⊢
    rw [hval, hlam_end]
    simp [c]
  · dsimp only
    rw [List.replicate_succ']
    exact hlam'_shift (List.replicate m g0) g0

/-- Repaired **Observation (2)** over any strict ordered ring `R`: if $k \ge 1$, `A` is
nonnegative and **row-and-column essential**, and $A \in P(k, n)$, then $(A^n)_{i, j} > 0$ for all
`i, j`. -/
theorem pow_pos_of_isFair_of_essential_ring {D R : Type*} [Fintype D] [DecidableEq D]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix D D R}
    (hAnonneg : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i : D, ∃ j : D, 0 < A i j) (hcol : ∀ j : D, ∃ i : D, 0 < A i j)
    {k n : ℕ} (hk : 1 ≤ k) (hfair : IsFair A k n) (i j : D) : 0 < (A ^ n) i j := by
  obtain ⟨f, hf0, hfn, hstep⟩ := exists_path_of_isFair_of_essential hrow hcol hk hfair i j
  rw [← hf0, ← hfn]
  exact pow_pos_of_path hAnonneg hstep

/-- Repaired **Observation (2)** (primitivity) over any strict ordered ring `R`: if $k \ge 1$,
`A` is nonnegative and **row-and-column essential**, and $A \in P(k, n)$, then `A.IsPrimitive`. -/
theorem isPrimitive_of_isFair_of_essential_ring {D R : Type*} [Fintype D] [DecidableEq D]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix D D R}
    (hAnonneg : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i : D, ∃ j : D, 0 < A i j) (hcol : ∀ j : D, ∃ i : D, 0 < A i j)
    {k n : ℕ} (hk : 1 ≤ k) (hfair : IsFair A k n) : A.IsPrimitive := by
  refine ⟨hAnonneg, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun i j ↦ ?_⟩
    obtain ⟨lam, hlam, hlam_root⟩ := exists_treeShift_of_root (k := k) hrow i
    have harr : (fun x : treeLevel k 0 ↦ lam x.1) ∈ arrivalSet A [] (treeLevel k 0) i :=
      ⟨lam, hlam, hlam_root, rfl⟩
    rw [hfair i j] at harr
    obtain ⟨lam', _, hlam'_root, hlam'_eq⟩ := harr
    have h0 : lam' [] = lam [] := congrFun hlam'_eq ⟨[], rfl⟩
    obtain rfl : i = j := hlam_root.symm.trans (h0.symm.trans hlam'_root)
    obtain ⟨b, hb⟩ := hrow i
    obtain ⟨lam_b, hlam_b, hlam_b_root⟩ := exists_treeShift_of_root (k := k) hrow b
    have harr_b : (fun x : treeLevel k 0 ↦ lam_b x.1) ∈
        arrivalSet A [] (treeLevel k 0) b := ⟨lam_b, hlam_b, hlam_b_root, rfl⟩
    rw [hfair b i] at harr_b
    obtain ⟨lam_b', _, hlam_b'_root, hlam_b'_eq⟩ := harr_b
    have hb_eq : lam_b' [] = lam_b [] := congrFun hlam_b'_eq ⟨[], rfl⟩
    obtain rfl : i = b := hlam_b'_root.symm.trans (hb_eq.trans hlam_b_root)
    simpa [pow_one] using hb
  · exact ⟨n, hn, fun i j ↦ pow_pos_of_isFair_of_essential_ring hAnonneg hrow hcol hk hfair i j⟩

/-- Repaired **Observation (2)** over `ℕ` (using `Matrix.natPow`, without requiring `[DecidableEq
D]`): if $k \ge 1$, `A` is row-and-column essential, and $A \in P(k, n)$, then `0 < (A.natPow n)
i j` for all `i, j`. -/
theorem natPow_pos_of_isFair_of_essential {D : Type*} [Fintype D] {A : Matrix D D ℕ}
    (hrow : ∀ i : D, ∃ j : D, 0 < A i j) (hcol : ∀ j : D, ∃ i : D, 0 < A i j)
    {k n : ℕ} (hk : 1 ≤ k) (hfair : IsFair A k n) (i j : D) : 0 < (A.natPow n) i j := by
  obtain ⟨f, hf0, hfn, hstep⟩ := exists_path_of_isFair_of_essential hrow hcol hk hfair i j
  rw [← hf0, ← hfn]
  exact natPow_pos_of_path hstep

/-- Repaired **Observation (2)** (primitivity) over `ℕ`: if $k \ge 1$, `A` is row-and-column
essential, and $A \in P(k, n)$, then `A.IsPrimitiveNat`. -/
theorem isPrimitiveNat_of_isFair_of_essential {D : Type*} [Fintype D] {A : Matrix D D ℕ}
    (hrow : ∀ i : D, ∃ j : D, 0 < A i j) (hcol : ∀ j : D, ∃ i : D, 0 < A i j)
    {k n : ℕ} (hk : 1 ≤ k) (hfair : IsFair A k n) : A.IsPrimitiveNat := by
  classical
  have hprim := isPrimitive_of_isFair_of_essential_ring (R := ℤ) (A := A.map Nat.cast) (n := n)
    (fun i j ↦ Nat.cast_nonneg _)
    (fun i ↦ let ⟨j, hj⟩ := hrow i; ⟨j, by simpa using hj⟩)
    (fun j ↦ let ⟨i, hi⟩ := hcol j; ⟨i, by simpa using hi⟩)
    hk (fun i j ↦ ?_)
  · exact (Matrix.isPrimitive_map_natCast_iff (R := ℤ) (M := A)).mp hprim
  · ext xi
    simp only [mem_arrivalSet_iff, mem_treeShift_iff, Matrix.map_apply, Nat.cast_pos]
    exact hfair i j |> fun h ↦ by
      have := Set.ext_iff.mp h xi
      simpa [mem_arrivalSet_iff, mem_treeShift_iff] using this

private theorem arrivalSet_dim_subset_arrivalSet_succ_dim {D R : Type*} [Zero R] [LT R]
    {A : Matrix D D R} {k n : ℕ} (hk : 1 ≤ k) {i j : D}
    (hsub : arrivalSet A [] (treeLevel (k + 1) n) i ⊆
      arrivalSet A [] (treeLevel (k + 1) n) j) :
    arrivalSet A [] (treeLevel k n) i ⊆ arrivalSet A [] (treeLevel k n) j := by
  intro xi hxi
  rw [mem_arrivalSet_iff] at hxi ⊢
  obtain ⟨lam, hlam_shift, hlam_root, rfl⟩ := hxi
  let projFin : Fin (k + 1) → Fin k := fun g ↦
    if hg : g.1 < k then ⟨g.1, hg⟩ else ⟨0, hk⟩
  let lamBig : List (Fin (k + 1)) → D := fun x ↦ lam (x.map projFin)
  have hlamBig_shift : lamBig ∈ treeShift (k + 1) A := fun x g ↦ by
    dsimp only [lamBig]
    rw [List.map_append, List.map_singleton]
    exact hlam_shift (x.map projFin) (projFin g)
  have hmem : (fun y : treeLevel (k + 1) n ↦ lamBig y.1) ∈
      arrivalSet A [] (treeLevel (k + 1) n) i :=
    ⟨lamBig, hlamBig_shift, hlam_root, rfl⟩
  obtain ⟨lamBig', hlamBig'_shift, hlamBig'_root, hlamBig'_eq⟩ := hsub hmem
  refine ⟨fun x ↦ lamBig' (x.map Fin.castSucc), fun x g ↦ ?_, hlamBig'_root, ?_⟩
  · simpa [List.map_append] using hlamBig'_shift (x.map Fin.castSucc) g.castSucc
  · ext ⟨x, hx⟩
    have hx' : x.map Fin.castSucc ∈ treeLevel (k + 1) n := by simpa using hx
    have hval := congrFun hlamBig'_eq ⟨x.map Fin.castSucc, hx'⟩
    dsimp only at hval
    have hproj : (x.map Fin.castSucc).map projFin = x := by
      rw [List.map_map]
      have hcomp : projFin ∘ Fin.castSucc = id := by
        ext g
        simp [projFin, g.isLt]
      rw [hcomp, List.map_id]
    simpa [lamBig, hproj] using hval

/-- **Observation (3a)**: $P(k + 1, n) \subseteq P(k, n)$ for $k \ge 1$. -/
theorem isFair_of_isFair_succ_dim {D R : Type*} [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    (hk : 1 ≤ k) (hfair : IsFair A (k + 1) n) : IsFair A k n := fun i j ↦
  Set.Subset.antisymm
    (arrivalSet_dim_subset_arrivalSet_succ_dim hk (hfair i j).subset)
    (arrivalSet_dim_subset_arrivalSet_succ_dim hk (hfair j i).subset)

private theorem arrivalSet_level_subset_arrivalSet_succ_level {D R : Type*} [Zero R] [LT R]
    {A : Matrix D D R} {k n : ℕ} {i j : D}
    (hsub : arrivalSet A [] (treeLevel k n) i ⊆ arrivalSet A [] (treeLevel k n) j) :
    arrivalSet A [] (treeLevel k (n + 1)) i ⊆ arrivalSet A [] (treeLevel k (n + 1)) j := by
  intro xi hxi
  rw [mem_arrivalSet_iff] at hxi ⊢
  obtain ⟨lam, hlam_shift, hlam_root, rfl⟩ := hxi
  have hmem_n : (fun x : treeLevel k n ↦ lam x.1) ∈ arrivalSet A [] (treeLevel k n) i :=
    ⟨lam, hlam_shift, hlam_root, rfl⟩
  obtain ⟨lam', hlam'_shift, hlam'_root, hlam'_eq⟩ := hsub hmem_n
  refine ⟨fun x ↦ if x.length ≤ n then lam' x else lam x, fun x g ↦ ?_, by simpa using hlam'_root,
    ?_⟩
  · by_cases hlt : x.length < n
    · have h1 : (x ++ [g]).length ≤ n := by simp; omega
      simp only [hlt.le, ↓reduceIte, h1]
      exact hlam'_shift x g
    · by_cases heq : x.length = n
      · have h1 : ¬ (x ++ [g]).length ≤ n := by simp; omega
        simp only [heq.le, ↓reduceIte, h1]
        have hagree : lam' x = lam x := congrFun hlam'_eq ⟨x, heq⟩
        rw [hagree]
        exact hlam_shift x g
      · have hgt : ¬ x.length ≤ n := by omega
        have h1 : ¬ (x ++ [g]).length ≤ n := by simp; omega
        simp only [hgt, ↓reduceIte, h1]
        exact hlam_shift x g
  · ext ⟨x, hx⟩
    have hx_gt : ¬ x.length ≤ n := by simp at hx; omega
    simp [hx_gt]

/-- **Observation (3b)**: $P(k, n) \subseteq P(k, n + 1)$ for all $k, n$. -/
theorem isFair_succ_level_of_isFair {D R : Type*} [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ}
    (hfair : IsFair A k n) : IsFair A k (n + 1) := fun i j ↦
  Set.Subset.antisymm
    (arrivalSet_level_subset_arrivalSet_succ_level (hfair i j).subset)
    (arrivalSet_level_subset_arrivalSet_succ_level (hfair j i).subset)

private theorem isComplete_succ_of_path_to_pos_row {D R : Type*} [Zero R] [LT R]
    {A : Matrix D D R} {k n : ℕ} (hrow : ∀ a : D, ∃ b : D, 0 < A a b) {i₀ : D}
    (hi₀ : ∀ j : D, 0 < A i₀ j)
    (hex : ∀ i : D, ∃ p : ℕ → D, p 0 = i ∧ p n = i₀ ∧ ∀ m < n, 0 < A (p m) (p (m + 1))) :
    IsComplete A k (n + 1) := by
  intro i
  ext xi
  simp only [mem_arrivalSet_iff, mem_univ, iff_true]
  obtain ⟨p, hp0, hpn, hstep⟩ := hex i
  classical
  let lam₀ : List (Fin k) → D := fun x ↦
    if hx : x.length = n + 1 then xi ⟨x, hx⟩ else p x.length
  obtain ⟨lam, hlam_shift, hlam_agree⟩ :=
    exists_treeShift_agree_on_treeBall (n := n + 1) hrow lam₀ fun x hx g ↦ by
      dsimp only [lam₀]
      have hx_ne : x.length ≠ n + 1 := by omega
      rw [dite_eq_right hx_ne]
      by_cases hxn : x.length = n
      · have hxg : (x ++ [g]).length = n + 1 := by simp [hxn]
        rw [dite_eq_left hxg, hxn, hpn]
        exact hi₀ _
      · have hxg_ne : (x ++ [g]).length ≠ n + 1 := by simp; omega
        rw [dite_eq_right hxg_ne, List.length_append, List.length_singleton]
        exact hstep x.length (by omega)
  refine ⟨lam, hlam_shift, ?_, ?_⟩
  · rw [hlam_agree [] (Nat.zero_le _)]
    simp [lam₀, hp0]
  · ext ⟨x, hx⟩
    rw [hlam_agree x (Nat.le_of_eq (mem_treeLevel_iff.mp hx))]
    simp [lam₀, mem_treeLevel_iff.mp hx]

/-- Strengthened **Observation (4)** over a strict ordered ring `R`: if $A$ is nonnegative,
$A^n > 0$, and $A$ has a positive row, then $A \in P^*(k, n + 1)$. -/
theorem isComplete_succ_of_pow_pos_of_pos_row {D R : Type*} [Fintype D] [DecidableEq D]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix D D R}
    (hAnonneg : ∀ i j, 0 ≤ A i j) {k n : ℕ} (hpow : ∀ i j : D, 0 < (A ^ n) i j)
    (hposrow : ∃ i₀ : D, ∀ j : D, 0 < A i₀ j) :
    IsComplete A k (n + 1) := by
  obtain ⟨i₀, hi₀⟩ := hposrow
  have hrow : ∀ a : D, ∃ b : D, 0 < A a b := fun a ↦ by
    obtain ⟨p, hp0, hpn, hp⟩ := exists_path_of_pow_pos hAnonneg (hpow a i₀)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨i₀, (hp0.symm.trans hpn) ▸ hi₀ i₀⟩
    · exact ⟨p 1, by simpa [hp0] using hp 0 hn⟩
  exact isComplete_succ_of_path_to_pos_row hrow hi₀
    fun i ↦ exists_path_of_pow_pos hAnonneg (hpow i i₀)

/-- **Observation (4)** over any strict ordered ring `R`: if $A$ is nonnegative, $A^n > 0$, and
$A$ has a positive row, then $A \in P(k, n + 1)$. -/
theorem isFair_succ_of_pow_pos_of_pos_row {D R : Type*} [Fintype D] [DecidableEq D]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix D D R}
    (hAnonneg : ∀ i j, 0 ≤ A i j) {k n : ℕ} (hpow : ∀ i j : D, 0 < (A ^ n) i j)
    (hposrow : ∃ i₀ : D, ∀ j : D, 0 < A i₀ j) :
    IsFair A k (n + 1) :=
  isFair_of_isComplete (isComplete_succ_of_pow_pos_of_pos_row hAnonneg hpow hposrow)

/-- Strengthened **Observation (4)** over `ℕ`: if `A.natPow n` has strictly positive entries and
`A` has a positive row, then $A \in P^*(k, n + 1)$. -/
theorem isComplete_succ_of_natPow_pos_of_pos_row {D : Type*} [Fintype D] {A : Matrix D D ℕ}
    {k n : ℕ} (hpow : ∀ i j : D, 0 < (A.natPow n) i j) (hposrow : ∃ i₀ : D, ∀ j : D, 0 < A i₀ j) :
    IsComplete A k (n + 1) := by
  obtain ⟨i₀, hi₀⟩ := hposrow
  have hrow : ∀ a : D, ∃ b : D, 0 < A a b := fun a ↦ by
    obtain ⟨p, hp0, hpn, hp⟩ := exists_path_of_natPow_pos (hpow a i₀)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨i₀, (hp0.symm.trans hpn) ▸ hi₀ i₀⟩
    · exact ⟨p 1, by simpa [hp0] using hp 0 hn⟩
  exact isComplete_succ_of_path_to_pos_row hrow hi₀
    fun i ↦ exists_path_of_natPow_pos (hpow i i₀)

/-- **Observation (4)** over `ℕ`: if `A.natPow n` has strictly positive entries and `A` has a
positive row, then $A \in P(k, n + 1)$. -/
theorem isFair_succ_of_natPow_pos_of_pos_row {D : Type*} [Fintype D] {A : Matrix D D ℕ}
    {k n : ℕ} (hpow : ∀ i j : D, 0 < (A.natPow n) i j) (hposrow : ∃ i₀ : D, ∀ j : D, 0 < A i₀ j) :
    IsFair A k (n + 1) :=
  isFair_of_isComplete (isComplete_succ_of_natPow_pos_of_pos_row hpow hposrow)

/-- The $3 \times 3$ matrix `[0 1 1 | 1 0 0 | 0 1 0]` of Observation (5). -/
def obs5Matrix : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 1
    | 0, 2 => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Definitional expansion of `obs5Matrix`. -/
theorem obs5Matrix_def :
    obs5Matrix = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 1 => 1
      | 0, 2 => 1
      | 1, 0 => 1
      | 2, 1 => 1
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `obs5Matrix`. -/
@[simp, grind =]
theorem obs5Matrix_apply (i j : Fin 3) :
    obs5Matrix i j =
      match i.1, j.1 with
      | 0, 1 => 1
      | 0, 2 => 1
      | 1, 0 => 1
      | 2, 1 => 1
      | _, _ => 0 := rfl

/-- `obs5Matrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_obs5Matrix : obs5Matrix.IsZeroOne := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp

private def obs5Step (a : Fin 3) (g : Fin 2) : Fin 3 :=
  match a.1, g.1 with
  | 0, 0 => 1
  | 0, _ => 2
  | 1, _ => 0
  | _, _ => 1

private theorem obs5Step_valid (a : Fin 3) (g : Fin 2) : 0 < obs5Matrix a (obs5Step a g) := by
  fin_cases a <;> fin_cases g <;> simp [obs5Step]

private def obs5Canonical (a : Fin 3) (x : List (Fin 2)) : Fin 3 :=
  x.foldl obs5Step a

private theorem obs5Canonical_mem_treeShift (a : Fin 3) :
    obs5Canonical a ∈ treeShift 2 obs5Matrix := fun x g ↦ by
  dsimp only [obs5Canonical]
  rw [List.foldl_concat]
  exact obs5Step_valid _ g

private theorem obs5Canonical_root_forced : ∀ (n : ℕ) (lam : List (Fin 2) → Fin 3),
    lam ∈ treeShift 2 obs5Matrix →
      ((∀ x, x.length = n → lam x = obs5Canonical 0 x) → lam [] = 0) ∧
      ((∀ x, x.length = n → lam x = obs5Canonical 1 x) → lam [] = 1) ∧
      ((∀ x, x.length = n → lam x = obs5Canonical 2 x) → lam [] = 0 ∨ lam [] = 2) := by
  intro n
  induction n with
  | zero =>
    intro lam _
    exact ⟨fun h ↦ h [] rfl, fun h ↦ h [] rfl, fun h ↦ Or.inr (h [] rfl)⟩
  | succ n ih =>
    intro lam hlam
    have hlam0 : (fun x ↦ lam (0 :: x)) ∈ treeShift 2 obs5Matrix := fun x g ↦ by
      simpa [List.cons_append] using hlam (0 :: x) g
    have hlam1 : (fun x ↦ lam (1 :: x)) ∈ treeShift 2 obs5Matrix := fun x g ↦ by
      simpa [List.cons_append] using hlam (1 :: x) g
    obtain ⟨ih0_0, ih0_1, ih0_2⟩ := ih (fun x ↦ lam (0 :: x)) hlam0
    obtain ⟨_, _, ih1_2⟩ := ih (fun x ↦ lam (1 :: x)) hlam1
    have hstep0 := hlam [] 0
    have hstep1 := hlam [] 1
    dsimp only [List.nil_append] at hstep0 hstep1
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have hl0 : lam [0] = 1 := ih0_1 fun x hx ↦ by
        simpa [obs5Canonical, obs5Step] using h0 (0 :: x) (by simpa using hx)
      have hl1 : lam [1] = 0 ∨ lam [1] = 2 := ih1_2 fun x hx ↦ by
        simpa [obs5Canonical, obs5Step] using h0 (1 :: x) (by simpa using hx)
      rw [hl0] at hstep0
      rcases hl1 with h1eq | h1eq <;> rw [h1eq] at hstep1 <;>
        · generalize hr : lam [] = r at hstep0 hstep1
          fin_cases r <;> first | exact rfl | (simp at hstep0 hstep1)
    · have hl0 : lam [0] = 0 := ih0_0 fun x hx ↦ by
        simpa [obs5Canonical, obs5Step] using h1 (0 :: x) (by simpa using hx)
      rw [hl0] at hstep0
      generalize hr : lam [] = r at hstep0 hstep1
      fin_cases r <;> first | exact rfl | (simp at hstep0 hstep1)
    · have hl0 : lam [0] = 1 := ih0_1 fun x hx ↦ by
        simpa [obs5Canonical, obs5Step] using h2 (0 :: x) (by simpa using hx)
      rw [hl0] at hstep0
      generalize hr : lam [] = r at hstep0 hstep1
      fin_cases r <;> first | exact Or.inl rfl | exact Or.inr rfl | (simp at hstep0 hstep1)

/-- **Observation (5)**: `obs5Matrix = [0 1 1 | 1 0 0 | 0 1 0]` is not in $P(2, n)$ for any
`n : ℕ`. -/
theorem not_isFair_obs5Matrix (n : ℕ) : ¬ IsFair obs5Matrix 2 n := by
  intro hfair
  have hmem : (fun x : treeLevel 2 n ↦ obs5Canonical 0 x.1) ∈
      arrivalSet obs5Matrix [] (treeLevel 2 n) 0 :=
    ⟨obs5Canonical 0, obs5Canonical_mem_treeShift 0, rfl, rfl⟩
  rw [hfair 0 1] at hmem
  obtain ⟨lam, hlam, hroot, heq⟩ := hmem
  have h0 : lam [] = 0 :=
    (obs5Canonical_root_forced n lam hlam).1 fun x hx ↦ congrFun heq ⟨x, hx⟩
  have h10 : (1 : Fin 3) = 0 := hroot.symm.trans h0
  exact absurd h10 (by decide)

end Observations

/-! ### Part 4: Characterizations of `P^*(k, n)` and `P^*(k)` -/

section Characterizations

private def treeLastDir {k : ℕ} (hk : 1 ≤ k) : List (Fin k) → Fin k
  | [] => ⟨0, hk⟩
  | [g] => g
  | _ :: xs => treeLastDir hk xs

private theorem treeLastDir_append_singleton {k : ℕ} (hk : 1 ≤ k) (u : List (Fin k))
    (g : Fin k) : treeLastDir hk (u ++ [g]) = g := by
  induction u with
  | nil => rfl
  | cons _ u ih =>
    cases u with
    | nil => rfl
    | cons b us => exact ih

private theorem exists_cycle_label_of_pred {D : Type*} [Finite D] [Nonempty D]
    {R : Type*} [Zero R] [LT R] {A : Matrix D D R} {k : ℕ} (p : D → D)
    (hp : ∀ a : D, 0 < A (p a) a) : ∃ lam ∈ treeShift k A, True := by
  let a₀ : D := Classical.arbitrary D
  obtain ⟨r₁, r₂, hne, hq⟩ := Finite.exists_ne_map_eq_of_infinite (fun r : ℕ ↦ p^[r] a₀)
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this r₂ r₁ hne.symm hq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let m : ℕ := r₂ - r₁
  have hm : 1 ≤ m := by omega
  let c₀ : D := p^[r₁] a₀
  have hper : p^[m] c₀ = c₀ := by
    dsimp only [c₀, m]
    rw [← Function.iterate_add_apply, show r₂ - r₁ + r₁ = r₂ by omega]
    exact hq.symm
  let lam : List (Fin k) → D := fun x ↦ p^[m - 1 - x.length % m] c₀
  refine ⟨lam, fun x g ↦ ?_, trivial⟩
  dsimp only [lam]
  rw [List.length_append, List.length_singleton]
  rcases Nat.eq_or_lt_of_le hm with hm1 | hm1
  · simp only [← hm1, Nat.mod_one, Nat.sub_self, Function.iterate_zero_apply]
    rw [← hm1, Function.iterate_one] at hper
    simpa [hper] using hp c₀
  · have hmod_lt : x.length % m < m := Nat.mod_lt _ hm
    by_cases hlast : x.length % m = m - 1
    · have hsub1 : m - 1 - x.length % m = 0 := by omega
      have hmod_succ : (x.length + 1) % m = 0 := by
        rw [Nat.add_mod, hlast, Nat.mod_eq_of_lt hm1, show m - 1 + 1 = m by omega, Nat.mod_self]
      have hstep : c₀ = p (p^[m - 1] c₀) := by
        have hm_eq : (m - 1) + 1 = m := by omega
        calc
          c₀ = p^[m] c₀ := hper.symm
          _ = p^[(m - 1) + 1] c₀ := by rw [hm_eq]
          _ = p (p^[m - 1] c₀) := Function.iterate_succ_apply' p (m - 1) c₀
      rw [hsub1, Function.iterate_zero_apply, hmod_succ, Nat.sub_zero]
      nth_rw 1 [hstep]
      exact hp _
    · have hmod_succ : (x.length + 1) % m = x.length % m + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_succ, show m - 1 - x.length % m = (m - 1 - (x.length % m + 1)) + 1 by omega,
        Function.iterate_succ_apply']
      exact hp _

private noncomputable def predChainBackSafe {D : Type*} [Nonempty D] {k n : ℕ}
    (xi : treeLevel k n → D) (predOf : (Fin k → D) → D) :
    ℕ → List (Fin k) → D
  | 0, x => if hx : x.length = n then xi ⟨x, hx⟩ else Classical.arbitrary D
  | d + 1, x => predOf fun g ↦ predChainBackSafe xi predOf d (x ++ [g])

/-- **Proposition (`\label{prop:P*}`)**: For $k, n \ge 1$ on a nonempty finite alphabet `D`,
$A \in P^*(k, n)$ if and only if $A \in P(k, n)$ and every $k$-tuple `(a₁, …, aₖ) ∈ D^k` has a
common predecessor $i \in D$ with $A(i, a_g) > 0$ for all $g$. -/
theorem isComplete_iff_isFair_and_forall_common_pred {D R : Type*} [Finite D] [Nonempty D]
    [Zero R] [LT R] {A : Matrix D D R} {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsComplete A k n ↔
      IsFair A k n ∧ ∀ t : Fin k → D, ∃ i : D, ∀ g : Fin k, 0 < A i (t g) := by
  refine ⟨fun hcomp ↦ ⟨isFair_of_isComplete hcomp, fun t ↦ ?_⟩, fun ⟨hfair, hpred⟩ i ↦ ?_⟩
  · let xi : treeLevel k n → D := fun x ↦ t (treeLastDir hk x.1)
    have hmem : xi ∈ arrivalSet A [] (treeLevel k n) (Classical.arbitrary D) := by
      rw [hcomp (Classical.arbitrary D)]
      trivial
    obtain ⟨lam, hlam_shift, _, hlam_eq⟩ := hmem
    let u : List (Fin k) := List.replicate (n - 1) ⟨0, hk⟩
    refine ⟨lam u, fun g ↦ ?_⟩
    have hu_len : (u ++ [g]).length = n := by simp [u]; omega
    have hval := congrFun hlam_eq ⟨u ++ [g], hu_len⟩
    have htg : xi ⟨u ++ [g], hu_len⟩ = t g := by
      dsimp only [xi]
      rw [treeLastDir_append_singleton]
    rw [← htg, ← hval]
    exact hlam_shift u g
  · choose predOf hpredOf using hpred
    have hrow : ∀ a : D, ∃ b : D, 0 < A a b := by
      obtain ⟨lam₀, hlam₀, _⟩ := exists_cycle_label_of_pred (k := k) (A := A)
        (fun a ↦ predOf (fun _ ↦ a)) (fun a ↦ hpredOf (fun _ ↦ a) ⟨0, hk⟩)
      intro a
      have harr : (fun x : treeLevel k n ↦ lam₀ x.1) ∈
          arrivalSet A [] (treeLevel k n) (lam₀ []) :=
        ⟨lam₀, hlam₀, rfl, rfl⟩
      rw [hfair (lam₀ []) a] at harr
      obtain ⟨lam', hlam'_shift, hlam'_root, _⟩ := harr
      rw [← hlam'_root]
      exact exists_follower_of_mem_treeShift hk hlam'_shift []
    ext xi
    simp only [mem_arrivalSet_iff, mem_univ, iff_true]
    let lam₀ : List (Fin k) → D := fun x ↦ predChainBackSafe xi predOf (n - x.length) x
    obtain ⟨lam, hlam_shift, hlam_agree⟩ :=
      exists_treeShift_agree_on_treeBall (n := n) hrow lam₀ fun x hx g ↦ by
        dsimp only [lam₀]
        have hxg_len : (x ++ [g]).length = x.length + 1 := by simp
        have hsub : n - x.length = (n - (x.length + 1)) + 1 := by omega
        rw [hsub, predChainBackSafe, hxg_len]
        exact hpredOf (fun g' ↦ predChainBackSafe xi predOf (n - (x.length + 1)) (x ++ [g'])) g
    have harr : (fun x : treeLevel k n ↦ lam x.1) ∈ arrivalSet A [] (treeLevel k n) (lam []) :=
      ⟨lam, hlam_shift, rfl, rfl⟩
    rw [hfair (lam []) i] at harr
    obtain ⟨lam', hlam'_shift, hlam'_root, hlam'_eq⟩ := harr
    refine ⟨lam', hlam'_shift, hlam'_root, ?_⟩
    rw [hlam'_eq]
    ext ⟨x, hx⟩
    have hx_le : x.length ≤ n := Nat.le_of_eq (mem_treeLevel_iff.mp hx)
    rw [hlam_agree x hx_le]
    have hxn : n - x.length = 0 := by simp [mem_treeLevel_iff.mp hx]
    dsimp only [lam₀]
    rw [hxn, predChainBackSafe]
    exact dite_eq_left (mem_treeLevel_iff.mp hx)

private def specialLabel {D : Type*} {k : ℕ} (succFun : D → Fin k → D) (a : D)
    (x : List (Fin k)) : D :=
  x.foldl succFun a

private theorem specialLabel_mem_treeShift {D : Type*} {k : ℕ} {A : Matrix D D ℕ}
    (succFun : D → Fin k → D) (hsucc : ∀ a g, 0 < A a (succFun a g)) (a : D) :
    specialLabel succFun a ∈ treeShift k A := fun x g ↦ by
  dsimp only [specialLabel]
  rw [List.foldl_concat]
  exact hsucc _ g

private theorem specialLabel_eq_root {D : Type*} [Fintype D] {A : Matrix D D ℕ} {k : ℕ}
    (h01 : A.IsZeroOne) (succFun : D → Fin k → D)
    (hsurj : ∀ i : D, ∀ b ∈ followerFinset A i, ∃ g : Fin k, succFun i g = b)
    (hcard_k : ∀ i : D, (followerFinset A i).card = k)
    (hinj : Function.Injective (followerFinset A)) :
    ∀ (n : ℕ) (a : D) (lam : List (Fin k) → D), lam ∈ treeShift k A →
      (∀ x : List (Fin k), x.length = n → lam x = specialLabel succFun a x) →
      lam [] = a := by
  intro n
  induction n with
  | zero =>
    intro a lam _ hagree
    exact hagree [] rfl
  | succ n ih =>
    intro a lam hlam hagree
    refine ih a lam hlam fun x hx ↦ ?_
    have hsub : followerFinset A (specialLabel succFun a x) ⊆ followerFinset A (lam x) := by
      intro b hb
      obtain ⟨g, rfl⟩ := hsurj (specialLabel succFun a x) b hb
      have hx1 : (x ++ [g]).length = n + 1 := by simp [hx]
      have hl : lam (x ++ [g]) = succFun (specialLabel succFun a x) g := by
        simpa [specialLabel, List.foldl_concat] using hagree (x ++ [g]) hx1
      have hpos := hlam x g
      rw [hl] at hpos
      rw [mem_followerFinset_iff]
      rcases h01 (lam x) _ with h0 | h1
      · rw [h0] at hpos
        exact absurd hpos (lt_irrefl 0)
      · exact h1
    have hle :
        (followerFinset A (lam x)).card ≤ (followerFinset A (specialLabel succFun a x)).card :=
      by rw [hcard_k (lam x), hcard_k (specialLabel succFun a x)]
    have heq : followerFinset A (specialLabel succFun a x) = followerFinset A (lam x) :=
      Finset.eq_of_subset_of_card_le hsub hle
    exact (hinj heq).symm

/-- **Proposition (`\label{prop:positiverow}`)**: Suppose $k \ge 1$, $|D| = k + 1$, and $A$ is a
`{0, 1}` primitive matrix. Then $A \in P^*(k)$ if and only if $A$ has a positive row. -/
theorem isEventuallyComplete_iff_exists_pos_row {D : Type*} [Fintype D] {A : Matrix D D ℕ}
    {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card D = k + 1) (h01 : A.IsZeroOne)
    (hprim : A.IsPrimitiveNat) :
    IsEventuallyComplete A k ↔ ∃ i₀ : D, ∀ j : D, 0 < A i₀ j := by
  classical
  have : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_, ?_⟩
  · intro ⟨n, hcomp⟩
    by_contra hno
    push Not at hno
    have : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨i, j, hij⟩ := exists_pair_ne D
      have hmem : (fun _ : treeLevel k 0 ↦ j) ∈ arrivalSet A [] (treeLevel k 0) i := by
        rw [hcomp i]
        trivial
      obtain ⟨lam, _, hroot, heq⟩ := hmem
      have h0 : lam [] = j := congrFun heq ⟨[], rfl⟩
      exact hij (hroot.symm.trans h0)
    · have hcard_le : ∀ i : D, (followerFinset A i).card ≤ k := fun i ↦ by
        obtain ⟨j, hj⟩ := hno i
        have hnot : j ∉ followerFinset A i := by
          rw [mem_followerFinset_iff]
          omega
        have hsub : followerFinset A i ⊆ Finset.univ.erase j :=
          Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnot⟩
        exact le_trans (Finset.card_le_card hsub) (by simp [hcard])
      by_cases hfull : (∀ i : D, (followerFinset A i).card = k) ∧
          Function.Injective (followerFinset A)
      · obtain ⟨hcard_k, hinj⟩ := hfull
        let equivFin : ∀ i : D, followerFinset A i ≃ Fin k := fun i ↦
          Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_k i])
        let succFun : D → Fin k → D := fun i g ↦ ((equivFin i).symm g).1
        have hsucc_pos : ∀ i g, 0 < A i (succFun i g) := fun i g ↦ by
          have hmem := ((equivFin i).symm g).2
          rw [mem_followerFinset_iff] at hmem
          dsimp only [succFun]
          omega
        have hsucc_surj : ∀ i : D, ∀ b ∈ followerFinset A i, ∃ g : Fin k, succFun i g = b :=
          fun i b hb ↦ ⟨equivFin i ⟨b, hb⟩, by simp [succFun]⟩
        obtain ⟨i, j, hij⟩ := exists_pair_ne D
        have hmem : (fun x : treeLevel k n ↦ specialLabel succFun i x.1) ∈
            arrivalSet A [] (treeLevel k n) j := by
          rw [hcomp j]
          trivial
        obtain ⟨lam, hlam, hroot, heq⟩ := hmem
        have hlam_i := specialLabel_eq_root h01 succFun hsucc_surj hcard_k hinj n i lam hlam
          fun x hx ↦ congrFun heq ⟨x, hx⟩
        exact hij (hlam_i.symm.trans hroot)
      · let cands : Finset (Finset D) := Finset.univ.image fun d : D ↦ Finset.univ.erase d
        have hcands_card : cands.card = Fintype.card D := by
          refine Finset.card_image_of_injective Finset.univ fun d₁ d₂ heq ↦ ?_
          by_contra hne
          have hd : d₁ ∈ Finset.univ.erase d₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          rw [← heq] at hd
          exact (Finset.mem_erase.mp hd).1 rfl
        let hitS : Finset (Finset D) :=
          (Finset.univ.image (followerFinset A)).filter fun S ↦ S.card = k
        have hhit_lt : hitS.card < cands.card := by
          rw [hcands_card]
          by_cases hcards : ∀ i : D, (followerFinset A i).card = k
          · have hnotinj : ¬ Function.Injective (followerFinset A) := fun h ↦ hfull ⟨hcards, h⟩
            have himg_lt : (Finset.univ.image (followerFinset A)).card < Fintype.card D := by
              by_contra hge
              have hle := Finset.card_image_le (f := followerFinset A) (s := Finset.univ)
              rw [Finset.card_univ] at hle
              have heq_card : (Finset.univ.image (followerFinset A)).card =
                  (Finset.univ : Finset D).card := le_antisymm hle (by simpa using hge)
              exact hnotinj fun a b hab ↦
                (Finset.card_image_iff.mp heq_card) (Finset.mem_univ a) (Finset.mem_univ b) hab
            exact lt_of_le_of_lt (Finset.card_filter_le _ _) himg_lt
          · push Not at hcards
            obtain ⟨i₀, hi₀⟩ := hcards
            let fullIdx := Finset.univ.filter fun i : D ↦ (followerFinset A i).card = k
            have hsub_hit : hitS ⊆ fullIdx.image (followerFinset A) := fun S hS ↦ by
              rw [Finset.mem_filter, Finset.mem_image] at hS
              obtain ⟨⟨i, _, rfl⟩, hSk⟩ := hS
              exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSk⟩, rfl⟩
            have hlt_idx : fullIdx.card < Fintype.card D := by
              rw [← Finset.card_univ]
              refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ hi₀ ?_⟩
              exact (Finset.mem_filter.mp (hsub (Finset.mem_univ i₀))).2
            exact lt_of_le_of_lt (Finset.card_le_card hsub_hit)
              (lt_of_le_of_lt Finset.card_image_le hlt_idx)
        have hnot_sub : ¬ cands ⊆ hitS := fun hsub ↦
          absurd (Finset.card_le_card hsub) (not_le.mpr hhit_lt)
        obtain ⟨S, hScands, hSnot⟩ := Finset.not_subset.mp hnot_sub
        obtain ⟨d₀, _, rfl⟩ := Finset.mem_image.mp hScands
        have hScard : (Finset.univ.erase d₀).card = k := by simp [hcard]
        let equivS : Finset.univ.erase d₀ ≃ Fin k :=
          Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
        let t : Fin k → D := fun g ↦ (equivS.symm g).1
        obtain ⟨i, hi⟩ :=
          ((isComplete_iff_isFair_and_forall_common_pred hk hn).mp hcomp).2 t
        have hsubS : Finset.univ.erase d₀ ⊆ followerFinset A i := fun b hb ↦ by
          let g : Fin k := equivS ⟨b, hb⟩
          have htg : t g = b := congrArg Subtype.val (equivS.symm_apply_apply ⟨b, hb⟩)
          have hpos := htg ▸ hi g
          rw [mem_followerFinset_iff]
          rcases h01 i b with h0 | h1
          · rw [h0] at hpos
            exact absurd hpos (lt_irrefl 0)
          · exact h1
        have heqS : followerFinset A i = Finset.univ.erase d₀ :=
          (Finset.eq_of_subset_of_card_le hsubS (by rw [hScard]; exact hcard_le i)).symm
        exact hSnot (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heqS⟩,
          heqS ▸ hScard⟩)
  · intro ⟨i₀, hi₀⟩
    obtain ⟨p, _, hpow⟩ := hprim
    exact ⟨p + 1, isComplete_succ_of_natPow_pos_of_pos_row hpow ⟨i₀, hi₀⟩⟩

end Characterizations

end Papers.«arxiv_2406_13033»
