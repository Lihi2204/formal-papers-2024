module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hansen Shieh, Michael Yang, Ashley Yu,
   "Stack-Sorting with Dotted-Pattern-Avoiding Stacks", arXiv:2411.11914 (v2),
   https://arxiv.org/abs/2411.11914. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11914.TStackSortable

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Order, Minimally Sorted, and Highly Sorted Permutations under `s_{1\dot{2}}`

Order of `S_n` under `s_{1\dot{2}}`, enumeration of minimally sorted and `(n - 2)`-stack-sortable
permutations, characterization of `s_{1\dot{2}}^{n-2}(S_n)`, and formalization notes with
counterexamples for the boundary and terminology discrepancies in Section 5 of *Stack-Sorting with
Dotted-Pattern-Avoiding Stacks* (`arXiv:2411.11914v2`).

## Main declarations

- **Periodic points and order**: `isMapPeriodicPt_oneDotTwoStackSort_iff`,
  `orderOfSet_oneDotTwoStackSort_univ`, `orderOfSetZero_oneDotTwoStackSort_univ`,
  `isMinimallySorted_oneDotTwoStackSort_iff`, `isMinimallySortedZero_oneDotTwoStackSort_iff`.
- **Corollary 5.1 (repaired statements & counterexamples)**:
  `card_nSubTwo_stackSortable_oneDotTwo`, `card_minimallySorted_oneDotTwoStackSort`,
  `card_minimallySortedZero_oneDotTwoStackSort`, `card_highlySorted_oneDotTwoStackSort`,
  `card_minimallySorted_oneDotTwoStackSort_two_counterexample`, and
  `card_highlySorted_oneDotTwoStackSort_three_counterexample`.
- **Theorem 5.2**: `range_iterate_oneDotTwoStackSort_sub_two`.

## Source correspondence

Corresponds to `highmin.tex` (lines 4–19, `arXiv:2411.11914v2`):
- `highmin.tex:4`: `orderOfSet_oneDotTwoStackSort_univ`, `orderOfSetZero_oneDotTwoStackSort_univ`.
- Corollary 5.1 (`highmin.tex:6-10`): `card_nSubTwo_stackSortable_oneDotTwo`,
  `card_minimallySorted_oneDotTwoStackSort`, `card_minimallySortedZero_oneDotTwoStackSort`,
  `card_highlySorted_oneDotTwoStackSort`, and the counterexamples at `n = 2` and `n = 3`.
- Theorem 5.2 (`highmin.tex:14-19`): `range_iterate_oneDotTwoStackSort_sub_two`.

## Formalization notes

Documents two discrepancies in Corollary 5.1 (`highmin.tex:6-10`):
1. Under the paper's definition of highly sorted (`nutsandbolts.tex:12`, `introduction.tex:7`),
   the `(n - 2)`-sorted image `s_{1\dot{2}}^{n-2}(S_n)` has cardinality `2` for `n ≥ 2` rather
   than `(n - 1) * (n - 1)!` (proved at `n = 3` in
   `card_highlySorted_oneDotTwoStackSort_three_counterexample`); the quantity `(n - 1) * (n - 1)!`
   counts `(n - 2)`-stack-sortable permutations (`card_nSubTwo_stackSortable_oneDotTwo`).
2. Under the strictly positive order definition `orderOfSet` (`nutsandbolts.tex:10`), at `n = 2`
   both elements of `S_2` have order `1 = ord(S_2)` so there are `2 ≠ (2 - 1)!` minimally sorted
   permutations (`card_minimallySorted_oneDotTwoStackSort_two_counterexample`); the formula
   `(n - 1)!` holds for all `n ≥ 3` under `orderOfSet` and for all `n ≥ 1` under the nonnegative
   convention `orderOfSetZero`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_11914

/-! ### 1. Periodic points and order of `s_{1\dot{2}}` -/

section OrderOneDotTwo

private lemma iterate_mul_eq_self_of_iterate_eq_self {α : Type*} (f : α → α) {x : α} {p : ℕ}
    (h : f^[p] x = x) (k : ℕ) : f^[k * p] x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, h, ih]

/-- The identity permutation is the unique periodic point of `s_{1\dot{2}}` in `S_n`. -/
theorem isMapPeriodicPt_oneDotTwoStackSort_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    IsMapPeriodicPt oneDotTwoStackSort ω ↔ ω = 1 := by
  rw [isMapPeriodicPt_iff_mem_periodicPts]
  constructor
  · rintro ⟨p, hp, hper⟩
    have hmul : oneDotTwoStackSort^[(n - 1) * p] ω = ω :=
      iterate_mul_eq_self_of_iterate_eq_self oneDotTwoStackSort hper (n - 1)
    have hle : n - 1 ≤ (n - 1) * p := Nat.le_mul_of_pos_right (n - 1) hp
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [← hmul, hd, add_comm (n - 1) d, Function.iterate_add_apply,
      iterate_oneDotTwoStackSort_pred, iterate_oneDotTwoStackSort_one]
  · rintro rfl
    exact ⟨1, Nat.zero_lt_one, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩

/-- For `n ≥ 2`, the number of `(n - 2)`-stack-sortable permutations under `s_{1\dot{2}}` is
`(n - 1) * (n - 1)!`. -/
theorem card_nSubTwo_stackSortable_oneDotTwo (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ.filter
      (IsMapTStackSortable oneDotTwoStackSort (n - 2) : Equiv.Perm (Fin n) → Prop)).card =
      (n - 1) * (n - 1).factorial := by
  rw [card_tStackSortable_oneDotTwo n (n - 2)]
  have hnot : ¬ n ≤ n - 2 := by omega
  simp only [hnot, ↓reduceIte]
  have hsub : n - (n - 2) = 2 := by omega
  have hsucc : n - 2 + 1 = n - 1 := by omega
  have hfac : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega]
    exact Nat.factorial_succ m
  rw [hsub, hsucc, hfac]
  ring

/-- For `n ≥ 2`, there exists a permutation in `S_n` that is not `(n - 2)`-stack-sortable under
`s_{1\dot{2}}`. -/
theorem exists_not_nSubTwo_stackSortable_oneDotTwo {n : ℕ} (hn : 2 ≤ n) :
    ∃ ω : Equiv.Perm (Fin n), oneDotTwoStackSort^[n - 2] ω ≠ 1 := by
  let s : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (IsMapTStackSortable oneDotTwoStackSort (n - 2))
  have hs_card : s.card = (n - 1) * (n - 1).factorial :=
    card_nSubTwo_stackSortable_oneDotTwo n hn
  have huniv_card : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    simp [Fintype.card_perm]
  have hlt : s.card < (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [hs_card, huniv_card]
    have hfac : n.factorial = n * (n - 1).factorial := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
      rw [show 1 + m - 1 = m by omega, add_comm 1 m]
      exact Nat.factorial_succ m
    rw [hfac]
    have hpos : 0 < (n - 1).factorial := Nat.factorial_pos _
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
  obtain ⟨ω, _, hnotmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ω, ?_⟩
  simpa [s, Finset.mem_filter, isMapTStackSortable_iff] using hnotmem

private lemma iterate_oneDotTwoStackSort_eq_one_of_le {n : ℕ} {ω : Equiv.Perm (Fin n)} {a b : ℕ}
    (hab : a ≤ b) (ha : oneDotTwoStackSort^[a] ω = 1) : oneDotTwoStackSort^[b] ω = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm a d, Function.iterate_add_apply, ha, iterate_oneDotTwoStackSort_one]

/-- Under the positive-integer order definition, `ord_{s_{1\dot{2}}}(S_n) = n - 1` for `n ≥ 2`. -/
theorem orderOfSet_oneDotTwoStackSort_univ {n : ℕ} (hn : 2 ≤ n) :
    orderOfSet oneDotTwoStackSort (Set.univ : Set (Equiv.Perm (Fin n))) = n - 1 := by
  apply le_antisymm
  · exact orderOfSet_le oneDotTwoStackSort Set.univ (by omega) fun ω _ ↦
      (isMapPeriodicPt_oneDotTwoStackSort_iff _).mpr (iterate_oneDotTwoStackSort_pred ω)
  · by_contra hlt
    push Not at hlt
    have hle : orderOfSet oneDotTwoStackSort (Set.univ : Set (Equiv.Perm (Fin n))) ≤ n - 2 := by
      omega
    obtain ⟨ω, hω⟩ := exists_not_nSubTwo_stackSortable_oneDotTwo hn
    have hper := isMapPeriodicPt_iterate_orderOfSet oneDotTwoStackSort
      (Set.univ : Set (Equiv.Perm (Fin n))) (Set.mem_univ ω)
    have h1 := (isMapPeriodicPt_oneDotTwoStackSort_iff _).mp hper
    exact hω (iterate_oneDotTwoStackSort_eq_one_of_le hle h1)

/-- Under the nonnegative-integer order convention, `ord^0_{s_{1\dot{2}}}(S_n) = n - 1` for all
`n ≥ 1`. -/
theorem orderOfSetZero_oneDotTwoStackSort_univ {n : ℕ} (hn : 1 ≤ n) :
    orderOfSetZero oneDotTwoStackSort (Set.univ : Set (Equiv.Perm (Fin n))) = n - 1 := by
  apply le_antisymm
  · exact orderOfSetZero_le oneDotTwoStackSort Set.univ fun ω _ ↦
      (isMapPeriodicPt_oneDotTwoStackSort_iff _).mpr (iterate_oneDotTwoStackSort_pred ω)
  · by_cases hn2 : 2 ≤ n
    · by_contra hlt
      push Not at hlt
      have hle : orderOfSetZero oneDotTwoStackSort (Set.univ : Set (Equiv.Perm (Fin n))) ≤ n - 2 :=
        by omega
      obtain ⟨ω, hω⟩ := exists_not_nSubTwo_stackSortable_oneDotTwo hn2
      have hper := isMapPeriodicPt_iterate_orderOfSetZero oneDotTwoStackSort
        (Set.univ : Set (Equiv.Perm (Fin n))) (Set.mem_univ ω)
      have h1 := (isMapPeriodicPt_oneDotTwoStackSort_iff _).mp hper
      exact hω (iterate_oneDotTwoStackSort_eq_one_of_le hle h1)
    · omega

/-- For `n ≥ 3`, a permutation `ω ∈ S_n` is minimally sorted under `s_{1\dot{2}}` (with positive
order) iff it is not `(n - 2)`-stack-sortable. -/
theorem isMinimallySorted_oneDotTwoStackSort_iff {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) :
    IsMinimallySorted oneDotTwoStackSort ω ↔
      ¬ IsMapTStackSortable oneDotTwoStackSort (n - 2) ω := by
  rw [isMinimallySorted_iff, orderOfSet_oneDotTwoStackSort_univ (by omega),
    isMapTStackSortable_iff]
  constructor
  · intro hord h1
    have hle : orderOfSet oneDotTwoStackSort {ω} ≤ n - 2 :=
      orderOfSet_le oneDotTwoStackSort {ω} (by omega) fun σ hσ ↦ by
        rw [Set.mem_singleton_iff.mp hσ]
        exact (isMapPeriodicPt_oneDotTwoStackSort_iff _).mpr h1
    omega
  · intro hne
    apply le_antisymm
    · exact orderOfSet_le oneDotTwoStackSort {ω} (by omega) fun σ hσ ↦ by
        rw [Set.mem_singleton_iff.mp hσ]
        exact (isMapPeriodicPt_oneDotTwoStackSort_iff _).mpr (iterate_oneDotTwoStackSort_pred ω)
    · by_contra hlt
      push Not at hlt
      have hle : orderOfSet oneDotTwoStackSort {ω} ≤ n - 2 := by omega
      have hper := isMapPeriodicPt_iterate_orderOfSet oneDotTwoStackSort {ω} (Set.mem_singleton ω)
      have h1 := (isMapPeriodicPt_oneDotTwoStackSort_iff _).mp hper
      exact hne (iterate_oneDotTwoStackSort_eq_one_of_le hle h1)

/-- For `n ≥ 2`, a permutation `ω ∈ S_n` is minimally sorted under `s_{1\dot{2}}` with nonnegative
order iff it is not `(n - 2)`-stack-sortable. -/
theorem isMinimallySortedZero_oneDotTwoStackSort_iff {n : ℕ} (hn : 2 ≤ n)
    (ω : Equiv.Perm (Fin n)) :
    IsMinimallySortedZero oneDotTwoStackSort ω ↔
      ¬ IsMapTStackSortable oneDotTwoStackSort (n - 2) ω := by
  rw [isMinimallySortedZero_iff, orderOfSetZero_oneDotTwoStackSort_univ (by omega),
    isMapTStackSortable_iff]
  constructor
  · intro hord h1
    have hle : orderOfSetZero oneDotTwoStackSort {ω} ≤ n - 2 :=
      orderOfSetZero_le oneDotTwoStackSort {ω} fun σ hσ ↦ by
        rw [Set.mem_singleton_iff.mp hσ]
        exact (isMapPeriodicPt_oneDotTwoStackSort_iff _).mpr h1
    omega
  · intro hne
    apply le_antisymm
    · exact orderOfSetZero_le oneDotTwoStackSort {ω} fun σ hσ ↦ by
        rw [Set.mem_singleton_iff.mp hσ]
        exact (isMapPeriodicPt_oneDotTwoStackSort_iff _).mpr (iterate_oneDotTwoStackSort_pred ω)
    · by_contra hlt
      push Not at hlt
      have hle : orderOfSetZero oneDotTwoStackSort {ω} ≤ n - 2 := by omega
      have hper := isMapPeriodicPt_iterate_orderOfSetZero oneDotTwoStackSort {ω}
        (Set.mem_singleton ω)
      have h1 := (isMapPeriodicPt_oneDotTwoStackSort_iff _).mp hper
      exact hne (iterate_oneDotTwoStackSort_eq_one_of_le hle h1)

end OrderOneDotTwo

/-! ### 2. Corollary 5.1 (repaired enumerations and boundary counterexample) -/

section MinimallySortedCounts

private lemma card_compl_nSubTwo_stackSortable (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦
      ¬ IsMapTStackSortable oneDotTwoStackSort (n - 2) ω)).card = (n - 1).factorial := by
  let s₁ : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (IsMapTStackSortable oneDotTwoStackSort (n - 2))
  let s₂ : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun ω ↦ ¬ IsMapTStackSortable oneDotTwoStackSort (n - 2) ω)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext ω; simp [s₁, s₂, em]
  have hsum : s₁.card + s₂.card = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [card_nSubTwo_stackSortable_oneDotTwo n hn, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at hsum
  have hfac : n.factorial = n * (n - 1).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    rw [show 1 + m - 1 = m by omega, add_comm 1 m]
    exact Nat.factorial_succ m
  have hsub : n * (n - 1).factorial = (n - 1) * (n - 1).factorial + (n - 1).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    rw [Nat.add_sub_cancel_left]
    ring
  change s₂.card = (n - 1).factorial
  omega

/-- Sharp repair of Corollary 5.1 under positive-integer `orderOfSet`: for all
`n ≥ 3`, there are `(n - 1)!` minimally sorted permutations under `s_{1\dot{2}}`. -/
theorem card_minimallySorted_oneDotTwoStackSort (n : ℕ) (hn : 3 ≤ n) :
    Nat.card {ω : Equiv.Perm (Fin n) // IsMinimallySorted oneDotTwoStackSort ω} =
      (n - 1).factorial := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq : Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦
        IsMinimallySorted oneDotTwoStackSort ω) =
      Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦
        ¬ IsMapTStackSortable oneDotTwoStackSort (n - 2) ω) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isMinimallySorted_oneDotTwoStackSort_iff hn ω
  rw [heq]
  exact card_compl_nSubTwo_stackSortable n (by omega)

/-- Sharp repair of Corollary 5.1 under nonnegative `orderOfSetZero`: for all
`n ≥ 1`, there are `(n - 1)!` minimally sorted permutations under `s_{1\dot{2}}`. -/
theorem card_minimallySortedZero_oneDotTwoStackSort (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {ω : Equiv.Perm (Fin n) // IsMinimallySortedZero oneDotTwoStackSort ω} =
      (n - 1).factorial := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hn2 : 2 ≤ n
  · have heq : Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦
          IsMinimallySortedZero oneDotTwoStackSort ω) =
        Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦
          ¬ IsMapTStackSortable oneDotTwoStackSort (n - 2) ω) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isMinimallySortedZero_oneDotTwoStackSort_iff hn2 ω
    rw [heq]
    exact card_compl_nSubTwo_stackSortable n hn2
  · have hn1 : n = 1 := by omega
    subst hn1
    have hfilter : Finset.univ.filter (fun ω : Equiv.Perm (Fin 1) ↦
        IsMinimallySortedZero oneDotTwoStackSort ω) = Finset.univ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, isMinimallySortedZero_iff,
        orderOfSetZero_oneDotTwoStackSort_univ (le_refl 1), Nat.sub_self]
      have hω : ω = 1 := Subsingleton.elim ω 1
      subst hω
      exact Nat.eq_zero_of_le_zero (orderOfSetZero_le oneDotTwoStackSort {1} fun σ hσ ↦ by
        rw [Set.mem_singleton_iff.mp hσ]
        exact (isMapPeriodicPt_oneDotTwoStackSort_iff (1 : Equiv.Perm (Fin 1))).mpr rfl)
    rw [hfilter, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide

/-- Counterexample at `n = 2` for Corollary 5.1 under the literal positive-integer
definition of `ord` (`nutsandbolts.tex:10`): both permutations of `S_2` have order `1 = ord(S_2)`,
giving `2 ≠ (2 - 1)! = 1` minimally sorted permutations. -/
theorem card_minimallySorted_oneDotTwoStackSort_two_counterexample :
    Nat.card {ω : Equiv.Perm (Fin 2) // IsMinimallySorted oneDotTwoStackSort ω} = 2 ∧
      Nat.card {ω : Equiv.Perm (Fin 2) // IsMinimallySorted oneDotTwoStackSort ω} ≠
        (2 - 1).factorial := by
  classical
  have hord_univ : orderOfSet oneDotTwoStackSort (Set.univ : Set (Equiv.Perm (Fin 2))) = 1 :=
    orderOfSet_oneDotTwoStackSort_univ (le_refl 2)
  have hcard : Nat.card {ω : Equiv.Perm (Fin 2) // IsMinimallySorted oneDotTwoStackSort ω} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilter : Finset.univ.filter (fun ω : Equiv.Perm (Fin 2) ↦
        IsMinimallySorted oneDotTwoStackSort ω) = Finset.univ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, isMinimallySorted_iff,
        hord_univ]
      apply le_antisymm
      · exact orderOfSet_le oneDotTwoStackSort {ω} (le_refl 1) fun σ hσ ↦ by
          rw [Set.mem_singleton_iff.mp hσ]
          exact (isMapPeriodicPt_oneDotTwoStackSort_iff _).mpr
            (iterate_oneDotTwoStackSort_pred (n := 2) ω)
      · exact orderOfSet_pos oneDotTwoStackSort {ω}
    rw [hfilter, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  exact ⟨hcard, by rw [hcard]; decide⟩

end MinimallySortedCounts

/-! ### 3. Theorem 5.2 and `(n - 2)`-sorted cardinality -/

section ImageSubTwo

private lemma iterate_oneDotTwoStackSort_sub_two_fix_ge_two :
    ∀ (m : ℕ) (ω : Equiv.Perm (Fin (2 + m))) (i : Fin (2 + m)),
      2 ≤ i.val → (oneDotTwoStackSort^[m] ω) i = i := by
  intro m
  induction m with
  | zero =>
    intro ω i hi
    have := i.isLt
    omega
  | succ m ih =>
    intro ω i hi
    have hlast : oneDotTwoStackSort ω (Fin.last (2 + m)) = Fin.last (2 + m) :=
      oneDotTwoStackSort_apply_last ω
    obtain ⟨σ, hσ⟩ := exists_extendLast_of_apply_last hlast
    have hstep : oneDotTwoStackSort^[m + 1] ω = extendLast (oneDotTwoStackSort^[m] σ) := by
      rw [Function.iterate_succ_apply, hσ, iterate_oneDotTwoStackSort_extendLast]
    rw [hstep]
    revert hi
    refine Fin.lastCases ?_ ?_ i
    · intro _; exact extendLast_last _
    · intro j hj
      rw [extendLast_castSucc, ih σ j (by simpa using hj)]

private lemma eq_one_or_swap01_of_fix_ge_two {n : ℕ} (hn : 2 ≤ n) {ω : Equiv.Perm (Fin n)}
    (hfix : ∀ i : Fin n, 2 ≤ i.val → ω i = i) :
    ω = 1 ∨ ω = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hω0_lt : (ω i0).val < 2 := by
    by_contra hge
    push Not at hge
    have heq := hfix (ω i0) hge
    have h0 := ω.injective heq
    have : (i0).val ≥ 2 := by rw [← h0]; exact hge
    simp [i0] at this
  have hω1_lt : (ω i1).val < 2 := by
    by_contra hge
    push Not at hge
    have heq := hfix (ω i1) hge
    have h1 := ω.injective heq
    have : (i1).val ≥ 2 := by rw [← h1]; exact hge
    simp [i1] at this
  have hcases : ω i0 = i0 ∨ ω i0 = i1 := by
    rcases (show (ω i0).val = 0 ∨ (ω i0).val = 1 by omega) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases hcases with h0 | h0
  · left
    ext x
    by_cases hx : 2 ≤ x.val
    · simpa using congrArg Fin.val (hfix x hx)
    · rcases (show x.val = 0 ∨ x.val = 1 by omega) with hx0 | hx1
      · have : x = i0 := Fin.ext hx0; subst this; simp [h0]
      · have : x = i1 := Fin.ext hx1; subst this
        have hne : ω i1 ≠ i0 := fun heq ↦ h01 (ω.injective (h0.trans heq.symm))
        have hval : (ω i1).val = 1 := by
          have : (ω i1).val ≠ 0 := fun h ↦ hne (Fin.ext h)
          omega
        simp [i1, hval]
  · right
    ext x
    by_cases hx : 2 ≤ x.val
    · have hx0 : x ≠ i0 := fun h ↦ by subst h; simp [i0] at hx
      have hx1 : x ≠ i1 := fun h ↦ by subst h; simp [i1] at hx
      rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
      exact congrArg Fin.val (hfix x hx)
    · rcases (show x.val = 0 ∨ x.val = 1 by omega) with hx0 | hx1
      · have : x = i0 := Fin.ext hx0; subst this
        change (ω i0).val = (Equiv.swap i0 i1 i0).val
        rw [h0, Equiv.swap_apply_left]
      · have : x = i1 := Fin.ext hx1; subst this
        have hne : ω i1 ≠ i1 := fun heq ↦ h01 (ω.injective (h0.trans heq.symm))
        have hval : (ω i1).val = 0 := by
          have : (ω i1).val ≠ 1 := fun h ↦ hne (Fin.ext h)
          omega
        change (ω i1).val = (Equiv.swap i0 i1 i1).val
        rw [Equiv.swap_apply_right, hval]

/-- Theorem 5.2: for `n ≥ 2`, the image `s_{1\dot{2}}^{n-2}(S_n)` consists of
precisely `1234…n` (`1`) and `2134…n` (`Equiv.swap 0 1`). -/
theorem range_iterate_oneDotTwoStackSort_sub_two {n : ℕ} (hn : 2 ≤ n) :
    Set.range (oneDotTwoStackSort (n := n)^[n - 2]) =
      {1, Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩} := by
  have hfix : ∀ (ω : Equiv.Perm (Fin n)) (i : Fin n),
      2 ≤ i.val → (oneDotTwoStackSort^[n - 2] ω) i = i := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [Nat.add_sub_cancel_left] using iterate_oneDotTwoStackSort_sub_two_fix_ge_two m
  ext σ
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ω, rfl⟩
    exact eq_one_or_swap01_of_fix_ge_two hn (hfix ω)
  · rintro (rfl | rfl)
    · exact ⟨1, iterate_oneDotTwoStackSort_one n (n - 2)⟩
    · obtain ⟨ω, hω⟩ := exists_not_nSubTwo_stackSortable_oneDotTwo hn
      rcases eq_one_or_swap01_of_fix_ge_two hn (hfix ω) with h1 | hswap
      · exact absurd h1 hω
      · exact ⟨ω, hswap⟩

/-- For all `n ≥ 2`, the number of `(n - 2)`-sorted (i.e. highly sorted at `t = n - 2`)
permutations under `s_{1\dot{2}}` is `2`. -/
theorem card_highlySorted_oneDotTwoStackSort (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ.filter (IsHighlySorted (oneDotTwoStackSort (n := n)) (n - 2))).card = 2 := by
  let s01 : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hne : (1 : Equiv.Perm (Fin n)) ≠ s01 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩).val) h
    simp [s01] at h0
  have hfilter : Finset.univ.filter (IsHighlySorted (oneDotTwoStackSort (n := n)) (n - 2)) =
      {1, s01} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHighlySorted_iff, isMapTSorted_iff,
      Finset.mem_insert, Finset.mem_singleton]
    have hr := Set.ext_iff.mp (range_iterate_oneDotTwoStackSort_sub_two hn) σ
    simpa [s01] using hr
  rw [hfilter, Finset.card_pair hne]

/-- Counterexample at `n = 3` for Corollary 5.1: under the paper's definition of
highly sorted as `t`-sorted (`nutsandbolts.tex:12`, `introduction.tex:7`), the number of
`(3 - 2)`-sorted permutations under `s_{1\dot{2}}` is `2 ≠ (3 - 1) * (3 - 1)! = 4`. -/
theorem card_highlySorted_oneDotTwoStackSort_three_counterexample :
    (Finset.univ.filter (IsHighlySorted (oneDotTwoStackSort (n := 3)) (3 - 2))).card = 2 ∧
      (Finset.univ.filter (IsHighlySorted (oneDotTwoStackSort (n := 3)) (3 - 2))).card ≠
        (3 - 1) * (3 - 1).factorial := by
  have h2 := card_highlySorted_oneDotTwoStackSort 3 (by decide)
  exact ⟨h2, by rw [h2]; decide⟩

end ImageSubTwo

end Papers.arxiv_2411_11914
