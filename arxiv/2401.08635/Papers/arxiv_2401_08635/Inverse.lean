module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic van der Zypen, "Knuth's
   non-associative "group" on ${\mathcal P}(\mathbb{N})$", arXiv:2401.08635 (v1),
   https://arxiv.org/abs/2401.08635v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08635.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Basic

/-!
# Knuth's Non-Associative Operation on $\mathcal{P}(\mathbb{N})$: Explicit Inverses

This module formalizes the backward stretch function, the worked diagram example, and the
explicit inverse construction from Section 4 of Dominic van der Zypen's preprint
*"Knuth's non-associative 'group' on $\mathcal{P}(\mathbb{N})$"* (`arXiv:2401.08635v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_08635.backwardStretch`: the backward stretch `backwardStretch A n`,
  defined as `0` when `n ∉ A` and `max {k ≤ n | [n - k, n] ⊆ A} + 1` when `n ∈ A`, together
  with its interval characterization `le_backwardStretch_iff`, recurrence
  `backwardStretch_succ_of_mem`, and parity characterization `backwardStretch_even_iff`.
* `Papers.arxiv_2401_08635.knuthInv`: the explicit inverse map
  `knuthInv A = {x ∈ A | Odd (backwardStretch A x)} ∪`
  `{y ∈ Aᶜ | 0 < y ∧ Odd (backwardStretch A (y - 1))}`.
* `Papers.arxiv_2401_08635.knuthAdd_knuthInv` and `Papers.arxiv_2401_08635.exists_knuthInv`:
  proof that `knuthAdd A (knuthInv A) = ∅` for every `A : Set ℕ` (generalizing the nonempty case
  in the source) and existence of inverses under `knuthAdd`.
* `Papers.arxiv_2401_08635.exampleSetA`, `Papers.arxiv_2401_08635.exampleSetA'`,
  `Papers.arxiv_2401_08635.knuthInv_exampleSetA`, and
  `Papers.arxiv_2401_08635.knuthAdd_exampleSetA`: verification of the worked diagram example
  `A = {3, 4, 5, 10, 12}` and `A' = {3, 5, 6, 10, 11, 12, 13}`, including all labeled backward
  stretch values.

## Source correspondence

* **Section 4 (Backward stretch)**: `backwardStretch`, `backwardStretch_of_notMem`,
  `backwardStretch_zero_of_mem`, `backwardStretch_succ_of_mem`, `backwardStretch_eq_zero_iff`,
  `backwardStretch_pos_iff`, `backwardStretch_ge_two_iff`, `backwardStretch_even_iff`,
  `le_backwardStretch_iff`.
* **Section 4 (Worked diagram example)**: `exampleSetA`, `exampleSetA'`,
  `backwardStretch_exampleSetA_5`, `backwardStretch_exampleSetA'_11`,
  `backwardStretch_exampleSetA_12`, `backwardStretch_exampleSetA'_4`,
  `backwardStretch_exampleSetA'_2`, `knuthInv_exampleSetA`, `knuthAdd_exampleSetA`.
* **Section 4 (Inverse proposition)**: `knuthInv`, `knuthInv_def`, `mem_knuthInv`,
  `knuthInv_empty`, `knuthAdd_knuthInv`, `exists_knuthInv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08635

/-! ### Backward Stretch Function -/

/-- The backward stretch of `A : Set ℕ` at `n : ℕ`, equal to `0` if `n ∉ A` and
`max {k ≤ n | [n - k, n] ⊆ A} + 1` if `n ∈ A`. -/
noncomputable def backwardStretch (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact if hn : n ∈ A then
    ((Finset.range (n + 1)).filter (fun k => Set.Icc (n - k) n ⊆ A)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), by
        simpa using hn⟩⟩ + 1
  else 0

/-- If `n ∉ A`, then `backwardStretch A n = 0`. -/
theorem backwardStretch_of_notMem {A : Set ℕ} {n : ℕ} (hn : n ∉ A) :
    backwardStretch A n = 0 := by
  classical
  unfold backwardStretch
  split_ifs
  rfl

/-- Interval-maximum characterization of `backwardStretch`: for every `k > 0`,
`k ≤ backwardStretch A n` if and only if `k - 1 ≤ n` and `[n - (k - 1), n] ⊆ A`. -/
theorem le_backwardStretch_iff {A : Set ℕ} {n k : ℕ} (hk : 0 < k) :
    k ≤ backwardStretch A n ↔ k - 1 ≤ n ∧ Set.Icc (n - (k - 1)) n ⊆ A := by
  classical
  unfold backwardStretch
  split_ifs with hn
  · set s : Finset ℕ := (Finset.range (n + 1)).filter (fun j => Set.Icc (n - j) n ⊆ A)
    have hs : s.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), by simpa using hn⟩⟩
    have hk_iff : k ≤ s.max' hs + 1 ↔ k - 1 ≤ s.max' hs := by omega
    rw [hk_iff]
    constructor
    · intro hkm
      have hmem := Finset.max'_mem s hs
      rw [Finset.mem_filter, Finset.mem_range] at hmem
      refine ⟨by omega, fun x hx => hmem.2 ?_⟩
      rw [Set.mem_Icc] at hx ⊢
      exact ⟨le_trans (Nat.sub_le_sub_left hkm n) hx.1, hx.2⟩
    · rintro ⟨hle, hsub⟩
      exact Finset.le_max' s (k - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsub⟩)
  · constructor
    · intro hk0
      omega
    · rintro ⟨hle, hsub⟩
      exact absurd (hsub (Set.mem_Icc.mpr ⟨Nat.sub_le n (k - 1), le_rfl⟩)) hn

/-- `backwardStretch A n = 0` if and only if `n ∉ A`. -/
@[simp, grind =]
theorem backwardStretch_eq_zero_iff {A : Set ℕ} {n : ℕ} :
    backwardStretch A n = 0 ↔ n ∉ A := by
  constructor
  · intro hzero hn
    have hle : 1 ≤ backwardStretch A n :=
      (le_backwardStretch_iff (A := A) (n := n) (k := 1) Nat.one_pos).mpr
        ⟨Nat.zero_le n, by simpa using hn⟩
    omega
  · exact backwardStretch_of_notMem

/-- `0 < backwardStretch A n` if and only if `n ∈ A`. -/
@[simp, grind =]
theorem backwardStretch_pos_iff {A : Set ℕ} {n : ℕ} :
    0 < backwardStretch A n ↔ n ∈ A := by
  rw [Nat.pos_iff_ne_zero, ne_eq, backwardStretch_eq_zero_iff, not_not]

/-- The backward stretch of the empty set is identically `0`. -/
@[simp]
theorem backwardStretch_empty (n : ℕ) : backwardStretch ∅ n = 0 :=
  backwardStretch_of_notMem (Set.notMem_empty n)

/-- If `0 ∈ A`, then `backwardStretch A 0 = 1`. -/
theorem backwardStretch_zero_of_mem {A : Set ℕ} (h0 : 0 ∈ A) :
    backwardStretch A 0 = 1 := by
  have h1 : 1 ≤ backwardStretch A 0 := backwardStretch_pos_iff.mpr h0
  have h2 : ¬ 2 ≤ backwardStretch A 0 := by
    rw [le_backwardStretch_iff (A := A) (n := 0) (k := 2) (by omega)]
    omega
  omega

private theorem Icc_sub_succ_subset_iff {A : Set ℕ} {n m : ℕ} (hm : m ≤ n) (hn : n + 1 ∈ A) :
    Set.Icc (n + 1 - (m + 1)) (n + 1) ⊆ A ↔ Set.Icc (n - m) n ⊆ A := by
  have hsub : n + 1 - (m + 1) = n - m := by omega
  rw [hsub]
  constructor
  · intro h x hx
    rw [Set.mem_Icc] at hx
    exact h (Set.mem_Icc.mpr ⟨hx.1, Nat.le_succ_of_le hx.2⟩)
  · intro h x hx
    rw [Set.mem_Icc] at hx
    rcases Nat.eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hn
    · exact h (Set.mem_Icc.mpr ⟨hx.1, Nat.lt_succ_iff.mp hlt⟩)

/-- If `n + 1 ∈ A`, then `backwardStretch A (n + 1) = backwardStretch A n + 1`. -/
theorem backwardStretch_succ_of_mem {A : Set ℕ} {n : ℕ} (hn : n + 1 ∈ A) :
    backwardStretch A (n + 1) = backwardStretch A n + 1 := by
  apply Nat.le_antisymm
  · by_cases hle : backwardStretch A (n + 1) ≤ 1
    · omega
    · have hk : 0 < backwardStretch A (n + 1) := by omega
      obtain ⟨hsub_le, hsub⟩ :=
        (le_backwardStretch_iff (A := A) (n := n + 1) hk).mp le_rfl
      set m := backwardStretch A (n + 1) - 2
      have hkm : backwardStretch A (n + 1) - 1 = m + 1 := by omega
      have hm_le : m ≤ n := by omega
      rw [hkm, Icc_sub_succ_subset_iff hm_le hn] at hsub
      have hm1 : m + 1 ≤ backwardStretch A n :=
        (le_backwardStretch_iff (A := A) (n := n) (k := m + 1) (Nat.succ_pos m)).mpr
          ⟨hm_le, hsub⟩
      omega
  · by_cases hzero : backwardStretch A n = 0
    · rw [hzero]
      exact backwardStretch_pos_iff.mpr hn
    · have hk : 0 < backwardStretch A n := Nat.pos_of_ne_zero hzero
      obtain ⟨hm_le, hsub⟩ :=
        (le_backwardStretch_iff (A := A) (n := n) hk).mp le_rfl
      set m := backwardStretch A n - 1
      have hsub' : Set.Icc (n + 1 - (m + 1)) (n + 1) ⊆ A :=
        (Icc_sub_succ_subset_iff hm_le hn).mpr hsub
      have hle' : m + 2 ≤ backwardStretch A (n + 1) :=
        (le_backwardStretch_iff (A := A) (n := n + 1) (k := m + 2) (by omega)).mpr
          ⟨by omega, hsub'⟩
      omega

/-- `2 ≤ backwardStretch A n` if and only if `n ∈ A`, `0 < n`, and `n - 1 ∈ A`. -/
theorem backwardStretch_ge_two_iff {A : Set ℕ} {n : ℕ} :
    2 ≤ backwardStretch A n ↔ n ∈ A ∧ 0 < n ∧ n - 1 ∈ A := by
  rcases n with _ | m
  · constructor
    · intro h
      by_cases h0 : 0 ∈ A
      · rw [backwardStretch_zero_of_mem h0] at h
        omega
      · rw [backwardStretch_of_notMem h0] at h
        omega
    · rintro ⟨-, h0, -⟩
      omega
  · constructor
    · intro h
      have hm1 : m + 1 ∈ A := backwardStretch_pos_iff.mp (by omega)
      rw [backwardStretch_succ_of_mem hm1] at h
      have hm : m ∈ A := backwardStretch_pos_iff.mp (by omega)
      exact ⟨hm1, Nat.succ_pos m, hm⟩
    · rintro ⟨hm1, -, hm⟩
      rw [backwardStretch_succ_of_mem hm1]
      have hpos : 0 < backwardStretch A m := backwardStretch_pos_iff.mpr hm
      omega

/-- For `n ∈ A`, `backwardStretch A n` is even if and only if `0 < n`, `n - 1 ∈ A`, and
`backwardStretch A (n - 1)` is odd. -/
theorem backwardStretch_even_iff {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    Even (backwardStretch A n) ↔ 0 < n ∧ n - 1 ∈ A ∧ Odd (backwardStretch A (n - 1)) := by
  rcases n with _ | m
  · rw [backwardStretch_zero_of_mem hn]
    simp
  · rw [backwardStretch_succ_of_mem hn, Nat.even_add_one, Nat.not_even_iff_odd]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.succ_pos, true_and]
    constructor
    · intro hodd
      have hne : backwardStretch A m ≠ 0 := by
        rintro h0
        rw [h0] at hodd
        exact Nat.not_odd_zero hodd
      exact ⟨backwardStretch_pos_iff.mp (Nat.pos_of_ne_zero hne), hodd⟩
    · rintro ⟨-, hodd⟩
      exact hodd

/-! ### Explicit Inverse Construction -/

/-- Explicit inverse `knuthInv A` of `A : Set ℕ` under `knuthAdd`, consisting of all `x ∈ A`
with odd backward stretch together with all `y ∉ A` (`y > 0`) such that `y - 1` has odd
backward stretch in `A`. -/
noncomputable def knuthInv (A : Set ℕ) : Set ℕ :=
  {x ∈ A | Odd (backwardStretch A x)} ∪
    {y ∈ Aᶜ | 0 < y ∧ Odd (backwardStretch A (y - 1))}

/-- Definitional unfolding of `knuthInv`. -/
theorem knuthInv_def (A : Set ℕ) :
    knuthInv A =
      {x ∈ A | Odd (backwardStretch A x)} ∪
        {y ∈ Aᶜ | 0 < y ∧ Odd (backwardStretch A (y - 1))} :=
  rfl

/-- Membership characterization for `knuthInv A`. -/
@[simp, grind =]
theorem mem_knuthInv (A : Set ℕ) (n : ℕ) :
    n ∈ knuthInv A ↔
      (n ∈ A ∧ Odd (backwardStretch A n)) ∨
        (n ∉ A ∧ 0 < n ∧ Odd (backwardStretch A (n - 1))) :=
  Iff.rfl

/-- The explicit inverse of the empty set is empty. -/
@[simp]
theorem knuthInv_empty : knuthInv ∅ = ∅ := by
  ext n
  simp

/-- Every `A : Set ℕ` satisfies `knuthAdd A (knuthInv A) = ∅`. -/
theorem knuthAdd_knuthInv (A : Set ℕ) : knuthAdd A (knuthInv A) = ∅ := by
  rw [knuthAdd_eq_empty_iff]
  ext x
  rw [Set.mem_symmDiff, mem_shiftOne]
  constructor
  · rintro (⟨hxA, hxInv⟩ | ⟨hxInv, hxA⟩)
    · have hnotOdd : ¬ Odd (backwardStretch A x) := fun h => hxInv (Or.inl ⟨hxA, h⟩)
      have heven : Even (backwardStretch A x) := Nat.not_odd_iff_even.mp hnotOdd
      obtain ⟨hxpos, hxmA, hxmOdd⟩ := (backwardStretch_even_iff hxA).mp heven
      have hxmInv : x - 1 ∈ knuthInv A := Or.inl ⟨hxmA, hxmOdd⟩
      exact ⟨x - 1, ⟨hxmA, hxmInv⟩, Nat.sub_add_cancel hxpos⟩
    · obtain ⟨-, hxpos, hxmOdd⟩ := (mem_knuthInv A x).mp hxInv |>.resolve_left
        (fun h => hxA h.1)
      have hxmPos : 0 < backwardStretch A (x - 1) := by
        by_contra hle
        have hzero : backwardStretch A (x - 1) = 0 := by omega
        rw [hzero] at hxmOdd
        exact Nat.not_odd_zero hxmOdd
      have hxmA : x - 1 ∈ A := backwardStretch_pos_iff.mp hxmPos
      have hxmInv : x - 1 ∈ knuthInv A := Or.inl ⟨hxmA, hxmOdd⟩
      exact ⟨x - 1, ⟨hxmA, hxmInv⟩, Nat.sub_add_cancel hxpos⟩
  · rintro ⟨y, ⟨hyA, hyInv⟩, rfl⟩
    have hyOdd : Odd (backwardStretch A y) := by
      rcases (mem_knuthInv A y).mp hyInv with ⟨-, h⟩ | ⟨hnotA, -, -⟩
      · exact h
      · exact absurd hyA hnotA
    by_cases hxA : y + 1 ∈ A
    · refine Or.inl ⟨hxA, ?_⟩
      have heven : Even (backwardStretch A (y + 1)) :=
        (backwardStretch_even_iff hxA).mpr ⟨Nat.succ_pos y, hyA, hyOdd⟩
      have hnotOdd : ¬ Odd (backwardStretch A (y + 1)) :=
        Nat.not_odd_iff_even.mpr heven
      rintro (⟨-, h⟩ | ⟨hnotA, -, -⟩)
      · exact hnotOdd h
      · exact hnotA hxA
    · refine Or.inr ⟨?_, hxA⟩
      exact Or.inr ⟨hxA, Nat.succ_pos y, hyOdd⟩

/-- Every subset `A : Set ℕ` admits an inverse `A'` with `knuthAdd A A' = ∅`. -/
theorem exists_knuthInv (A : Set ℕ) : ∃ A' : Set ℕ, knuthAdd A A' = ∅ :=
  ⟨knuthInv A, knuthAdd_knuthInv A⟩

/-! ### Worked Diagram Example -/

/-- Worked example set `A = {3, 4, 5, 10, 12}` from the Section 4 diagram. -/
def exampleSetA : Set ℕ := {3, 4, 5, 10, 12}

/-- Worked example inverse set `A' = {3, 5, 6, 10, 11, 12, 13}` from the Section 4 diagram. -/
def exampleSetA' : Set ℕ := {3, 5, 6, 10, 11, 12, 13}

private theorem mem_exampleSetA_iff (n : ℕ) :
    n ∈ exampleSetA ↔ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 10 ∨ n = 12 := by
  simp [exampleSetA]

private theorem mem_exampleSetA'_iff (n : ℕ) :
    n ∈ exampleSetA' ↔
      n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by
  simp [exampleSetA']

private theorem backwardStretch_exampleSetA_3 : backwardStretch exampleSetA 3 = 1 := by
  have h2 : (2 : ℕ) ∉ exampleSetA := by rw [mem_exampleSetA_iff]; omega
  have h3 : (3 : ℕ) ∈ exampleSetA := by rw [mem_exampleSetA_iff]; omega
  rw [backwardStretch_succ_of_mem h3, backwardStretch_of_notMem h2]

private theorem backwardStretch_exampleSetA_4 : backwardStretch exampleSetA 4 = 2 := by
  have h4 : (4 : ℕ) ∈ exampleSetA := by rw [mem_exampleSetA_iff]; omega
  rw [backwardStretch_succ_of_mem h4, backwardStretch_exampleSetA_3]

/-- Backward stretch `backwardStretch exampleSetA 5 = 3` from the Section 4 diagram. -/
theorem backwardStretch_exampleSetA_5 : backwardStretch exampleSetA 5 = 3 := by
  have h5 : (5 : ℕ) ∈ exampleSetA := by rw [mem_exampleSetA_iff]; omega
  rw [backwardStretch_succ_of_mem h5, backwardStretch_exampleSetA_4]

private theorem backwardStretch_exampleSetA_10 : backwardStretch exampleSetA 10 = 1 := by
  have h9 : (9 : ℕ) ∉ exampleSetA := by rw [mem_exampleSetA_iff]; omega
  have h10 : (10 : ℕ) ∈ exampleSetA := by rw [mem_exampleSetA_iff]; omega
  rw [backwardStretch_succ_of_mem h10, backwardStretch_of_notMem h9]

/-- Backward stretch `backwardStretch exampleSetA 12 = 1` from the Section 4 diagram. -/
theorem backwardStretch_exampleSetA_12 : backwardStretch exampleSetA 12 = 1 := by
  have h11 : (11 : ℕ) ∉ exampleSetA := by rw [mem_exampleSetA_iff]; omega
  have h12 : (12 : ℕ) ∈ exampleSetA := by rw [mem_exampleSetA_iff]; omega
  rw [backwardStretch_succ_of_mem h12, backwardStretch_of_notMem h11]

/-- Backward stretch `backwardStretch exampleSetA' 11 = 2` from the Section 4 diagram. -/
theorem backwardStretch_exampleSetA'_11 : backwardStretch exampleSetA' 11 = 2 := by
  have h9 : (9 : ℕ) ∉ exampleSetA' := by rw [mem_exampleSetA'_iff]; omega
  have h10 : (10 : ℕ) ∈ exampleSetA' := by rw [mem_exampleSetA'_iff]; omega
  have h11 : (11 : ℕ) ∈ exampleSetA' := by rw [mem_exampleSetA'_iff]; omega
  rw [backwardStretch_succ_of_mem h11, backwardStretch_succ_of_mem h10,
    backwardStretch_of_notMem h9]

/-- Backward stretch `backwardStretch exampleSetA' 4 = 0` from the Section 4 diagram. -/
theorem backwardStretch_exampleSetA'_4 : backwardStretch exampleSetA' 4 = 0 := by
  apply backwardStretch_of_notMem
  rw [mem_exampleSetA'_iff]
  omega

/-- Backward stretch `backwardStretch exampleSetA' 2 = 0` from the Section 4 diagram. -/
theorem backwardStretch_exampleSetA'_2 : backwardStretch exampleSetA' 2 = 0 := by
  apply backwardStretch_of_notMem
  rw [mem_exampleSetA'_iff]
  omega

/-- The explicit inverse of `exampleSetA = {3, 4, 5, 10, 12}` is
`exampleSetA' = {3, 5, 6, 10, 11, 12, 13}`. -/
theorem knuthInv_exampleSetA : knuthInv exampleSetA = exampleSetA' := by
  ext n
  rw [mem_knuthInv, mem_exampleSetA'_iff]
  constructor
  · rintro (⟨hnA, hnOdd⟩ | ⟨hnNotA, hnPos, hnmOdd⟩)
    · rw [mem_exampleSetA_iff] at hnA
      rcases hnA with rfl | rfl | rfl | rfl | rfl
      · simp
      · rw [backwardStretch_exampleSetA_4] at hnOdd
        exact absurd hnOdd (by decide)
      · simp
      · simp
      · simp
    · have hnmPos : 0 < backwardStretch exampleSetA (n - 1) := by
        by_contra hle
        have hzero : backwardStretch exampleSetA (n - 1) = 0 := by omega
        rw [hzero] at hnmOdd
        exact Nat.not_odd_zero hnmOdd
      have hnmA : n - 1 ∈ exampleSetA := backwardStretch_pos_iff.mp hnmPos
      rw [mem_exampleSetA_iff] at hnmA
      rw [mem_exampleSetA_iff] at hnNotA
      rcases hnmA with h | h | h | h | h <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · refine Or.inl ⟨?_, ?_⟩
      · rw [mem_exampleSetA_iff]; omega
      · rw [backwardStretch_exampleSetA_3]; decide
    · refine Or.inl ⟨?_, ?_⟩
      · rw [mem_exampleSetA_iff]; omega
      · rw [backwardStretch_exampleSetA_5]; decide
    · refine Or.inr ⟨?_, by omega, ?_⟩
      · rw [mem_exampleSetA_iff]; omega
      · have h5 : (6 - 1 : ℕ) = 5 := rfl
        rw [h5, backwardStretch_exampleSetA_5]; decide
    · refine Or.inl ⟨?_, ?_⟩
      · rw [mem_exampleSetA_iff]; omega
      · rw [backwardStretch_exampleSetA_10]; decide
    · refine Or.inr ⟨?_, by omega, ?_⟩
      · rw [mem_exampleSetA_iff]; omega
      · have h10 : (11 - 1 : ℕ) = 10 := rfl
        rw [h10, backwardStretch_exampleSetA_10]; decide
    · refine Or.inl ⟨?_, ?_⟩
      · rw [mem_exampleSetA_iff]; omega
      · rw [backwardStretch_exampleSetA_12]; decide
    · refine Or.inr ⟨?_, by omega, ?_⟩
      · rw [mem_exampleSetA_iff]; omega
      · have h12 : (13 - 1 : ℕ) = 12 := rfl
        rw [h12, backwardStretch_exampleSetA_12]; decide

/-- Worked example from Section 4: `{3, 4, 5, 10, 12} ⊕ₖ {3, 5, 6, 10, 11, 12, 13} = ∅`. -/
theorem knuthAdd_exampleSetA : knuthAdd exampleSetA exampleSetA' = ∅ := by
  rw [← knuthInv_exampleSetA, knuthAdd_knuthInv]

end Papers.arxiv_2401_08635
