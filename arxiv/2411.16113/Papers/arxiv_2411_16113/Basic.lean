module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "Counting up-up-or-down-down
   permutations", arXiv:2411.16113, https://arxiv.org/abs/2411.16113. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import PaperLib.Combinatorics.Permutation.ShelfShuffle.Valleys
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Basic

import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.FinCases

/-!
# Up-Up-or-Down-Down Permutations: Definitions, Peak-Valley Equivalence, and Centered Counts

This module formalizes the foundational definitions and Section 1 properties from Ira M. Gessel,
"Counting up-up-or-down-down permutations" (`arXiv:2411.16113`), using standard Lean axioms:

- `IsUpUpOrDownDownSeq` and `IsUpUpOrDownDown`: sequences and permutations `a₀, a₁, …, a_{m-1}`
  satisfying `a_{2i} < a_{2i+1} ↔ a_{2i+1} < a_{2i+2}` for all `2i + 2 < m` (corresponding to
  1-based `a_{2i-1} < a_{2i} ↔ a_{2i} < a_{2i+1}` for `1 ≤ i < m / 2`).
- Order-preserving and negation invariance (`isUpUpOrDownDownSeq_comp_strictMono`,
  `isUpUpOrDownDownSeq_neg_iff`).
- Equivalence with having all interior peaks (`Equiv.Perm.IsPeakAt`) and valleys
  (`Equiv.Perm.IsValleyAt` / `Tuple.IsValleyAt`) at even 0-based (equivalently odd 1-based)
  positions (`isUpUpOrDownDown_iff_peak_valley_even`, `isUpUpOrDownDown_iff_peak_valley_odd`).
- Counting finsets `uuddPerms m` and `uuddCount m`, evaluated for `m = 0, 1, 2, 3, 4`.
- Centered permutations of `{-n, …, n}` via `centeredIcc n`, `centeredSplitOrderIso`, and
  `centeredOrderIso n`, refined counts `p n k` of up-up-or-down-down permutations of
  `{-n, …, n}` ending at `k`, the base value `p 0 0 = 1`, the bridge `p_eq_card_perm_filter` to
  `Equiv.Perm (Fin (2 * n + 1))`, and the total sum identity `sum_Icc_p_eq_uuddCount`.

## Main declarations

* `IsUpUpOrDownDownSeq`, `IsUpUpOrDownDown`: up-up-or-down-down condition for sequences and perms.
* `isUpUpOrDownDown_iff_peak_valley_even`, `isUpUpOrDownDown_iff_peak_valley_odd`: peak/valley
  characterization via `Equiv.Perm.IsPeakAt` and `Equiv.Perm.IsValleyAt`.
* `uuddPerms`, `uuddCount`: finset and count of up-up-or-down-down permutations on `Fin m`.
* `centeredIcc`, `centeredSplitOrderIso`, `centeredOrderIso`, `uuddCenteredEndingAt`, `p`:
  centered permutations and refined counts `p n k`.
* `p_eq_card_perm_filter`, `sum_Icc_p_eq_uuddCount`: bridges to `Equiv.Perm (Fin (2 * n + 1))`.

## Source correspondence

* `up-up-or-down-down.tex`:
  * Abstract & Section 1 (`L36-L42`, `L54-L66`, `L79-L80`): `IsUpUpOrDownDownSeq`,
    `IsUpUpOrDownDown`, `isUpUpOrDownDown_iff_peak_valley_odd`, `uuddCount`, `p`, `p_zero_zero`,
    `p_one_neg_one`, `p_one_zero`, `p_one_one`, `sum_Icc_p_eq_uuddCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_16113

open PaperLib

/-! ### Up-up-or-down-down sequences and invariance -/

section Sequences

/-- A finite sequence `a : Fin m → α` is *up-up-or-down-down* if for every `i` with
`2 * i + 2 < m`, `a (2 * i) < a (2 * i + 1) ↔ a (2 * i + 1) < a (2 * i + 2)`. In 1-based
indexing, this is `a_{2i-1} < a_{2i} ↔ a_{2i} < a_{2i+1}` for `1 ≤ i < m / 2`. -/
def IsUpUpOrDownDownSeq {m : ℕ} {α : Type*} [LT α] (a : Fin m → α) : Prop :=
  ∀ i : ℕ, ∀ hi : 2 * i + 2 < m,
    a ⟨2 * i, by omega⟩ < a ⟨2 * i + 1, by omega⟩ ↔
      a ⟨2 * i + 1, by omega⟩ < a ⟨2 * i + 2, hi⟩

/-- Definitional characterization of `IsUpUpOrDownDownSeq`. -/
theorem isUpUpOrDownDownSeq_def {m : ℕ} {α : Type*} [LT α] (a : Fin m → α) :
    IsUpUpOrDownDownSeq a ↔
      ∀ i : ℕ, ∀ hi : 2 * i + 2 < m,
        a ⟨2 * i, by omega⟩ < a ⟨2 * i + 1, by omega⟩ ↔
          a ⟨2 * i + 1, by omega⟩ < a ⟨2 * i + 2, hi⟩ :=
  Iff.rfl

/-- Simp characterization of `IsUpUpOrDownDownSeq`. -/
@[simp]
theorem isUpUpOrDownDownSeq_iff {m : ℕ} {α : Type*} [LT α] (a : Fin m → α) :
    IsUpUpOrDownDownSeq a ↔
      ∀ i : ℕ, ∀ hi : 2 * i + 2 < m,
        a ⟨2 * i, by omega⟩ < a ⟨2 * i + 1, by omega⟩ ↔
          a ⟨2 * i + 1, by omega⟩ < a ⟨2 * i + 2, hi⟩ :=
  Iff.rfl

/-- Computable decidability of `IsUpUpOrDownDownSeq`. -/
instance instDecidablePredIsUpUpOrDownDownSeq {m : ℕ} {α : Type*} [LT α]
    [DecidableLT α] (a : Fin m → α) : Decidable (IsUpUpOrDownDownSeq a) :=
  decidable_of_iff
    (∀ i : Fin m, ∀ hi : 2 * i.val + 2 < m,
      a ⟨2 * i.val, by omega⟩ < a ⟨2 * i.val + 1, by omega⟩ ↔
        a ⟨2 * i.val + 1, by omega⟩ < a ⟨2 * i.val + 2, hi⟩)
    ⟨fun h ↦ (isUpUpOrDownDownSeq_iff a).mpr fun i hi ↦ h ⟨i, by omega⟩ hi,
     fun h i hi ↦ (isUpUpOrDownDownSeq_iff a).mp h i.val hi⟩

/-- Every sequence of length at most `2` is vacuously up-up-or-down-down. -/
theorem isUpUpOrDownDownSeq_of_le_two {m : ℕ} (hm : m ≤ 2) {α : Type*} [LT α]
    (a : Fin m → α) : IsUpUpOrDownDownSeq a := by
  rw [isUpUpOrDownDownSeq_iff]
  intro i hi
  omega

/-- Postcomposition by an order embedding preserves and reflects `IsUpUpOrDownDownSeq`. -/
theorem isUpUpOrDownDownSeq_comp_orderEmbedding {m : ℕ} {α β : Type*}
    [Preorder α] [Preorder β] (e : α ↪o β) (a : Fin m → α) :
    IsUpUpOrDownDownSeq (e ∘ a) ↔ IsUpUpOrDownDownSeq a := by
  simp [isUpUpOrDownDownSeq_iff, e.lt_iff_lt]

/-- Postcomposition by a strictly monotone map on a linear order preserves and reflects
`IsUpUpOrDownDownSeq`. -/
theorem isUpUpOrDownDownSeq_comp_strictMono {m : ℕ} {α β : Type*}
    [LinearOrder α] [Preorder β] {f : α → β} (hf : StrictMono f) (a : Fin m → α) :
    IsUpUpOrDownDownSeq (f ∘ a) ↔ IsUpUpOrDownDownSeq a := by
  simp [isUpUpOrDownDownSeq_iff, hf.lt_iff_lt]

/-- Postcomposition of an injective sequence by a strictly antitone map preserves and reflects
`IsUpUpOrDownDownSeq`. -/
theorem isUpUpOrDownDownSeq_comp_strictAnti {m : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictAnti f)
    {a : Fin m → α} (ha : Function.Injective a) :
    IsUpUpOrDownDownSeq (f ∘ a) ↔ IsUpUpOrDownDownSeq a := by
  have hlt_iff : ∀ x y : α, f x < f y ↔ y < x := fun x y ↦
    ⟨fun h ↦ lt_of_not_ge fun hle ↦ not_lt_of_ge (hf.antitone hle) h, fun h ↦ hf h⟩
  rw [isUpUpOrDownDownSeq_iff, isUpUpOrDownDownSeq_iff]
  refine forall₂_congr fun i hi ↦ ?_
  have h01 : a ⟨2 * i, by omega⟩ ≠ a ⟨2 * i + 1, by omega⟩ :=
    fun h ↦ by have := ha h; simp [Fin.ext_iff] at this
  have h12 : a ⟨2 * i + 1, by omega⟩ ≠ a ⟨2 * i + 2, hi⟩ :=
    fun h ↦ by have := ha h; simp [Fin.ext_iff] at this
  simp only [Function.comp_apply, hlt_iff]
  have h01' : a ⟨2 * i + 1, by omega⟩ < a ⟨2 * i, by omega⟩ ↔
      ¬ a ⟨2 * i, by omega⟩ < a ⟨2 * i + 1, by omega⟩ :=
    ⟨lt_asymm, fun h ↦ (lt_or_gt_of_ne h01).resolve_left h⟩
  have h12' : a ⟨2 * i + 2, hi⟩ < a ⟨2 * i + 1, by omega⟩ ↔
      ¬ a ⟨2 * i + 1, by omega⟩ < a ⟨2 * i + 2, hi⟩ :=
    ⟨lt_asymm, fun h ↦ (lt_or_gt_of_ne h12).resolve_left h⟩
  rw [h01', h12']
  tauto

/-- Negating an injective sequence in a linearly ordered additive commutative group preserves
and reflects `IsUpUpOrDownDownSeq`. -/
theorem isUpUpOrDownDownSeq_neg_iff {m : ℕ} {α : Type*}
    [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {a : Fin m → α} (ha : Function.Injective a) :
    IsUpUpOrDownDownSeq (fun i ↦ -a i) ↔ IsUpUpOrDownDownSeq a :=
  isUpUpOrDownDownSeq_comp_strictAnti (fun _ _ h ↦ neg_lt_neg h) ha

end Sequences

/-! ### Up-up-or-down-down permutations and peak/valley equivalence -/

section Permutations

/-- A permutation `σ : Equiv.Perm (Fin m)` is *up-up-or-down-down* if its one-line word
`⇑σ` satisfies `IsUpUpOrDownDownSeq`. -/
def IsUpUpOrDownDown {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  IsUpUpOrDownDownSeq (⇑σ)

/-- Definitional bridge from `IsUpUpOrDownDown` to `IsUpUpOrDownDownSeq`. -/
theorem isUpUpOrDownDown_def {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsUpUpOrDownDown σ ↔ IsUpUpOrDownDownSeq (⇑σ) :=
  Iff.rfl

/-- Explicit index characterization of `IsUpUpOrDownDown`. -/
@[simp]
theorem isUpUpOrDownDown_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsUpUpOrDownDown σ ↔
      ∀ i : ℕ, ∀ hi : 2 * i + 2 < m,
        σ ⟨2 * i, by omega⟩ < σ ⟨2 * i + 1, by omega⟩ ↔
          σ ⟨2 * i + 1, by omega⟩ < σ ⟨2 * i + 2, hi⟩ :=
  Iff.rfl

/-- Computable decidability of `IsUpUpOrDownDown`. -/
instance instDecidablePredIsUpUpOrDownDown {m : ℕ} :
    DecidablePred (IsUpUpOrDownDown (m := m)) :=
  fun σ ↦ decidable_of_iff
    (∀ i : Fin m, ∀ hi : 2 * i.val + 2 < m,
      σ ⟨2 * i.val, by omega⟩ < σ ⟨2 * i.val + 1, by omega⟩ ↔
        σ ⟨2 * i.val + 1, by omega⟩ < σ ⟨2 * i.val + 2, hi⟩)
    ⟨fun h ↦ (isUpUpOrDownDown_iff σ).mpr fun i hi ↦ h ⟨i, by omega⟩ hi,
     fun h i hi ↦ (isUpUpOrDownDown_iff σ).mp h i.val hi⟩

/-- Sequence-level interior peak predicate at position `i : Fin m`: `0 < i.val`, `i.val + 1 < m`,
and `a (i - 1) < a i > a (i + 1)`. -/
def IsSeqPeakAt {m : ℕ} {α : Type*} [LT α] (a : Fin m → α) (i : Fin m) : Prop :=
  ∃ (h1 : 0 < i.val) (h2 : i.val + 1 < m),
    a ⟨i.val - 1, by omega⟩ < a i ∧ a ⟨i.val + 1, h2⟩ < a i

/-- Definitional characterization of `IsSeqPeakAt`. -/
theorem isSeqPeakAt_def {m : ℕ} {α : Type*} [LT α] (a : Fin m → α) (i : Fin m) :
    IsSeqPeakAt a i ↔
      ∃ (h1 : 0 < i.val) (h2 : i.val + 1 < m),
        a ⟨i.val - 1, by omega⟩ < a i ∧ a ⟨i.val + 1, h2⟩ < a i :=
  Iff.rfl

/-- Simp characterization of `IsSeqPeakAt`. -/
@[simp]
theorem isSeqPeakAt_iff {m : ℕ} {α : Type*} [LT α] (a : Fin m → α) (i : Fin m) :
    IsSeqPeakAt a i ↔
      ∃ (h1 : 0 < i.val) (h2 : i.val + 1 < m),
        a ⟨i.val - 1, by omega⟩ < a i ∧ a ⟨i.val + 1, h2⟩ < a i :=
  Iff.rfl

/-- Computable decidability of `IsSeqPeakAt`. -/
instance instDecidablePredIsSeqPeakAt {m : ℕ} {α : Type*} [LT α] [DecidableLT α]
    (a : Fin m → α) : DecidablePred (IsSeqPeakAt a) :=
  fun i ↦ inferInstanceAs
    (Decidable (∃ (h1 : 0 < i.val) (h2 : i.val + 1 < m),
      a ⟨i.val - 1, by omega⟩ < a i ∧ a ⟨i.val + 1, h2⟩ < a i))

/-- Sequence-level peaks of `⇑σ` coincide with `Equiv.Perm.IsPeakAt`. -/
theorem isSeqPeakAt_perm_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    IsSeqPeakAt (⇑σ) i ↔ σ.IsPeakAt i := by
  rw [isSeqPeakAt_iff, Equiv.Perm.isPeakAt_iff]
  exact ⟨fun ⟨h1, h2, hl, hr⟩ ↦ ⟨h1, h2, hl, hr⟩, fun ⟨h1, h2, hl, hr⟩ ↦ ⟨h1, h2, hl, hr⟩⟩

/-- An injective finite sequence is up-up-or-down-down if and only if every interior peak and
every interior valley occurs at an even 0-based index. -/
theorem isUpUpOrDownDownSeq_iff_peak_valley_even {m : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin m → α} (ha : Function.Injective a) :
    IsUpUpOrDownDownSeq a ↔
      ∀ i : Fin m, (IsSeqPeakAt a i ∨ Tuple.IsValleyAt a i) → Even i.val := by
  constructor
  · intro h j hj
    by_contra hnot
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnot
    rcases hj with ⟨h1, h2, hl, hr⟩ | ⟨h1, h2, hl, hr⟩
    · have hk2 : 2 * k + 2 < m := by omega
      have heq := (isUpUpOrDownDownSeq_iff a).mp h k hk2
      have hl' : a ⟨2 * k, by omega⟩ < a ⟨2 * k + 1, by omega⟩ := by
        convert hl using 2 <;> ext <;> dsimp <;> omega
      have hr' : a ⟨2 * k + 2, hk2⟩ < a ⟨2 * k + 1, by omega⟩ := by
        convert hr using 2 <;> ext <;> dsimp <;> omega
      exact lt_asymm hr' (heq.mp hl')
    · have hk2 : 2 * k + 2 < m := by omega
      have heq := (isUpUpOrDownDownSeq_iff a).mp h k hk2
      have hl' : a ⟨2 * k + 1, by omega⟩ < a ⟨2 * k, by omega⟩ := by
        convert hl using 2 <;> ext <;> dsimp <;> omega
      have hr' : a ⟨2 * k + 1, by omega⟩ < a ⟨2 * k + 2, hk2⟩ := by
        convert hr using 2 <;> ext <;> dsimp <;> omega
      exact lt_asymm hl' (heq.mpr hr')
  · intro h
    rw [isUpUpOrDownDownSeq_iff]
    intro k hk
    let j : Fin m := ⟨2 * k + 1, by omega⟩
    have hnot_even : ¬ Even j.val := by
      rw [Nat.not_even_iff_odd]
      exact ⟨k, rfl⟩
    have hj_neither : ¬ IsSeqPeakAt a j ∧ ¬ Tuple.IsValleyAt a j := by
      refine ⟨fun hp ↦ hnot_even (h j (Or.inl hp)), fun hv ↦ hnot_even (h j (Or.inr hv))⟩
    have h01 : a ⟨2 * k, by omega⟩ ≠ a j :=
      fun heq ↦ by have := ha heq; simp [j, Fin.ext_iff] at this
    have h12 : a j ≠ a ⟨2 * k + 2, hk⟩ :=
      fun heq ↦ by have := ha heq; simp [j, Fin.ext_iff] at this
    have hj0 : (⟨j.val - 1, by omega⟩ : Fin m) = ⟨2 * k, by omega⟩ := by ext; rfl
    have hj2 : (⟨j.val + 1, by dsimp [j]; omega⟩ : Fin m) = ⟨2 * k + 2, hk⟩ := by ext; rfl
    constructor
    · intro hlt
      by_contra hnot
      have hge : a ⟨2 * k + 2, hk⟩ ≤ a j := le_of_not_gt hnot
      have hgt : a ⟨2 * k + 2, hk⟩ < a j := lt_of_le_of_ne hge h12.symm
      apply hj_neither.1
      rw [isSeqPeakAt_iff]
      refine ⟨by dsimp [j]; omega, by dsimp [j]; omega, ?_, ?_⟩
      · simpa [hj0] using hlt
      · simpa [hj2] using hgt
    · intro hlt
      by_contra hnot
      have hge : a j ≤ a ⟨2 * k, by omega⟩ := le_of_not_gt hnot
      have hgt : a j < a ⟨2 * k, by omega⟩ := lt_of_le_of_ne hge h01.symm
      apply hj_neither.2
      rw [Tuple.isValleyAt_iff]
      refine ⟨by dsimp [j]; omega, by dsimp [j]; omega, ?_, ?_⟩
      · simpa [hj0] using hgt
      · simpa [hj2] using hlt

/-- 1-based odd-position characterization of `IsUpUpOrDownDownSeq` for injective sequences. -/
theorem isUpUpOrDownDownSeq_iff_peak_valley_odd {m : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin m → α} (ha : Function.Injective a) :
    IsUpUpOrDownDownSeq a ↔
      ∀ i : Fin m, (IsSeqPeakAt a i ∨ Tuple.IsValleyAt a i) → Odd (i.val + 1) := by
  rw [isUpUpOrDownDownSeq_iff_peak_valley_even ha]
  simp [Nat.odd_add]

/-- A permutation `σ : Equiv.Perm (Fin m)` is up-up-or-down-down if and only if every peak and
every valley of `σ` occurs at an even 0-based index. -/
theorem isUpUpOrDownDown_iff_peak_valley_even {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsUpUpOrDownDown σ ↔
      ∀ i : Fin m, (σ.IsPeakAt i ∨ PaperLib.Equiv.Perm.IsValleyAt σ i) → Even i.val := by
  rw [isUpUpOrDownDown_def, isUpUpOrDownDownSeq_iff_peak_valley_even σ.injective]
  refine forall_congr' fun i ↦ ?_
  simp only [isSeqPeakAt_perm_iff, PaperLib.Equiv.Perm.isValleyAt_def]

/-- A permutation `σ : Equiv.Perm (Fin m)` is up-up-or-down-down if and only if every peak and
every valley of `σ` occurs at an odd 1-based position `i.val + 1`. -/
theorem isUpUpOrDownDown_iff_peak_valley_odd {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsUpUpOrDownDown σ ↔
      ∀ i : Fin m, (σ.IsPeakAt i ∨ PaperLib.Equiv.Perm.IsValleyAt σ i) → Odd (i.val + 1) := by
  rw [isUpUpOrDownDown_iff_peak_valley_even]
  simp [Nat.odd_add]

end Permutations

/-! ### Counting up-up-or-down-down permutations -/

section Counts

/-- The finset of all up-up-or-down-down permutations of `Fin m`. -/
def uuddPerms (m : ℕ) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter IsUpUpOrDownDown

/-- Definitional characterization of `uuddPerms`. -/
theorem uuddPerms_def (m : ℕ) :
    uuddPerms m = Finset.univ.filter IsUpUpOrDownDown := by rfl

/-- Membership in `uuddPerms m` is equivalent to `IsUpUpOrDownDown`. -/
@[simp]
theorem mem_uuddPerms_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    σ ∈ uuddPerms m ↔ IsUpUpOrDownDown σ := by
  simp [uuddPerms_def]

/-- The number of up-up-or-down-down permutations of `Fin m`. -/
def uuddCount (m : ℕ) : ℕ :=
  (uuddPerms m).card

/-- Definitional characterization of `uuddCount`. -/
theorem uuddCount_def (m : ℕ) : uuddCount m = (uuddPerms m).card := by rfl

/-- For `m ≤ 2`, every permutation of `Fin m` is up-up-or-down-down. -/
theorem uuddPerms_of_le_two {m : ℕ} (hm : m ≤ 2) : uuddPerms m = Finset.univ := by
  ext σ
  simp only [Finset.mem_univ, iff_true, mem_uuddPerms_iff, isUpUpOrDownDown_def]
  exact isUpUpOrDownDownSeq_of_le_two hm _

/-- `uuddCount 0 = 1`. -/
theorem uuddCount_zero : uuddCount 0 = 1 := by
  rw [uuddCount_def, uuddPerms_of_le_two (by omega), Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  decide

/-- `uuddCount 1 = 1`. -/
theorem uuddCount_one : uuddCount 1 = 1 := by
  rw [uuddCount_def, uuddPerms_of_le_two (by omega), Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  decide

/-- `uuddCount 2 = 2`. -/
theorem uuddCount_two : uuddCount 2 = 2 := by
  rw [uuddCount_def, uuddPerms_of_le_two (by omega), Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  decide

/-- On `Fin 3`, the up-up-or-down-down permutations are precisely `1` and `Fin.revPerm`. -/
theorem uuddPerms_three : uuddPerms 3 = {1, Fin.revPerm} := by
  ext σ
  simp only [mem_uuddPerms_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hσ
    have h012 := (isUpUpOrDownDown_iff σ).mp hσ 0 (by omega)
    have h01 : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; omega
    have h12 : σ 1 ≠ σ 2 := fun h ↦ by have := σ.injective h; omega
    by_cases hlt : σ 0 < σ 1
    · have hlt2 : σ 1 < σ 2 := h012.mp hlt
      left
      ext i
      have hv0 : (σ 0).val = 0 := by omega
      have hv1 : (σ 1).val = 1 := by omega
      have hv2 : (σ 2).val = 2 := by omega
      fin_cases i <;> simp [hv0, hv1, hv2]
    · have hgt1 : σ 1 < σ 0 := lt_of_le_of_ne (le_of_not_gt hlt) h01.symm
      have hgt2 : σ 2 < σ 1 := by
        by_contra hnot
        exact hlt (h012.mpr (lt_of_le_of_ne (le_of_not_gt hnot) h12))
      right
      ext i
      have hv0 : (σ 0).val = 2 := by omega
      have hv1 : (σ 1).val = 1 := by omega
      have hv2 : (σ 2).val = 0 := by omega
      fin_cases i <;> simp [hv0, hv1, hv2]
  · rintro (rfl | rfl) <;> rw [isUpUpOrDownDown_iff] <;> intro i hi <;>
      (have hi0 : i = 0 := by omega) <;> subst hi0 <;> (revert hi; decide)

/-- `uuddCount 3 = 2`. -/
theorem uuddCount_three : uuddCount 3 = 2 := by
  rw [uuddCount_def, uuddPerms_three, Finset.card_pair]
  intro h
  have : (1 : Equiv.Perm (Fin 3)) 0 = Fin.revPerm 0 := congrArg (fun τ ↦ τ 0) h
  revert this; decide

private noncomputable def mkUuddFin4Base (k : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective
    (fun i : Fin 4 ↦ if h : i.val < 3 then k.succAbove ⟨i.val, h⟩ else k)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
      dsimp only at hij
      split_ifs at hij with hi hj hj
      · have hidx := k.succAbove_right_injective hij
        exact Fin.ext (by simpa using congrArg Fin.val hidx)
      · exact absurd hij (Fin.succAbove_ne k _)
      · exact absurd hij.symm (Fin.succAbove_ne k _)
      · ext; omega, rfl⟩)

private lemma mkUuddFin4Base_zero (k : Fin 4) : mkUuddFin4Base k 0 = k.succAbove 0 := by
  simp [mkUuddFin4Base, Equiv.ofBijective_apply]

private lemma mkUuddFin4Base_one (k : Fin 4) : mkUuddFin4Base k 1 = k.succAbove 1 := by
  simp [mkUuddFin4Base, Equiv.ofBijective_apply]

private lemma mkUuddFin4Base_two (k : Fin 4) : mkUuddFin4Base k 2 = k.succAbove 2 := by
  simp [mkUuddFin4Base, Equiv.ofBijective_apply]

private lemma mkUuddFin4Base_three (k : Fin 4) : mkUuddFin4Base k 3 = k := by
  simp [mkUuddFin4Base, Equiv.ofBijective_apply]

private noncomputable def mkUuddFin4 (k : Fin 4) (b : Bool) : Equiv.Perm (Fin 4) :=
  if b then mkUuddFin4Base k else mkUuddFin4Base k * Equiv.swap (0 : Fin 4) 2

private lemma swap02_zero : Equiv.swap (0 : Fin 4) 2 0 = 2 := Equiv.swap_apply_left 0 2
private lemma swap02_one : Equiv.swap (0 : Fin 4) 2 1 = 1 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
private lemma swap02_two : Equiv.swap (0 : Fin 4) 2 2 = 0 := Equiv.swap_apply_right 0 2
private lemma swap02_three : Equiv.swap (0 : Fin 4) 2 3 = 3 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

private lemma mkUuddFin4_mem (k : Fin 4) (b : Bool) : mkUuddFin4 k b ∈ uuddPerms 4 := by
  rw [mem_uuddPerms_iff, isUpUpOrDownDown_iff]
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  change mkUuddFin4 k b 0 < mkUuddFin4 k b 1 ↔ mkUuddFin4 k b 1 < mkUuddFin4 k b 2
  have h01 : k.succAbove 0 < k.succAbove 1 := k.succAbove_lt_succAbove_iff.mpr (by decide)
  have h12 : k.succAbove 1 < k.succAbove 2 := k.succAbove_lt_succAbove_iff.mpr (by decide)
  cases b
  · dsimp only [mkUuddFin4]
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_apply,
      swap02_zero, swap02_one, swap02_two,
      mkUuddFin4Base_zero, mkUuddFin4Base_one, mkUuddFin4Base_two]
    exact iff_of_false (lt_asymm h12) (lt_asymm h01)
  · dsimp only [mkUuddFin4]
    simp only [↓reduceIte, mkUuddFin4Base_zero, mkUuddFin4Base_one, mkUuddFin4Base_two]
    exact iff_of_true h01 h12

private lemma mkUuddFin4_three (k : Fin 4) (b : Bool) : mkUuddFin4 k b 3 = k := by
  cases b <;>
    simp [mkUuddFin4, Equiv.Perm.mul_apply, swap02_three, mkUuddFin4Base_three]

private lemma mkUuddFin4_lt_iff (k : Fin 4) (b : Bool) :
    mkUuddFin4 k b 0 < mkUuddFin4 k b 1 ↔ b = true := by
  have h01 : k.succAbove 0 < k.succAbove 1 := k.succAbove_lt_succAbove_iff.mpr (by decide)
  have h12 : k.succAbove 1 < k.succAbove 2 := k.succAbove_lt_succAbove_iff.mpr (by decide)
  cases b
  · simp [mkUuddFin4, Equiv.Perm.mul_apply, swap02_one,
      mkUuddFin4Base_two, mkUuddFin4Base_one, lt_asymm h12]
  · simp [mkUuddFin4, mkUuddFin4Base_zero, mkUuddFin4Base_one, h01]

private lemma eq_of_strictMono_three_fin4 {σ₁ σ₂ : Equiv.Perm (Fin 4)}
    (h3 : σ₁ 3 = σ₂ 3)
    (h₁ : σ₁ 0 < σ₁ 1 ∧ σ₁ 1 < σ₁ 2)
    (h₂ : σ₂ 0 < σ₂ 1 ∧ σ₂ 1 < σ₂ 2) : σ₁ = σ₂ := by
  have hmem : ∀ (τ₁ τ₂ : Equiv.Perm (Fin 4)), τ₁ 3 = τ₂ 3 → ∀ j : Fin 3,
      ∃ i : Fin 3, τ₂ i.castSucc = τ₁ j.castSucc := by
    intro τ₁ τ₂ hτ j
    obtain ⟨i, hi⟩ := τ₂.surjective (τ₁ j.castSucc)
    have hi3 : i ≠ 3 := by
      rintro rfl
      rw [← hτ] at hi
      exact absurd (τ₁.injective hi) (by fin_cases j <;> decide)
    exact ⟨⟨i.val, by omega⟩, by simpa using hi⟩
  have hmin : ∀ (τ₁ τ₂ : Equiv.Perm (Fin 4)), τ₁ 3 = τ₂ 3 →
      (τ₁ 0 < τ₁ 1 ∧ τ₁ 1 < τ₁ 2) → (τ₂ 0 < τ₂ 1 ∧ τ₂ 1 < τ₂ 2) →
      τ₂ 0 ≤ τ₁ 0 := by
    intro τ₁ τ₂ hτ _ hτ₂
    obtain ⟨i, hi⟩ := hmem τ₁ τ₂ hτ 0
    change τ₂ i.castSucc = τ₁ 0 at hi
    rw [← hi]
    fin_cases i
    · exact le_rfl
    · exact hτ₂.1.le
    · exact (hτ₂.1.trans hτ₂.2).le
  have h0 : σ₁ 0 = σ₂ 0 :=
    le_antisymm (hmin σ₂ σ₁ h3.symm h₂ h₁) (hmin σ₁ σ₂ h3 h₁ h₂)
  have hle1 : ∀ (τ₁ τ₂ : Equiv.Perm (Fin 4)), τ₁ 3 = τ₂ 3 → τ₁ 0 = τ₂ 0 →
      (τ₁ 0 < τ₁ 1 ∧ τ₁ 1 < τ₁ 2) → (τ₂ 0 < τ₂ 1 ∧ τ₂ 1 < τ₂ 2) →
      τ₂ 1 ≤ τ₁ 1 := by
    intro τ₁ τ₂ hτ hτ0 hτ₁ hτ₂
    obtain ⟨i, hi⟩ := hmem τ₁ τ₂ hτ 1
    change τ₂ i.castSucc = τ₁ 1 at hi
    rw [← hi]
    fin_cases i
    · exfalso
      have : τ₁ 0 = τ₁ 1 := hτ0.trans hi
      exact lt_irrefl _ (this ▸ hτ₁.1)
    · exact le_rfl
    · exact hτ₂.2.le
  have h1 : σ₁ 1 = σ₂ 1 :=
    le_antisymm (hle1 σ₂ σ₁ h3.symm h0.symm h₂ h₁) (hle1 σ₁ σ₂ h3 h0 h₁ h₂)
  have h2 : σ₁ 2 = σ₂ 2 := by
    obtain ⟨i, hi⟩ := hmem σ₁ σ₂ h3 2
    change σ₂ i.castSucc = σ₁ 2 at hi
    fin_cases i
    · exfalso; have : σ₁ 0 = σ₁ 2 := h0.trans hi; exact lt_irrefl _ (this ▸ h₁.1.trans h₁.2)
    · exfalso; have : σ₁ 1 = σ₁ 2 := h1.trans hi; exact lt_irrefl _ (this ▸ h₁.2)
    · exact hi.symm
  ext i
  fin_cases i <;> dsimp <;> first
    | exact congrArg Fin.val h0
    | exact congrArg Fin.val h1
    | exact congrArg Fin.val h2
    | exact congrArg Fin.val h3

/-- `uuddCount 4 = 8`. -/
theorem uuddCount_four : uuddCount 4 = 8 := by
  rw [uuddCount_def]
  have hcard : (uuddPerms 4).card = (Finset.univ : Finset (Fin 4 × Bool)).card := by
    refine Finset.card_bij (fun σ _ ↦ (σ 3, decide (σ 0 < σ 1)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro σ₁ h₁ σ₂ h₂ heq
      have h3 : σ₁ 3 = σ₂ 3 := congrArg Prod.fst heq
      have hb : decide (σ₁ 0 < σ₁ 1) = decide (σ₂ 0 < σ₂ 1) := congrArg Prod.snd heq
      have h012₁ := (isUpUpOrDownDown_iff σ₁).mp ((mem_uuddPerms_iff σ₁).mp h₁) 0 (by omega)
      have h012₂ := (isUpUpOrDownDown_iff σ₂).mp ((mem_uuddPerms_iff σ₂).mp h₂) 0 (by omega)
      by_cases hlt₁ : σ₁ 0 < σ₁ 1
      · have hlt₂ : σ₂ 0 < σ₂ 1 := by
          have : decide (σ₂ 0 < σ₂ 1) = true := hb.symm.trans (decide_eq_true hlt₁)
          exact of_decide_eq_true this
        exact eq_of_strictMono_three_fin4 h3 ⟨hlt₁, h012₁.mp hlt₁⟩ ⟨hlt₂, h012₂.mp hlt₂⟩
      · have hlt₂ : ¬ σ₂ 0 < σ₂ 1 := by
          have : decide (σ₂ 0 < σ₂ 1) = false := hb.symm.trans (decide_eq_false hlt₁)
          exact of_decide_eq_false this
        have hgt₁₀ : σ₁ 1 < σ₁ 0 :=
          lt_of_le_of_ne (le_of_not_gt hlt₁) (fun h ↦ by have := σ₁.injective h; omega)
        have hgt₁₂ : σ₁ 2 < σ₁ 1 := by
          by_contra hnot
          have h12 : σ₁ 1 < σ₁ 2 :=
            lt_of_le_of_ne (le_of_not_gt hnot) (fun h ↦ by have := σ₁.injective h; omega)
          exact hlt₁ (h012₁.mpr h12)
        have hgt₂₀ : σ₂ 1 < σ₂ 0 :=
          lt_of_le_of_ne (le_of_not_gt hlt₂) (fun h ↦ by have := σ₂.injective h; omega)
        have hgt₂₂ : σ₂ 2 < σ₂ 1 := by
          by_contra hnot
          have h12 : σ₂ 1 < σ₂ 2 :=
            lt_of_le_of_ne (le_of_not_gt hnot) (fun h ↦ by have := σ₂.injective h; omega)
          exact hlt₂ (h012₂.mpr h12)
        have hswap : ∀ τ : Equiv.Perm (Fin 4),
            τ 2 < τ 1 ∧ τ 1 < τ 0 →
              (τ * Equiv.swap (0 : Fin 4) 2) 0 < (τ * Equiv.swap (0 : Fin 4) 2) 1 ∧
                (τ * Equiv.swap (0 : Fin 4) 2) 1 < (τ * Equiv.swap (0 : Fin 4) 2) 2 := by
          intro τ hτ
          simpa [Equiv.Perm.mul_apply, swap02_zero, swap02_one, swap02_two] using hτ
        have heq_swap :
            σ₁ * Equiv.swap (0 : Fin 4) 2 = σ₂ * Equiv.swap (0 : Fin 4) 2 :=
          eq_of_strictMono_three_fin4
            (by simpa [Equiv.Perm.mul_apply, swap02_three] using h3)
            (hswap σ₁ ⟨hgt₁₂, hgt₁₀⟩)
            (hswap σ₂ ⟨hgt₂₂, hgt₂₀⟩)
        exact mul_right_cancel heq_swap
    · intro ⟨k, b⟩ _
      refine ⟨mkUuddFin4 k b, mkUuddFin4_mem k b, ?_⟩
      ext <;> simp [mkUuddFin4_three, mkUuddFin4_lt_iff]
  rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

end Counts

/-! ### Centered permutations of `{-n, …, n}` and the numbers `p n k` -/

section Centered

/-- The centered integer interval `{-n, …, n}` as a `Finset ℤ`. -/
def centeredIcc (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ)) n

/-- Definitional characterization of `centeredIcc`. -/
theorem centeredIcc_def (n : ℕ) :
    centeredIcc n = Finset.Icc (-(n : ℤ)) n := by rfl

/-- Membership in `centeredIcc n`. -/
@[simp]
theorem mem_centeredIcc_iff (n : ℕ) (k : ℤ) :
    k ∈ centeredIcc n ↔ -(n : ℤ) ≤ k ∧ k ≤ n := by
  simp [centeredIcc_def]

/-- Cardinality of `Finset.Icc (-(n : ℤ)) n` is `2 * n + 1`. -/
theorem card_centeredIcc (n : ℕ) : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
  rw [Int.card_Icc]
  omega

/-- Canonical order isomorphism `Fin (m + n + 1) ≃o Finset.Icc (-(m : ℤ)) n` sending `i` to
`(i : ℤ) - m`. -/
def centeredSplitOrderIso (m n : ℕ) : Fin (m + n + 1) ≃o Finset.Icc (-(m : ℤ)) n where
  toFun i := ⟨(i : ℤ) - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨((x : ℤ) + m).toNat, by have hx := Finset.mem_Icc.mp x.2; omega⟩
  left_inv i := by ext; simp
  right_inv x := by
    ext
    have hx := Finset.mem_Icc.mp x.2
    simp; omega
  map_rel_iff' := by
    intro i j
    change (i : ℤ) - m ≤ (j : ℤ) - m ↔ i ≤ j
    rw [Fin.le_def]
    omega

/-- Forward action of `centeredSplitOrderIso m n` coerced to `ℤ`. -/
@[simp]
theorem centeredSplitOrderIso_apply (m n : ℕ) (i : Fin (m + n + 1)) :
    ((centeredSplitOrderIso m n i : Finset.Icc (-(m : ℤ)) n) : ℤ) = (i : ℤ) - m := by
  rw [centeredSplitOrderIso]; rfl

/-- Inverse action of `centeredSplitOrderIso m n` coerced to `ℕ`. -/
@[simp]
theorem centeredSplitOrderIso_symm_apply (m n : ℕ) (x : Finset.Icc (-(m : ℤ)) n) :
    ((centeredSplitOrderIso m n).symm x : ℕ) = ((x : ℤ) + m).toNat := by
  rw [centeredSplitOrderIso]; rfl

/-- Inverse action of `centeredSplitOrderIso m n` coerced to `ℤ`. -/
theorem coe_centeredSplitOrderIso_symm_apply (m n : ℕ) (x : Finset.Icc (-(m : ℤ)) n) :
    (((centeredSplitOrderIso m n).symm x : Fin (m + n + 1)) : ℤ) = (x : ℤ) + m := by
  have hx := Finset.mem_Icc.mp x.2
  simp [centeredSplitOrderIso_symm_apply]
  omega

/-- Canonical order isomorphism `Fin (2 * n + 1) ≃o Finset.Icc (-(n : ℤ)) n` sending `i` to
`(i : ℤ) - n`. -/
def centeredOrderIso (n : ℕ) : Fin (2 * n + 1) ≃o Finset.Icc (-(n : ℤ)) n :=
  (Fin.castOrderIso (by omega)).trans (centeredSplitOrderIso n n)

/-- Forward action of `centeredOrderIso n` coerced to `ℤ`. -/
@[simp]
theorem centeredOrderIso_apply (n : ℕ) (i : Fin (2 * n + 1)) :
    ((centeredOrderIso n i : Finset.Icc (-(n : ℤ)) n) : ℤ) = (i : ℤ) - n := by
  simp [centeredOrderIso]

/-- Inverse action of `centeredOrderIso n` coerced to `ℕ`. -/
@[simp]
theorem centeredOrderIso_symm_apply (n : ℕ) (x : Finset.Icc (-(n : ℤ)) n) :
    ((centeredOrderIso n).symm x : ℕ) = ((x : ℤ) + n).toNat := by
  simp [centeredOrderIso]

/-- Inverse action of `centeredOrderIso n` coerced to `ℤ`. -/
theorem coe_centeredOrderIso_symm_apply (n : ℕ) (x : Finset.Icc (-(n : ℤ)) n) :
    (((centeredOrderIso n).symm x : Fin (2 * n + 1)) : ℤ) = (x : ℤ) + n := by
  have hx := Finset.mem_Icc.mp x.2
  simp [centeredOrderIso_symm_apply]
  omega

/-- The finset of up-up-or-down-down bijections `Fin (2 * n + 1) ≃ Finset.Icc (-(n : ℤ)) n`
whose last entry equals `k`. -/
def uuddCenteredEndingAt (n : ℕ) (k : ℤ) :
    Finset (Fin (2 * n + 1) ≃ Finset.Icc (-(n : ℤ)) n) :=
  Finset.univ.filter fun a ↦
    IsUpUpOrDownDownSeq (fun i ↦ (a i : ℤ)) ∧ (a (Fin.last (2 * n)) : ℤ) = k

/-- Definitional characterization of `uuddCenteredEndingAt`. -/
theorem uuddCenteredEndingAt_def (n : ℕ) (k : ℤ) :
    uuddCenteredEndingAt n k =
      Finset.univ.filter fun a ↦
        IsUpUpOrDownDownSeq (fun i ↦ (a i : ℤ)) ∧ (a (Fin.last (2 * n)) : ℤ) = k := by
  rfl

/-- Membership characterization of `uuddCenteredEndingAt`. -/
@[simp]
theorem mem_uuddCenteredEndingAt_iff {n : ℕ} {k : ℤ}
    (a : Fin (2 * n + 1) ≃ Finset.Icc (-(n : ℤ)) n) :
    a ∈ uuddCenteredEndingAt n k ↔
      IsUpUpOrDownDownSeq (fun i ↦ (a i : ℤ)) ∧ (a (Fin.last (2 * n)) : ℤ) = k := by
  simp [uuddCenteredEndingAt_def]

/-- `p n k` is the number of up-up-or-down-down permutations of `{-n, …, n}` ending with `k`. -/
def p (n : ℕ) (k : ℤ) : ℕ :=
  (uuddCenteredEndingAt n k).card

/-- Definitional characterization of `p`. -/
theorem p_def (n : ℕ) (k : ℤ) : p n k = (uuddCenteredEndingAt n k).card := by rfl

/-- If `k ∉ {-n, …, n}`, then `p n k = 0`. -/
theorem p_eq_zero_of_not_mem {n : ℕ} {k : ℤ} (hk : k ∉ Finset.Icc (-(n : ℤ)) n) :
    p n k = 0 := by
  rw [p_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨_, hlast⟩ := (mem_uuddCenteredEndingAt_iff a).mp ha
  exact hk (hlast ▸ (a (Fin.last (2 * n))).2)

/-- Bridge expressing `p n k` as the number of permutations in `Equiv.Perm (Fin (2 * n + 1))`
satisfying `IsUpUpOrDownDown` whose final entry maps to `k` under `centeredOrderIso n`. -/
theorem p_eq_card_perm_filter (n : ℕ) (k : ℤ) :
    p n k =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n + 1)) ↦
        IsUpUpOrDownDown σ ∧ (σ (Fin.last (2 * n)) : ℤ) - n = k).card := by
  rw [p_def]
  refine Finset.card_bij
    (fun a _ ↦ a.trans (centeredOrderIso n).toEquiv.symm) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hseq, hlast⟩ := (mem_uuddCenteredEndingAt_iff a).mp ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rw [isUpUpOrDownDown_def]
      have hcomp : (⇑(a.trans (centeredOrderIso n).toEquiv.symm)) =
          (fun x : Finset.Icc (-(n : ℤ)) n ↦ (centeredOrderIso n).symm x) ∘ (⇑a) := rfl
      have hmono : StrictMono (fun x : Finset.Icc (-(n : ℤ)) n ↦ (centeredOrderIso n).symm x) :=
        (centeredOrderIso n).symm.strictMono
      have hval : StrictMono (fun x : Finset.Icc (-(n : ℤ)) n ↦ (x : ℤ)) :=
        fun _ _ h ↦ h
      have h1 := (isUpUpOrDownDownSeq_comp_strictMono hmono (⇑a)).mpr
        ((isUpUpOrDownDownSeq_comp_strictMono hval (⇑a)).mp hseq)
      simpa [hcomp] using h1
    · have hval :
          (((a.trans (centeredOrderIso n).toEquiv.symm) (Fin.last (2 * n)) :
              Fin (2 * n + 1)) : ℤ) =
            (a (Fin.last (2 * n)) : ℤ) + n := by
        change (((centeredOrderIso n).symm (a (Fin.last (2 * n))) : Fin (2 * n + 1)) : ℤ) = _
        exact coe_centeredOrderIso_symm_apply n _
      rw [hval, hlast]
      ring
  · intro a₁ _ a₂ _ heq
    exact Equiv.ext fun i ↦ (centeredOrderIso n).toEquiv.symm.injective
      (by simpa [Equiv.trans_apply] using Equiv.congr_fun heq i)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨hσ_uudd, hσ_last⟩ := hσ
    refine ⟨σ.trans (centeredOrderIso n).toEquiv, ?_, ?_⟩
    · rw [mem_uuddCenteredEndingAt_iff]
      constructor
      · have hmono : StrictMono (fun i : Fin (2 * n + 1) ↦ (centeredOrderIso n i : ℤ)) := by
          intro i j hij
          simp only [centeredOrderIso_apply]
          omega
        exact (isUpUpOrDownDownSeq_comp_strictMono hmono (⇑σ)).mpr
          ((isUpUpOrDownDown_def σ).mp hσ_uudd)
      · simp [Equiv.trans_apply, hσ_last]
    · ext i
      simp [Equiv.trans_apply]

/-- Filtered-finset bridge expressing `p n k` as a fiber count inside `uuddPerms (2 * n + 1)`. -/
theorem p_eq_card_uuddPerms_filter (n : ℕ) (k : ℤ) :
    p n k =
      ((uuddPerms (2 * n + 1)).filter
        (fun σ ↦ (σ (Fin.last (2 * n)) : ℤ) - n = k)).card := by
  rw [p_eq_card_perm_filter, uuddPerms_def, Finset.filter_filter]

/-- Base value `p 0 0 = 1`. -/
theorem p_zero_zero : p 0 0 = 1 := by
  rw [p_eq_card_uuddPerms_filter]
  have h0 : uuddPerms (2 * 0 + 1) = Finset.univ := uuddPerms_of_le_two (by omega)
  rw [h0]
  have hfilt :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * 0 + 1)) ↦
        (σ (Fin.last (2 * 0)) : ℤ) - (0 : ℕ) = 0) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hlt := (σ (Fin.last (2 * 0))).isLt
    omega
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Summing `p n k` over `k ∈ {-n, …, n}` yields `uuddCount (2 * n + 1)`. -/
theorem sum_Icc_p_eq_uuddCount (n : ℕ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, p n k = uuddCount (2 * n + 1) := by
  rw [uuddCount_def]
  have hmaps :
      ∀ σ ∈ uuddPerms (2 * n + 1),
        (σ (Fin.last (2 * n)) : ℤ) - n ∈ Finset.Icc (-(n : ℤ)) n := by
    intro σ _
    rw [Finset.mem_Icc]
    have hlt := (σ (Fin.last (2 * n))).isLt
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact p_eq_card_uuddPerms_filter n k

/-- Small values for `n = 1`: `p 1 (-1) = 1`. -/
theorem p_one_neg_one : p 1 (-1) = 1 := by
  rw [p_eq_card_uuddPerms_filter, uuddPerms_three]
  decide

/-- Small values for `n = 1`: `p 1 0 = 0`. -/
theorem p_one_zero : p 1 0 = 0 := by
  rw [p_eq_card_uuddPerms_filter, uuddPerms_three]
  decide

/-- Small values for `n = 1`: `p 1 1 = 1`. -/
theorem p_one_one : p 1 1 = 1 := by
  rw [p_eq_card_uuddPerms_filter, uuddPerms_three]
  decide

end Centered

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness: there exists an up-up-or-down-down permutation on `Fin 3`. -/
theorem exists_isUpUpOrDownDown_fin3 : ∃ σ : Equiv.Perm (Fin 3), IsUpUpOrDownDown σ :=
  ⟨1, by
    rw [isUpUpOrDownDown_iff]
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp⟩

/-- Non-tautology witness: there exists a permutation on `Fin 3` that is not
up-up-or-down-down. -/
theorem exists_not_isUpUpOrDownDown_fin3 : ∃ σ : Equiv.Perm (Fin 3), ¬ IsUpUpOrDownDown σ :=
  ⟨Equiv.swap 1 2, by
    rw [isUpUpOrDownDown_iff]
    intro h
    have h0 := h 0 (by omega)
    revert h0
    decide⟩

end Witnesses

end Papers.arxiv_2411_16113
