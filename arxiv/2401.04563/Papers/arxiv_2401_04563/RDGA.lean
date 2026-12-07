module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giorgio Abelli, Maximilian Katzmann, Imran Khan, Olaf Maurer, Julius Pätzold, Paweł Pszona, and
Jan-David Salchow, "Joint Order Selection, Allocation, Batching and Picking for Large Scale
Warehouses", arXiv:2401.04563 (staged 2025-06-25), https://arxiv.org/abs/2401.04563. Original
paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2401_04563.Defs
public import Papers.arxiv_2401_04563.DGA

import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Randomized Distance Greedy Algorithm (RDGA) for JOSABPP

Complete Lean 4 formalization of the Randomized Distance Greedy Algorithm (`RDGA`) from Section 4
of `sections/greedyalgorithm.tex`, parameterized over an arbitrary order selector
`sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}` (with canonical deterministic
instance `firstOrderSelector`).

Two concrete item-allocation variants are formalized over a shared parameterized batching engine:

- `rdgaGreedy`: retains DGA's pairwise item-to-`L` allocation (`allocOrderItems`), matching
  Section 4's RDGA description (`O(|I|^3)` worst-case distance evaluations).
- `rdgaFast`: replaces pairwise item-to-`L` minimization with a single-pass depot-nearest scan
  (`fastItemForArticle` / `fastAllocOrderItems`), achieving `O(|I| (|I| + |Z|))` steps.

## Main declarations

- **Order selector**: `Papers.arxiv_2401_04563.firstOrderSelector`.
- **Linear-scan item allocation**: `Papers.arxiv_2401_04563.fastItemForArticle`,
  `Papers.arxiv_2401_04563.fastAllocOrderItems`, `Papers.arxiv_2401_04563.fastAllocOrderItems_spec`.
- **Unified batching engine**: `Papers.arxiv_2401_04563.selBatchInner`,
  `Papers.arxiv_2401_04563.selBatchOuter`, `Papers.arxiv_2401_04563.selBatchRun`,
  `Papers.arxiv_2401_04563.selBatch_feasible`.
- **RDGA variants**: `Papers.arxiv_2401_04563.rdgaGreedy`,
  `Papers.arxiv_2401_04563.rdgaGreedyDistEvals`, `Papers.arxiv_2401_04563.rdgaGreedySteps`,
  `Papers.arxiv_2401_04563.rdgaGreedy_feasible`, `Papers.arxiv_2401_04563.rdgaFast`,
  `Papers.arxiv_2401_04563.rdgaFastDistEvals`, `Papers.arxiv_2401_04563.rdgaFastSteps`,
  `Papers.arxiv_2401_04563.rdgaFast_feasible`.

## Source correspondence

- `sections/greedyalgorithm.tex`, Section 4 (RDGA): `Papers.arxiv_2401_04563.selBatchInner`,
  `Papers.arxiv_2401_04563.selBatchOuter`, `Papers.arxiv_2401_04563.rdgaGreedy`,
  `Papers.arxiv_2401_04563.rdgaGreedy_feasible`, `Papers.arxiv_2401_04563.rdgaFast`,
  `Papers.arxiv_2401_04563.rdgaFast_feasible`.
-/

public section

namespace Papers.arxiv_2401_04563

open scoped BigOperators

/-! ### Order selectors and single-pass depot-nearest item allocation -/

section FastAlloc

variable {Article Zone Order Item : Type*}

/-- Canonical deterministic order selector choosing the least remaining order under
`[LinearOrder Order]`. -/
@[expose] def firstOrderSelector [LinearOrder Order] (O : Finset Order) (hO : O.Nonempty) :
    {o : Order // o ∈ O} :=
  ⟨O.min' hO, Finset.min'_mem O hO⟩

/-- Linear-scan item selector for article `a`, picking the item in `avail \ s` of article `a`
minimizing round-trip depot distance `(W.distVal (W.zoneOf i) (W.depot (W.zoneOf i))
(W.coords i), i)` without scanning `candLocsSameZone`. -/
@[expose] noncomputable def fastItemForArticle (W : Warehouse Article Zone Order Item)
    [DecidableEq Article] [LinearOrder Item] (s avail : Finset Item) (a : Article) :
    Option (ℝ × Item) × ℕ :=
  let candItems := ((avail \ s).filter (fun i ↦ W.art i = a)).sort (· ≤ ·)
  let best? :=
    (candItems.argmin (fun i ↦
      toLex (W.distVal (W.zoneOf i) (W.depot (W.zoneOf i)) (W.coords i), i))).map
      fun i ↦ (W.distVal (W.zoneOf i) (W.depot (W.zoneOf i)) (W.coords i), i)
  (best?, candItems.length)

/-- Definitional formula for `fastItemForArticle`. -/
theorem fastItemForArticle_def (W : Warehouse Article Zone Order Item)
    [DecidableEq Article] [LinearOrder Item] (s avail : Finset Item) (a : Article) :
    fastItemForArticle W s avail a =
      let candItems := ((avail \ s).filter (fun i ↦ W.art i = a)).sort (· ≤ ·)
      let best? :=
        (candItems.argmin (fun i ↦
          toLex (W.distVal (W.zoneOf i) (W.depot (W.zoneOf i)) (W.coords i), i))).map
          fun i ↦ (W.distVal (W.zoneOf i) (W.depot (W.zoneOf i)) (W.coords i), i)
      (best?, candItems.length) := rfl

/-- Exact evaluation count of `fastItemForArticle`. -/
theorem fastItemForArticle_evalCount (W : Warehouse Article Zone Order Item)
    [DecidableEq Article] [LinearOrder Item] (s avail : Finset Item) (a : Article) :
    (fastItemForArticle W s avail a).2 =
      ((avail \ s).filter (fun i ↦ W.art i = a)).card := by
  rw [fastItemForArticle_def W s avail a]
  exact Finset.length_sort _

/-- Linear evaluation-count upper bound for `fastItemForArticle`. -/
theorem fastItemForArticle_evalCount_le (W : Warehouse Article Zone Order Item)
    [DecidableEq Article] [LinearOrder Item] (s avail : Finset Item) (a : Article) :
    (fastItemForArticle W s avail a).2 ≤ (avail \ s).card := by
  rw [fastItemForArticle_evalCount W s avail a]
  exact Finset.card_filter_le _ _

/-- `fastItemForArticle` returns `some` whenever `avail \ s` contains an item of article `a`. -/
theorem fastItemForArticle_spec (W : Warehouse Article Zone Order Item)
    [DecidableEq Article] [LinearOrder Item] {s avail : Finset Item} {a : Article}
    (hne : ((avail \ s).filter (fun i ↦ W.art i = a)).Nonempty) :
    ∃ d' i', (fastItemForArticle W s avail a).1 = some (d', i') ∧
      i' ∈ avail \ s ∧ W.art i' = a ∧ 0 ≤ d' := by
  rw [fastItemForArticle_def]
  dsimp only
  set cands := ((avail \ s).filter (fun i ↦ W.art i = a)).sort (· ≤ ·)
  have hcands_ne : cands ≠ [] := by
    intro h
    obtain ⟨i₀, hi₀⟩ := hne
    have hm : i₀ ∈ cands := (Finset.mem_sort (· ≤ ·)).mpr hi₀
    rw [h] at hm
    simp at hm
  have harg_ne :
      cands.argmin (fun i ↦
        toLex (W.distVal (W.zoneOf i) (W.depot (W.zoneOf i)) (W.coords i), i)) ≠ none := by
    intro h
    rw [List.argmin_eq_none] at h
    exact hcands_ne h
  obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp harg_ne
  have himem : i' ∈ cands := List.argmin_mem hi'
  rw [Finset.mem_sort, Finset.mem_filter] at himem
  refine ⟨W.distVal (W.zoneOf i') (W.depot (W.zoneOf i')) (W.coords i'), i', ?_,
    himem.1, himem.2, W.distVal_nonneg _ _ _⟩
  simp only [Option.map_some, hi']

/-- Single-pass sequential allocation of warehouse items across a sorted article list, returning
`(allocated?, distEvals, scanSteps)`. -/
@[expose] noncomputable def fastAllocOrderItems (W : Warehouse Article Zone Order Item)
    [DecidableEq Article] [LinearOrder Item] (avail : Finset Item) :
    List Article → Finset Item → ℝ → Option (Finset Item × ℝ) × ℕ × ℕ
  | [], s, d => (some (s, d), 0, 0)
  | a :: as, s, d =>
    let stepRes := fastItemForArticle W s avail a
    let scan := avail.card + 1
    match stepRes.1 with
    | none => (none, stepRes.2, scan)
    | some (d', i') =>
      let recRes := fastAllocOrderItems W avail as (insert i' s) (d + d')
      (recRes.1, stepRes.2 + recRes.2.1, scan + recRes.2.2)

@[simp, grind =]
theorem fastAllocOrderItems_nil (W : Warehouse Article Zone Order Item)
    [DecidableEq Article] [LinearOrder Item] (avail : Finset Item) (s : Finset Item) (d : ℝ) :
    fastAllocOrderItems W avail [] s d = (some (s, d), 0, 0) := rfl

@[simp, grind =]
theorem fastAllocOrderItems_cons (W : Warehouse Article Zone Order Item)
    [DecidableEq Article] [LinearOrder Item] (avail : Finset Item) (a : Article)
    (as : List Article) (s : Finset Item) (d : ℝ) :
    fastAllocOrderItems W avail (a :: as) s d =
      let stepRes := fastItemForArticle W s avail a
      let scan := avail.card + 1
      match stepRes.1 with
      | none => (none, stepRes.2, scan)
      | some (d', i') =>
        let recRes := fastAllocOrderItems W avail as (insert i' s) (d + d')
        (recRes.1, stepRes.2 + recRes.2.1, scan + recRes.2.2) := rfl

private lemma mem_sum_singleton_iff {α β : Type*} {s : Finset α} {f : α → β} {b : β} :
    b ∈ ∑ i ∈ s, ({f i} : Multiset β) ↔ ∃ i ∈ s, f i = b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Multiset.mem_add, Multiset.mem_singleton, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨x, Finset.mem_insert_self x s, rfl⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, rfl⟩

private lemma sdiff_insert_eq_erase_item {α : Type*} [DecidableEq α] {avail s : Finset α}
    {x : α} (hx : x ∈ avail \ s) : avail \ insert x s = (avail \ s).erase x := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or] at hx ⊢
  tauto

/-- Correctness of `fastAllocOrderItems`: whenever `avail \ s` covers `as`, allocation succeeds
with a subset `s' ⊆ avail` realizing exact article multiset equality. -/
theorem fastAllocOrderItems_spec (W : Warehouse Article Zone Order Item)
    [DecidableEq Article] [LinearOrder Item] {avail s : Finset Item} {as : List Article} {d : ℝ}
    (hs : s ⊆ avail)
    (hcov : (as : Multiset Article) ≤ ∑ i ∈ avail \ s, ({W.art i} : Multiset Article))
    (hd : 0 ≤ d) :
    ∃ s' d', (fastAllocOrderItems W avail as s d).1 = some (s', d') ∧
      s ⊆ s' ∧ s' ⊆ avail ∧
      (∑ i ∈ s', ({W.art i} : Multiset Article)) =
        (∑ i ∈ s, ({W.art i} : Multiset Article)) + (as : Multiset Article) ∧
      0 ≤ d' := by
  induction as generalizing s d with
  | nil =>
    exact ⟨s, d, rfl, Finset.Subset.refl _, hs, by simp, hd⟩
  | cons a as ih =>
    have ha_mem : a ∈ ∑ i ∈ avail \ s, ({W.art i} : Multiset Article) :=
      Multiset.mem_of_le hcov (by simp)
    obtain ⟨i₀, hi₀, ha_eq⟩ := mem_sum_singleton_iff.mp ha_mem
    have hne : ((avail \ s).filter (fun i ↦ W.art i = a)).Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, ha_eq⟩⟩
    obtain ⟨d', i', hstep, hi'mem, hi'art, hd'⟩ := fastItemForArticle_spec W hne
    have hi'avail : i' ∈ avail := (Finset.mem_sdiff.mp hi'mem).1
    have hi's : i' ∉ s := (Finset.mem_sdiff.mp hi'mem).2
    have hsum_split :
        (∑ i ∈ avail \ s, ({W.art i} : Multiset Article)) =
          ({a} : Multiset Article) +
            ∑ i ∈ avail \ insert i' s, ({W.art i} : Multiset Article) := by
      rw [sdiff_insert_eq_erase_item hi'mem, ← Finset.add_sum_erase _ _ hi'mem, hi'art]
    have hcov' :
        (as : Multiset Article) ≤
          ∑ i ∈ avail \ insert i' s, ({W.art i} : Multiset Article) := by
      have h1 : ({a} : Multiset Article) + (as : Multiset Article) ≤
          ({a} : Multiset Article) +
            ∑ i ∈ avail \ insert i' s, ({W.art i} : Multiset Article) := by
        simpa [← hsum_split] using hcov
      exact (add_le_add_iff_left ({a} : Multiset Article)).mp h1
    obtain ⟨s', d'', hrec, hsub1, hsub2, hmult, hd''⟩ :=
      ih (Finset.insert_subset_iff.mpr ⟨hi'avail, hs⟩) hcov' (add_nonneg hd hd')
    refine ⟨s', d'', ?_, (Finset.subset_insert i' s).trans hsub1, hsub2, ?_, hd''⟩
    · rw [fastAllocOrderItems_cons]
      dsimp only
      rw [hstep]
      exact hrec
    · rw [hmult, Finset.sum_insert hi's, hi'art]
      have hcons : (({a} : Multiset Article) + (as : Multiset Article)) =
          ((a :: as : List Article) : Multiset Article) := by
        rw [Multiset.singleton_add]; rfl
      rw [← hcons]
      abel

end FastAlloc

/-! ### Parameterized order-selection batching engine (`selBatch`) -/

section SelBatch

variable {Article Zone Order Item : Type*}

/-- Generic inner batch-filling loop parameterized by an order selector `sel` and an item
allocator `alloc`, returning `((O_b, S, O_rem', I_rem'), distEvals, scanSteps)`. -/
noncomputable def selBatchInner (J : Josabpp Article Zone Order Item)
    [DecidableEq Order] [DecidableEq Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    (O_rem : Finset Order) (I_rem : Finset Item) (remIG : ℕ)
    (O_b : Finset Order) (S : Finset Item) :
    (Finset Order × Finset Item × Finset Order × Finset Item) × ℕ × ℕ :=
  if hcond : O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG then
    let o := (sel O_rem hcond.2.1).1
    let al := alloc S I_rem o
    match al.1 with
    | none => ((O_b, S, O_rem, I_rem), al.2.1, al.2.2)
    | some s =>
      let recRes := selBatchInner J sel alloc (O_rem.erase o) (I_rem \ s) remIG
        (insert o O_b) (S ∪ s)
      (recRes.1, al.2.1 + recRes.2.1, al.2.2 + 1 + recRes.2.2)
  else
    ((O_b, S, O_rem, I_rem), 0, 0)
termination_by O_rem.card
decreasing_by exact Finset.card_erase_lt_of_mem (sel O_rem hcond.2.1).2

/-- Stopping equation for `selBatchInner`. -/
theorem selBatchInner_of_not (J : Josabpp Article Zone Order Item)
    [DecidableEq Order] [DecidableEq Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    {O_b : Finset Order} {S : Finset Item}
    (h : ¬ (O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG)) :
    selBatchInner J sel alloc O_rem I_rem remIG O_b S = ((O_b, S, O_rem, I_rem), 0, 0) := by
  have hnot : ¬ (O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG) := h
  conv_lhs => rw [selBatchInner]
  exact dite_eq_right (fun hc ↦ absurd hc hnot)

/-- Step equation for `selBatchInner` when `alloc` succeeds. -/
theorem selBatchInner_step (J : Josabpp Article Zone Order Item)
    [DecidableEq Order] [DecidableEq Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    {O_b : Finset Order} {S : Finset Item}
    (h : O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG)
    {s : Finset Item} (hal : (alloc S I_rem (sel O_rem h.2.1).1).1 = some s) :
    let o := (sel O_rem h.2.1).1
    let al := alloc S I_rem o
    let recRes := selBatchInner J sel alloc (O_rem.erase o) (I_rem \ s) remIG
      (insert o O_b) (S ∪ s)
    selBatchInner J sel alloc O_rem I_rem remIG O_b S =
      (recRes.1, al.2.1 + recRes.2.1, al.2.2 + 1 + recRes.2.2) := by
  dsimp only
  conv_lhs => rw [selBatchInner]; dsimp only
  split_ifs
  rw [hal]

/-- Generic outer batch-building loop parameterized by an order selector `sel` and an item
allocator `alloc`, returning `(B, distEvals, totalSteps)`. -/
noncomputable def selBatchOuter (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    (O_rem : Finset Order) (I_rem : Finset Item) (remIG : ℕ) :
    List (Batch Order Item) × ℕ × ℕ :=
  if 0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty then
    let inner := selBatchInner J sel alloc O_rem I_rem remIG ∅ ∅
    let O_b := inner.1.1
    let S := inner.1.2.1
    let O_rem' := inner.1.2.2.1
    let I_rem' := inner.1.2.2.2
    let P := computePicklists J.toWarehouse J.picklistVolVal S
    let pSteps := computePicklistsSteps J.toWarehouse S
    if hdec : O_rem'.card < O_rem.card then
      let recRes := selBatchOuter J sel alloc O_rem' I_rem' (remIG - S.card)
      (Batch.mk O_b P :: recRes.1, inner.2.1 + recRes.2.1,
        inner.2.2 + pSteps + 1 + recRes.2.2)
    else
      ([Batch.mk O_b P], inner.2.1, inner.2.2 + pSteps + 1)
  else
    ([], 0, 0)
termination_by O_rem.card

/-- Stopping equation for `selBatchOuter`. -/
theorem selBatchOuter_of_not (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    (h : ¬ (0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty)) :
    selBatchOuter J sel alloc O_rem I_rem remIG = ([], 0, 0) := by
  have hnot : ¬ (0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty) := h
  conv_lhs => rw [selBatchOuter]
  simp only [hnot, ↓reduceIte]

/-- Recursive step equation for `selBatchOuter` when `inner` strictly shrinks `O_rem`. -/
theorem selBatchOuter_step_rec (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    (h : 0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty)
    (hdec : (selBatchInner J sel alloc O_rem I_rem remIG ∅ ∅).1.2.2.1.card < O_rem.card) :
    let inner := selBatchInner J sel alloc O_rem I_rem remIG ∅ ∅
    let O_b := inner.1.1
    let S := inner.1.2.1
    let O_rem' := inner.1.2.2.1
    let I_rem' := inner.1.2.2.2
    let P := computePicklists J.toWarehouse J.picklistVolVal S
    let pSteps := computePicklistsSteps J.toWarehouse S
    let recRes := selBatchOuter J sel alloc O_rem' I_rem' (remIG - S.card)
    selBatchOuter J sel alloc O_rem I_rem remIG =
      (Batch.mk O_b P :: recRes.1, inner.2.1 + recRes.2.1,
        inner.2.2 + pSteps + 1 + recRes.2.2) := by
  dsimp only
  conv_lhs => rw [selBatchOuter]; dsimp only
  split_ifs
  rfl

/-- Non-recursive step equation for `selBatchOuter` if `O_rem'` does not shrink. -/
theorem selBatchOuter_step_stop (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    (h : 0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty)
    (hnot : ¬ (selBatchInner J sel alloc O_rem I_rem remIG ∅ ∅).1.2.2.1.card < O_rem.card) :
    let inner := selBatchInner J sel alloc O_rem I_rem remIG ∅ ∅
    let O_b := inner.1.1
    let S := inner.1.2.1
    let P := computePicklists J.toWarehouse J.picklistVolVal S
    let pSteps := computePicklistsSteps J.toWarehouse S
    selBatchOuter J sel alloc O_rem I_rem remIG =
      ([Batch.mk O_b P], inner.2.1, inner.2.2 + pSteps + 1) := by
  dsimp only
  conv_lhs => rw [selBatchOuter]; dsimp only
  split_ifs
  rfl

/-- Complete instrumented execution of `selBatchOuter` starting from all orders and items. -/
@[expose] noncomputable def selBatchRun (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ) :
    (Finset Order × Finset Item × List (Batch Order Item)) × ℕ × ℕ :=
  let res := selBatchOuter J sel alloc Finset.univ Finset.univ J.itemGoal
  ((unionBatchOrders res.1, unionBatchItems res.1, res.1), res.2.1, res.2.2)

/-- Definitional formula for `selBatchRun`. -/
theorem selBatchRun_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ) :
    selBatchRun J sel alloc =
      let res := selBatchOuter J sel alloc Finset.univ Finset.univ J.itemGoal
      ((unionBatchOrders res.1, unionBatchItems res.1, res.1), res.2.1, res.2.2) := rfl

private lemma selBatchInner_invariant (J : Josabpp Article Zone Order Item)
    [DecidableEq Order] [DecidableEq Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    (halloc : ∀ {S avail : Finset Item} {o : Order},
      J.toWarehouse.orderArticles o ≤ ∑ i ∈ avail, ({J.toWarehouse.art i} : Multiset Article) →
      ∃ s, (alloc S avail o).1 = some s ∧ s ⊆ avail ∧
        ∑ i ∈ s, ({J.toWarehouse.art i} : Multiset Article) = J.toWarehouse.orderArticles o)
    (hord : J.toWarehouse.HasNonemptyOrders)
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    {O_b : Finset Order} {S : Finset Item}
    (hcov : (∑ o ∈ O_rem, J.toWarehouse.orderArticles o) ≤
      ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article))
    (hdisjO : Disjoint O_b O_rem) (hdisjI : Disjoint S I_rem)
    (hmult : ∑ o ∈ O_b, J.toWarehouse.orderArticles o =
      ∑ i ∈ S, ({J.toWarehouse.art i} : Multiset Article))
    (hQ : O_b.card ≤ J.maxOrdersPerBatch) :
    let res := (selBatchInner J sel alloc O_rem I_rem remIG O_b S).1
    let O_b' := res.1
    let S' := res.2.1
    let O_rem' := res.2.2.1
    let I_rem' := res.2.2.2
    O_b' ∪ O_rem' = O_b ∪ O_rem ∧
    Disjoint O_b' O_rem' ∧
    O_b ⊆ O_b' ∧
    O_rem' ⊆ O_rem ∧
    S' ∪ I_rem' = S ∪ I_rem ∧
    Disjoint S' I_rem' ∧
    S ⊆ S' ∧
    I_rem' ⊆ I_rem ∧
    (∑ o ∈ O_rem', J.toWarehouse.orderArticles o) ≤
      ∑ i ∈ I_rem', ({J.toWarehouse.art i} : Multiset Article) ∧
    ∑ o ∈ O_b', J.toWarehouse.orderArticles o =
      ∑ i ∈ S', ({J.toWarehouse.art i} : Multiset Article) ∧
    O_b'.card ≤ J.maxOrdersPerBatch ∧
    (O_b'.card = J.maxOrdersPerBatch ∨ O_rem' = ∅ ∨ remIG ≤ S'.card) ∧
    (O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG →
      O_rem'.card < O_rem.card ∧ S.card < S'.card) := by
  induction hn : O_rem.card using Nat.strong_induction_on
      generalizing O_rem I_rem O_b S with
  | ind n ih =>
    subst hn
    rw [selBatchInner]
    dsimp only
    split_ifs with hcond
    · set o := (sel O_rem hcond.2.1).1
      have ho_mem : o ∈ O_rem := (sel O_rem hcond.2.1).2
      have hcov_o : J.toWarehouse.orderArticles o ≤
          ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article) :=
        (Finset.single_le_sum (fun _ _ ↦ Multiset.zero_le _) ho_mem).trans hcov
      obtain ⟨s, hal, hs_sub, hmult_s⟩ := halloc hcov_o
      rw [hal]
      dsimp only
      have hcov' :
          (∑ x ∈ O_rem.erase o, J.toWarehouse.orderArticles x) ≤
            ∑ i ∈ I_rem \ s, ({J.toWarehouse.art i} : Multiset Article) := by
        have hL :
            (∑ x ∈ O_rem, J.toWarehouse.orderArticles x) =
              J.toWarehouse.orderArticles o +
                ∑ x ∈ O_rem.erase o, J.toWarehouse.orderArticles x :=
          (Finset.add_sum_erase O_rem _ ho_mem).symm
        have hR :
            (∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article)) =
              (∑ i ∈ s, ({J.toWarehouse.art i} : Multiset Article)) +
                ∑ i ∈ I_rem \ s, ({J.toWarehouse.art i} : Multiset Article) := by
          rw [← Finset.sum_sdiff hs_sub, add_comm]
        rw [hL, hR, hmult_s] at hcov
        exact (add_le_add_iff_left _).mp hcov
      have hdisjO' : Disjoint (insert o O_b) (O_rem.erase o) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_insert] at hx₁
        rw [Finset.mem_erase] at hx₂
        rcases hx₁ with rfl | hx₁
        · exact hx₂.1 rfl
        · exact (Finset.disjoint_left.mp hdisjO) hx₁ hx₂.2
      have hdisjI' : Disjoint (S ∪ s) (I_rem \ s) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_union] at hx₁
        rw [Finset.mem_sdiff] at hx₂
        rcases hx₁ with hxS | hxs
        · exact (Finset.disjoint_left.mp hdisjI) hxS hx₂.1
        · exact hx₂.2 hxs
      have ho_not_Ob : o ∉ O_b := fun h ↦ (Finset.disjoint_left.mp hdisjO) h ho_mem
      have hS_disj_s : Disjoint S s := Finset.disjoint_of_subset_right hs_sub hdisjI
      have hmult' :
          ∑ x ∈ insert o O_b, J.toWarehouse.orderArticles x =
            ∑ i ∈ S ∪ s, ({J.toWarehouse.art i} : Multiset Article) := by
        rw [Finset.sum_insert ho_not_Ob, Finset.sum_union hS_disj_s, hmult, hmult_s, add_comm]
      have hQ' : (insert o O_b).card ≤ J.maxOrdersPerBatch := by
        rw [Finset.card_insert_of_notMem ho_not_Ob]
        exact hcond.1
      have hcard_lt : (O_rem.erase o).card < O_rem.card := Finset.card_erase_lt_of_mem ho_mem
      have hrec := ih (O_rem.erase o).card hcard_lt hcov' hdisjO' hdisjI' hmult' hQ' rfl
      dsimp only at hrec
      rcases hrec with ⟨hO_u, hO_d, hO_sub1, hO_sub2, hI_u, hI_d, hI_sub1, hI_sub2,
        hcov_rec, hmult_rec, hQ_rec, hstop_rec, _⟩
      have hs_ne : s.Nonempty := by
        by_contra hs_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
        subst hs_empty
        simp only [Finset.sum_empty] at hmult_s
        exact (hord o) hmult_s.symm
      have hO_eq : insert o O_b ∪ O_rem.erase o = O_b ∪ O_rem := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ((rfl | hx) | ⟨_, hx⟩) <;> tauto
        · rintro (hx | hx)
          · exact Or.inl (Or.inr hx)
          · by_cases hxo : x = o
            · exact Or.inl (Or.inl hxo)
            · exact Or.inr ⟨hxo, hx⟩
      have hI_eq : (S ∪ s) ∪ (I_rem \ s) = S ∪ I_rem := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      refine ⟨hO_u.trans hO_eq, hO_d, (Finset.subset_insert o O_b).trans hO_sub1,
        hO_sub2.trans (Finset.erase_subset o O_rem), hI_u.trans hI_eq, hI_d,
        Finset.subset_union_left.trans hI_sub1, hI_sub2.trans Finset.sdiff_subset,
        hcov_rec, hmult_rec, hQ_rec, hstop_rec, fun _ ↦ ⟨?_, ?_⟩⟩
      · exact lt_of_le_of_lt (Finset.card_le_card hO_sub2) hcard_lt
      · have hS_lt : S.card < (S ∪ s).card := by
          rw [Finset.card_union_of_disjoint hS_disj_s]
          exact Nat.lt_add_of_pos_right hs_ne.card_pos
        exact lt_of_lt_of_le hS_lt (Finset.card_le_card hI_sub1)
    · have hstop : O_b.card = J.maxOrdersPerBatch ∨ O_rem = ∅ ∨ remIG ≤ S.card := by
        by_contra hnot
        push Not at hnot
        refine hcond ⟨lt_of_le_of_ne hQ hnot.1, hnot.2.1, hnot.2.2⟩
      exact ⟨rfl, hdisjO, Finset.Subset.refl _, Finset.Subset.refl _, rfl, hdisjI,
        Finset.Subset.refl _, Finset.Subset.refl _, hcov, hmult, hQ, hstop,
        fun h ↦ absurd h hcond⟩

private lemma card_multiset_sum_eq {α β : Type*} (s : Finset α) (f : α → Multiset β) :
    (∑ x ∈ s, f x).card = ∑ x ∈ s, (f x).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih => simp [Finset.sum_insert hxs, ih]

private lemma selBatchOuter_invariant (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    (halloc : ∀ {S avail : Finset Item} {o : Order},
      J.toWarehouse.orderArticles o ≤ ∑ i ∈ avail, ({J.toWarehouse.art i} : Multiset Article) →
      ∃ s, (alloc S avail o).1 = some s ∧ s ⊆ avail ∧
        ∑ i ∈ s, ({J.toWarehouse.art i} : Multiset Article) = J.toWarehouse.orderArticles o)
    (hord : J.toWarehouse.HasNonemptyOrders)
    (hvol : ∀ a : Article, J.toWarehouse.volVal a ≤ J.picklistVolVal) :
    ∀ (n : ℕ) {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ},
      O_rem.card = n →
      (remIG = 0 ∨ 0 < J.maxOrdersPerBatch) →
      (∑ o ∈ O_rem, J.toWarehouse.orderArticles o) ≤
        ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article) →
      let B := (selBatchOuter J sel alloc O_rem I_rem remIG).1
      B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.orders b₂.orders) ∧
      unionBatchOrders B ⊆ O_rem ∧
      unionBatchItems B ⊆ I_rem ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, p ≠ [] ∧ p.Nodup) ∧
      (∀ b ∈ B, (b.picklists : Set (List Item)).Pairwise
        (fun p₁ p₂ ↦ Disjoint p₁.toFinset p₂.toFinset)) ∧
      B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.items b₂.items) ∧
      (∀ b ∈ B, b.orderMultiset J.toWarehouse = b.picklistMultiset J.toWarehouse) ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, PicklistSameZone J.toWarehouse p) ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, picklistVolSum J.toWarehouse p ≤ J.picklistVolVal) ∧
      (∀ b ∈ B, b.orders.card ≤ J.maxOrdersPerBatch) ∧
      (remIG ≤ (unionBatchItems B).card ∨ unionBatchOrders B = O_rem) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro O_rem I_rem remIG hcard hQ hcov
    subst hcard
    rw [selBatchOuter]
    dsimp only
    split_ifs with hcond hdec
    · have hinner := selBatchInner_invariant J sel alloc halloc hord (remIG := remIG) hcov
        (Finset.disjoint_empty_left O_rem) (Finset.disjoint_empty_left I_rem)
        (by simp) (Nat.zero_le _)
      dsimp only at hinner
      set inner := selBatchInner J sel alloc O_rem I_rem remIG ∅ ∅
      set O_b := inner.1.1
      set S := inner.1.2.1
      set O_rem' := inner.1.2.2.1
      set I_rem' := inner.1.2.2.2
      rcases hinner with ⟨hO_u, hO_d, _, hO_sub, hI_u, hI_d, _, hI_sub,
        hcov', hmult', hQ', _, _⟩
      rw [Finset.empty_union] at hO_u hI_u
      set P := computePicklists J.toWarehouse J.picklistVolVal S
      have hP := computePicklists_spec J.toWarehouse (V := J.picklistVolVal) (S := S)
        (fun i _ ↦ hvol (J.toWarehouse.art i))
      dsimp only at hP
      rcases hP with ⟨hP_ne, hP_disj, hP_union, hP_zone, hP_vol, hP_multi⟩
      have hb_items : (Batch.mk O_b P).items = S := by
        rw [Batch.items_def]
        exact hP_union
      have hb_multi :
          (Batch.mk O_b P).orderMultiset J.toWarehouse =
            (Batch.mk O_b P).picklistMultiset J.toWarehouse := by
        rw [Batch.orderMultiset_def, Batch.picklistMultiset_def, hmult', ← hP_multi]
      have hrec := ih O_rem'.card hdec (remIG := remIG - S.card) rfl (Or.inr hcond.1) hcov'
      dsimp only at hrec
      set B_rec := (selBatchOuter J sel alloc O_rem' I_rem' (remIG - S.card)).1
      rcases hrec with ⟨hr_pO, hr_subO, hr_subI, hr_ne, hr_pdisj, hr_pI, hr_multi, hr_zone,
        hr_vol, hr_Q, hr_goal⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun b' hb' ↦ ?_, hr_pO⟩
        have hb'_sub : b'.orders ⊆ O_rem' := fun o ho ↦
          hr_subO (mem_unionBatchOrders_iff.mpr ⟨b', hb', ho⟩)
        exact Finset.disjoint_of_subset_right hb'_sub hO_d
      · rw [unionBatchOrders_cons, Finset.union_subset_iff]
        refine ⟨?_, hr_subO.trans hO_sub⟩
        intro o ho
        rw [← hO_u]
        exact Finset.mem_union_left _ ho
      · rw [unionBatchItems_cons, hb_items, Finset.union_subset_iff]
        refine ⟨?_, hr_subI.trans hI_sub⟩
        intro i hi
        rw [← hI_u]
        exact Finset.mem_union_left _ hi
      · intro b hb p hp
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hP_ne p hp
        · exact hr_ne b hb p hp
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hP_disj
        · exact hr_pdisj b hb
      · rw [List.pairwise_cons]
        refine ⟨fun b' hb' ↦ ?_, hr_pI⟩
        rw [hb_items]
        have hb'_sub : b'.items ⊆ I_rem' := fun i hi ↦
          hr_subI (mem_unionBatchItems_iff.mpr ⟨b', hb', by
            obtain ⟨p, hp, hip⟩ := Batch.mem_items_iff.mp hi
            exact ⟨p, hp, hip⟩⟩)
        exact Finset.disjoint_of_subset_right hb'_sub hI_d
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hb_multi
        · exact hr_multi b hb
      · intro b hb p hp
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hP_zone p hp
        · exact hr_zone b hb p hp
      · intro b hb p hp
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hP_vol p hp
        · exact hr_vol b hb p hp
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hQ'
        · exact hr_Q b hb
      · rcases hr_goal with hcard_rec | hfull_rec
        · left
          have hdisj_S_rec : Disjoint S (unionBatchItems B_rec) :=
            Finset.disjoint_of_subset_right hr_subI hI_d
          rw [unionBatchItems_cons, hb_items, Finset.card_union_of_disjoint hdisj_S_rec]
          omega
        · right
          rw [unionBatchOrders_cons, hfull_rec, hO_u]
    · have hinner := selBatchInner_invariant J sel alloc halloc hord (remIG := remIG) hcov
        (Finset.disjoint_empty_left O_rem) (Finset.disjoint_empty_left I_rem)
        (by simp) (Nat.zero_le _)
      dsimp only at hinner
      exact absurd (hinner.2.2.2.2.2.2.2.2.2.2.2.2 ⟨hcond.1, hcond.2.2, by simpa using hcond.2.1⟩).1
        hdec
    · refine ⟨List.Pairwise.nil, Finset.empty_subset _, Finset.empty_subset _,
        by simp, by simp, List.Pairwise.nil, by simp, by simp, by simp, by simp, ?_⟩
      by_cases hrem : remIG = 0
      · exact Or.inl (by simp [hrem])
      · have hQpos : 0 < J.maxOrdersPerBatch := hQ.resolve_left hrem
        have hrem_pos : 0 < remIG := Nat.pos_of_ne_zero hrem
        have hnot_ne : ¬ O_rem.Nonempty := fun h ↦ hcond ⟨hQpos, hrem_pos, h⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hnot_ne
        exact Or.inr (by simp [hnot_ne])

private lemma sum_selBatch_orderMultiset_card (W : Warehouse Article Zone Order Item)
    [DecidableEq Order] :
    ∀ {L : List (Batch Order Item)},
      L.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.orders b₂.orders) →
      (L.map (fun b ↦ (b.orderMultiset W).card)).sum =
        (∑ o ∈ unionBatchOrders L, W.orderArticles o).card
  | [], _ => by simp
  | b :: bs, hpL => by
    rw [List.pairwise_cons] at hpL
    have hdisj_u : Disjoint b.orders (unionBatchOrders bs) := by
      rw [Finset.disjoint_left]
      intro o ho₁ ho₂
      obtain ⟨b', hb', ho₂'⟩ := mem_unionBatchOrders_iff.mp ho₂
      exact (Finset.disjoint_left.mp (hpL.1 b' hb')) ho₁ ho₂'
    rw [List.map_cons, List.sum_cons, sum_selBatch_orderMultiset_card W hpL.2,
      unionBatchOrders_cons, Finset.sum_union hdisj_u, Multiset.card_add,
      Batch.orderMultiset_def, card_multiset_sum_eq, card_multiset_sum_eq]

/-- Unified feasibility theorem for `selBatchRun`: whenever `alloc` allocates covered orders,
the resulting plan satisfies all JOSABPP feasibility conditions. -/
theorem selBatch_feasible (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    (halloc : ∀ {S avail : Finset Item} {o : Order},
      J.toWarehouse.orderArticles o ≤ ∑ i ∈ avail, ({J.toWarehouse.art i} : Multiset Article) →
      ∃ s, (alloc S avail o).1 = some s ∧ s ⊆ avail ∧
        ∑ i ∈ s, ({J.toWarehouse.art i} : Multiset Article) = J.toWarehouse.orderArticles o)
    (hQ : J.itemGoal = 0 ∨ 0 < J.maxOrdersPerBatch)
    (hinv : J.toWarehouse.HasSufficientInventory)
    (hord : J.toWarehouse.HasNonemptyOrders)
    (hvol : ∀ a : Article, J.toWarehouse.volVal a ≤ J.picklistVolVal)
    (hgoal : J.itemGoal ≤ (∑ o : Order, J.toWarehouse.orderArticles o).card) :
    let res := (selBatchRun J sel alloc).1
    J.IsFeasiblePlan res.1 res.2.1 res.2.2 := by
  have hcov :
      (∑ o ∈ (Finset.univ : Finset Order), J.toWarehouse.orderArticles o) ≤
        ∑ i ∈ (Finset.univ : Finset Item), ({J.toWarehouse.art i} : Multiset Article) :=
    J.toWarehouse.hasSufficientInventory_iff.mp hinv
  have hinv_outer :=
    selBatchOuter_invariant J sel alloc halloc hord hvol (Finset.univ : Finset Order).card
      rfl hQ hcov
  dsimp only at hinv_outer
  rcases hinv_outer with ⟨hpO, _, _, hne, hpdisj, hpI, hmulti, hzone, hvol_p, hQ_p, hIG_or_all⟩
  rw [selBatchRun_def, Josabpp.isFeasiblePlan_iff]
  refine ⟨hpO, rfl, hne, hpdisj, hpI, rfl, hmulti, hzone, hvol_p, hQ_p, ?_⟩
  rcases hIG_or_all with hIG | hall
  · exact hIG
  · have hfeas_zero : ({J with itemGoal := 0} : Josabpp Article Zone Order Item).IsFeasiblePlan
        (unionBatchOrders (selBatchOuter J sel alloc Finset.univ Finset.univ J.itemGoal).1)
        (unionBatchItems (selBatchOuter J sel alloc Finset.univ Finset.univ J.itemGoal).1)
        (selBatchOuter J sel alloc Finset.univ Finset.univ J.itemGoal).1 := by
      rw [Josabpp.isFeasiblePlan_iff]
      exact ⟨hpO, rfl, hne, hpdisj, hpI, rfl, hmulti, hzone, hvol_p, hQ_p, Nat.zero_le _⟩
    have hcard_I := Josabpp.card_items_eq_sum_picklist_length hfeas_zero
    have hsum_len :
        ((selBatchOuter J sel alloc Finset.univ Finset.univ J.itemGoal).1.map
          (fun b ↦ ∑ p ∈ b.picklists, p.length)).sum =
          (∑ o : Order, J.toWarehouse.orderArticles o).card := by
      set B := (selBatchOuter J sel alloc Finset.univ Finset.univ J.itemGoal).1
      have hcard_mult :
          ∀ b ∈ B, (∑ p ∈ b.picklists, p.length) = (b.orderMultiset J.toWarehouse).card := by
        intro b hb
        rw [hmulti b hb, Batch.picklistMultiset_def, card_multiset_sum_eq]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Multiset.coe_card, List.length_map]
      rw [List.map_congr_left hcard_mult, sum_selBatch_orderMultiset_card J.toWarehouse hpO, hall]
    rw [hcard_I, hsum_len]
    exact hgoal

end SelBatch

/-! ### Concrete RDGA variants (`rdgaGreedy` and `rdgaFast`) -/

section RDGAVariants

variable {Article Zone Order Item : Type*}

/-- Greedy pairwise item-to-`L` order allocator used by literal `RDGA`. -/
@[expose] noncomputable def rdgaGreedyAlloc (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Item]
    (S avail : Finset Item) (o : Order) : Option (Finset Item) × ℕ × ℕ :=
  let res := allocOrderItems W S avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0
  (res.1.map Prod.fst, res.2.1, res.2.2)

/-- Definitional formula for `rdgaGreedyAlloc`. -/
theorem rdgaGreedyAlloc_def (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Item]
    (S avail : Finset Item) (o : Order) :
    rdgaGreedyAlloc W S avail o =
      let res := allocOrderItems W S avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0
      (res.1.map Prod.fst, res.2.1, res.2.2) := rfl

private lemma rdgaGreedyAlloc_spec (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Item]
    {S avail : Finset Item} {o : Order}
    (hcov : W.orderArticles o ≤ ∑ i ∈ avail, ({W.art i} : Multiset Article)) :
    ∃ s, (rdgaGreedyAlloc W S avail o).1 = some s ∧ s ⊆ avail ∧
      ∑ i ∈ s, ({W.art i} : Multiset Article) = W.orderArticles o := by
  have ho :
      (((W.orderArticles o).sort (· ≤ ·) : List Article) : Multiset Article) ≤
        ∑ i ∈ avail \ ∅, ({W.art i} : Multiset Article) := by
    rw [Finset.sdiff_empty, Multiset.sort_eq]
    exact hcov
  obtain ⟨s, d, halloc, _, hs_avail, hmult, _⟩ :=
    allocOrderItems_spec W (Finset.empty_subset avail) ho le_rfl
  rw [Finset.sum_empty, zero_add, Multiset.sort_eq] at hmult
  refine ⟨s, ?_, hs_avail, hmult⟩
  rw [rdgaGreedyAlloc_def]
  dsimp only
  rw [halloc]
  rfl

/-- Complete instrumented execution of the randomized-order greedy variant `rdgaGreedy` combining
an arbitrary order selector `sel` with DGA's pairwise item-to-`L` allocation. -/
@[expose] noncomputable def rdgaGreedyRun (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    (Finset Order × Finset Item × List (Batch Order Item)) × ℕ × ℕ :=
  selBatchRun J sel (rdgaGreedyAlloc J.toWarehouse)

/-- Definitional formula for `rdgaGreedyRun`. -/
theorem rdgaGreedyRun_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    rdgaGreedyRun J sel = selBatchRun J sel (rdgaGreedyAlloc J.toWarehouse) := rfl

/-- Solution `(O, I, B)` computed by `rdgaGreedy`. -/
@[expose] noncomputable def rdgaGreedy (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    Finset Order × Finset Item × List (Batch Order Item) :=
  (rdgaGreedyRun J sel).1

/-- Definitional formula for `rdgaGreedy`. -/
theorem rdgaGreedy_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    rdgaGreedy J sel = (rdgaGreedyRun J sel).1 := rfl

/-- Total inner-loop `(i, j)` distance evaluations performed by `rdgaGreedy J sel`. -/
@[expose] noncomputable def rdgaGreedyDistEvals (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) : ℕ :=
  (rdgaGreedyRun J sel).2.1

/-- Definitional formula for `rdgaGreedyDistEvals`. -/
theorem rdgaGreedyDistEvals_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    rdgaGreedyDistEvals J sel = (rdgaGreedyRun J sel).2.1 := rfl

/-- Total elementary operations performed by `rdgaGreedy J sel`. -/
@[expose] noncomputable def rdgaGreedySteps (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) : ℕ :=
  (rdgaGreedyRun J sel).2.1 + (rdgaGreedyRun J sel).2.2

/-- Definitional formula for `rdgaGreedySteps`. -/
theorem rdgaGreedySteps_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    rdgaGreedySteps J sel = (rdgaGreedyRun J sel).2.1 + (rdgaGreedyRun J sel).2.2 := rfl

/-- Distance evaluation count never exceeds total operation count `rdgaGreedySteps`. -/
theorem rdgaGreedyDistEvals_le_rdgaGreedySteps (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    rdgaGreedyDistEvals J sel ≤ rdgaGreedySteps J sel :=
  Nat.le_add_right (rdgaGreedyRun J sel).2.1 (rdgaGreedyRun J sel).2.2

/-- **Feasibility of `rdgaGreedy`**: for every selector `sel`, under the standing warehouse
assumptions `rdgaGreedy J sel` produces a feasible JOSABPP plan. -/
theorem rdgaGreedy_feasible (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (hQ : J.itemGoal = 0 ∨ 0 < J.maxOrdersPerBatch)
    (hinv : J.toWarehouse.HasSufficientInventory)
    (hord : J.toWarehouse.HasNonemptyOrders)
    (hvol : ∀ a : Article, J.toWarehouse.volVal a ≤ J.picklistVolVal)
    (hgoal : J.itemGoal ≤ (∑ o : Order, J.toWarehouse.orderArticles o).card) :
    let res := rdgaGreedy J sel
    J.IsFeasiblePlan res.1 res.2.1 res.2.2 :=
  selBatch_feasible J sel (rdgaGreedyAlloc J.toWarehouse)
    (fun hcov ↦ rdgaGreedyAlloc_spec J.toWarehouse hcov) hQ hinv hord hvol hgoal

/-- Single-pass depot-nearest order allocator used by `rdgaFast`. -/
@[expose] noncomputable def rdgaFastAlloc (W : Warehouse Article Zone Order Item)
    [LinearOrder Article] [LinearOrder Item]
    (_ avail : Finset Item) (o : Order) : Option (Finset Item) × ℕ × ℕ :=
  let res := fastAllocOrderItems W avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0
  (res.1.map Prod.fst, res.2.1, res.2.2)

/-- Definitional formula for `rdgaFastAlloc`. -/
theorem rdgaFastAlloc_def (W : Warehouse Article Zone Order Item)
    [LinearOrder Article] [LinearOrder Item] (S avail : Finset Item) (o : Order) :
    rdgaFastAlloc W S avail o =
      let res := fastAllocOrderItems W avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0
      (res.1.map Prod.fst, res.2.1, res.2.2) := rfl

private lemma rdgaFastAlloc_spec (W : Warehouse Article Zone Order Item)
    [LinearOrder Article] [LinearOrder Item] {S avail : Finset Item} {o : Order}
    (hcov : W.orderArticles o ≤ ∑ i ∈ avail, ({W.art i} : Multiset Article)) :
    ∃ s, (rdgaFastAlloc W S avail o).1 = some s ∧ s ⊆ avail ∧
      ∑ i ∈ s, ({W.art i} : Multiset Article) = W.orderArticles o := by
  have ho :
      (((W.orderArticles o).sort (· ≤ ·) : List Article) : Multiset Article) ≤
        ∑ i ∈ avail \ ∅, ({W.art i} : Multiset Article) := by
    rw [Finset.sdiff_empty, Multiset.sort_eq]
    exact hcov
  obtain ⟨s, d, halloc, _, hs_avail, hmult, _⟩ :=
    fastAllocOrderItems_spec W (Finset.empty_subset avail) ho le_rfl
  rw [Finset.sum_empty, zero_add, Multiset.sort_eq] at hmult
  refine ⟨s, ?_, hs_avail, hmult⟩
  rw [rdgaFastAlloc_def]
  dsimp only
  rw [halloc]
  rfl

/-- Complete instrumented execution of `rdgaFast`. -/
@[expose] noncomputable def rdgaFastRun (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    (Finset Order × Finset Item × List (Batch Order Item)) × ℕ × ℕ :=
  selBatchRun J sel (rdgaFastAlloc J.toWarehouse)

/-- Definitional formula for `rdgaFastRun`. -/
theorem rdgaFastRun_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    rdgaFastRun J sel = selBatchRun J sel (rdgaFastAlloc J.toWarehouse) := rfl

/-- Solution `(O, I, B)` computed by `rdgaFast`. -/
@[expose] noncomputable def rdgaFast (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    Finset Order × Finset Item × List (Batch Order Item) :=
  (rdgaFastRun J sel).1

/-- Definitional formula for `rdgaFast`. -/
theorem rdgaFast_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    rdgaFast J sel = (rdgaFastRun J sel).1 := rfl

/-- Total depot distance evaluations performed by `rdgaFast J sel`. -/
@[expose] noncomputable def rdgaFastDistEvals (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) : ℕ :=
  (rdgaFastRun J sel).2.1

/-- Definitional formula for `rdgaFastDistEvals`. -/
theorem rdgaFastDistEvals_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    rdgaFastDistEvals J sel = (rdgaFastRun J sel).2.1 := rfl

/-- Total elementary operations performed by `rdgaFast J sel`. -/
@[expose] noncomputable def rdgaFastSteps (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) : ℕ :=
  (rdgaFastRun J sel).2.1 + (rdgaFastRun J sel).2.2

/-- Definitional formula for `rdgaFastSteps`. -/
theorem rdgaFastSteps_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    rdgaFastSteps J sel = (rdgaFastRun J sel).2.1 + (rdgaFastRun J sel).2.2 := rfl

/-- Distance evaluation count never exceeds total operation count `rdgaFastSteps`. -/
theorem rdgaFastDistEvals_le_rdgaFastSteps (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O}) :
    rdgaFastDistEvals J sel ≤ rdgaFastSteps J sel :=
  Nat.le_add_right (rdgaFastRun J sel).2.1 (rdgaFastRun J sel).2.2

/-- **Feasibility of `rdgaFast`**: for every selector `sel`, under the standing warehouse
assumptions `rdgaFast J sel` produces a feasible JOSABPP plan. -/
theorem rdgaFast_feasible (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (hQ : J.itemGoal = 0 ∨ 0 < J.maxOrdersPerBatch)
    (hinv : J.toWarehouse.HasSufficientInventory)
    (hord : J.toWarehouse.HasNonemptyOrders)
    (hvol : ∀ a : Article, J.toWarehouse.volVal a ≤ J.picklistVolVal)
    (hgoal : J.itemGoal ≤ (∑ o : Order, J.toWarehouse.orderArticles o).card) :
    let res := rdgaFast J sel
    J.IsFeasiblePlan res.1 res.2.1 res.2.2 :=
  selBatch_feasible J sel (rdgaFastAlloc J.toWarehouse)
    (fun hcov ↦ rdgaFastAlloc_spec J.toWarehouse hcov) hQ hinv hord hvol hgoal

end RDGAVariants

end Papers.arxiv_2401_04563
