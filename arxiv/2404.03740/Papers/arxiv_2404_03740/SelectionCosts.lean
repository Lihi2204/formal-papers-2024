module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Multiset.Sort

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Lemmas

/-!
# Additive Selection Costs, Sorted Cost Majorization, and Budget Cardinality Bound

This module defines additive sensor selection costs, squared selection costs, nondecreasing sorted
cost lists, maximum element cost, prefix-sum majorization, and the sorted-cost budget cardinality
threshold `budgetCardBound` (`U`) on finite ground sets.

## Main declarations

* `Papers.arxiv_2404_03740.setCost`, `Papers.arxiv_2404_03740.setCostSq`
* `Papers.arxiv_2404_03740.sortedCosts`, `Papers.arxiv_2404_03740.maxCost`,
  `Papers.arxiv_2404_03740.sum_take_sortedCosts_le_setCost`
* `Papers.arxiv_2404_03740.budgetCardBound`,
  `Papers.arxiv_2404_03740.card_lt_budgetCardBound_of_setCost_lt`,
  `Papers.arxiv_2404_03740.card_le_budgetCardBound_of_setCost_le`,
  `Papers.arxiv_2404_03740.le_budgetCardBound_mul_maxCost`,
  `Papers.arxiv_2404_03740.budgetCardBound_const_one`

## Source correspondence

Formalizes additive selection costs, squared costs, ordered costs `$\bar{\mathcal{C}}$`,
`$c_{\max}$`, and budget cardinality threshold `$U$` in `main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03740

/-! ### Additive selection costs, squared costs, sorted costs, and budget cardinality bound -/

section SetCosts
variable {E : Type*}

/-- Additive selection cost `c(S) = ∑ j ∈ S, c j` of a finite subset `S`. -/
def setCost (c : E → ℝ) (S : Finset E) : ℝ :=
  ∑ j ∈ S, c j

/-- Definitional formula for `setCost`. -/
theorem setCost_def (c : E → ℝ) (S : Finset E) : setCost c S = ∑ j ∈ S, c j := rfl

/-- The additive cost of the empty set is `0`. -/
@[simp, grind =] theorem setCost_empty (c : E → ℝ) : setCost c ∅ = 0 := Finset.sum_empty

/-- The additive cost of a singleton `{j}` is `c j`. -/
@[simp, grind =] theorem setCost_singleton (c : E → ℝ) (j : E) : setCost c {j} = c j :=
  Finset.sum_singleton c j

/-- Inserting a fresh element `j ∉ S` adds `c j` to `setCost c S`. -/
@[simp, grind =] theorem setCost_insert [DecidableEq E] (c : E → ℝ) {j : E} {S : Finset E}
    (hj : j ∉ S) : setCost c (insert j S) = c j + setCost c S :=
  Finset.sum_insert hj

/-- Additive cost distributes across disjoint finite unions. -/
theorem setCost_union_of_disjoint [DecidableEq E] (c : E → ℝ) {S T : Finset E}
    (hST : Disjoint S T) : setCost c (S ∪ T) = setCost c S + setCost c T :=
  Finset.sum_union hST

/-- When element costs are nonnegative, `setCost c S` is nonnegative for every `S`. -/
theorem setCost_nonneg {c : E → ℝ} (hc : ∀ j, 0 ≤ c j) (S : Finset E) : 0 ≤ setCost c S :=
  Finset.sum_nonneg fun j _ ↦ hc j

/-- When element costs are nonnegative, `setCost c` is monotone with respect to subset inclusion. -/
theorem setCost_mono {c : E → ℝ} (hc : ∀ j, 0 ≤ c j) : Monotone (setCost c) :=
  fun _ _ hST ↦ Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ hc j

/-- Under nonnegative costs, removing elements cannot increase `setCost c`. -/
theorem setCost_sdiff_le [DecidableEq E] {c : E → ℝ} (hc : ∀ j, 0 ≤ c j) (S T : Finset E) :
    setCost c (S \ T) ≤ setCost c S :=
  setCost_mono hc Finset.sdiff_subset

/-- Under unit costs `c = fun _ ↦ 1`, `setCost` equals the set cardinality `(S.card : ℝ)`. -/
@[simp, grind =] theorem setCost_const_one (S : Finset E) :
    setCost (fun _ : E ↦ (1 : ℝ)) S = (S.card : ℝ) := by
  simp [setCost_def]

/-- Nonnegative additive selection costs form a polymatroid rank function. -/
theorem isPolymatroidFn_setCost [DecidableEq E] {c : E → ℝ} (hc : ∀ j, 0 ≤ c j) :
    IsPolymatroidFn (setCost c) :=
  isPolymatroidFn_finsetSum hc

/-- Sum of squared selection costs `c²(S) = ∑ j ∈ S, (c j) ^ 2` of a finite subset `S`. -/
def setCostSq (c : E → ℝ) (S : Finset E) : ℝ :=
  ∑ j ∈ S, c j ^ 2

/-- Definitional formula for `setCostSq`. -/
theorem setCostSq_def (c : E → ℝ) (S : Finset E) : setCostSq c S = ∑ j ∈ S, c j ^ 2 := rfl

/-- The squared selection cost of the empty set is `0`. -/
@[simp, grind =] theorem setCostSq_empty (c : E → ℝ) : setCostSq c ∅ = 0 := Finset.sum_empty

/-- The squared selection cost of a singleton `{j}` is `c j ^ 2`. -/
@[simp, grind =] theorem setCostSq_singleton (c : E → ℝ) (j : E) : setCostSq c {j} = c j ^ 2 :=
  Finset.sum_singleton (fun x ↦ c x ^ 2) j

/-- Inserting a fresh element `j ∉ S` adds `c j ^ 2` to `setCostSq c S`. -/
@[simp, grind =] theorem setCostSq_insert [DecidableEq E] (c : E → ℝ) {j : E} {S : Finset E}
    (hj : j ∉ S) : setCostSq c (insert j S) = c j ^ 2 + setCostSq c S :=
  Finset.sum_insert hj

/-- `setCostSq c S` is nonnegative for every cost vector `c` and finite subset `S`. -/
theorem setCostSq_nonneg (c : E → ℝ) (S : Finset E) : 0 ≤ setCostSq c S :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (c j)

/-- `setCostSq c` is monotone with respect to subset inclusion for every `c : E → ℝ`. -/
theorem setCostSq_mono (c : E → ℝ) : Monotone (setCostSq c) :=
  fun _ _ hST ↦ Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ sq_nonneg (c j)

/-- Under unit costs `c = fun _ ↦ 1`, `setCostSq` equals `(S.card : ℝ)`. -/
@[simp, grind =] theorem setCostSq_const_one (S : Finset E) :
    setCostSq (fun _ : E ↦ (1 : ℝ)) S = (S.card : ℝ) := by
  simp [setCostSq_def]

/-- If `0 ≤ c j ≤ M` for all `j`, then `setCostSq c S ≤ M * setCost c S`. -/
theorem setCostSq_le_mul_setCost {c : E → ℝ} {M : ℝ} (hc : ∀ j, 0 ≤ c j) (hM : ∀ j, c j ≤ M)
    (S : Finset E) : setCostSq c S ≤ M * setCost c S := by
  rw [setCostSq_def, setCost_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [sq] using mul_le_mul_of_nonneg_right (hM j) (hc j)

/-- If `0 ≤ c j ≤ M` for all `j`, then `setCostSq c S ≤ S.card * M ^ 2`. -/
theorem setCostSq_le_card_mul_sq {c : E → ℝ} {M : ℝ} (hc : ∀ j, 0 ≤ c j) (hM : ∀ j, c j ≤ M)
    (S : Finset E) : setCostSq c S ≤ (S.card : ℝ) * M ^ 2 := by
  rw [setCostSq_def]
  have hM0 : ∀ j, c j ^ 2 ≤ M ^ 2 := fun j ↦ pow_le_pow_left₀ (hc j) (hM j) 2
  exact (Finset.sum_le_sum fun j _ ↦ hM0 j).trans_eq (by simp)

end SetCosts

section SortedCostsAndBudgetBound
variable {E : Type*} [Fintype E]

/-- List of all ground-set costs `(c j)_{j : E}` sorted in nondecreasing order. -/
noncomputable def sortedCosts (c : E → ℝ) : List ℝ :=
  (Finset.univ.val.map c).sort (· ≤ ·)

/-- Definitional formula for `sortedCosts`. -/
theorem sortedCosts_def (c : E → ℝ) :
    sortedCosts c = (Finset.univ.val.map c).sort (· ≤ ·) := rfl

/-- The length of `sortedCosts c` equals the cardinality `Fintype.card E` of the ground set. -/
@[simp, grind =] theorem length_sortedCosts (c : E → ℝ) :
    (sortedCosts c).length = Fintype.card E := by
  simp [sortedCosts_def]

/-- `sortedCosts c` is sorted in nondecreasing order (`List.Pairwise (· ≤ ·)`). -/
theorem pairwise_sortedCosts (c : E → ℝ) : (sortedCosts c).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

/-- Coercing `sortedCosts c` to a `Multiset ℝ` recovers `Finset.univ.val.map c`. -/
theorem coe_sortedCosts (c : E → ℝ) :
    ((sortedCosts c : List ℝ) : Multiset ℝ) = Finset.univ.val.map c :=
  Multiset.sort_eq _ _

/-- Membership in `sortedCosts c` is equivalent to being the cost `c j` of some `j : E`. -/
theorem mem_sortedCosts_iff {c : E → ℝ} {x : ℝ} :
    x ∈ sortedCosts c ↔ ∃ j : E, c j = x := by
  simp [sortedCosts_def]

/-- Summing all entries of `sortedCosts c` equals the total ground-set cost
`setCost c Finset.univ`. -/
@[simp] theorem sum_sortedCosts (c : E → ℝ) :
    (sortedCosts c).sum = setCost c Finset.univ := by
  have h := congrArg Multiset.sum (coe_sortedCosts c)
  rw [Multiset.sum_coe] at h
  rw [setCost_def, Finset.sum_eq_multiset_sum]
  exact h

/-- When `E` is nonempty, `sortedCosts c` is nonempty. -/
theorem sortedCosts_ne_nil [Nonempty E] (c : E → ℝ) : sortedCosts c ≠ [] := by
  rw [← List.length_pos_iff, length_sortedCosts]
  exact Fintype.card_pos

/-- Maximum element cost `c_max` over the finite ground set `E` (equal to `0` if `E` is empty). -/
noncomputable def maxCost (c : E → ℝ) : ℝ :=
  if h : (Finset.univ : Finset E).Nonempty then Finset.univ.sup' h c else 0

/-- Definitional formula for `maxCost`. -/
theorem maxCost_def (c : E → ℝ) :
    maxCost c = if h : (Finset.univ : Finset E).Nonempty then Finset.univ.sup' h c else 0 := rfl

/-- Every element cost `c j` is bounded above by `maxCost c`. -/
theorem le_maxCost (c : E → ℝ) (j : E) : c j ≤ maxCost c := by
  have hne : (Finset.univ : Finset E).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [maxCost_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' c (Finset.mem_univ j)

/-- When all element costs are nonnegative, `maxCost c` is nonnegative. -/
theorem maxCost_nonneg {c : E → ℝ} (hc : ∀ j, 0 ≤ c j) : 0 ≤ maxCost c := by
  rw [maxCost_def]
  split_ifs with h
  · obtain ⟨j, _⟩ := h
    exact (hc j).trans (Finset.le_sup' c (Finset.mem_univ j))
  · exact le_rfl

/-- On a nonempty ground set, `maxCost c ≤ M` whenever `c j ≤ M` for all `j : E`. -/
theorem maxCost_le [Nonempty E] {c : E → ℝ} {M : ℝ} (hM : ∀ j, c j ≤ M) : maxCost c ≤ M := by
  rw [maxCost_def, dite_eq_left_of_eq_true (eq_true Finset.univ_nonempty)]
  exact Finset.sup'_le Finset.univ_nonempty c fun j _ ↦ hM j

/-- On a nonempty ground set, `maxCost c` is attained at some element `j : E`. -/
theorem exists_eq_maxCost [Nonempty E] (c : E → ℝ) : ∃ j : E, c j = maxCost c := by
  rw [maxCost_def, dite_eq_left_of_eq_true (eq_true Finset.univ_nonempty)]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
  exact ⟨j, hj.symm⟩

private lemma le_getLast_of_pairwise_le {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) (hne : l ≠ [])
    {x : ℝ} (hx : x ∈ l) : x ≤ l.getLast hne := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp only [List.mem_singleton] at hx
      simp [hx]
    · rw [List.pairwise_cons] at hl
      rw [List.getLast_cons (List.cons_ne_nil b t')]
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact (hl.1 _ (List.getLast_mem (List.cons_ne_nil b t'))).trans_eq rfl
      · exact ih hl.2 (List.cons_ne_nil b t') hxt

/-- On a nonempty ground set, `maxCost c` coincides with the last entry of `sortedCosts c`. -/
theorem maxCost_eq_getLast_sortedCosts [Nonempty E] (c : E → ℝ) :
    maxCost c = (sortedCosts c).getLast (sortedCosts_ne_nil c) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj⟩ := exists_eq_maxCost c
    rw [← hj]
    exact le_getLast_of_pairwise_le (pairwise_sortedCosts c) (sortedCosts_ne_nil c)
      (mem_sortedCosts_iff.mpr ⟨j, rfl⟩)
  · obtain ⟨j, hj⟩ := mem_sortedCosts_iff.mp (List.getLast_mem (sortedCosts_ne_nil c))
    rw [← hj]
    exact le_maxCost c j

private lemma sum_take_cons_le_sum_take_of_pairwise {a : ℝ} {l : List ℝ}
    (hl : (a :: l).Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ l.length) :
    ((a :: l).take k).sum ≤ (l.take k).sum := by
  induction k generalizing a l with
  | zero => simp
  | succ m ih =>
    rcases l with _ | ⟨b, l'⟩
    · simp at hk
    · rw [List.pairwise_cons] at hl
      have hab : a ≤ b := hl.1 b List.mem_cons_self
      have hm : m ≤ l'.length := Nat.le_of_succ_le_succ hk
      simp only [List.take_succ_cons, List.sum_cons]
      exact add_le_add hab (ih hl.2 hm)

private lemma multiset_le_of_le_cons_of_notMem {a : ℝ} {s t : Multiset ℝ} (h : s ≤ a ::ₘ t)
    (ha : a ∉ s) : s ≤ t := by
  rw [Multiset.le_iff_count] at h ⊢
  intro x
  by_cases hxa : x = a
  · subst hxa
    rw [Multiset.count_eq_zero.mpr ha]
    exact Nat.zero_le _
  · simpa [Multiset.count_cons_of_ne hxa] using h x

private lemma sum_take_le_multiset_sum_of_pairwise {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    {s : Multiset ℝ} (hs : s ≤ (l : Multiset ℝ)) :
    (l.take s.card).sum ≤ s.sum := by
  induction l generalizing s with
  | nil =>
    have hs0 : s = 0 := Multiset.le_zero.mp hs
    simp [hs0]
  | cons a l' ih =>
    by_cases has : a ∈ s
    · have hcons : a ::ₘ s.erase a ≤ a ::ₘ (l' : Multiset ℝ) := by
        simpa [Multiset.cons_erase has] using hs
      have hs' : s.erase a ≤ (l' : Multiset ℝ) := (Multiset.cons_le_cons_iff a).mp hcons
      have hcard : s.card = (s.erase a).card + 1 :=
        (Multiset.card_erase_add_one has).symm
      have hsum : s.sum = a + (s.erase a).sum := by
        conv_lhs => rw [← Multiset.cons_erase has]
        exact Multiset.sum_cons a (s.erase a)
      rw [hcard, List.take_succ_cons, List.sum_cons, hsum]
      exact add_le_add le_rfl (ih (List.pairwise_cons.mp hl).2 hs')
    · have hs' : s ≤ (l' : Multiset ℝ) := multiset_le_of_le_cons_of_notMem hs has
      have hlen : s.card ≤ l'.length := by
        simpa using Multiset.card_le_card hs'
      exact (sum_take_cons_le_sum_take_of_pairwise hl hlen).trans
        (ih (List.pairwise_cons.mp hl).2 hs')

/-- **Sorted-cost prefix majorization**: for any cost vector `c : E → ℝ` and finite subset
`S : Finset E`, the sum of the `S.card` smallest costs in `sortedCosts c` is at most
`setCost c S`. -/
theorem sum_take_sortedCosts_le_setCost (c : E → ℝ) (S : Finset E) :
    ((sortedCosts c).take S.card).sum ≤ setCost c S := by
  have hs : S.val.map c ≤ ((sortedCosts c : List ℝ) : Multiset ℝ) := by
    rw [coe_sortedCosts]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
  have h := sum_take_le_multiset_sum_of_pairwise (pairwise_sortedCosts c) hs
  rw [Multiset.card_map] at h
  rw [setCost_def, Finset.sum_eq_multiset_sum]
  exact h

/-- The budget cardinality bound `U`: the smallest integer `k ≤ Fintype.card E` whose `k` smallest
costs in `sortedCosts c` sum to at least `B` (defaulting to `Fintype.card E` if no such `k`
exists). -/
noncomputable def budgetCardBound (c : E → ℝ) (B : ℝ) : ℕ :=
  @dite ℕ (∃ k, k ≤ Fintype.card E ∧ B ≤ ((sortedCosts c).take k).sum) (Classical.dec _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ Fintype.card E)

/-- Definitional formula for `budgetCardBound`. -/
theorem budgetCardBound_def (c : E → ℝ) (B : ℝ) :
    budgetCardBound c B =
      @dite ℕ (∃ k, k ≤ Fintype.card E ∧ B ≤ ((sortedCosts c).take k).sum) (Classical.dec _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h)
        (fun _ ↦ Fintype.card E) := rfl

/-- `budgetCardBound c B` never exceeds `Fintype.card E`. -/
theorem budgetCardBound_le_card (c : E → ℝ) (B : ℝ) :
    budgetCardBound c B ≤ Fintype.card E := by
  classical
  rw [budgetCardBound_def]
  split_ifs with h
  · exact (@Nat.find_spec _ (Classical.decPred _) h).1
  · exact le_rfl

/-- Whenever `B ≤ setCost c Finset.univ`, the sum of the first `budgetCardBound c B` entries of
`sortedCosts c` is at least `B`. -/
theorem le_sum_take_budgetCardBound {c : E → ℝ} {B : ℝ} (hB : B ≤ setCost c Finset.univ) :
    B ≤ ((sortedCosts c).take (budgetCardBound c B)).sum := by
  have hex : ∃ k, k ≤ Fintype.card E ∧ B ≤ ((sortedCosts c).take k).sum := by
    refine ⟨Fintype.card E, le_rfl, ?_⟩
    rw [List.take_of_length_le (length_sortedCosts c).le, sum_sortedCosts]
    exact hB
  rw [budgetCardBound_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (@Nat.find_spec _ (Classical.decPred _) hex).2

/-- For every `k < budgetCardBound c B`, the sum of the `k` smallest costs is strictly less than
`B`. -/
theorem sum_take_lt_of_lt_budgetCardBound {c : E → ℝ} {B : ℝ} {k : ℕ}
    (hk : k < budgetCardBound c B) :
    ((sortedCosts c).take k).sum < B := by
  classical
  rw [budgetCardBound_def] at hk
  split_ifs at hk with hex
  · have hmin := @Nat.find_min _ (Classical.decPred _) hex k hk
    have hkle : k ≤ Fintype.card E :=
      hk.le.trans (@Nat.find_spec _ (Classical.decPred _) hex).1
    exact lt_of_not_ge fun hge ↦ hmin ⟨hkle, hge⟩
  · push Not at hex
    exact hex k hk.le

private lemma sum_take_mono_of_nonneg {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : (l.take k₁).sum ≤ (l.take k₂).sum := by
  induction l generalizing k₁ k₂ with
  | nil => simp
  | cons a t ih =>
    rcases k₁ with _ | k₁'
    · simp only [List.take_zero, List.sum_nil]
      exact List.sum_nonneg fun x hx ↦ hl x (List.mem_of_mem_take hx)
    · rcases k₂ with _ | k₂'
      · exact absurd hk (Nat.not_succ_le_zero k₁')
      · simp only [List.take_succ_cons, List.sum_cons]
        exact add_le_add le_rfl
          (ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) (Nat.le_of_succ_le_succ hk))

private lemma sum_take_strictMono_of_pos {l : List ℝ} (hl : ∀ x ∈ l, 0 < x) {k₁ k₂ : ℕ}
    (hk : k₁ < k₂) (hk₂ : k₂ ≤ l.length) : (l.take k₁).sum < (l.take k₂).sum := by
  induction l generalizing k₁ k₂ with
  | nil =>
    simp only [List.length_nil, nonpos_iff_eq_zero] at hk₂
    omega
  | cons a t ih =>
    rcases k₂ with _ | k₂'
    · omega
    · rcases k₁ with _ | k₁'
      · simp only [List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons]
        have ha : 0 < a := hl a List.mem_cons_self
        have ht : 0 ≤ (t.take k₂').sum :=
          List.sum_nonneg fun x hx ↦ (hl x (List.mem_cons_of_mem a (List.mem_of_mem_take hx))).le
        linarith
      · simp only [List.take_succ_cons, List.sum_cons]
        have hih := ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
          (Nat.lt_of_succ_lt_succ hk) (Nat.le_of_succ_le_succ hk₂)
        linarith

/-- Under nonnegative costs `0 ≤ c j`, if `B ≤ setCost c Finset.univ` and `setCost c S < B`, then
`S.card < budgetCardBound c B`. -/
theorem card_lt_budgetCardBound_of_setCost_lt {c : E → ℝ} {B : ℝ} {S : Finset E}
    (hc : ∀ j, 0 ≤ c j) (hB : B ≤ setCost c Finset.univ) (hS : setCost c S < B) :
    S.card < budgetCardBound c B := by
  by_contra! hle
  have hnonneg : ∀ x ∈ sortedCosts c, 0 ≤ x := by
    intro x hx
    obtain ⟨j, rfl⟩ := mem_sortedCosts_iff.mp hx
    exact hc j
  have h1 : B ≤ ((sortedCosts c).take (budgetCardBound c B)).sum :=
    le_sum_take_budgetCardBound hB
  have h2 : ((sortedCosts c).take (budgetCardBound c B)).sum ≤
      ((sortedCosts c).take S.card).sum :=
    sum_take_mono_of_nonneg hnonneg hle
  have h3 : ((sortedCosts c).take S.card).sum ≤ setCost c S :=
    sum_take_sortedCosts_le_setCost c S
  linarith

/-- Under strictly positive costs `0 < c j`, if `B ≤ setCost c Finset.univ` and `setCost c S ≤ B`,
then `S.card ≤ budgetCardBound c B`. -/
theorem card_le_budgetCardBound_of_setCost_le {c : E → ℝ} {B : ℝ} {S : Finset E}
    (hc : ∀ j, 0 < c j) (hB : B ≤ setCost c Finset.univ) (hS : setCost c S ≤ B) :
    S.card ≤ budgetCardBound c B := by
  by_contra! hlt
  have hpos : ∀ x ∈ sortedCosts c, 0 < x := by
    intro x hx
    obtain ⟨j, rfl⟩ := mem_sortedCosts_iff.mp hx
    exact hc j
  have hcard : S.card ≤ (sortedCosts c).length := by
    rw [length_sortedCosts]
    exact S.card_le_univ
  have h1 : B ≤ ((sortedCosts c).take (budgetCardBound c B)).sum :=
    le_sum_take_budgetCardBound hB
  have h2 : ((sortedCosts c).take (budgetCardBound c B)).sum <
      ((sortedCosts c).take S.card).sum :=
    sum_take_strictMono_of_pos hpos hlt hcard
  have h3 : ((sortedCosts c).take S.card).sum ≤ setCost c S :=
    sum_take_sortedCosts_le_setCost c S
  linarith

private lemma list_sum_le_length_mul {l : List ℝ} {M : ℝ} (hM : ∀ x ∈ l, x ≤ M) :
    l.sum ≤ (l.length : ℝ) * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : a ≤ M := hM a List.mem_cons_self
    have ht : t.sum ≤ (t.length : ℝ) * M := ih fun x hx ↦ hM x (List.mem_cons_of_mem a hx)
    linarith

/-- Whenever `B ≤ setCost c Finset.univ`, the budget `B` is bounded above by
`(budgetCardBound c B : ℝ) * maxCost c`. -/
theorem le_budgetCardBound_mul_maxCost {c : E → ℝ} {B : ℝ} (hB : B ≤ setCost c Finset.univ) :
    B ≤ (budgetCardBound c B : ℝ) * maxCost c := by
  have h1 : B ≤ ((sortedCosts c).take (budgetCardBound c B)).sum :=
    le_sum_take_budgetCardBound hB
  have hlen : ((sortedCosts c).take (budgetCardBound c B)).length = budgetCardBound c B := by
    apply List.length_take_of_le
    rw [length_sortedCosts]
    exact budgetCardBound_le_card c B
  have h2 : ((sortedCosts c).take (budgetCardBound c B)).sum ≤
      (((sortedCosts c).take (budgetCardBound c B)).length : ℝ) * maxCost c := by
    refine list_sum_le_length_mul fun x hx ↦ ?_
    obtain ⟨j, rfl⟩ := mem_sortedCosts_iff.mp (List.mem_of_mem_take hx)
    exact le_maxCost c j
  rw [hlen] at h2
  exact h1.trans h2

/-- Under unit costs `c = fun _ ↦ 1` and `B ≤ Fintype.card E`, `budgetCardBound` equals the ceiling
`⌈B⌉₊`. -/
theorem budgetCardBound_const_one {B : ℝ} (hB : B ≤ Fintype.card E) :
    budgetCardBound (fun _ : E ↦ (1 : ℝ)) B = ⌈B⌉₊ := by
  have hrep : sortedCosts (fun _ : E ↦ (1 : ℝ)) = List.replicate (Fintype.card E) (1 : ℝ) := by
    refine List.eq_replicate_iff.mpr ⟨length_sortedCosts _, fun x hx ↦ ?_⟩
    obtain ⟨_, rfl⟩ := mem_sortedCosts_iff.mp hx
    rfl
  have htake_sum : ∀ k ≤ Fintype.card E,
      ((sortedCosts (fun _ : E ↦ (1 : ℝ))).take k).sum = (k : ℝ) := by
    intro k hk
    rw [hrep, List.take_replicate, Nat.min_eq_left hk, List.sum_replicate, nsmul_eq_mul, mul_one]
  refine le_antisymm ?_ ?_
  · have hceil_le : ⌈B⌉₊ ≤ Fintype.card E := Nat.ceil_le.mpr hB
    have hsum_ceil : B ≤ ((sortedCosts (fun _ : E ↦ (1 : ℝ))).take ⌈B⌉₊).sum := by
      rw [htake_sum ⌈B⌉₊ hceil_le]
      exact Nat.le_ceil B
    have hex : ∃ k, k ≤ Fintype.card E ∧
        B ≤ ((sortedCosts (fun _ : E ↦ (1 : ℝ))).take k).sum := ⟨⌈B⌉₊, hceil_le, hsum_ceil⟩
    rw [budgetCardBound_def, dite_eq_left_of_eq_true (eq_true hex)]
    exact @Nat.find_min' _ (Classical.decPred _) hex ⌈B⌉₊ ⟨hceil_le, hsum_ceil⟩
  · have hB_univ : B ≤ setCost (fun _ : E ↦ (1 : ℝ)) Finset.univ := by
      simpa using hB
    have hsum_le := le_sum_take_budgetCardBound hB_univ
    rw [htake_sum _ (budgetCardBound_le_card _ B)] at hsum_le
    exact Nat.ceil_le.mpr hsum_le

end SortedCostsAndBudgetBound

end Papers.arxiv_2404_03740

end
