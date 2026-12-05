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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2401_04563.GridLayout
public import Papers.arxiv_2401_04563.RDGA

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Complexity Bounds and Lower-Bound Witnesses for DGA and RDGA

Exact asymptotic and non-asymptotic operation-count analysis for `DGA` and both `RDGA` variants
from Section 4 of `arXiv:2401.04563`:

- **Sharp worst-case upper bounds**:
  - `DGA`: `O(|I|^3 (|I| + |Z|))` steps (`O(|I|^4)` whenever `|Z| ≤ c * |I|`), matching Lemma 4.1.
  - `rdgaGreedy`: `O(|I|^2 (|I| + |Z|))` steps (`O(|I|^3)` whenever `|Z| ≤ c * |I|`), matching
    Section 4's RDGA bound.
  - `rdgaFast`: `O(|I| (|I| + |Z|))` steps (`O(|I|^2)` whenever `|Z| ≤ c * |I|`).
- **Tightness lower-bound family**: `Papers.arxiv_2401_04563.gridCounterexample (n : ℕ)`, a
  Section 5 three-cross-aisle warehouse instance satisfying all standing assumptions on which:
  - `12 * dgaDistEvals (gridCounterexample n) = n * (n + 1)^2 * (n + 2)` (`Ω(n^4)`), confirming
    that Lemma 4.1's `O(n^4)` bound for DGA is tight,
  - `6 * rdgaGreedyDistEvals (gridCounterexample n) sel = n * (n + 1) * (n + 2)` (`Ω(n^3)`),
    confirming that Section 4's `O(|I|^3)` bound for RDGA is tight.

## Main declarations

- **Upper bounds (`DGA`)**: `Papers.arxiv_2401_04563.sortScanCost_le`,
  `Papers.arxiv_2401_04563.computePicklistsSteps_le`, `Papers.arxiv_2401_04563.dgaDistEvals_le`,
  `Papers.arxiv_2401_04563.dgaSteps_le`, `Papers.arxiv_2401_04563.dgaSteps_isBigO`,
  `Papers.arxiv_2401_04563.dgaSteps_isBigO_pow_four`.
- **Upper bounds (`RDGA`)**: `Papers.arxiv_2401_04563.rdgaGreedyDistEvals_le`,
  `Papers.arxiv_2401_04563.rdgaGreedySteps_le`, `Papers.arxiv_2401_04563.rdgaGreedySteps_isBigO`,
  `Papers.arxiv_2401_04563.rdgaGreedySteps_isBigO_pow_three`,
  `Papers.arxiv_2401_04563.rdgaFastDistEvals_le`, `Papers.arxiv_2401_04563.rdgaFastSteps_le`,
  `Papers.arxiv_2401_04563.rdgaFastSteps_isBigO`,
  `Papers.arxiv_2401_04563.rdgaFastSteps_isBigO_pow_two`.
- **Lower-bound family**: `Papers.arxiv_2401_04563.gridCounterexample`,
  `Papers.arxiv_2401_04563.gridCounterexample_dgaDistEvals`,
  `Papers.arxiv_2401_04563.gridCounterexample_rdgaGreedyDistEvals`,
  `Papers.arxiv_2401_04563.not_dgaDistEvals_cubic`,
  `Papers.arxiv_2401_04563.not_rdgaGreedyDistEvals_quadratic`.

## Source correspondence

- `sections/greedyalgorithm.tex`, Lemma 4.1: `Papers.arxiv_2401_04563.dgaSteps_le`,
  `Papers.arxiv_2401_04563.dgaSteps_isBigO_pow_four`,
  `Papers.arxiv_2401_04563.gridCounterexample_dgaDistEvals`,
  `Papers.arxiv_2401_04563.not_dgaDistEvals_cubic`.
- `sections/greedyalgorithm.tex`, Section 4 (RDGA): `Papers.arxiv_2401_04563.rdgaGreedySteps_le`,
  `Papers.arxiv_2401_04563.rdgaFastSteps_le`,
  `Papers.arxiv_2401_04563.gridCounterexample_rdgaGreedyDistEvals`,
  `Papers.arxiv_2401_04563.not_rdgaGreedyDistEvals_quadratic`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04563

open scoped BigOperators
open Filter

/-! ### Standing inventory cardinality bounds and picklist step bounds -/

section CardinalityAndPicklists

private lemma card_multiset_sum_eq {α β : Type*} (s : Finset α) (f : α → Multiset β) :
    (∑ x ∈ s, f x).card = ∑ x ∈ s, (f x).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih => simp [Finset.sum_insert hxs, ih]

private lemma sum_orderArticles_card_le_of_cov {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) {O_rem : Finset Order} {I_rem : Finset Item}
    (hcov : (∑ o ∈ O_rem, W.orderArticles o) ≤ ∑ i ∈ I_rem, ({W.art i} : Multiset Article)) :
    ∑ o ∈ O_rem, (W.orderArticles o).card ≤ I_rem.card := by
  have hle := Multiset.card_le_card hcov
  rw [card_multiset_sum_eq, card_multiset_sum_eq] at hle
  simpa using hle

private lemma card_le_sum_orderArticles_of_nonempty {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) (hord : W.HasNonemptyOrders)
    (O_rem : Finset Order) :
    O_rem.card ≤ ∑ o ∈ O_rem, (W.orderArticles o).card := by
  have h1 : O_rem.card = ∑ _o ∈ O_rem, (1 : ℕ) := by simp
  rw [h1]
  refine Finset.sum_le_sum fun o _ ↦ ?_
  exact Multiset.card_pos.mpr ((Warehouse.hasNonemptyOrders_iff W).mp hord o)

private lemma cov_erase_sdiff {Article Order Item : Type*} [DecidableEq Order] [DecidableEq Item]
    (art : Item → Article) (ord : Order → Multiset Article)
    {O_rem : Finset Order} {I_rem s : Finset Item} {o : Order} (ho : o ∈ O_rem) (hs : s ⊆ I_rem)
    (hmult : ∑ i ∈ s, ({art i} : Multiset Article) = ord o)
    (hcov : (∑ x ∈ O_rem, ord x) ≤ ∑ i ∈ I_rem, ({art i} : Multiset Article)) :
    (∑ x ∈ O_rem.erase o, ord x) ≤ ∑ i ∈ I_rem \ s, ({art i} : Multiset Article) := by
  have hL := (Finset.add_sum_erase O_rem ord ho).symm
  have hR : (∑ i ∈ I_rem, ({art i} : Multiset Article)) =
      (∑ i ∈ s, ({art i} : Multiset Article)) +
        ∑ i ∈ I_rem \ s, ({art i} : Multiset Article) := by
    rw [← Finset.sum_sdiff hs, add_comm]
  rw [hL, hR, hmult] at hcov
  exact (add_le_add_iff_left _).mp hcov

private lemma disjoint_union_sdiff {α : Type*} [DecidableEq α] {S I_rem s : Finset α}
    (h : Disjoint S I_rem) : Disjoint (S ∪ s) (I_rem \ s) :=
  Finset.disjoint_union_left.mpr ⟨h.mono_right Finset.sdiff_subset,
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (Finset.mem_sdiff.mp hx₂).2 hx₁⟩

/-- Under sufficient inventory and nonempty orders, the total number of orders and requested
articles are both bounded by `Fintype.card Item`. -/
theorem card_order_le_card_item {Article Zone Order Item : Type*}
    [Fintype Order] [Fintype Item] (W : Warehouse Article Zone Order Item)
    (hinv : W.HasSufficientInventory) (hord : W.HasNonemptyOrders) :
    Fintype.card Order ≤ (∑ o : Order, (W.orderArticles o).card) ∧
      (∑ o : Order, (W.orderArticles o).card) ≤ Fintype.card Item := by
  have hcov := (Warehouse.hasSufficientInventory_iff W).mp hinv
  exact ⟨by simpa using card_le_sum_orderArticles_of_nonempty W hord Finset.univ,
    by simpa using sum_orderArticles_card_le_of_cov W hcov⟩

/-- Quadratic upper bound on `sortScanCost n`. -/
theorem sortScanCost_le (n : ℕ) : sortScanCost n ≤ n * (n + 2) + 1 := by
  rw [sortScanCost_def]
  have hlog : Nat.log 2 (n + 1) ≤ n := Nat.lt_succ_iff.mp (Nat.log_lt_self 2 (Nat.succ_ne_zero n))
  nlinarith

private lemma computePicklistsStepsAux_le {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) [DecidableEq Zone] (S : Finset Item) :
    ∀ (zs : List Zone), zs.Nodup →
      let tot := ∑ z ∈ zs.toFinset, (S.filter (fun i ↦ W.zoneOf i = z)).card
      computePicklistsStepsAux W S zs ≤ zs.length * (S.card + 1) + tot * (tot + 2)
  | [], _ => by simp
  | z :: zs, hnodup => by
    rw [List.nodup_cons] at hnodup
    have ih := computePicklistsStepsAux_le W S zs hnodup.2
    dsimp only at ih ⊢
    rw [computePicklistsStepsAux_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hnodup.1), List.length_cons]
    set iz := (S.filter (fun i ↦ W.zoneOf i = z)).card
    set rest := ∑ z' ∈ zs.toFinset, (S.filter (fun i ↦ W.zoneOf i = z')).card
    have hsort := sortScanCost_le iz
    have hsq : iz * (iz + 2) + rest * (rest + 2) ≤ (iz + rest) * (iz + rest + 2) := by
      nlinarith
    nlinarith

private lemma sum_filter_zone_card_le {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) [DecidableEq Zone] (S : Finset Item)
    (zs : Finset Zone) :
    ∑ z ∈ zs, (S.filter (fun i ↦ W.zoneOf i = z)).card ≤ S.card := by
  classical
  have hdisj : (zs : Set Zone).PairwiseDisjoint (fun z ↦ S.filter (fun i ↦ W.zoneOf i = z)) := by
    intro z₁ _ z₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun z _ ↦ Finset.filter_subset _ _)

/-- Total step count upper bound for `computePicklists W V S` in terms of `Fintype.card Zone`
and `S.card`. -/
theorem computePicklistsSteps_le {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) [Fintype Zone] [LinearOrder Zone] (S : Finset Item) :
    computePicklistsSteps W S ≤ Fintype.card Zone * (S.card + 1) + S.card * (S.card + 2) := by
  rw [computePicklistsSteps_def]
  have haux := computePicklistsStepsAux_le W S ((Finset.univ : Finset Zone).sort (· ≤ ·))
    (Finset.sort_nodup (Finset.univ : Finset Zone) (· ≤ ·))
  dsimp only at haux
  have htot :
      ∑ z ∈ ((Finset.univ : Finset Zone).sort (· ≤ ·)).toFinset,
          (S.filter (fun i ↦ W.zoneOf i = z)).card ≤ S.card :=
    sum_filter_zone_card_le W S _
  have hquad : ∀ a b : ℕ, a ≤ b → a * (a + 2) ≤ b * (b + 2) := fun a b hab ↦ by nlinarith
  have hlen : ((Finset.univ : Finset Zone).sort (· ≤ ·)).length = Fintype.card Zone := by
    rw [Finset.length_sort, Finset.card_univ]
  rw [hlen] at haux
  exact haux.trans (Nat.add_le_add_left (hquad _ _ htot) _)

end CardinalityAndPicklists

/-! ### Worst-case upper bounds for DGA -/

section DGAUpperBounds

private lemma allocOrderItems_counts_le {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) [DecidableEq Zone] [DecidableEq Article]
    [Fintype Item] [LinearOrder Item] (S avail : Finset Item) :
    ∀ (as : List Article) (s : Finset Item) (d : ℝ),
      (allocOrderItems W S avail as s d).2.1 ≤
        as.length * (Fintype.card Item * (Fintype.card Item + 1)) ∧
      (allocOrderItems W S avail as s d).2.2 ≤ as.length * (2 * Fintype.card Item + 1)
  | [], s, d => by simp
  | a :: as, s, d => by
    rw [allocOrderItems_cons]
    dsimp only
    have heval : (bestItemForArticle W S s avail a).2 ≤
        Fintype.card Item * (Fintype.card Item + 1) := by
      refine (bestItemForArticle_evalCount_le W S s avail a).trans ?_
      exact Nat.mul_le_mul (Finset.card_le_univ _) (Nat.add_le_add_right (Finset.card_le_univ _) 1)
    have hscan : avail.card + (s ∪ S).card + 1 ≤ 2 * Fintype.card Item + 1 := by
      have ha : avail.card ≤ Fintype.card Item := Finset.card_le_univ _
      have hs : (s ∪ S).card ≤ Fintype.card Item := Finset.card_le_univ _
      omega
    cases hstep : (bestItemForArticle W S s avail a).1 with
    | none =>
      simp only [List.length_cons]
      exact ⟨heval.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
        hscan.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
    | some val =>
      rcases val with ⟨d', i'⟩
      have hrec := allocOrderItems_counts_le W S avail as (insert i' s) (d + d')
      rw [List.length_cons, Nat.add_mul, one_mul, Nat.add_mul, one_mul]
      exact ⟨(Nat.add_le_add heval hrec.1).trans (le_of_eq (Nat.add_comm _ _)),
        (Nat.add_le_add hscan hrec.2).trans (le_of_eq (Nat.add_comm _ _))⟩

private lemma bestOrderAux_counts_le {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) [DecidableEq Zone] [LinearOrder Article]
    [DecidableEq Order] [Fintype Item] [LinearOrder Item] (S avail : Finset Item) :
    ∀ (os : List Order) (best? : Option (Order × Finset Item × ℝ)), os.Nodup →
      let tot := ∑ o ∈ os.toFinset, (W.orderArticles o).card
      (bestOrderAux W S avail os best?).2.1 ≤
        tot * (Fintype.card Item * (Fintype.card Item + 1)) ∧
      (bestOrderAux W S avail os best?).2.2 ≤
        tot * (2 * Fintype.card Item + 1) + os.length
  | [], best?, _ => by simp
  | o :: os, best?, hnodup => by
    rw [List.nodup_cons] at hnodup
    rw [bestOrderAux_cons]
    dsimp only
    have halloc := allocOrderItems_counts_le W S avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0
    have hlen : ((W.orderArticles o).sort (· ≤ ·)).length = (W.orderArticles o).card := by
      rw [← Multiset.coe_card, Multiset.sort_eq]
    rw [hlen] at halloc
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnodup.1),
      List.length_cons]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul]
      exact Nat.add_le_add halloc.1 (bestOrderAux_counts_le W S avail os _ hnodup.2).1
    · rw [show ((W.orderArticles o).card + ∑ x ∈ os.toFinset, (W.orderArticles x).card) *
          (2 * Fintype.card Item + 1) + (os.length + 1) =
          ((W.orderArticles o).card * (2 * Fintype.card Item + 1) + 1) +
          ((∑ x ∈ os.toFinset, (W.orderArticles x).card) *
            (2 * Fintype.card Item + 1) + os.length) by ring]
      exact Nat.add_le_add (Nat.add_le_add_right halloc.2 1)
        (bestOrderAux_counts_le W S avail os _ hnodup.2).2

private lemma bestOrder_counts_le {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) [DecidableEq Zone] [LinearOrder Article]
    [LinearOrder Order] [Fintype Item] [LinearOrder Item]
    {O_rem : Finset Order} {S avail : Finset Item}
    (hord : W.HasNonemptyOrders)
    (hcov : (∑ o ∈ O_rem, W.orderArticles o) ≤ ∑ i ∈ avail, ({W.art i} : Multiset Article)) :
    (bestOrder W O_rem S avail).2.1 ≤
      Fintype.card Item * (Fintype.card Item * (Fintype.card Item + 1)) ∧
    (bestOrder W O_rem S avail).2.2 ≤
      Fintype.card Item * (2 * Fintype.card Item + 1) + Fintype.card Item := by
  rw [bestOrder_def]
  have haux := bestOrderAux_counts_le W S avail (O_rem.sort (· ≤ ·)) none
    (Finset.sort_nodup O_rem (· ≤ ·))
  dsimp only at haux
  have hto : (O_rem.sort (· ≤ ·)).toFinset = O_rem := Finset.sort_toFinset O_rem (· ≤ ·)
  have hsum : ∑ o ∈ O_rem, (W.orderArticles o).card ≤ Fintype.card Item :=
    (sum_orderArticles_card_le_of_cov W hcov).trans (Finset.card_le_univ _)
  have hlen : (O_rem.sort (· ≤ ·)).length ≤ Fintype.card Item := by
    rw [Finset.length_sort]
    exact (card_le_sum_orderArticles_of_nonempty W hord O_rem).trans hsum
  rw [hto] at haux
  exact ⟨haux.1.trans (Nat.mul_le_mul_right _ hsum),
    haux.2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hsum) hlen)⟩

private lemma dgaInner_counts_le {Article Zone Order Item : Type*}
    (J : Josabpp Article Zone Order Item) [DecidableEq Zone] [LinearOrder Article]
    [LinearOrder Order] [Fintype Item] [LinearOrder Item]
    (hord : J.toWarehouse.HasNonemptyOrders) :
    ∀ (n : ℕ) {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
      {O_b : Finset Order} {S : Finset Item},
      O_rem.card = n →
      (∑ o ∈ O_rem, J.toWarehouse.orderArticles o) ≤
        ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article) →
      Disjoint S I_rem →
      let inner := dgaInner J O_rem I_rem remIG O_b S
      let S' := inner.1.2.1
      let O_rem' := inner.1.2.2.1
      let I_rem' := inner.1.2.2.2
      I_rem' ⊆ I_rem ∧
      Disjoint S' I_rem' ∧
      S.card + (I_rem.card - I_rem'.card) = S'.card ∧
      (∑ o ∈ O_rem', J.toWarehouse.orderArticles o) ≤
        ∑ i ∈ I_rem', ({J.toWarehouse.art i} : Multiset Article) ∧
      (O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG →
        O_rem'.card < O_rem.card ∧ I_rem'.card < I_rem.card) ∧
      inner.2.1 ≤ (I_rem.card - I_rem'.card) *
        (Fintype.card Item * (Fintype.card Item * (Fintype.card Item + 1))) ∧
      inner.2.2 ≤ (I_rem.card - I_rem'.card) *
        (Fintype.card Item * (2 * Fintype.card Item + 1) + Fintype.card Item + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro O_rem I_rem remIG O_b S hcard hcov hdisjI
    subst hcard
    by_cases hcond : O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG
    · have hcov_each : ∀ o ∈ O_rem, J.toWarehouse.orderArticles o ≤
          ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article) := fun o ho ↦
        (Finset.single_le_sum (fun _ _ ↦ Multiset.zero_le _) ho).trans hcov
      obtain ⟨o, s, hbo, ho_mem, hs_sub, hmult_s⟩ :=
        bestOrder_spec J.toWarehouse hcond.2.1 hcov_each
      have hstep := dgaInner_step J hcond hbo ho_mem
      have hbo_le := bestOrder_counts_le J.toWarehouse (O_rem := O_rem) (S := S) (avail := I_rem)
        hord hcov
      have hcov' := cov_erase_sdiff J.toWarehouse.art J.toWarehouse.orderArticles
        ho_mem hs_sub hmult_s hcov
      have hdisjI' := disjoint_union_sdiff (s := s) hdisjI
      have hrec := ih (O_rem.erase o).card (Finset.card_erase_lt_of_mem ho_mem)
        (O_rem := O_rem.erase o) (I_rem := I_rem \ s) (remIG := remIG)
        (O_b := insert o O_b) (S := S ∪ s) rfl hcov' hdisjI'
      dsimp only at hrec ⊢
      rcases hrec with ⟨hr_sub, hr_disj, hr_sum, hr_cov, _, hr_d, hr_s⟩
      have hs_ne : s.Nonempty := by
        by_contra hs_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
        subst hs_empty
        simp only [Finset.sum_empty] at hmult_s
        exact ((Warehouse.hasNonemptyOrders_iff J.toWarehouse).mp hord o) hmult_s.symm
      have hcard_sdiff : (I_rem \ s).card + s.card = I_rem.card := by
        rw [Finset.card_sdiff_of_subset hs_sub]
        exact Nat.sub_add_cancel (Finset.card_le_card hs_sub)
      have hS_disj_s : Disjoint S s := Finset.disjoint_of_subset_right hs_sub hdisjI
      have hcard_Ss : (S ∪ s).card = S.card + s.card := Finset.card_union_of_disjoint hS_disj_s
      have hrec_I_le : (dgaInner J (O_rem.erase o) (I_rem \ s) remIG (insert o O_b)
          (S ∪ s)).1.2.2.2.card ≤ (I_rem \ s).card := Finset.card_le_card hr_sub
      have hstep_pos : 1 ≤ I_rem.card - (I_rem \ s).card := by
        have hs1 : 1 ≤ s.card := hs_ne.card_pos
        omega
      have hdiff_split : I_rem.card - (dgaInner J (O_rem.erase o) (I_rem \ s) remIG
          (insert o O_b) (S ∪ s)).1.2.2.2.card =
          (I_rem.card - (I_rem \ s).card) +
            ((I_rem \ s).card - (dgaInner J (O_rem.erase o) (I_rem \ s) remIG
              (insert o O_b) (S ∪ s)).1.2.2.2.card) := by
        have hlt : (I_rem \ s).card ≤ I_rem.card := Finset.card_le_card Finset.sdiff_subset
        omega
      have hO_lt : (dgaInner J (O_rem.erase o) (I_rem \ s) remIG (insert o O_b)
          (S ∪ s)).1.2.2.1.card < O_rem.card := by
        have hsub : (dgaInner J (O_rem.erase o) (I_rem \ s) remIG (insert o O_b)
            (S ∪ s)).1.2.2.1.card ≤ (O_rem.erase o).card := by
          have hsub_gen :
              ∀ m {Or : Finset Order} {Ir : Finset Item} {Ob : Finset Order} {Si : Finset Item},
              Or.card = m → (∑ x ∈ Or, J.toWarehouse.orderArticles x) ≤
                ∑ i ∈ Ir, ({J.toWarehouse.art i} : Multiset Article) →
              (dgaInner J Or Ir remIG Ob Si).1.2.2.1 ⊆ Or := by
            intro m
            induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro Or Ir Ob Si hm hc
              subst hm
              by_cases hcnd : Ob.card < J.maxOrdersPerBatch ∧ Or.Nonempty ∧ Si.card < remIG
              · have hc_e : ∀ x ∈ Or, J.toWarehouse.orderArticles x ≤
                    ∑ i ∈ Ir, ({J.toWarehouse.art i} : Multiset Article) := fun x hx ↦
                  (Finset.single_le_sum (fun _ _ ↦ Multiset.zero_le _) hx).trans hc
                obtain ⟨o₁, s₁, hbo₁, ho₁, hs₁, hm₁⟩ := bestOrder_spec J.toWarehouse hcnd.2.1 hc_e
                rw [dgaInner_step J hcnd hbo₁ ho₁]
                have hc' := cov_erase_sdiff J.toWarehouse.art J.toWarehouse.orderArticles
                  ho₁ hs₁ hm₁ hc
                exact (ihm (Or.erase o₁).card (Finset.card_erase_lt_of_mem ho₁) rfl hc').trans
                  (Finset.erase_subset _ _)
              · rw [dgaInner_of_not J hcnd]
          exact Finset.card_le_card (hsub_gen (O_rem.erase o).card rfl hcov')
        exact lt_of_le_of_lt hsub (Finset.card_erase_lt_of_mem ho_mem)
      rw [hstep]
      dsimp only
      refine ⟨hr_sub.trans Finset.sdiff_subset, hr_disj, ?_, hr_cov, fun _ ↦ ⟨hO_lt, ?_⟩, ?_, ?_⟩
      · omega
      · have hs1 : 1 ≤ s.card := hs_ne.card_pos
        omega
      · rw [hdiff_split, Nat.add_mul]
        exact Nat.add_le_add
          (hbo_le.1.trans (Nat.le_mul_of_pos_left _ hstep_pos)) hr_d
      · rw [hdiff_split, Nat.add_mul]
        refine Nat.add_le_add ?_ hr_s
        have h1 : (bestOrder J.toWarehouse O_rem S I_rem).2.2 + 1 ≤
            Fintype.card Item * (2 * Fintype.card Item + 1) + Fintype.card Item + 1 := by
          omega
        exact h1.trans (Nat.le_mul_of_pos_left _ hstep_pos)
    · rw [dgaInner_of_not J hcond]
      exact ⟨Finset.Subset.refl _, hdisjI, by simp, hcov, fun h ↦ absurd h hcond, by simp, by simp⟩

private lemma dgaOuter_counts_le {Article Zone Order Item : Type*}
    (J : Josabpp Article Zone Order Item) [Fintype Zone] [LinearOrder Zone]
    [LinearOrder Article] [LinearOrder Order] [Fintype Item] [LinearOrder Item]
    (hord : J.toWarehouse.HasNonemptyOrders) :
    ∀ (n : ℕ) {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ},
      O_rem.card = n →
      (∑ o ∈ O_rem, J.toWarehouse.orderArticles o) ≤
        ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article) →
      let out := dgaOuter J O_rem I_rem remIG
      out.2.1 ≤ I_rem.card *
        (Fintype.card Item * (Fintype.card Item * (Fintype.card Item + 1))) ∧
      out.2.2 ≤ I_rem.card *
        (Fintype.card Item * (2 * Fintype.card Item + 3) + 2 * Fintype.card Zone + 4) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro O_rem I_rem remIG hcard hcov
    subst hcard
    by_cases hcond : 0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty
    · have hinner := dgaInner_counts_le J hord O_rem.card (remIG := remIG) (O_b := ∅) (S := ∅)
        rfl hcov (Finset.disjoint_empty_left I_rem)
      dsimp only at hinner
      rcases hinner with ⟨hI_sub, _, hS_card, hcov', hprog, hd_le, hs_le⟩
      simp only [Finset.card_empty, zero_add] at hS_card
      obtain ⟨hO_lt, hI_lt⟩ := hprog ⟨hcond.1, hcond.2.2, by simpa using hcond.2.1⟩
      rw [dgaOuter_step_rec J hcond hO_lt]
      dsimp only
      set inner := dgaInner J O_rem I_rem remIG ∅ ∅
      have hrec := ih inner.1.2.2.1.card hO_lt (remIG := remIG - inner.1.2.1.card) rfl hcov'
      dsimp only at hrec
      have hS_pos : 1 ≤ inner.1.2.1.card := by omega
      have hS_univ : inner.1.2.1.card ≤ Fintype.card Item := Finset.card_le_univ _
      have hp_le : computePicklistsSteps J.toWarehouse inner.1.2.1 ≤
          inner.1.2.1.card * (2 * Fintype.card Zone + Fintype.card Item + 2) := by
        refine (computePicklistsSteps_le J.toWarehouse inner.1.2.1).trans ?_
        have h1 : Fintype.card Zone * (inner.1.2.1.card + 1) ≤
            inner.1.2.1.card * (2 * Fintype.card Zone) := by nlinarith
        have h2 : inner.1.2.1.card * (inner.1.2.1.card + 2) ≤
            inner.1.2.1.card * (Fintype.card Item + 2) := by nlinarith
        linarith
      have hI_split : I_rem.card =
          (I_rem.card - inner.1.2.2.2.card) + inner.1.2.2.2.card := by
        have : inner.1.2.2.2.card ≤ I_rem.card := Finset.card_le_card hI_sub
        omega
      refine ⟨?_, ?_⟩
      · rw [hI_split, Nat.add_mul]
        exact Nat.add_le_add hd_le hrec.1
      · rw [hI_split, Nat.add_mul]
        have hcur :
            inner.2.2 + computePicklistsSteps J.toWarehouse inner.1.2.1 + 1 ≤
              (I_rem.card - inner.1.2.2.2.card) *
                (Fintype.card Item * (2 * Fintype.card Item + 3) +
                  2 * Fintype.card Zone + 4) := by
          rw [hS_card] at hs_le ⊢
          nlinarith
        exact Nat.add_le_add hcur hrec.2
    · rw [dgaOuter_of_not J hcond]
      simp

/-- Non-asymptotic worst-case upper bound on the number of inner-loop `(i, j)` distance
evaluations in `dga J`. -/
theorem dgaDistEvals_le {Article Zone Order Item : Type*}
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (J : Josabpp Article Zone Order Item)
    (hinv : J.toWarehouse.HasSufficientInventory) (hord : J.toWarehouse.HasNonemptyOrders) :
    dgaDistEvals J ≤ (Fintype.card Item) ^ 4 + (Fintype.card Item) ^ 3 := by
  rw [dgaDistEvals_def, dgaRun_def]
  have hout := dgaOuter_counts_le J hord (Finset.univ : Finset Order).card
    (I_rem := Finset.univ) (remIG := J.itemGoal) rfl
    ((Warehouse.hasSufficientInventory_iff J.toWarehouse).mp hinv)
  dsimp only at hout
  have h1 := hout.1
  rw [Finset.card_univ] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- Non-asymptotic worst-case upper bound on total elementary operations `dgaSteps J`. -/
theorem dgaSteps_le {Article Zone Order Item : Type*}
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (J : Josabpp Article Zone Order Item)
    (hinv : J.toWarehouse.HasSufficientInventory) (hord : J.toWarehouse.HasNonemptyOrders) :
    dgaSteps J ≤
      (Fintype.card Item) ^ 4 + 3 * (Fintype.card Item) ^ 3 +
        3 * (Fintype.card Item) ^ 2 + 2 * Fintype.card Item * Fintype.card Zone +
        4 * Fintype.card Item := by
  rw [dgaSteps_def, dgaRun_def]
  have hout := dgaOuter_counts_le J hord (Finset.univ : Finset Order).card
    (I_rem := Finset.univ) (remIG := J.itemGoal) rfl
    ((Warehouse.hasSufficientInventory_iff J.toWarehouse).mp hinv)
  dsimp only at hout
  have hsum := Nat.add_le_add hout.1 hout.2
  rw [Finset.card_univ] at hsum
  refine hsum.trans (le_of_eq ?_)
  ring

/-- Asymptotic worst-case complexity of `DGA`: `O(|I|^3 (|I| + |Z|))`. -/
theorem dgaSteps_isBigO {A Z O I : ℕ → Type*}
    [∀ k, Fintype (Z k)] [∀ k, Fintype (O k)] [∀ k, Fintype (I k)]
    [∀ k, LinearOrder (Z k)] [∀ k, LinearOrder (A k)]
    [∀ k, LinearOrder (O k)] [∀ k, LinearOrder (I k)]
    (J : ∀ k, Josabpp (A k) (Z k) (O k) (I k))
    (hinv : ∀ k, (J k).toWarehouse.HasSufficientInventory)
    (hord : ∀ k, (J k).toWarehouse.HasNonemptyOrders) :
    (fun k ↦ (dgaSteps (J k) : ℝ)) =O[atTop]
      (fun k ↦ (Fintype.card (I k) : ℝ) ^ 3 *
        ((Fintype.card (I k) : ℝ) + (Fintype.card (Z k) : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 11 (Eventually.of_forall fun k ↦ ?_)
  have hle : dgaSteps (J k) ≤
      11 * (Fintype.card (I k) ^ 3 * (Fintype.card (I k) + Fintype.card (Z k))) := by
    refine (dgaSteps_le (J k) (hinv k) (hord k)).trans ?_
    set m := Fintype.card (I k)
    set z := Fintype.card (Z k)
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · have hm1 : m ≤ m ^ 3 := by simpa using Nat.pow_le_pow_right hmpos (by decide : 1 ≤ 3)
      have hm2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hmpos (by decide : 2 ≤ 3)
      have hm3 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hmpos (by decide : 3 ≤ 4)
      have hmz : m * z ≤ m ^ 3 * z := Nat.mul_le_mul_right z hm1
      nlinarith
  have hreal : (dgaSteps (J k) : ℝ) ≤
      11 * ((Fintype.card (I k) : ℝ) ^ 3 *
        ((Fintype.card (I k) : ℝ) + (Fintype.card (Z k) : ℝ))) := by
    exact_mod_cast hle
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact hreal

/-- Whenever zone count satisfies `|Z| ≤ c * |I|`, `DGA` runs in `O(|I|^4)` steps. -/
theorem dgaSteps_isBigO_pow_four {A Z O I : ℕ → Type*}
    [∀ k, Fintype (Z k)] [∀ k, Fintype (O k)] [∀ k, Fintype (I k)]
    [∀ k, LinearOrder (Z k)] [∀ k, LinearOrder (A k)]
    [∀ k, LinearOrder (O k)] [∀ k, LinearOrder (I k)]
    (J : ∀ k, Josabpp (A k) (Z k) (O k) (I k))
    (hinv : ∀ k, (J k).toWarehouse.HasSufficientInventory)
    (hord : ∀ k, (J k).toWarehouse.HasNonemptyOrders)
    {c : ℕ} (hz : ∀ k, Fintype.card (Z k) ≤ c * Fintype.card (I k)) :
    (fun k ↦ (dgaSteps (J k) : ℝ)) =O[atTop] (fun k ↦ (Fintype.card (I k) : ℝ) ^ 4) := by
  refine Asymptotics.IsBigO.of_bound ((11 : ℝ) + 2 * (c : ℝ)) (Eventually.of_forall fun k ↦ ?_)
  have hle : dgaSteps (J k) ≤ (11 + 2 * c) * Fintype.card (I k) ^ 4 := by
    refine (dgaSteps_le (J k) (hinv k) (hord k)).trans ?_
    set m := Fintype.card (I k)
    have hzk := hz k
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · have hm1 : m ≤ m ^ 4 := by simpa using Nat.pow_le_pow_right hmpos (by decide : 1 ≤ 4)
      have hm2 : m ^ 2 ≤ m ^ 4 := Nat.pow_le_pow_right hmpos (by decide : 2 ≤ 4)
      have hm3 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hmpos (by decide : 3 ≤ 4)
      have hmz : m * Fintype.card (Z k) ≤ c * m ^ 4 := by
        calc m * Fintype.card (Z k) ≤ m * (c * m) := Nat.mul_le_mul_left m hzk
        _ = c * m ^ 2 := by ring
        _ ≤ c * m ^ 4 := Nat.mul_le_mul_left c hm2
      nlinarith
  have hreal : (dgaSteps (J k) : ℝ) ≤ (11 + 2 * (c : ℝ)) * (Fintype.card (I k) : ℝ) ^ 4 := by
    exact_mod_cast hle
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact hreal

end DGAUpperBounds

/-! ### Unified worst-case upper bounds for `rdgaGreedy` and `rdgaFast` -/

section RDGAUpperBounds

private lemma selBatchInner_counts_le {Article Zone Order Item : Type*}
    (J : Josabpp Article Zone Order Item) [DecidableEq Order] [DecidableEq Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    (K₁ K₂ : ℕ)
    (halloc : ∀ {S avail : Finset Item} {o : Order},
      J.toWarehouse.orderArticles o ≤ ∑ i ∈ avail, ({J.toWarehouse.art i} : Multiset Article) →
      ∃ s, (alloc S avail o).1 = some s ∧ s ⊆ avail ∧
        ∑ i ∈ s, ({J.toWarehouse.art i} : Multiset Article) = J.toWarehouse.orderArticles o ∧
        (alloc S avail o).2.1 ≤ s.card * K₁ ∧ (alloc S avail o).2.2 ≤ s.card * K₂)
    (hord : J.toWarehouse.HasNonemptyOrders) :
    ∀ (n : ℕ) {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
      {O_b : Finset Order} {S : Finset Item},
      O_rem.card = n →
      (∑ o ∈ O_rem, J.toWarehouse.orderArticles o) ≤
        ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article) →
      Disjoint S I_rem →
      let inner := selBatchInner J sel alloc O_rem I_rem remIG O_b S
      let S' := inner.1.2.1
      let O_rem' := inner.1.2.2.1
      let I_rem' := inner.1.2.2.2
      I_rem' ⊆ I_rem ∧
      Disjoint S' I_rem' ∧
      S.card + (I_rem.card - I_rem'.card) = S'.card ∧
      (∑ o ∈ O_rem', J.toWarehouse.orderArticles o) ≤
        ∑ i ∈ I_rem', ({J.toWarehouse.art i} : Multiset Article) ∧
      (O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG →
        O_rem'.card < O_rem.card ∧ I_rem'.card < I_rem.card) ∧
      inner.2.1 ≤ (I_rem.card - I_rem'.card) * K₁ ∧
      inner.2.2 ≤ (I_rem.card - I_rem'.card) * (K₂ + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro O_rem I_rem remIG O_b S hcard hcov hdisjI
    subst hcard
    by_cases hcond : O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG
    · set o := (sel O_rem hcond.2.1).1
      have ho_mem : o ∈ O_rem := (sel O_rem hcond.2.1).2
      have hcov_o : J.toWarehouse.orderArticles o ≤
          ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article) :=
        (Finset.single_le_sum (fun _ _ ↦ Multiset.zero_le _) ho_mem).trans hcov
      obtain ⟨s, hal, hs_sub, hmult_s, hK₁, hK₂⟩ := halloc hcov_o
      have hstep := selBatchInner_step J sel alloc hcond hal
      have hcov' := cov_erase_sdiff J.toWarehouse.art J.toWarehouse.orderArticles
        ho_mem hs_sub hmult_s hcov
      have hdisjI' := disjoint_union_sdiff (s := s) hdisjI
      have hrec := ih (O_rem.erase o).card (Finset.card_erase_lt_of_mem ho_mem)
        (O_rem := O_rem.erase o) (I_rem := I_rem \ s) (remIG := remIG)
        (O_b := insert o O_b) (S := S ∪ s) rfl hcov' hdisjI'
      dsimp only at hrec ⊢
      rcases hrec with ⟨hr_sub, hr_disj, hr_sum, hr_cov, _, hr_d, hr_s⟩
      have hs_ne : s.Nonempty := by
        by_contra hs_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
        subst hs_empty
        simp only [Finset.sum_empty] at hmult_s
        exact ((Warehouse.hasNonemptyOrders_iff J.toWarehouse).mp hord o) hmult_s.symm
      have hcard_sdiff : (I_rem \ s).card + s.card = I_rem.card := by
        rw [Finset.card_sdiff_of_subset hs_sub]
        exact Nat.sub_add_cancel (Finset.card_le_card hs_sub)
      have hS_disj_s : Disjoint S s := Finset.disjoint_of_subset_right hs_sub hdisjI
      have hcard_Ss : (S ∪ s).card = S.card + s.card := Finset.card_union_of_disjoint hS_disj_s
      have hrec_I_le : (selBatchInner J sel alloc (O_rem.erase o) (I_rem \ s) remIG
          (insert o O_b) (S ∪ s)).1.2.2.2.card ≤ (I_rem \ s).card := Finset.card_le_card hr_sub
      have hs_eq_diff : s.card = I_rem.card - (I_rem \ s).card := by omega
      have hdiff_split : I_rem.card - (selBatchInner J sel alloc (O_rem.erase o) (I_rem \ s)
          remIG (insert o O_b) (S ∪ s)).1.2.2.2.card =
          s.card + ((I_rem \ s).card - (selBatchInner J sel alloc (O_rem.erase o) (I_rem \ s)
            remIG (insert o O_b) (S ∪ s)).1.2.2.2.card) := by
        have hlt : (I_rem \ s).card ≤ I_rem.card := Finset.card_le_card Finset.sdiff_subset
        omega
      have hO_lt : (selBatchInner J sel alloc (O_rem.erase o) (I_rem \ s) remIG (insert o O_b)
          (S ∪ s)).1.2.2.1.card < O_rem.card := by
        have hsub : (selBatchInner J sel alloc (O_rem.erase o) (I_rem \ s) remIG (insert o O_b)
            (S ∪ s)).1.2.2.1.card ≤ (O_rem.erase o).card := by
          have hsub_gen :
              ∀ m {Or : Finset Order} {Ir : Finset Item} {Ob : Finset Order} {Si : Finset Item},
              Or.card = m → (∑ x ∈ Or, J.toWarehouse.orderArticles x) ≤
                ∑ i ∈ Ir, ({J.toWarehouse.art i} : Multiset Article) →
              (selBatchInner J sel alloc Or Ir remIG Ob Si).1.2.2.1 ⊆ Or := by
            intro m
            induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro Or Ir Ob Si hm hc
              subst hm
              by_cases hcnd : Ob.card < J.maxOrdersPerBatch ∧ Or.Nonempty ∧ Si.card < remIG
              · set o₁ := (sel Or hcnd.2.1).1
                have ho₁ : o₁ ∈ Or := (sel Or hcnd.2.1).2
                have hc_o₁ := (Finset.single_le_sum (fun _ _ ↦ Multiset.zero_le _) ho₁).trans hc
                obtain ⟨s₁, hal₁, hs₁, hm₁, _⟩ := halloc hc_o₁
                rw [selBatchInner_step J sel alloc hcnd hal₁]
                have hc' := cov_erase_sdiff J.toWarehouse.art J.toWarehouse.orderArticles
                  ho₁ hs₁ hm₁ hc
                exact (ihm (Or.erase o₁).card (Finset.card_erase_lt_of_mem ho₁) rfl hc').trans
                  (Finset.erase_subset _ _)
              · rw [selBatchInner_of_not J sel alloc hcnd]
          exact Finset.card_le_card (hsub_gen (O_rem.erase o).card rfl hcov')
        exact lt_of_le_of_lt hsub (Finset.card_erase_lt_of_mem ho_mem)
      rw [hstep]
      dsimp only [o] at *
      refine ⟨hr_sub.trans Finset.sdiff_subset, hr_disj, ?_, hr_cov, fun _ ↦ ⟨hO_lt, ?_⟩, ?_, ?_⟩
      · omega
      · have hs1 : 1 ≤ s.card := hs_ne.card_pos
        omega
      · rw [hdiff_split, Nat.add_mul]
        exact Nat.add_le_add hK₁ hr_d
      · rw [hdiff_split, Nat.add_mul]
        have hs1 : 1 ≤ s.card := hs_ne.card_pos
        have hstep_s : (alloc S I_rem (sel O_rem hcond.2.1).1).2.2 + 1 ≤ s.card * (K₂ + 1) := by
          calc (alloc S I_rem (sel O_rem hcond.2.1).1).2.2 + 1 ≤ s.card * K₂ + s.card :=
            Nat.add_le_add hK₂ hs1
          _ = s.card * (K₂ + 1) := by ring
        exact Nat.add_le_add hstep_s hr_s
    · rw [selBatchInner_of_not J sel alloc hcond]
      exact ⟨Finset.Subset.refl _, hdisjI, by simp, hcov, fun h ↦ absurd h hcond, by simp, by simp⟩

private lemma selBatchOuter_counts_le {Article Zone Order Item : Type*}
    (J : Josabpp Article Zone Order Item) [Fintype Zone] [LinearOrder Zone]
    [DecidableEq Order] [Fintype Item] [LinearOrder Item]
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    (K₁ K₂ : ℕ)
    (halloc : ∀ {S avail : Finset Item} {o : Order},
      J.toWarehouse.orderArticles o ≤ ∑ i ∈ avail, ({J.toWarehouse.art i} : Multiset Article) →
      ∃ s, (alloc S avail o).1 = some s ∧ s ⊆ avail ∧
        ∑ i ∈ s, ({J.toWarehouse.art i} : Multiset Article) = J.toWarehouse.orderArticles o ∧
        (alloc S avail o).2.1 ≤ s.card * K₁ ∧ (alloc S avail o).2.2 ≤ s.card * K₂)
    (hord : J.toWarehouse.HasNonemptyOrders) :
    ∀ (n : ℕ) {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ},
      O_rem.card = n →
      (∑ o ∈ O_rem, J.toWarehouse.orderArticles o) ≤
        ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article) →
      let out := selBatchOuter J sel alloc O_rem I_rem remIG
      out.2.1 ≤ I_rem.card * K₁ ∧
      out.2.2 ≤ I_rem.card * (K₂ + Fintype.card Item + 2 * Fintype.card Zone + 4) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro O_rem I_rem remIG hcard hcov
    subst hcard
    by_cases hcond : 0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty
    · have hinner := selBatchInner_counts_le J sel alloc K₁ K₂ halloc hord O_rem.card
        (remIG := remIG) (O_b := ∅) (S := ∅) rfl hcov (Finset.disjoint_empty_left I_rem)
      dsimp only at hinner
      rcases hinner with ⟨hI_sub, _, hS_card, hcov', hprog, hd_le, hs_le⟩
      simp only [Finset.card_empty, zero_add] at hS_card
      obtain ⟨hO_lt, hI_lt⟩ := hprog ⟨hcond.1, hcond.2.2, by simpa using hcond.2.1⟩
      rw [selBatchOuter_step_rec J sel alloc hcond hO_lt]
      dsimp only
      set inner := selBatchInner J sel alloc O_rem I_rem remIG ∅ ∅
      have hrec := ih inner.1.2.2.1.card hO_lt (remIG := remIG - inner.1.2.1.card) rfl hcov'
      dsimp only at hrec
      have hS_pos : 1 ≤ inner.1.2.1.card := by omega
      have hS_univ : inner.1.2.1.card ≤ Fintype.card Item := Finset.card_le_univ _
      have hp_le : computePicklistsSteps J.toWarehouse inner.1.2.1 ≤
          inner.1.2.1.card * (2 * Fintype.card Zone + Fintype.card Item + 2) := by
        refine (computePicklistsSteps_le J.toWarehouse inner.1.2.1).trans ?_
        have h1 : Fintype.card Zone * (inner.1.2.1.card + 1) ≤
            inner.1.2.1.card * (2 * Fintype.card Zone) := by nlinarith
        have h2 : inner.1.2.1.card * (inner.1.2.1.card + 2) ≤
            inner.1.2.1.card * (Fintype.card Item + 2) := by nlinarith
        linarith
      have hI_split : I_rem.card =
          (I_rem.card - inner.1.2.2.2.card) + inner.1.2.2.2.card := by
        have : inner.1.2.2.2.card ≤ I_rem.card := Finset.card_le_card hI_sub
        omega
      refine ⟨?_, ?_⟩
      · rw [hI_split, Nat.add_mul]
        exact Nat.add_le_add hd_le hrec.1
      · rw [hI_split, Nat.add_mul]
        have hcur :
            inner.2.2 + computePicklistsSteps J.toWarehouse inner.1.2.1 + 1 ≤
              (I_rem.card - inner.1.2.2.2.card) *
                (K₂ + Fintype.card Item + 2 * Fintype.card Zone + 4) := by
          rw [hS_card] at hs_le ⊢
          nlinarith
        exact Nat.add_le_add hcur hrec.2
    · rw [selBatchOuter_of_not J sel alloc hcond]
      simp

private lemma rdgaGreedyAlloc_counts_le {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) [DecidableEq Zone] [LinearOrder Article]
    [Fintype Item] [LinearOrder Item] {S avail : Finset Item} {o : Order}
    (hcov : W.orderArticles o ≤ ∑ i ∈ avail, ({W.art i} : Multiset Article)) :
    ∃ s, (rdgaGreedyAlloc W S avail o).1 = some s ∧ s ⊆ avail ∧
      ∑ i ∈ s, ({W.art i} : Multiset Article) = W.orderArticles o ∧
      (rdgaGreedyAlloc W S avail o).2.1 ≤
        s.card * (Fintype.card Item * (Fintype.card Item + 1)) ∧
      (rdgaGreedyAlloc W S avail o).2.2 ≤ s.card * (2 * Fintype.card Item + 1) := by
  have ho : (((W.orderArticles o).sort (· ≤ ·) : List Article) : Multiset Article) ≤
      ∑ i ∈ avail \ ∅, ({W.art i} : Multiset Article) := by
    rw [Finset.sdiff_empty, Multiset.sort_eq]; exact hcov
  obtain ⟨s, d, halloc, _, hs_avail, hmult, _⟩ :=
    allocOrderItems_spec W (Finset.empty_subset avail) ho le_rfl
  rw [Finset.sum_empty, zero_add, Multiset.sort_eq] at hmult
  have hscard : ((W.orderArticles o).sort (· ≤ ·)).length = s.card := by
    have := congrArg Multiset.card hmult
    rw [card_multiset_sum_eq] at this
    simpa [Multiset.coe_card, Multiset.sort_eq] using this.symm
  have hc := allocOrderItems_counts_le W S avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0
  rw [hscard] at hc
  refine ⟨s, ?_, hs_avail, hmult, ?_, ?_⟩
  · rw [rdgaGreedyAlloc_def]; dsimp only; rw [halloc]; rfl
  · simpa [rdgaGreedyAlloc_def] using hc.1
  · simpa [rdgaGreedyAlloc_def] using hc.2

private lemma fastAllocOrderItems_counts_le {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) [DecidableEq Article] [Fintype Item] [LinearOrder Item]
    (avail : Finset Item) :
    ∀ (as : List Article) (s : Finset Item) (d : ℝ),
      (fastAllocOrderItems W avail as s d).2.1 ≤ as.length * Fintype.card Item ∧
      (fastAllocOrderItems W avail as s d).2.2 ≤ as.length * (Fintype.card Item + 1)
  | [], s, d => by simp
  | a :: as, s, d => by
    rw [fastAllocOrderItems_cons]
    dsimp only
    have heval : (fastItemForArticle W s avail a).2 ≤ Fintype.card Item :=
      (fastItemForArticle_evalCount_le W s avail a).trans (Finset.card_le_univ _)
    have hscan : avail.card + 1 ≤ Fintype.card Item + 1 :=
      Nat.add_le_add_right (Finset.card_le_univ _) 1
    cases hstep : (fastItemForArticle W s avail a).1 with
    | none =>
      simp only [List.length_cons]
      exact ⟨heval.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
        hscan.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
    | some val =>
      rcases val with ⟨d', i'⟩
      have hrec := fastAllocOrderItems_counts_le W avail as (insert i' s) (d + d')
      rw [List.length_cons, Nat.add_mul, one_mul, Nat.add_mul, one_mul]
      exact ⟨(Nat.add_le_add heval hrec.1).trans (le_of_eq (Nat.add_comm _ _)),
        (Nat.add_le_add hscan hrec.2).trans (le_of_eq (Nat.add_comm _ _))⟩

private lemma rdgaFastAlloc_counts_le {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) [LinearOrder Article] [Fintype Item] [LinearOrder Item]
    {S avail : Finset Item} {o : Order}
    (hcov : W.orderArticles o ≤ ∑ i ∈ avail, ({W.art i} : Multiset Article)) :
    ∃ s, (rdgaFastAlloc W S avail o).1 = some s ∧ s ⊆ avail ∧
      ∑ i ∈ s, ({W.art i} : Multiset Article) = W.orderArticles o ∧
      (rdgaFastAlloc W S avail o).2.1 ≤ s.card * Fintype.card Item ∧
      (rdgaFastAlloc W S avail o).2.2 ≤ s.card * (Fintype.card Item + 1) := by
  have ho : (((W.orderArticles o).sort (· ≤ ·) : List Article) : Multiset Article) ≤
      ∑ i ∈ avail \ ∅, ({W.art i} : Multiset Article) := by
    rw [Finset.sdiff_empty, Multiset.sort_eq]; exact hcov
  obtain ⟨s, d, halloc, _, hs_avail, hmult, _⟩ :=
    fastAllocOrderItems_spec W (Finset.empty_subset avail) ho le_rfl
  rw [Finset.sum_empty, zero_add, Multiset.sort_eq] at hmult
  have hscard : ((W.orderArticles o).sort (· ≤ ·)).length = s.card := by
    have := congrArg Multiset.card hmult
    rw [card_multiset_sum_eq] at this
    simpa [Multiset.coe_card, Multiset.sort_eq] using this.symm
  have hc := fastAllocOrderItems_counts_le W avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0
  rw [hscard] at hc
  refine ⟨s, ?_, hs_avail, hmult, ?_, ?_⟩
  · rw [rdgaFastAlloc_def]; dsimp only; rw [halloc]; rfl
  · simpa [rdgaFastAlloc_def] using hc.1
  · simpa [rdgaFastAlloc_def] using hc.2

private lemma selBatchRun_counts_le {Article Zone Order Item : Type*}
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [DecidableEq Order] [LinearOrder Item]
    (J : Josabpp Article Zone Order Item)
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (alloc : Finset Item → Finset Item → Order → Option (Finset Item) × ℕ × ℕ)
    (K₁ K₂ : ℕ)
    (halloc : ∀ {S avail : Finset Item} {o : Order},
      J.toWarehouse.orderArticles o ≤ ∑ i ∈ avail, ({J.toWarehouse.art i} : Multiset Article) →
      ∃ s, (alloc S avail o).1 = some s ∧ s ⊆ avail ∧
        ∑ i ∈ s, ({J.toWarehouse.art i} : Multiset Article) = J.toWarehouse.orderArticles o ∧
        (alloc S avail o).2.1 ≤ s.card * K₁ ∧ (alloc S avail o).2.2 ≤ s.card * K₂)
    (hinv : J.toWarehouse.HasSufficientInventory) (hord : J.toWarehouse.HasNonemptyOrders) :
    (selBatchRun J sel alloc).2.1 ≤ Fintype.card Item * K₁ ∧
      (selBatchRun J sel alloc).2.1 + (selBatchRun J sel alloc).2.2 ≤
        Fintype.card Item * K₁ +
          Fintype.card Item * (K₂ + Fintype.card Item + 2 * Fintype.card Zone + 4) := by
  rw [selBatchRun_def]
  have hout := selBatchOuter_counts_le J sel alloc K₁ K₂ halloc hord
    (Finset.univ : Finset Order).card (I_rem := Finset.univ) (remIG := J.itemGoal) rfl
    ((Warehouse.hasSufficientInventory_iff J.toWarehouse).mp hinv)
  dsimp only at hout
  rw [Finset.card_univ] at hout
  exact ⟨hout.1, Nat.add_le_add hout.1 hout.2⟩

/-- Non-asymptotic worst-case upper bound on distance evaluations in `rdgaGreedy J sel`. -/
theorem rdgaGreedyDistEvals_le {Article Zone Order Item : Type*}
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (J : Josabpp Article Zone Order Item)
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (hinv : J.toWarehouse.HasSufficientInventory) (hord : J.toWarehouse.HasNonemptyOrders) :
    rdgaGreedyDistEvals J sel ≤ (Fintype.card Item) ^ 3 + (Fintype.card Item) ^ 2 := by
  rw [rdgaGreedyDistEvals_def, rdgaGreedyRun_def]
  have h := (selBatchRun_counts_le J sel (rdgaGreedyAlloc J.toWarehouse)
    (Fintype.card Item * (Fintype.card Item + 1)) (2 * Fintype.card Item + 1)
    (fun hcov ↦ rdgaGreedyAlloc_counts_le J.toWarehouse hcov) hinv hord).1
  refine h.trans (le_of_eq (by ring))

/-- Non-asymptotic worst-case upper bound on total elementary operations in `rdgaGreedy J sel`. -/
theorem rdgaGreedySteps_le {Article Zone Order Item : Type*}
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (J : Josabpp Article Zone Order Item)
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (hinv : J.toWarehouse.HasSufficientInventory) (hord : J.toWarehouse.HasNonemptyOrders) :
    rdgaGreedySteps J sel ≤
      (Fintype.card Item) ^ 3 + 4 * (Fintype.card Item) ^ 2 +
        2 * Fintype.card Item * Fintype.card Zone + 5 * Fintype.card Item := by
  rw [rdgaGreedySteps_def, rdgaGreedyRun_def]
  have h := (selBatchRun_counts_le J sel (rdgaGreedyAlloc J.toWarehouse)
    (Fintype.card Item * (Fintype.card Item + 1)) (2 * Fintype.card Item + 1)
    (fun hcov ↦ rdgaGreedyAlloc_counts_le J.toWarehouse hcov) hinv hord).2
  refine h.trans (le_of_eq (by ring))

/-- Asymptotic worst-case complexity of `rdgaGreedy`: `O(|I|^2 (|I| + |Z|))`. -/
theorem rdgaGreedySteps_isBigO {A Z O I : ℕ → Type*}
    [∀ k, Fintype (Z k)] [∀ k, Fintype (O k)] [∀ k, Fintype (I k)]
    [∀ k, LinearOrder (Z k)] [∀ k, LinearOrder (A k)]
    [∀ k, DecidableEq (O k)] [∀ k, LinearOrder (I k)]
    (J : ∀ k, Josabpp (A k) (Z k) (O k) (I k))
    (sel : ∀ k, (Oset : Finset (O k)) → Oset.Nonempty → {o : O k // o ∈ Oset})
    (hinv : ∀ k, (J k).toWarehouse.HasSufficientInventory)
    (hord : ∀ k, (J k).toWarehouse.HasNonemptyOrders) :
    (fun k ↦ (rdgaGreedySteps (J k) (sel k) : ℝ)) =O[atTop]
      (fun k ↦ (Fintype.card (I k) : ℝ) ^ 2 *
        ((Fintype.card (I k) : ℝ) + (Fintype.card (Z k) : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 10 (Eventually.of_forall fun k ↦ ?_)
  have hle : rdgaGreedySteps (J k) (sel k) ≤
      10 * (Fintype.card (I k) ^ 2 * (Fintype.card (I k) + Fintype.card (Z k))) := by
    refine (rdgaGreedySteps_le (J k) (sel k) (hinv k) (hord k)).trans ?_
    set m := Fintype.card (I k)
    set z := Fintype.card (Z k)
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · have hm1 : m ≤ m ^ 3 := by simpa using Nat.pow_le_pow_right hmpos (by decide : 1 ≤ 3)
      have hm2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hmpos (by decide : 2 ≤ 3)
      have hmz : m * z ≤ m ^ 2 * z := by nlinarith
      nlinarith
  have hreal : (rdgaGreedySteps (J k) (sel k) : ℝ) ≤
      10 * ((Fintype.card (I k) : ℝ) ^ 2 *
        ((Fintype.card (I k) : ℝ) + (Fintype.card (Z k) : ℝ))) := by
    exact_mod_cast hle
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact hreal

/-- Whenever `|Z| ≤ c * |I|`, `rdgaGreedy` runs in `O(|I|^3)` steps. -/
theorem rdgaGreedySteps_isBigO_pow_three {A Z O I : ℕ → Type*}
    [∀ k, Fintype (Z k)] [∀ k, Fintype (O k)] [∀ k, Fintype (I k)]
    [∀ k, LinearOrder (Z k)] [∀ k, LinearOrder (A k)]
    [∀ k, DecidableEq (O k)] [∀ k, LinearOrder (I k)]
    (J : ∀ k, Josabpp (A k) (Z k) (O k) (I k))
    (sel : ∀ k, (Oset : Finset (O k)) → Oset.Nonempty → {o : O k // o ∈ Oset})
    (hinv : ∀ k, (J k).toWarehouse.HasSufficientInventory)
    (hord : ∀ k, (J k).toWarehouse.HasNonemptyOrders)
    {c : ℕ} (hz : ∀ k, Fintype.card (Z k) ≤ c * Fintype.card (I k)) :
    (fun k ↦ (rdgaGreedySteps (J k) (sel k) : ℝ)) =O[atTop]
      (fun k ↦ (Fintype.card (I k) : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound ((10 : ℝ) + 2 * (c : ℝ)) (Eventually.of_forall fun k ↦ ?_)
  have hle : rdgaGreedySteps (J k) (sel k) ≤ (10 + 2 * c) * Fintype.card (I k) ^ 3 := by
    refine (rdgaGreedySteps_le (J k) (sel k) (hinv k) (hord k)).trans ?_
    set m := Fintype.card (I k)
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · have hm1 : m ≤ m ^ 3 := by simpa using Nat.pow_le_pow_right hmpos (by decide : 1 ≤ 3)
      have hm2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hmpos (by decide : 2 ≤ 3)
      have hmz : m * Fintype.card (Z k) ≤ c * m ^ 3 := by
        calc m * Fintype.card (Z k) ≤ m * (c * m) := Nat.mul_le_mul_left m (hz k)
        _ = c * m ^ 2 := by ring
        _ ≤ c * m ^ 3 := Nat.mul_le_mul_left c hm2
      nlinarith
  have hreal : (rdgaGreedySteps (J k) (sel k) : ℝ) ≤
      (10 + 2 * (c : ℝ)) * (Fintype.card (I k) : ℝ) ^ 3 := by
    exact_mod_cast hle
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact hreal

/-- Non-asymptotic worst-case upper bound on distance evaluations in `rdgaFast J sel`. -/
theorem rdgaFastDistEvals_le {Article Zone Order Item : Type*}
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (J : Josabpp Article Zone Order Item)
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (hinv : J.toWarehouse.HasSufficientInventory) (hord : J.toWarehouse.HasNonemptyOrders) :
    rdgaFastDistEvals J sel ≤ (Fintype.card Item) ^ 2 := by
  rw [rdgaFastDistEvals_def, rdgaFastRun_def]
  have h := (selBatchRun_counts_le J sel (rdgaFastAlloc J.toWarehouse)
    (Fintype.card Item) (Fintype.card Item + 1)
    (fun hcov ↦ rdgaFastAlloc_counts_le J.toWarehouse hcov) hinv hord).1
  refine h.trans (le_of_eq (by ring))

/-- Non-asymptotic worst-case upper bound on total elementary operations in `rdgaFast J sel`. -/
theorem rdgaFastSteps_le {Article Zone Order Item : Type*}
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [DecidableEq Order] [LinearOrder Item]
    (J : Josabpp Article Zone Order Item)
    (sel : (O : Finset Order) → O.Nonempty → {o : Order // o ∈ O})
    (hinv : J.toWarehouse.HasSufficientInventory) (hord : J.toWarehouse.HasNonemptyOrders) :
    rdgaFastSteps J sel ≤
      3 * (Fintype.card Item) ^ 2 + 2 * Fintype.card Item * Fintype.card Zone +
        5 * Fintype.card Item := by
  rw [rdgaFastSteps_def, rdgaFastRun_def]
  have h := (selBatchRun_counts_le J sel (rdgaFastAlloc J.toWarehouse)
    (Fintype.card Item) (Fintype.card Item + 1)
    (fun hcov ↦ rdgaFastAlloc_counts_le J.toWarehouse hcov) hinv hord).2
  refine h.trans (le_of_eq (by ring))

/-- Asymptotic worst-case complexity of `rdgaFast`: `O(|I| (|I| + |Z|))`. -/
theorem rdgaFastSteps_isBigO {A Z O I : ℕ → Type*}
    [∀ k, Fintype (Z k)] [∀ k, Fintype (O k)] [∀ k, Fintype (I k)]
    [∀ k, LinearOrder (Z k)] [∀ k, LinearOrder (A k)]
    [∀ k, DecidableEq (O k)] [∀ k, LinearOrder (I k)]
    (J : ∀ k, Josabpp (A k) (Z k) (O k) (I k))
    (sel : ∀ k, (Oset : Finset (O k)) → Oset.Nonempty → {o : O k // o ∈ Oset})
    (hinv : ∀ k, (J k).toWarehouse.HasSufficientInventory)
    (hord : ∀ k, (J k).toWarehouse.HasNonemptyOrders) :
    (fun k ↦ (rdgaFastSteps (J k) (sel k) : ℝ)) =O[atTop]
      (fun k ↦ (Fintype.card (I k) : ℝ) *
        ((Fintype.card (I k) : ℝ) + (Fintype.card (Z k) : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 8 (Eventually.of_forall fun k ↦ ?_)
  have hle : rdgaFastSteps (J k) (sel k) ≤
      8 * (Fintype.card (I k) * (Fintype.card (I k) + Fintype.card (Z k))) := by
    refine (rdgaFastSteps_le (J k) (sel k) (hinv k) (hord k)).trans ?_
    set m := Fintype.card (I k)
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · have hm1 : m ≤ m ^ 2 := by nlinarith
      nlinarith
  have hreal : (rdgaFastSteps (J k) (sel k) : ℝ) ≤
      8 * ((Fintype.card (I k) : ℝ) *
        ((Fintype.card (I k) : ℝ) + (Fintype.card (Z k) : ℝ))) := by
    exact_mod_cast hle
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact hreal

/-- Whenever `|Z| ≤ c * |I|`, `rdgaFast` runs in `O(|I|^2)` steps, providing a quadratic-time
depot-nearest variant of RDGA. -/
theorem rdgaFastSteps_isBigO_pow_two {A Z O I : ℕ → Type*}
    [∀ k, Fintype (Z k)] [∀ k, Fintype (O k)] [∀ k, Fintype (I k)]
    [∀ k, LinearOrder (Z k)] [∀ k, LinearOrder (A k)]
    [∀ k, DecidableEq (O k)] [∀ k, LinearOrder (I k)]
    (J : ∀ k, Josabpp (A k) (Z k) (O k) (I k))
    (sel : ∀ k, (Oset : Finset (O k)) → Oset.Nonempty → {o : O k // o ∈ Oset})
    (hinv : ∀ k, (J k).toWarehouse.HasSufficientInventory)
    (hord : ∀ k, (J k).toWarehouse.HasNonemptyOrders)
    {c : ℕ} (hz : ∀ k, Fintype.card (Z k) ≤ c * Fintype.card (I k)) :
    (fun k ↦ (rdgaFastSteps (J k) (sel k) : ℝ)) =O[atTop]
      (fun k ↦ (Fintype.card (I k) : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound ((8 : ℝ) + 2 * (c : ℝ)) (Eventually.of_forall fun k ↦ ?_)
  have hle : rdgaFastSteps (J k) (sel k) ≤ (8 + 2 * c) * Fintype.card (I k) ^ 2 := by
    refine (rdgaFastSteps_le (J k) (sel k) (hinv k) (hord k)).trans ?_
    set m := Fintype.card (I k)
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · have hm1 : m ≤ m ^ 2 := by nlinarith
      have hmz : m * Fintype.card (Z k) ≤ c * m ^ 2 := by
        calc m * Fintype.card (Z k) ≤ m * (c * m) := Nat.mul_le_mul_left m (hz k)
        _ = c * m ^ 2 := by ring
      nlinarith
  have hreal : (rdgaFastSteps (J k) (sel k) : ℝ) ≤
      (8 + 2 * (c : ℝ)) * (Fintype.card (I k) : ℝ) ^ 2 := by
    exact_mod_cast hle
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact hreal

end RDGAUpperBounds

/-! ### Explicit `Ω(n^4)` and `Ω(n^3)` lower-bound family (`gridCounterexample`) -/

section LowerBoundFamily

/-- Single-zone three-cross-aisle JOSABPP family of size `n` (`n` single-item orders requesting
article `0`, `n` items placed at distinct racks `(1, 1), …, (n, 1)` on aisle `1`, `itemGoal = n`,
`picklistVol = 1`, `maxOrdersPerBatch = n`). -/
def gridCounterexample (n : ℕ) : Josabpp (Fin 1) (Fin 1) (Fin n) (Fin n) where
  toWarehouse := threeCrossAisleWarehouse 0 50 100
    (fun _ ↦ ⟨1, zero_lt_one⟩)
    (fun _ ↦ {0})
    (fun _ ↦ 0)
    (fun i ↦ ⟨0, (i.1 : ℤ) + 1, 1⟩)
  itemGoal := n
  picklistVol := ⟨1, zero_lt_one⟩
  maxOrdersPerBatch := n

/-- `gridCounterexample n` satisfies `HasSufficientInventory`. -/
theorem gridCounterexample_hasSufficientInventory (n : ℕ) :
    (gridCounterexample n).toWarehouse.HasSufficientInventory := by
  rw [Warehouse.hasSufficientInventory_iff]
  simp [gridCounterexample]

/-- `gridCounterexample n` satisfies `HasNonemptyOrders`. -/
theorem gridCounterexample_hasNonemptyOrders (n : ℕ) :
    (gridCounterexample n).toWarehouse.HasNonemptyOrders := by
  rw [Warehouse.hasNonemptyOrders_iff]
  intro o
  simp [gridCounterexample]

/-- `gridCounterexample n` satisfies `IsMetricZoneDist`. -/
theorem gridCounterexample_isMetricZoneDist (n : ℕ) :
    (gridCounterexample n).toWarehouse.IsMetricZoneDist := by
  dsimp only [gridCounterexample]
  exact threeCrossAisleWarehouse_isMetricZoneDist 0 50 100 _ _ _ _

/-- Every article in `gridCounterexample n` satisfies `volVal a ≤ picklistVolVal`. -/
theorem gridCounterexample_vol_le (n : ℕ) (a : Fin 1) :
    (gridCounterexample n).toWarehouse.volVal a ≤ (gridCounterexample n).picklistVolVal := by
  rw [Warehouse.volVal_def, Josabpp.picklistVolVal_def]
  simp [gridCounterexample]

/-- `gridCounterexample n` satisfies `itemGoal ≤ ∑ o, (orderArticles o).card`. -/
theorem gridCounterexample_goal_le (n : ℕ) :
    (gridCounterexample n).itemGoal ≤
      (∑ o : Fin n, (gridCounterexample n).toWarehouse.orderArticles o).card := by
  simp [gridCounterexample]

/-- `gridCounterexample n` has `itemGoal = n` and `maxOrdersPerBatch = n`. -/
theorem gridCounterexample_params (n : ℕ) :
    (gridCounterexample n).itemGoal = n ∧ (gridCounterexample n).maxOrdersPerBatch = n :=
  ⟨rfl, rfl⟩

private lemma gridCounterexample_coords_inj (n : ℕ) :
    Function.Injective (gridCounterexample n).toWarehouse.coords := by
  intro i j hij
  rw [Warehouse.coords_def, Warehouse.coords_def] at hij
  dsimp only [gridCounterexample] at hij
  simp only [threeCrossAisleWarehouse_loc, WarehouseLocation.coords_mk, Prod.mk.injEq] at hij
  exact Fin.ext (by omega)

private lemma gridCounterexample_candLocsSameZone_length (n : ℕ) (S : Finset (Fin n))
    (i : Fin n) :
    (candLocsSameZone (gridCounterexample n).toWarehouse S ∅ i).length = S.card + 1 := by
  rw [candLocsSameZone_def, Finset.length_sort]
  have hfilt : (∅ ∪ S).filter
      (fun j ↦ (gridCounterexample n).toWarehouse.zoneOf j =
        (gridCounterexample n).toWarehouse.zoneOf i) = S := by
    ext j
    simp [Subsingleton.elim ((gridCounterexample n).toWarehouse.zoneOf j)
      ((gridCounterexample n).toWarehouse.zoneOf i)]
  rw [hfilt]
  have hdisj : Disjoint (S.image (gridCounterexample n).toWarehouse.coords)
      {(gridCounterexample n).toWarehouse.depot ((gridCounterexample n).toWarehouse.zoneOf i)} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    rw [Warehouse.coords_def] at hj
    dsimp only [gridCounterexample] at hj
    simp only [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_depot,
      WarehouseLocation.coords_mk, Prod.mk.injEq] at hj
    omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective S (gridCounterexample_coords_inj n), Finset.card_singleton]

private lemma foldl_add_const {α : Type*} (xs : List α) (f : α → ℕ) (c : ℕ)
    (hf : ∀ x ∈ xs, f x = c) (init : ℕ) :
    xs.foldl (fun acc x ↦ acc + f x) init = init + xs.length * c := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.length_cons, ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)),
      hf x List.mem_cons_self]
    ring

private lemma gridCounterexample_alloc_evals (n : ℕ) (S I_rem : Finset (Fin n)) (o : Fin n) :
    (allocOrderItems (gridCounterexample n).toWarehouse S I_rem
      (((gridCounterexample n).toWarehouse.orderArticles o).sort (· ≤ ·)) ∅ 0).2.1 =
      I_rem.card * (S.card + 1) := by
  have hsort : ((gridCounterexample n).toWarehouse.orderArticles o).sort (· ≤ ·) = [0] := by
    have ho : (gridCounterexample n).toWarehouse.orderArticles o = ({0} : Multiset (Fin 1)) := rfl
    rw [ho]
    exact Multiset.sort_singleton (0 : Fin 1) (· ≤ ·)
  rw [hsort, allocOrderItems_cons]
  dsimp only
  have hev : (bestItemForArticle (gridCounterexample n).toWarehouse S ∅ I_rem 0).2 =
      I_rem.card * (S.card + 1) := by
    rw [bestItemForArticle_evalCount]
    have hfilt : (I_rem \ ∅).filter
        (fun i ↦ (gridCounterexample n).toWarehouse.art i = 0) = I_rem := by
      ext i
      simp [Subsingleton.elim ((gridCounterexample n).toWarehouse.art i) (0 : Fin 1)]
    rw [hfilt, foldl_add_const _ _ (S.card + 1)
      (fun i _ ↦ gridCounterexample_candLocsSameZone_length n S i), Finset.length_sort, zero_add]
  cases hb : (bestItemForArticle (gridCounterexample n).toWarehouse S ∅ I_rem 0).1 with
  | none => exact hev
  | some val =>
    rcases val with ⟨d', i'⟩
    simp [hev]

private lemma gridCounterexample_bestOrder_evals (n : ℕ) (O_rem : Finset (Fin n))
    (S I_rem : Finset (Fin n)) :
    (bestOrder (gridCounterexample n).toWarehouse O_rem S I_rem).2.1 =
      O_rem.card * (I_rem.card * (S.card + 1)) := by
  rw [bestOrder_def]
  have haux : ∀ (os : List (Fin n)) (best? : Option (Fin n × Finset (Fin n) × ℝ)),
      (bestOrderAux (gridCounterexample n).toWarehouse S I_rem os best?).2.1 =
        os.length * (I_rem.card * (S.card + 1)) := by
    intro os
    induction os with
    | nil => intro best?; simp
    | cons o os ih =>
      intro best?
      rw [bestOrderAux_cons]
      dsimp only
      rw [gridCounterexample_alloc_evals, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [haux, Finset.length_sort]

private lemma card_s_eq_one_of_gridCounterexample {n : ℕ} {s : Finset (Fin n)} {o : Fin n}
    (hmult : ∑ i ∈ s, ({(gridCounterexample n).toWarehouse.art i} : Multiset (Fin 1)) =
      (gridCounterexample n).toWarehouse.orderArticles o) :
    s.card = 1 := by
  have := congrArg Multiset.card hmult
  rw [card_multiset_sum_eq] at this
  simpa [gridCounterexample] using this

private lemma dgaInner_gridCounterexample (n : ℕ) :
    ∀ (k : ℕ) {O_rem : Finset (Fin n)} {I_rem : Finset (Fin n)}
      {O_b : Finset (Fin n)} {S : Finset (Fin n)},
      O_rem.card = k → I_rem.card = k →
      O_b.card + k = n → S.card + k = n →
      (∑ o ∈ O_rem, (gridCounterexample n).toWarehouse.orderArticles o) ≤
        ∑ i ∈ I_rem, ({(gridCounterexample n).toWarehouse.art i} : Multiset (Fin 1)) →
      Disjoint O_b O_rem → Disjoint S I_rem →
      (dgaInner (gridCounterexample n) O_rem I_rem n O_b S).1.2.2.1 = ∅ ∧
      (dgaInner (gridCounterexample n) O_rem I_rem n O_b S).1.2.1.card = n ∧
      (dgaInner (gridCounterexample n) O_rem I_rem n O_b S).2.1 =
        ∑ t ∈ Finset.range k, (t + 1) ^ 2 * (n - t)
  | 0, O_rem, I_rem, O_b, S, hOk, _, _, hSk, _, _, _ => by
    have hO0 : O_rem = ∅ := Finset.card_eq_zero.mp hOk
    subst hO0
    have hcond : ¬ (O_b.card < (gridCounterexample n).maxOrdersPerBatch ∧
        (∅ : Finset (Fin n)).Nonempty ∧ S.card < n) := fun h ↦ by simp at h
    rw [dgaInner_of_not _ hcond]
    exact ⟨rfl, by simpa using hSk, by simp⟩
  | k + 1, O_rem, I_rem, O_b, S, hOk, hIk, hObn, hSn, hcov, hdisjO, hdisjI => by
    have hO_ne : O_rem.Nonempty := Finset.card_pos.mp (by omega)
    have hcond : O_b.card < (gridCounterexample n).maxOrdersPerBatch ∧ O_rem.Nonempty ∧
        S.card < n := ⟨by dsimp [gridCounterexample]; omega, hO_ne, by omega⟩
    have hcov_each : ∀ o ∈ O_rem, (gridCounterexample n).toWarehouse.orderArticles o ≤
        ∑ i ∈ I_rem, ({(gridCounterexample n).toWarehouse.art i} : Multiset (Fin 1)) :=
      fun o ho ↦ (Finset.single_le_sum (fun _ _ ↦ Multiset.zero_le _) ho).trans hcov
    obtain ⟨o, s, hbo, ho_mem, hs_sub, hmult_s⟩ :=
      bestOrder_spec (gridCounterexample n).toWarehouse hO_ne hcov_each
    have hs1 : s.card = 1 := card_s_eq_one_of_gridCounterexample hmult_s
    have hcov' := cov_erase_sdiff (gridCounterexample n).toWarehouse.art
      (gridCounterexample n).toWarehouse.orderArticles ho_mem hs_sub hmult_s hcov
    have hdisjO' : Disjoint (insert o O_b) (O_rem.erase o) :=
      Finset.disjoint_insert_left.mpr
        ⟨Finset.notMem_erase o O_rem, hdisjO.mono_right (Finset.erase_subset _ _)⟩
    have hdisjI' := disjoint_union_sdiff (s := s) hdisjI
    have ho_not_Ob : o ∉ O_b := fun h ↦ (Finset.disjoint_left.mp hdisjO) h ho_mem
    have hS_disj_s : Disjoint S s := Finset.disjoint_of_subset_right hs_sub hdisjI
    have hOk' : (O_rem.erase o).card = k := by
      rw [Finset.card_erase_of_mem ho_mem, hOk]; omega
    have hIk' : (I_rem \ s).card = k := by
      rw [Finset.card_sdiff_of_subset hs_sub, hIk, hs1]; omega
    have hObn' : (insert o O_b).card + k = n := by
      rw [Finset.card_insert_of_notMem ho_not_Ob]; omega
    have hSn' : (S ∪ s).card + k = n := by
      rw [Finset.card_union_of_disjoint hS_disj_s, hs1]; omega
    have ih := dgaInner_gridCounterexample n k hOk' hIk' hObn' hSn' hcov' hdisjO' hdisjI'
    rw [dgaInner_step (gridCounterexample n) hcond hbo ho_mem]
    refine ⟨ih.1, ih.2.1, ?_⟩
    rw [gridCounterexample_bestOrder_evals, ih.2.2, Finset.sum_range_succ, hOk, hIk]
    have hSk : S.card + 1 = n - k := by omega
    rw [hSk]
    ring

private lemma rdgaGreedyInner_gridCounterexample (n : ℕ)
    (sel : (O : Finset (Fin n)) → O.Nonempty → {o : Fin n // o ∈ O}) :
    ∀ (k : ℕ) {O_rem : Finset (Fin n)} {I_rem : Finset (Fin n)}
      {O_b : Finset (Fin n)} {S : Finset (Fin n)},
      O_rem.card = k → I_rem.card = k →
      O_b.card + k = n → S.card + k = n →
      (∑ o ∈ O_rem, (gridCounterexample n).toWarehouse.orderArticles o) ≤
        ∑ i ∈ I_rem, ({(gridCounterexample n).toWarehouse.art i} : Multiset (Fin 1)) →
      Disjoint O_b O_rem → Disjoint S I_rem →
      (selBatchInner (gridCounterexample n) sel
        (rdgaGreedyAlloc (gridCounterexample n).toWarehouse) O_rem I_rem n O_b S).1.2.2.1 = ∅ ∧
      (selBatchInner (gridCounterexample n) sel
        (rdgaGreedyAlloc (gridCounterexample n).toWarehouse) O_rem I_rem n O_b S).1.2.1.card = n ∧
      (selBatchInner (gridCounterexample n) sel
        (rdgaGreedyAlloc (gridCounterexample n).toWarehouse) O_rem I_rem n O_b S).2.1 =
        ∑ t ∈ Finset.range k, (t + 1) * (n - t)
  | 0, O_rem, I_rem, O_b, S, hOk, _, _, hSk, _, _, _ => by
    have hO0 : O_rem = ∅ := Finset.card_eq_zero.mp hOk
    subst hO0
    have hcond : ¬ (O_b.card < (gridCounterexample n).maxOrdersPerBatch ∧
        (∅ : Finset (Fin n)).Nonempty ∧ S.card < n) := fun h ↦ by simp at h
    rw [selBatchInner_of_not _ _ _ hcond]
    exact ⟨rfl, by simpa using hSk, by simp⟩
  | k + 1, O_rem, I_rem, O_b, S, hOk, hIk, hObn, hSn, hcov, hdisjO, hdisjI => by
    have hO_ne : O_rem.Nonempty := Finset.card_pos.mp (by omega)
    have hcond : O_b.card < (gridCounterexample n).maxOrdersPerBatch ∧ O_rem.Nonempty ∧
        S.card < n := ⟨by dsimp [gridCounterexample]; omega, hO_ne, by omega⟩
    set o := (sel O_rem hO_ne).1
    have ho_mem : o ∈ O_rem := (sel O_rem hO_ne).2
    have hcov_o : (gridCounterexample n).toWarehouse.orderArticles o ≤
        ∑ i ∈ I_rem, ({(gridCounterexample n).toWarehouse.art i} : Multiset (Fin 1)) :=
      (Finset.single_le_sum (fun _ _ ↦ Multiset.zero_le _) ho_mem).trans hcov
    obtain ⟨s, hal, hs_sub, hmult_s, _⟩ :=
      rdgaGreedyAlloc_counts_le (gridCounterexample n).toWarehouse (S := S) hcov_o
    have hs1 : s.card = 1 := card_s_eq_one_of_gridCounterexample hmult_s
    have hcov' := cov_erase_sdiff (gridCounterexample n).toWarehouse.art
      (gridCounterexample n).toWarehouse.orderArticles ho_mem hs_sub hmult_s hcov
    have hdisjO' : Disjoint (insert o O_b) (O_rem.erase o) :=
      Finset.disjoint_insert_left.mpr
        ⟨Finset.notMem_erase o O_rem, hdisjO.mono_right (Finset.erase_subset _ _)⟩
    have hdisjI' := disjoint_union_sdiff (s := s) hdisjI
    have ho_not_Ob : o ∉ O_b := fun h ↦ (Finset.disjoint_left.mp hdisjO) h ho_mem
    have hS_disj_s : Disjoint S s := Finset.disjoint_of_subset_right hs_sub hdisjI
    have hOk' : (O_rem.erase o).card = k := by
      rw [Finset.card_erase_of_mem ho_mem, hOk]; omega
    have hIk' : (I_rem \ s).card = k := by
      rw [Finset.card_sdiff_of_subset hs_sub, hIk, hs1]; omega
    have hObn' : (insert o O_b).card + k = n := by
      rw [Finset.card_insert_of_notMem ho_not_Ob]; omega
    have hSn' : (S ∪ s).card + k = n := by
      rw [Finset.card_union_of_disjoint hS_disj_s, hs1]; omega
    have ih := rdgaGreedyInner_gridCounterexample n sel k hOk' hIk' hObn' hSn'
      hcov' hdisjO' hdisjI'
    rw [selBatchInner_step (gridCounterexample n) sel
      (rdgaGreedyAlloc (gridCounterexample n).toWarehouse) hcond hal]
    refine ⟨ih.1, ih.2.1, ?_⟩
    have halloc_ev :
        (rdgaGreedyAlloc (gridCounterexample n).toWarehouse S I_rem o).2.1 =
          I_rem.card * (S.card + 1) := by
      rw [rdgaGreedyAlloc_def]; exact gridCounterexample_alloc_evals n S I_rem o
    rw [halloc_ev, ih.2.2, Finset.sum_range_succ, hIk]
    have hSk : S.card + 1 = n - k := by omega
    rw [hSk]
    ring

private lemma sum_weighted_sq_int (m : ℤ) :
    ∀ k : ℕ, 12 * ∑ t ∈ Finset.range k, ((t : ℤ) + 1) ^ 2 * (m - t) =
      (k : ℤ) * (k + 1) * (2 * (2 * k + 1) * (m + 1) - 3 * k * (k + 1))
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, sum_weighted_sq_int m k]
    push_cast
    ring

private lemma sum_weighted_lin_int (m : ℤ) :
    ∀ k : ℕ, 6 * ∑ t ∈ Finset.range k, ((t : ℤ) + 1) * (m - t) =
      (k : ℤ) * (k + 1) * (3 * (m + 1) - (2 * k + 1))
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, sum_weighted_lin_int m k]
    push_cast
    ring

private lemma sum_weighted_sq_nat (n : ℕ) :
    12 * ∑ t ∈ Finset.range n, (t + 1) ^ 2 * (n - t) = n * (n + 1) ^ 2 * (n + 2) := by
  rw [← Int.natCast_inj]
  push_cast
  have hcast :
      (∑ t ∈ Finset.range n, ((t : ℤ) + 1) ^ 2 * ((n - t : ℕ) : ℤ)) =
        ∑ t ∈ Finset.range n, ((t : ℤ) + 1) ^ 2 * ((n : ℤ) - t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Nat.cast_sub (Finset.mem_range.mp ht).le]
  rw [hcast, sum_weighted_sq_int (n : ℤ) n]
  ring

private lemma sum_weighted_lin_nat (n : ℕ) :
    6 * ∑ t ∈ Finset.range n, (t + 1) * (n - t) = n * (n + 1) * (n + 2) := by
  rw [← Int.natCast_inj]
  push_cast
  have hcast :
      (∑ t ∈ Finset.range n, ((t : ℤ) + 1) * ((n - t : ℕ) : ℤ)) =
        ∑ t ∈ Finset.range n, ((t : ℤ) + 1) * ((n : ℤ) - t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Nat.cast_sub (Finset.mem_range.mp ht).le]
  rw [hcast, sum_weighted_lin_int (n : ℤ) n]
  ring

/-- Exact closed-form number of `(i, j)` distance evaluations executed by `DGA` on
`gridCounterexample n`: `12 * dgaDistEvals (gridCounterexample n) = n (n + 1)^2 (n + 2)`. -/
theorem gridCounterexample_dgaDistEvals (n : ℕ) :
    12 * dgaDistEvals (gridCounterexample n) = n * (n + 1) ^ 2 * (n + 2) := by
  rw [dgaDistEvals_def, dgaRun_def]
  dsimp only [gridCounterexample]
  change 12 * (dgaOuter (gridCounterexample n) Finset.univ Finset.univ n).2.1 =
    n * (n + 1) ^ 2 * (n + 2)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcond : ¬ (0 < (gridCounterexample 0).maxOrdersPerBatch ∧ 0 < 0 ∧
        (Finset.univ : Finset (Fin 0)).Nonempty) := fun h ↦ by omega
    rw [dgaOuter_of_not _ hcond]
    simp
  · have hcond : 0 < (gridCounterexample n).maxOrdersPerBatch ∧ 0 < n ∧
        (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨hn, hn, Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩⟩
    have hinv := dgaInner_gridCounterexample n n (O_rem := Finset.univ) (I_rem := Finset.univ)
      (O_b := ∅) (S := ∅) (by simp) (by simp) (by simp) (by simp)
      ((Warehouse.hasSufficientInventory_iff _).mp (gridCounterexample_hasSufficientInventory n))
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    have hdec : (dgaInner (gridCounterexample n) Finset.univ Finset.univ n ∅ ∅).1.2.2.1.card <
        (Finset.univ : Finset (Fin n)).card := by
      rw [hinv.1, Finset.card_empty, Finset.card_univ, Fintype.card_fin]
      exact hn
    rw [dgaOuter_step_rec (gridCounterexample n) hcond hdec]
    dsimp only
    have hstop_cond : ¬ (0 < (gridCounterexample n).maxOrdersPerBatch ∧
        0 < n - (dgaInner (gridCounterexample n) Finset.univ Finset.univ n ∅ ∅).1.2.1.card ∧
        (dgaInner (gridCounterexample n) Finset.univ Finset.univ n ∅ ∅).1.2.2.1.Nonempty) := by
      rw [hinv.1, hinv.2.1]
      simp
    rw [dgaOuter_of_not _ hstop_cond, hinv.2.2]
    simpa using sum_weighted_sq_nat n

/-- Exact closed-form number of `(i, j)` distance evaluations executed by `rdgaGreedy` on
`gridCounterexample n`, independent of the order selector `sel`:
`6 * rdgaGreedyDistEvals (gridCounterexample n) sel = n (n + 1) (n + 2)`. -/
theorem gridCounterexample_rdgaGreedyDistEvals (n : ℕ)
    (sel : (O : Finset (Fin n)) → O.Nonempty → {o : Fin n // o ∈ O}) :
    6 * rdgaGreedyDistEvals (gridCounterexample n) sel = n * (n + 1) * (n + 2) := by
  rw [rdgaGreedyDistEvals_def, rdgaGreedyRun_def, selBatchRun_def]
  change 6 * (selBatchOuter (gridCounterexample n) sel
      (rdgaGreedyAlloc (gridCounterexample n).toWarehouse) Finset.univ Finset.univ n).2.1 =
    n * (n + 1) * (n + 2)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcond : ¬ (0 < (gridCounterexample 0).maxOrdersPerBatch ∧ 0 < 0 ∧
        (Finset.univ : Finset (Fin 0)).Nonempty) := fun h ↦ by omega
    rw [selBatchOuter_of_not _ _ _ hcond]
    simp
  · have hcond : 0 < (gridCounterexample n).maxOrdersPerBatch ∧ 0 < n ∧
        (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨hn, hn, Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩⟩
    have hinv := rdgaGreedyInner_gridCounterexample n sel n
      (O_rem := Finset.univ) (I_rem := Finset.univ) (O_b := ∅) (S := ∅)
      (by simp) (by simp) (by simp) (by simp)
      ((Warehouse.hasSufficientInventory_iff _).mp (gridCounterexample_hasSufficientInventory n))
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    have hdec : (selBatchInner (gridCounterexample n) sel
        (rdgaGreedyAlloc (gridCounterexample n).toWarehouse)
          Finset.univ Finset.univ n ∅ ∅).1.2.2.1.card <
        (Finset.univ : Finset (Fin n)).card := by
      rw [hinv.1, Finset.card_empty, Finset.card_univ, Fintype.card_fin]
      exact hn
    rw [selBatchOuter_step_rec (gridCounterexample n) sel _ hcond hdec]
    dsimp only
    have hstop_cond : ¬ (0 < (gridCounterexample n).maxOrdersPerBatch ∧
        0 < n - (selBatchInner (gridCounterexample n) sel
          (rdgaGreedyAlloc (gridCounterexample n).toWarehouse)
            Finset.univ Finset.univ n ∅ ∅).1.2.1.card ∧
        (selBatchInner (gridCounterexample n) sel
          (rdgaGreedyAlloc (gridCounterexample n).toWarehouse)
            Finset.univ Finset.univ n ∅ ∅).1.2.2.1.Nonempty) := by
      rw [hinv.1, hinv.2.1]
      simp
    rw [selBatchOuter_of_not _ _ _ hstop_cond, hinv.2.2]
    simpa using sum_weighted_lin_nat n

/-- Tightness lower bound for DGA's `O(n^4)` complexity (Lemma 4.1): no constant `C : ℝ` bounds
`dgaDistEvals (gridCounterexample n) ≤ C * n^3` for all `n ≥ 1`. -/
theorem not_dgaDistEvals_cubic :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (dgaDistEvals (gridCounterexample n) : ℝ) ≤ C * (n : ℝ) ^ 3 := by
  rintro ⟨C, hC⟩
  let n : ℕ := max 1 (Nat.ceil (12 * C) + 1)
  have hn1 : 1 ≤ n := le_max_left _ _
  have hnC : 12 * C < (n : ℝ) := by
    have h1 : (Nat.ceil (12 * C) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (12 * C) + 1)
    linarith [Nat.le_ceil (12 * C)]
  have hex := gridCounterexample_dgaDistEvals n
  have hreal_ex : (12 : ℝ) * (dgaDistEvals (gridCounterexample n) : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) := by
    exact_mod_cast hex
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpow4 : (n : ℝ) ^ 4 ≤ (12 : ℝ) * (dgaDistEvals (gridCounterexample n) : ℝ) := by
    rw [hreal_ex]
    nlinarith
  have hbound : (12 : ℝ) * (dgaDistEvals (gridCounterexample n) : ℝ) ≤ 12 * C * (n : ℝ) ^ 3 := by
    linarith [hC n hn1]
  have hcontra : (n : ℝ) * (n : ℝ) ^ 3 ≤ (12 * C) * (n : ℝ) ^ 3 := by
    calc (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by ring
    _ ≤ 12 * C * (n : ℝ) ^ 3 := hpow4.trans hbound
  have hnpos3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
  have hn_le : (n : ℝ) ≤ 12 * C := (mul_le_mul_iff_left₀ hnpos3).mp hcontra
  linarith

/-- Tightness lower bound for RDGA's `O(|I|^3)` complexity when preserving DGA's pairwise
item-to-`L` allocation (`rdgaGreedy`): for every family of order selectors, no constant `C : ℝ`
bounds `rdgaGreedyDistEvals (gridCounterexample n) (sel n) ≤ C * n^2` for all `n ≥ 1`. -/
theorem not_rdgaGreedyDistEvals_quadratic
    (sel : ∀ n : ℕ, (O : Finset (Fin n)) → O.Nonempty → {o : Fin n // o ∈ O}) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (rdgaGreedyDistEvals (gridCounterexample n) (sel n) : ℝ) ≤ C * (n : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  let n : ℕ := max 1 (Nat.ceil (6 * C) + 1)
  have hn1 : 1 ≤ n := le_max_left _ _
  have hnC : 6 * C < (n : ℝ) := by
    have h1 : (Nat.ceil (6 * C) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (6 * C) + 1)
    linarith [Nat.le_ceil (6 * C)]
  have hex := gridCounterexample_rdgaGreedyDistEvals n (sel n)
  have hreal_ex : (6 : ℝ) * (rdgaGreedyDistEvals (gridCounterexample n) (sel n) : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    exact_mod_cast hex
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpow3 : (n : ℝ) ^ 3 ≤
      (6 : ℝ) * (rdgaGreedyDistEvals (gridCounterexample n) (sel n) : ℝ) := by
    rw [hreal_ex]
    nlinarith
  have hbound : (6 : ℝ) * (rdgaGreedyDistEvals (gridCounterexample n) (sel n) : ℝ) ≤
      6 * C * (n : ℝ) ^ 2 := by
    linarith [hC n hn1]
  have hcontra : (n : ℝ) * (n : ℝ) ^ 2 ≤ (6 * C) * (n : ℝ) ^ 2 := by
    calc (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 := by ring
    _ ≤ 6 * C * (n : ℝ) ^ 2 := hpow3.trans hbound
  have hnpos2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
  have hn_le : (n : ℝ) ≤ 6 * C := (mul_le_mul_iff_left₀ hnpos2).mp hcontra
  linarith

end LowerBoundFamily

end Papers.arxiv_2401_04563
