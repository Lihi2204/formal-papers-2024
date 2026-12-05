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

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2401_04563.GridLayout

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-!
# Existence of Optimal Plans and Order-Selection Monotonicity for JOSABPP

Structural existence and comparison theorems for the Joint Order Selection, Allocation, Batching
and Picking Problem (`arXiv:2401.04563`, Sections 3 and 5): normalization of feasible plans by
dropping empty-order batches, finiteness of normalized feasible plans up to batch list reordering,
attainment of optimal `totalCost` and `pcpi` plans on finite warehouses, monotonicity in the item
goal `IG`, and the strict separation between order-selection JOSABPP and all-orders JOSABPP.

## Main declarations

- **Plan normalization**: `Papers.arxiv_2401_04563.normalizePlan`,
  `Papers.arxiv_2401_04563.normalizePlan_def`, `Papers.arxiv_2401_04563.normalizePlan_nonempty`,
  `Papers.arxiv_2401_04563.totalCost_normalizePlan`,
  `Papers.arxiv_2401_04563.unionBatchOrders_normalizePlan`,
  `Papers.arxiv_2401_04563.unionBatchItems_normalizePlan`,
  `Papers.arxiv_2401_04563.pcpi_normalizePlan`,
  `Papers.arxiv_2401_04563.isFeasiblePlan_normalizePlan`,
  `Papers.arxiv_2401_04563.length_normalizePlan_le`.
- **Existence of optimal plans**: `Papers.arxiv_2401_04563.exists_optimal_josabpp`,
  `Papers.arxiv_2401_04563.exists_optimal_pcpi_josabpp`,
  `Papers.arxiv_2401_04563.pcpi_eq_div_of_isFeasiblePlan`.
- **Monotonicity and order-selection separation**:
  `Papers.arxiv_2401_04563.isFeasiblePlan_mono_itemGoal`,
  `Papers.arxiv_2401_04563.optimal_cost_le_of_itemGoal_le`,
  `Papers.arxiv_2401_04563.isFeasiblePlan_of_isAllOrdersFeasiblePlan`,
  `Papers.arxiv_2401_04563.orderSelection_le_allOrders_optimalCost`,
  `Papers.arxiv_2401_04563.exists_allOrders_orderSelectionGap_feasible`,
  `Papers.arxiv_2401_04563.exists_strict_orderSelection_gain`.

## Source correspondence

- `sections/problemdefinition.tex`, Section 3, Definition 2:
  `Papers.arxiv_2401_04563.normalizePlan`, `Papers.arxiv_2401_04563.exists_optimal_josabpp`,
  `Papers.arxiv_2401_04563.exists_optimal_pcpi_josabpp`,
  `Papers.arxiv_2401_04563.pcpi_eq_div_of_isFeasiblePlan`,
  `Papers.arxiv_2401_04563.isFeasiblePlan_mono_itemGoal`,
  `Papers.arxiv_2401_04563.optimal_cost_le_of_itemGoal_le`.
- `sections/experiments.tex`, Section 5 ("Impact of Order Selection",
  `\label{tab:results-comparison-item-goal}`):
  `Papers.arxiv_2401_04563.isFeasiblePlan_of_isAllOrdersFeasiblePlan`,
  `Papers.arxiv_2401_04563.orderSelection_le_allOrders_optimalCost`,
  `Papers.arxiv_2401_04563.exists_allOrders_orderSelectionGap_feasible`,
  `Papers.arxiv_2401_04563.exists_strict_orderSelection_gain`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04563

open scoped BigOperators

/-! ### Plan normalization and batch count bound -/

section PlanNormalization

/-- Filters a batch list `B` to retain only batches with nonempty order sets. -/
def normalizePlan {Order Item : Type*} (B : List (Batch Order Item)) :
    List (Batch Order Item) :=
  B.filter (fun b ↦ decide b.orders.Nonempty)

/-- Definitional formula for `normalizePlan`. -/
theorem normalizePlan_def {Order Item : Type*} (B : List (Batch Order Item)) :
    normalizePlan B = B.filter (fun b ↦ decide b.orders.Nonempty) := rfl

@[simp, grind =]
theorem normalizePlan_nil {Order Item : Type*} :
    normalizePlan ([] : List (Batch Order Item)) = [] := rfl

@[simp, grind =]
theorem normalizePlan_cons {Order Item : Type*} (b : Batch Order Item)
    (B : List (Batch Order Item)) :
    normalizePlan (b :: B) =
      if b.orders.Nonempty then b :: normalizePlan B else normalizePlan B := by
  by_cases hb : b.orders.Nonempty <;> simp [normalizePlan_def, hb]

@[simp, grind =]
theorem mem_normalizePlan_iff {Order Item : Type*} {B : List (Batch Order Item)}
    {b : Batch Order Item} :
    b ∈ normalizePlan B ↔ b ∈ B ∧ b.orders.Nonempty := by
  rw [normalizePlan_def, List.mem_filter, decide_eq_true_eq]

/-- Every batch remaining in `normalizePlan B` has a nonempty order set. -/
theorem normalizePlan_nonempty {Order Item : Type*} {B : List (Batch Order Item)}
    {b : Batch Order Item} (hb : b ∈ normalizePlan B) : b.orders.Nonempty :=
  (mem_normalizePlan_iff.mp hb).2

private lemma card_multiset_sum_eq_sum_card {α β : Type*} (s : Finset α) (f : α → Multiset β) :
    (∑ x ∈ s, f x).card = ∑ x ∈ s, (f x).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih => simp [Finset.sum_insert hxs, ih]

private lemma picklists_eq_empty_of_not_nonempty_orders {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) {b : Batch Order Item}
    (hne : ∀ p ∈ b.picklists, p ≠ [])
    (hmatch : b.orderMultiset W = b.picklistMultiset W)
    (hb : ¬ b.orders.Nonempty) :
    b.picklists = ∅ := by
  have hb0 : b.orders = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
  have hord0 : b.orderMultiset W = 0 := by
    rw [Batch.orderMultiset_def, hb0, Finset.sum_empty]
  have hpick0 : b.picklistMultiset W = 0 := hmatch.symm.trans hord0
  have hcard0 : ∑ p ∈ b.picklists, p.length = 0 := by
    have hcard := congrArg Multiset.card hpick0
    rw [Batch.picklistMultiset_def, card_multiset_sum_eq_sum_card, Multiset.card_zero] at hcard
    simpa [Multiset.coe_card, List.length_map] using hcard
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hle : p.length ≤ ∑ p' ∈ b.picklists, p'.length :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
  have hpos : 0 < p.length := List.length_pos_of_ne_nil (hne p hp)
  omega

/-- Removing empty-order batches preserves `totalCost` when empty-order batches satisfy article
conservation and picklist nonemptiness. -/
theorem totalCost_normalizePlan {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) {B : List (Batch Order Item)}
    (hne : ∀ b ∈ B, ∀ p ∈ b.picklists, p ≠ [])
    (hmatch : ∀ b ∈ B, b.orderMultiset W = b.picklistMultiset W) :
    totalCost W (normalizePlan B) = totalCost W B := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    have ih' := ih
      (fun b' hb' ↦ hne b' (List.mem_cons_of_mem _ hb'))
      (fun b' hb' ↦ hmatch b' (List.mem_cons_of_mem _ hb'))
    rw [normalizePlan_cons]
    split_ifs with h
    · rw [totalCost_cons, totalCost_cons, ih']
    · have hp0 := picklists_eq_empty_of_not_nonempty_orders W
        (hne b List.mem_cons_self) (hmatch b List.mem_cons_self) h
      have hc0 : b.cost W = 0 := by rw [Batch.cost_def, hp0, Finset.sum_empty]
      rw [totalCost_cons, hc0, zero_add, ih']

/-- Removing empty-order batches preserves `unionBatchOrders`. -/
theorem unionBatchOrders_normalizePlan {Order Item : Type*} [DecidableEq Order]
    (B : List (Batch Order Item)) :
    unionBatchOrders (normalizePlan B) = unionBatchOrders B := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    rw [normalizePlan_cons]
    split_ifs with h
    · rw [unionBatchOrders_cons, unionBatchOrders_cons, ih]
    · have hb0 : b.orders = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [unionBatchOrders_cons, hb0, Finset.empty_union, ih]

/-- Removing empty-order batches preserves `unionBatchItems` when empty-order batches satisfy
article conservation and picklist nonemptiness. -/
theorem unionBatchItems_normalizePlan {Article Zone Order Item : Type*} [DecidableEq Item]
    (W : Warehouse Article Zone Order Item) {B : List (Batch Order Item)}
    (hne : ∀ b ∈ B, ∀ p ∈ b.picklists, p ≠ [])
    (hmatch : ∀ b ∈ B, b.orderMultiset W = b.picklistMultiset W) :
    unionBatchItems (normalizePlan B) = unionBatchItems B := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    have ih' := ih
      (fun b' hb' ↦ hne b' (List.mem_cons_of_mem _ hb'))
      (fun b' hb' ↦ hmatch b' (List.mem_cons_of_mem _ hb'))
    rw [normalizePlan_cons]
    split_ifs with h
    · rw [unionBatchItems_cons, unionBatchItems_cons, ih']
    · have hp0 := picklists_eq_empty_of_not_nonempty_orders W
        (hne b List.mem_cons_self) (hmatch b List.mem_cons_self) h
      have hi0 : b.items = ∅ := by rw [Batch.items_def, hp0, Finset.biUnion_empty]
      rw [unionBatchItems_cons, hi0, Finset.empty_union, ih']

/-- Removing empty-order batches preserves `pcpi` when empty-order batches satisfy article
conservation and picklist nonemptiness. -/
theorem pcpi_normalizePlan {Article Zone Order Item : Type*}
    (W : Warehouse Article Zone Order Item) {B : List (Batch Order Item)}
    (I : Finset Item) (hne : ∀ b ∈ B, ∀ p ∈ b.picklists, p ≠ [])
    (hmatch : ∀ b ∈ B, b.orderMultiset W = b.picklistMultiset W) :
    pcpi W (normalizePlan B) I = pcpi W B I := by
  rw [pcpi_def, pcpi_def, totalCost_normalizePlan W hne hmatch]

/-- Normalizing the batch list of a feasible JOSABPP plan preserves feasibility. -/
theorem isFeasiblePlan_normalizePlan {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    {J : Josabpp Article Zone Order Item} {O : Finset Order} {I : Finset Item}
    {B : List (Batch Order Item)} (h : J.IsFeasiblePlan O I B) :
    J.IsFeasiblePlan O I (normalizePlan B) := by
  rw [Josabpp.isFeasiblePlan_iff] at h ⊢
  rcases h with ⟨hdisjO, hO, hne, hdisjP, hdisjI, hI, hmatch, hzone, hvol, hmax, hgoal⟩
  have hne' : ∀ b ∈ B, ∀ p ∈ b.picklists, p ≠ [] := fun b hb p hp ↦ (hne b hb p hp).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgoal⟩
  · exact hdisjO.filter _
  · rw [hO, unionBatchOrders_normalizePlan]
  · exact fun b hb ↦ hne b (mem_normalizePlan_iff.mp hb).1
  · exact fun b hb ↦ hdisjP b (mem_normalizePlan_iff.mp hb).1
  · exact hdisjI.filter _
  · rw [hI, unionBatchItems_normalizePlan J.toWarehouse hne' hmatch]
  · exact fun b hb ↦ hmatch b (mem_normalizePlan_iff.mp hb).1
  · exact fun b hb ↦ hzone b (mem_normalizePlan_iff.mp hb).1
  · exact fun b hb ↦ hvol b (mem_normalizePlan_iff.mp hb).1
  · exact fun b hb ↦ hmax b (mem_normalizePlan_iff.mp hb).1

/-- A normalized batch list with pairwise disjoint order sets over a finite order universe has
length at most `Fintype.card Order`. -/
theorem length_normalizePlan_le {Order Item : Type*} [Fintype Order]
    {B : List (Batch Order Item)}
    (hdisj : B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.orders b₂.orders)) :
    (normalizePlan B).length ≤ Fintype.card Order := by
  have hdisj' : (normalizePlan B).Pairwise (fun b₁ b₂ ↦ Disjoint b₁.orders b₂.orders) :=
    hdisj.filter _
  have hne : ∀ k : Fin (normalizePlan B).length,
      (normalizePlan B)[k.1].orders.Nonempty :=
    fun k ↦ normalizePlan_nonempty (List.getElem_mem k.isLt)
  let f : Fin (normalizePlan B).length → Order := fun k ↦ (hne k).choose
  have hf_mem : ∀ k : Fin (normalizePlan B).length,
      f k ∈ (normalizePlan B)[k.1].orders :=
    fun k ↦ (hne k).choose_spec
  have hinj : Function.Injective f := by
    intro j k hjk
    rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
    · have hd := (List.pairwise_iff_getElem.mp hdisj') j.1 k.1 j.isLt k.isLt hlt
      exact absurd (hf_mem k) (Finset.disjoint_left.mp hd (hjk ▸ hf_mem j))
    · exact Fin.ext heq
    · have hd := (List.pairwise_iff_getElem.mp hdisj') k.1 j.1 k.isLt j.isLt hgt
      exact absurd (hf_mem j) (Finset.disjoint_left.mp hd (hjk.symm ▸ hf_mem k))
  simpa using Fintype.card_le_of_injective f hinj

end PlanNormalization

/-! ### Finite canonical encoding and existence of optimal plans -/

section OptimalExistence

private abbrev PlanCode (Order Item : Type*) [Fintype Order] :=
  Σ k : Fin (Fintype.card Order + 1),
    Fin k.1 → (Finset Order × Finset {p : List Item // p.Nodup})

private def decodeBatch {Order Item : Type*} [DecidableEq Item]
    (x : Finset Order × Finset {p : List Item // p.Nodup}) : Batch Order Item :=
  ⟨x.1, x.2.image Subtype.val⟩

private def decodeBatches {Order Item : Type*} [Fintype Order] [DecidableEq Item]
    (c : PlanCode Order Item) : List (Batch Order Item) :=
  (List.finRange c.1.1).map (fun j ↦ decodeBatch (c.2 j))

private lemma exists_planCode_of_isFeasiblePlan {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    [Fintype Order] [Finite Item]
    {J : Josabpp Article Zone Order Item} {O : Finset Order} {I : Finset Item}
    {B : List (Batch Order Item)} (h : J.IsFeasiblePlan O I B) :
    ∃ c : PlanCode Order Item,
      decodeBatches c = normalizePlan B ∧
      unionBatchOrders (decodeBatches c) = O ∧
      unionBatchItems (decodeBatches c) = I ∧
      J.IsFeasiblePlan (unionBatchOrders (decodeBatches c))
        (unionBatchItems (decodeBatches c)) (decodeBatches c) ∧
      totalCost J.toWarehouse (decodeBatches c) = totalCost J.toWarehouse B ∧
      pcpi J.toWarehouse (decodeBatches c) (unionBatchItems (decodeBatches c)) =
        pcpi J.toWarehouse B I := by
  have instFintypeItem : Fintype Item := Fintype.ofFinite Item
  have hnorm : J.IsFeasiblePlan O I (normalizePlan B) := isFeasiblePlan_normalizePlan h
  rcases Josabpp.isFeasiblePlan_iff.mp h with
    ⟨hdisjO, hO, hne, _, _, hI, hmatch, _⟩
  have hne_all : ∀ b ∈ B, ∀ p ∈ b.picklists, p ≠ [] :=
    fun b hb p hp ↦ (hne b hb p hp).1
  have hnodup_norm : ∀ b ∈ normalizePlan B, ∀ p ∈ b.picklists, p.Nodup :=
    fun b hb p hp ↦ (hne b (mem_normalizePlan_iff.mp hb).1 p hp).2
  let B' := normalizePlan B
  have hlen : B'.length < Fintype.card Order + 1 :=
    Nat.lt_succ_of_le (length_normalizePlan_le hdisjO)
  let k : Fin (Fintype.card Order + 1) := ⟨B'.length, hlen⟩
  let f : Fin k.1 → (Finset Order × Finset {p : List Item // p.Nodup}) := fun j ↦
    (B'[j.1].orders,
      Finset.univ.filter (fun q : {p : List Item // p.Nodup} ↦ q.1 ∈ B'[j.1].picklists))
  let c : PlanCode Order Item := ⟨k, f⟩
  have hdec : decodeBatches c = B' := by
    refine List.ext_getElem (by simp [decodeBatches, c, k]) fun n hn₁ hn₂ ↦ ?_
    simp only [decodeBatches, c, k, List.getElem_map, List.getElem_finRange]
    ext1
    · rfl
    · ext p
      simp only [decodeBatch, f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hnodup_norm _ (List.getElem_mem hn₂) p hp, hp⟩⟩
  refine ⟨c, hdec, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdec, unionBatchOrders_normalizePlan, ← hO]
  · rw [hdec, unionBatchItems_normalizePlan J.toWarehouse hne_all hmatch, ← hI]
  · rw [hdec, unionBatchOrders_normalizePlan, ← hO,
      unionBatchItems_normalizePlan J.toWarehouse hne_all hmatch, ← hI]
    exact hnorm
  · rw [hdec, totalCost_normalizePlan J.toWarehouse hne_all hmatch]
  · rw [hdec, unionBatchItems_normalizePlan J.toWarehouse hne_all hmatch, ← hI,
      pcpi_normalizePlan J.toWarehouse I hne_all hmatch]

private lemma exists_min_over_planCode {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    [Fintype Order] [Finite Item]
    (J : Josabpp Article Zone Order Item)
    (P : Finset Order → Finset Item → List (Batch Order Item) → Prop)
    (hP : ∀ O I B, P O I B → P O I (normalizePlan B))
    (hfeas : ∃ O I B, J.IsFeasiblePlan O I B ∧ P O I B)
    (obj : PlanCode Order Item → ℝ) :
    ∃ c : PlanCode Order Item,
      J.IsFeasiblePlan (unionBatchOrders (decodeBatches c))
        (unionBatchItems (decodeBatches c)) (decodeBatches c) ∧
      P (unionBatchOrders (decodeBatches c)) (unionBatchItems (decodeBatches c))
        (decodeBatches c) ∧
      ∀ c' : PlanCode Order Item,
        J.IsFeasiblePlan (unionBatchOrders (decodeBatches c'))
          (unionBatchItems (decodeBatches c')) (decodeBatches c') →
        P (unionBatchOrders (decodeBatches c')) (unionBatchItems (decodeBatches c'))
          (decodeBatches c') →
        obj c ≤ obj c' := by
  classical
  have instFintypeItem : Fintype Item := Fintype.ofFinite Item
  let Q : PlanCode Order Item → Prop := fun c ↦
    J.IsFeasiblePlan (unionBatchOrders (decodeBatches c))
      (unionBatchItems (decodeBatches c)) (decodeBatches c) ∧
    P (unionBatchOrders (decodeBatches c)) (unionBatchItems (decodeBatches c))
      (decodeBatches c)
  let S : Finset (PlanCode Order Item) := Finset.univ.filter Q
  obtain ⟨O₀, I₀, B₀, hfeas₀, hP₀⟩ := hfeas
  obtain ⟨c₀, hdec₀, hO₀, hI₀, hfeas_c₀, _, _⟩ := exists_planCode_of_isFeasiblePlan hfeas₀
  have hP_c₀ : P (unionBatchOrders (decodeBatches c₀)) (unionBatchItems (decodeBatches c₀))
      (decodeBatches c₀) := by
    rw [hO₀, hI₀, hdec₀]
    exact hP O₀ I₀ B₀ hP₀
  have hS_ne : S.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hfeas_c₀, hP_c₀⟩⟩
  obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image S obj hS_ne
  rw [Finset.mem_filter] at hc_mem
  refine ⟨c, hc_mem.2.1, hc_mem.2.2, fun c' hfeas' hP' ↦ ?_⟩
  exact hc_min c' (Finset.mem_filter.mpr ⟨Finset.mem_univ c', hfeas', hP'⟩)

private lemma exists_min_plan_of_finite {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    [Finite Order] [Finite Item]
    (J : Josabpp Article Zone Order Item)
    (hfeas : ∃ O I B, J.IsFeasiblePlan O I B)
    (obj : Finset Item → List (Batch Order Item) → ℝ)
    (hobj : ∀ {O I B}, J.IsFeasiblePlan O I B → obj I (normalizePlan B) = obj I B) :
    ∃ O I B, J.IsFeasiblePlan O I B ∧
      ∀ O' I' B', J.IsFeasiblePlan O' I' B' → obj I B ≤ obj I' B' := by
  have instFintypeOrder : Fintype Order := Fintype.ofFinite Order
  obtain ⟨O₀, I₀, B₀, h₀⟩ := hfeas
  obtain ⟨c, hfeas_c, _, hc_min⟩ := exists_min_over_planCode J (fun _ _ _ ↦ True)
    (fun _ _ _ _ ↦ trivial) ⟨O₀, I₀, B₀, h₀, trivial⟩
    (fun c ↦ obj (unionBatchItems (decodeBatches c)) (decodeBatches c))
  refine ⟨unionBatchOrders (decodeBatches c), unionBatchItems (decodeBatches c),
    decodeBatches c, hfeas_c, fun O' I' B' h' ↦ ?_⟩
  obtain ⟨c', hdec', _, hI', hfeas_c', _, _⟩ := exists_planCode_of_isFeasiblePlan h'
  rw [← hobj h', ← hI', ← hdec']
  exact hc_min c' hfeas_c' trivial

/-- Every feasible finite JOSABPP instance admits a feasible plan minimizing `totalCost`. -/
theorem exists_optimal_josabpp {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    [Finite Order] [Finite Item]
    (J : Josabpp Article Zone Order Item)
    (hfeas : ∃ O I B, J.IsFeasiblePlan O I B) :
    ∃ O I B, J.IsFeasiblePlan O I B ∧
      ∀ O' I' B', J.IsFeasiblePlan O' I' B' →
        totalCost J.toWarehouse B ≤ totalCost J.toWarehouse B' :=
  exists_min_plan_of_finite J hfeas (fun _ B ↦ totalCost J.toWarehouse B) fun h ↦ by
    rcases Josabpp.isFeasiblePlan_iff.mp h with ⟨_, _, hne, _, _, _, hmatch, _⟩
    exact totalCost_normalizePlan J.toWarehouse (fun b hb p hp ↦ (hne b hb p hp).1) hmatch

/-- Every feasible finite JOSABPP instance admits a feasible plan minimizing `pcpi`. -/
theorem exists_optimal_pcpi_josabpp {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    [Finite Order] [Finite Item]
    (J : Josabpp Article Zone Order Item)
    (hfeas : ∃ O I B, J.IsFeasiblePlan O I B) :
    ∃ O I B, J.IsFeasiblePlan O I B ∧
      ∀ O' I' B', J.IsFeasiblePlan O' I' B' →
        pcpi J.toWarehouse B I ≤ pcpi J.toWarehouse B' I' :=
  exists_min_plan_of_finite J hfeas (fun I B ↦ pcpi J.toWarehouse B I) fun h ↦ by
    rcases Josabpp.isFeasiblePlan_iff.mp h with ⟨_, _, hne, _, _, _, hmatch, _⟩
    exact pcpi_normalizePlan J.toWarehouse _ (fun b hb p hp ↦ (hne b hb p hp).1) hmatch

/-- Under a positive item goal `0 < J.itemGoal`, any feasible plan selects a nonempty item set
and satisfies `pcpi J.toWarehouse B I = totalCost J.toWarehouse B / (I.card : ℝ)`. -/
theorem pcpi_eq_div_of_isFeasiblePlan {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    {J : Josabpp Article Zone Order Item} {O : Finset Order} {I : Finset Item}
    {B : List (Batch Order Item)} (hgoal : 0 < J.itemGoal) (hfeas : J.IsFeasiblePlan O I B) :
    0 < I.card ∧ pcpi J.toWarehouse B I = totalCost J.toWarehouse B / (I.card : ℝ) := by
  rcases Josabpp.isFeasiblePlan_iff.mp hfeas with ⟨_, _, _, _, _, _, _, _, _, _, hle⟩
  have hI : 0 < I.card := lt_of_lt_of_le hgoal hle
  exact ⟨hI, pcpi_eq_div J.toWarehouse B hI⟩

end OptimalExistence

/-! ### Monotonicity in `itemGoal` and order-selection separation -/

section MonotonicityAndSeparation

/-- Reducing the item goal `itemGoal` preserves feasibility of any JOSABPP plan when the
warehouse, picklist volume bound, and batch order limit coincide. -/
theorem isFeasiblePlan_mono_itemGoal {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    {J₁ J₂ : Josabpp Article Zone Order Item}
    (hw : J₁.toWarehouse = J₂.toWarehouse)
    (hvol : J₁.picklistVolVal = J₂.picklistVolVal)
    (hmax : J₁.maxOrdersPerBatch = J₂.maxOrdersPerBatch)
    (hgoal : J₁.itemGoal ≤ J₂.itemGoal)
    {O : Finset Order} {I : Finset Item} {B : List (Batch Order Item)}
    (hfeas : J₂.IsFeasiblePlan O I B) :
    J₁.IsFeasiblePlan O I B := by
  rw [Josabpp.isFeasiblePlan_iff] at hfeas ⊢
  rcases hfeas with
    ⟨hdisjO, hO, hne, hdisjP, hdisjI, hI, hmatch, hzone, hvol_le, hmax_le, hgoal_le⟩
  refine ⟨hdisjO, hO, hne, hdisjP, hdisjI, hI, ?_, ?_, ?_, ?_, le_trans hgoal hgoal_le⟩
  · simpa [hw] using hmatch
  · simpa [hw] using hzone
  · intro b hb p hp
    rw [hw, hvol]
    exact hvol_le b hb p hp
  · intro b hb
    rw [hmax]
    exact hmax_le b hb

/-- Raising the item goal cannot decrease the optimal total picklist cost: whenever `J₁` and `J₂`
share warehouse parameters with `J₁.itemGoal ≤ J₂.itemGoal` and `J₂` is feasible, both admit
optimal plans and the optimal `totalCost` of `J₁` is at most that of `J₂`. -/
theorem optimal_cost_le_of_itemGoal_le {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    [Finite Order] [Finite Item]
    {J₁ J₂ : Josabpp Article Zone Order Item}
    (hw : J₁.toWarehouse = J₂.toWarehouse)
    (hvol : J₁.picklistVolVal = J₂.picklistVolVal)
    (hmax : J₁.maxOrdersPerBatch = J₂.maxOrdersPerBatch)
    (hgoal : J₁.itemGoal ≤ J₂.itemGoal)
    (hfeas₂ : ∃ O I B, J₂.IsFeasiblePlan O I B) :
    ∃ O₁ I₁ B₁, J₁.IsFeasiblePlan O₁ I₁ B₁ ∧
      (∀ O' I' B', J₁.IsFeasiblePlan O' I' B' →
        totalCost J₁.toWarehouse B₁ ≤ totalCost J₁.toWarehouse B') ∧
      ∃ O₂ I₂ B₂, J₂.IsFeasiblePlan O₂ I₂ B₂ ∧
      (∀ O' I' B', J₂.IsFeasiblePlan O' I' B' →
        totalCost J₂.toWarehouse B₂ ≤ totalCost J₂.toWarehouse B') ∧
      totalCost J₁.toWarehouse B₁ ≤ totalCost J₂.toWarehouse B₂ := by
  obtain ⟨O₀, I₀, B₀, h₀⟩ := hfeas₂
  have hfeas₁ : ∃ O I B, J₁.IsFeasiblePlan O I B :=
    ⟨O₀, I₀, B₀, isFeasiblePlan_mono_itemGoal hw hvol hmax hgoal h₀⟩
  obtain ⟨O₁, I₁, B₁, hfeas₁', hopt₁⟩ := exists_optimal_josabpp J₁ hfeas₁
  obtain ⟨O₂, I₂, B₂, hfeas₂', hopt₂⟩ := exists_optimal_josabpp J₂ ⟨O₀, I₀, B₀, h₀⟩
  refine ⟨O₁, I₁, B₁, hfeas₁', hopt₁, O₂, I₂, B₂, hfeas₂', hopt₂, ?_⟩
  rw [← hw]
  exact hopt₁ O₂ I₂ B₂ (isFeasiblePlan_mono_itemGoal hw hvol hmax hgoal hfeas₂')

/-- Every all-orders feasible plan is a feasible JOSABPP plan. -/
theorem isFeasiblePlan_of_isAllOrdersFeasiblePlan {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone] [Fintype Order]
    {J : Josabpp Article Zone Order Item} {O : Finset Order} {I : Finset Item}
    {B : List (Batch Order Item)} (h : J.IsAllOrdersFeasiblePlan O I B) :
    J.IsFeasiblePlan O I B :=
  (Josabpp.isAllOrdersFeasiblePlan_iff.mp h).1

/-- Allowing order selection cannot increase the optimal total picklist cost relative to
all-orders batching: whenever an all-orders feasible plan exists, both problems admit optimal
plans and the optimal `totalCost` under order selection is at most the all-orders optimal
`totalCost`. -/
theorem orderSelection_le_allOrders_optimalCost {Article Zone Order Item : Type*}
    [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    [Fintype Order] [Finite Item]
    (J : Josabpp Article Zone Order Item)
    (hall : ∃ O I B, J.IsAllOrdersFeasiblePlan O I B) :
    ∃ O₁ I₁ B₁, J.IsFeasiblePlan O₁ I₁ B₁ ∧
      (∀ O' I' B', J.IsFeasiblePlan O' I' B' →
        totalCost J.toWarehouse B₁ ≤ totalCost J.toWarehouse B') ∧
      ∃ O₂ I₂ B₂, J.IsAllOrdersFeasiblePlan O₂ I₂ B₂ ∧
      (∀ O' I' B', J.IsAllOrdersFeasiblePlan O' I' B' →
        totalCost J.toWarehouse B₂ ≤ totalCost J.toWarehouse B') ∧
      totalCost J.toWarehouse B₁ ≤ totalCost J.toWarehouse B₂ := by
  obtain ⟨O₀, I₀, B₀, hall₀⟩ := hall
  obtain ⟨O₁, I₁, B₁, hfeas₁, hopt₁⟩ :=
    exists_optimal_josabpp J ⟨O₀, I₀, B₀, isFeasiblePlan_of_isAllOrdersFeasiblePlan hall₀⟩
  obtain ⟨c, hfeas_c, hO_c, hc_min⟩ := exists_min_over_planCode J (fun O _ _ ↦ O = Finset.univ)
    (fun _ _ _ h ↦ h)
    ⟨O₀, I₀, B₀, isFeasiblePlan_of_isAllOrdersFeasiblePlan hall₀,
      (Josabpp.isAllOrdersFeasiblePlan_iff.mp hall₀).2⟩
    (fun c ↦ totalCost J.toWarehouse (decodeBatches c))
  refine ⟨O₁, I₁, B₁, hfeas₁, hopt₁,
    unionBatchOrders (decodeBatches c), unionBatchItems (decodeBatches c), decodeBatches c,
    Josabpp.isAllOrdersFeasiblePlan_iff.mpr ⟨hfeas_c, hO_c⟩, ?_, ?_⟩
  · intro O' I' B' hall'
    rw [Josabpp.isAllOrdersFeasiblePlan_iff] at hall'
    obtain ⟨c', _, hO_c', _, hfeas_c', hcost_c', _⟩ := exists_planCode_of_isFeasiblePlan hall'.1
    rw [← hcost_c']
    exact hc_min c' hfeas_c' (hO_c'.trans hall'.2)
  · exact hopt₁ _ _ _ hfeas_c

/-- Explicit all-orders feasible plan `({0, 1}, {0, 1}, [⟨{0, 1}, {[0], [1]}⟩])` for
`orderSelectionGapJosabpp`. -/
theorem exists_allOrders_orderSelectionGap_feasible :
    orderSelectionGapJosabpp.IsAllOrdersFeasiblePlan
      {0, 1} {0, 1} [⟨{0, 1}, {[0], [1]}⟩] := by
  rw [Josabpp.isAllOrdersFeasiblePlan_iff, Josabpp.isFeasiblePlan_iff]
  have hpick_ne : ([0] : List (Fin 2)) ≠ [1] := by decide
  refine ⟨⟨List.pairwise_singleton _ _, ?_, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, by decide⟩
  · ext o
    simp [unionBatchOrders_cons, unionBatchOrders_nil]
  · intro b hb p hp
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  · ext i
    simp only [unionBatchItems_cons, unionBatchItems_nil, Finset.union_empty, Batch.mem_items_iff,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> simp
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [Batch.orderMultiset_def, Batch.picklistMultiset_def]
    rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_pair hpick_ne]
    simp
  · intro b hb p hp
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact picklistSameZone_singleton _ _
  · intro b hb p hp
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp
  · simp

/-- Strict separation between order-selection JOSABPP and all-orders JOSABPP on
`orderSelectionGapJosabpp`: optimal JOSABPP plans exist with `totalCost ≤ 2` and `pcpi ≤ 2`,
an all-orders feasible plan exists, and every all-orders feasible plan incurs `298 ≤ totalCost`
and `149 ≤ pcpi`. -/
theorem exists_strict_orderSelection_gain :
    (∃ O I B, orderSelectionGapJosabpp.IsFeasiblePlan O I B ∧
      (∀ O' I' B', orderSelectionGapJosabpp.IsFeasiblePlan O' I' B' →
        totalCost orderSelectionGapJosabpp.toWarehouse B ≤
          totalCost orderSelectionGapJosabpp.toWarehouse B') ∧
      totalCost orderSelectionGapJosabpp.toWarehouse B ≤ 2) ∧
    (∃ O I B, orderSelectionGapJosabpp.IsFeasiblePlan O I B ∧
      (∀ O' I' B', orderSelectionGapJosabpp.IsFeasiblePlan O' I' B' →
        pcpi orderSelectionGapJosabpp.toWarehouse B I ≤
          pcpi orderSelectionGapJosabpp.toWarehouse B' I') ∧
      pcpi orderSelectionGapJosabpp.toWarehouse B I ≤ 2) ∧
    (∃ O I B, orderSelectionGapJosabpp.IsAllOrdersFeasiblePlan O I B) ∧
    (∀ O I B, orderSelectionGapJosabpp.IsAllOrdersFeasiblePlan O I B →
      298 ≤ totalCost orderSelectionGapJosabpp.toWarehouse B ∧
        149 ≤ pcpi orderSelectionGapJosabpp.toWarehouse B I) := by
  obtain ⟨O₀, I₀, B₀, hfeas₀, hcost₀, hpcpi₀⟩ := exists_feasible_orderSelectionGap_cost_two
  obtain ⟨O₁, I₁, B₁, hfeas₁, hopt₁⟩ :=
    exists_optimal_josabpp orderSelectionGapJosabpp ⟨O₀, I₀, B₀, hfeas₀⟩
  obtain ⟨O₂, I₂, B₂, hfeas₂, hopt₂⟩ :=
    exists_optimal_pcpi_josabpp orderSelectionGapJosabpp ⟨O₀, I₀, B₀, hfeas₀⟩
  refine ⟨⟨O₁, I₁, B₁, hfeas₁, hopt₁, (hopt₁ O₀ I₀ B₀ hfeas₀).trans hcost₀.le⟩,
    ⟨O₂, I₂, B₂, hfeas₂, hopt₂, (hopt₂ O₀ I₀ B₀ hfeas₀).trans hpcpi₀.le⟩,
    ⟨{0, 1}, {0, 1}, [⟨{0, 1}, {[0], [1]}⟩], exists_allOrders_orderSelectionGap_feasible⟩,
    fun _ _ _ hall ↦ allOrders_orderSelectionGap_cost_ge hall⟩

end MonotonicityAndSeparation

end Papers.arxiv_2401_04563
