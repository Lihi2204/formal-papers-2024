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

public import Papers.arxiv_2401_04563.Complexity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Algorithm 1 Repair, Tightness Lower Bounds, and Illustrative Comparisons

Concrete witness instances built over Section 5 `threeCrossAisleWarehouse` grids satisfying all
standing paper assumptions (`HasSufficientInventory`, `HasNonemptyOrders`, `IsMetricZoneDist`, and
single-item volume bounds):

1. **Algorithm 1 duplicate-article repair (Note 1 in `README.md#formalization-notes`)**: In
   `sections/greedyalgorithm.tex`, Algorithm 1's `best_order` filters `avail` without excluding the
   partial selection `s`. On `erratum2aWarehouse` with a duplicate-article order `{0, 0}`,
   `bestOrderLiteral` selects item `0` twice (`s = {0}`, `s.card = 1`), violating article-multiset
   conservation, whereas repaired `bestOrder` (`avail \ s`) selects both items (`s.card = 2`).
2. **Complexity tightness lower bounds**: `gridCounterexample n` gives `Ω(n^4)` distance
   evaluations for DGA (confirming Lemma 4.1's `O(n^4)` bound is tight) and `Ω(n^3)` for
   `rdgaGreedy` (confirming Section 4's `O(|I|^3)` bound for RDGA is tight), alongside the
   `O(|I|^2)` depot-nearest variant `rdgaFast`.
3. **Illustrative comparisons**: `erratum1_*` contrasts the paper's same-zone picklist constraint
   (6) (`PicklistSameZone`) with a stricter same-location condition (`PicklistSameLocLiteral`), and
   `erratum2b_*` verifies that under Table 1's `d(x, y) = +∞` (`⊤ : WithTop ℝ`) for distinct zones,
   `bestItemForArticleLiteral` rejects cross-zone candidate locations (`walkDist = none`) and
   selects the same-zone conveyor (`bestItemForArticleLiteral_eq_bestItemForArticle`).

## Main declarations

- **Algorithm 1 repair**: `Papers.arxiv_2401_04563.erratum2aWarehouse`,
  `Papers.arxiv_2401_04563.erratum2a_bestOrderLiteral_card_one`,
  `Papers.arxiv_2401_04563.erratum2a_bestOrder_repaired`.
- **Complexity tightness & `rdgaFast`**:
  `Papers.arxiv_2401_04563.erratum3_dga_not_cubic_counterexample`,
  `Papers.arxiv_2401_04563.erratum3_dga_repaired_quartic`,
  `Papers.arxiv_2401_04563.erratum4_rdgaGreedy_not_quadratic_counterexample`,
  `Papers.arxiv_2401_04563.erratum4_rdgaFast_repaired_quadratic`.
- **Illustrative comparisons**: `Papers.arxiv_2401_04563.erratum1Josabpp`,
  `Papers.arxiv_2401_04563.erratum1_feasible_sameZone`,
  `Papers.arxiv_2401_04563.erratum1_not_literalLoc`,
  `Papers.arxiv_2401_04563.erratum1_dga_violates_literalLoc`,
  `Papers.arxiv_2401_04563.erratum1_no_singlePicklist_literalLoc`,
  `Papers.arxiv_2401_04563.erratum2bWarehouse`,
  `Papers.arxiv_2401_04563.erratum2b_crossZone_walkDist_none`,
  `Papers.arxiv_2401_04563.erratum2b_bestItem_repaired`,
  `Papers.arxiv_2401_04563.bestItemForArticleLiteral_eq_bestItemForArticle`.
-/

public section

namespace Papers.arxiv_2401_04563

open scoped BigOperators

/-! ### Helper lemmas for finite sorting and multiset cardinalities -/

private lemma fin1_univ_sort_eq {r : Fin 1 → Fin 1 → Prop} [DecidableRel r]
    [IsTrans (Fin 1) r] [Std.Antisymm r] [Std.Total r] :
    (Finset.univ : Finset (Fin 1)).sort r = [0] := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  rw [huniv, Finset.sort_singleton]

private lemma fin2_univ_sort_eq {r : Fin 2 → Fin 2 → Prop} [DecidableRel r]
    [IsTrans (Fin 2) r] [Std.Antisymm r] [Std.Total r] (h10 : ¬ r 1 0) :
    (Finset.univ : Finset (Fin 2)).sort r = [0, 1] := by
  set xs := (Finset.univ : Finset (Fin 2)).sort r
  have hlen : xs.length = 2 := by
    rw [Finset.length_sort, Finset.card_fin]
  have hnodup : xs.Nodup := Finset.sort_nodup _ _
  have hpair : xs.Pairwise r := Finset.pairwise_sort _ _
  rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · have hne : a ≠ b := (List.nodup_cons.mp hnodup).1 ∘ List.mem_singleton.mpr
    have hab : r a b := (List.pairwise_cons.mp hpair).1 b (List.mem_singleton.mpr rfl)
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · rfl
    · exact absurd hab h10
    · exact absurd rfl hne
  · simp at hlen

private lemma card_sum_singleton_multiset {α β : Type*} (s : Finset α) (f : α → β) :
    (∑ i ∈ s, ({f i} : Multiset β)).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Multiset.card_add, Multiset.card_singleton,
      Finset.card_insert_of_notMem hx, ih, add_comm]

/-! ### Comparison: Same-zone vs. literal same-location picklist constraint -/

/-- Single-zone, single-order, two-item JOSABPP instance on the three-cross-aisle grid
(`c₀ = 0`, `c₁ = 50`, `c₂ = 100`) with `orderArticles 0 = {0, 0}`, `loc 0 = ⟨0, 1, 0⟩`,
`loc 1 = ⟨0, 2, 0⟩`, `itemGoal = 2`, `picklistVol = 2`, and `maxOrdersPerBatch = 1`. -/
def erratum1Josabpp : Josabpp (Fin 1) (Fin 1) (Fin 1) (Fin 2) where
  toWarehouse := threeCrossAisleWarehouse 0 50 100
    (fun _ ↦ ⟨1, zero_lt_one⟩)
    (fun _ ↦ {0, 0})
    (fun _ ↦ 0)
    (fun i ↦ match i.1 with
      | 0 => ⟨0, 1, 0⟩
      | _ => ⟨0, 2, 0⟩)
  itemGoal := 2
  picklistVol := ⟨2, by norm_num⟩
  maxOrdersPerBatch := 1

/-- `erratum1Josabpp` satisfies `HasSufficientInventory`. -/
theorem erratum1Josabpp_hasSufficientInventory :
    erratum1Josabpp.toWarehouse.HasSufficientInventory := by
  rw [Warehouse.hasSufficientInventory_iff, Fin.sum_univ_one, Fin.sum_univ_two]
  dsimp only [erratum1Josabpp]
  simp [threeCrossAisleWarehouse_orderArticles, threeCrossAisleWarehouse_art]

/-- `erratum1Josabpp` satisfies `HasNonemptyOrders`. -/
theorem erratum1Josabpp_hasNonemptyOrders :
    erratum1Josabpp.toWarehouse.HasNonemptyOrders := by
  rw [Warehouse.hasNonemptyOrders_iff]
  intro o
  dsimp only [erratum1Josabpp]
  simp [threeCrossAisleWarehouse_orderArticles]

/-- `erratum1Josabpp` satisfies `IsMetricZoneDist`. -/
theorem erratum1Josabpp_isMetricZoneDist :
    erratum1Josabpp.toWarehouse.IsMetricZoneDist := by
  dsimp only [erratum1Josabpp]
  exact threeCrossAisleWarehouse_isMetricZoneDist 0 50 100 _ _ _ _

/-- Every article in `erratum1Josabpp` fits in a single picklist (`volVal a ≤ picklistVolVal`). -/
theorem erratum1Josabpp_vol_le (a : Fin 1) :
    erratum1Josabpp.toWarehouse.volVal a ≤ erratum1Josabpp.picklistVolVal := by
  rw [Warehouse.volVal_def, Josabpp.picklistVolVal_def]
  dsimp only [erratum1Josabpp]
  rw [threeCrossAisleWarehouse_vol]
  norm_num

/-- Under the repaired same-zone picklist restriction, consolidating `{0, 1}` into the single
picklist `[0, 1]` yields a feasible JOSABPP plan for `erratum1Josabpp`. -/
theorem erratum1_feasible_sameZone :
    erratum1Josabpp.IsFeasiblePlan {0} {0, 1} [⟨{0}, {[0, 1]}⟩] := by
  rw [Josabpp.isFeasiblePlan_iff]
  refine ⟨List.pairwise_singleton _ _, ?_, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · ext o
    simp [unionBatchOrders_cons, unionBatchOrders_nil]
  · intro b hb p hp
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact ⟨by decide, by decide⟩
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _
  · ext i
    simp only [unionBatchItems_cons, unionBatchItems_nil, Finset.union_empty, Batch.mem_items_iff,
      Finset.mem_singleton, exists_eq_left, Finset.mem_insert]
    fin_cases i <;> simp
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [Batch.orderMultiset_def, Batch.picklistMultiset_def, Finset.sum_singleton,
      Finset.sum_singleton]
    dsimp only [erratum1Josabpp]
    simp only [threeCrossAisleWarehouse_orderArticles, List.map_cons, threeCrossAisleWarehouse_art,
      List.map_nil]
    rfl
  · intro b hb p hp
    simp only [List.mem_singleton] at hb
    subst hb
    rw [picklistSameZone_iff]
    intro i _ j _
    rw [Warehouse.zoneOf_def, Warehouse.zoneOf_def]
    exact Subsingleton.elim _ _
  · intro b hb p hp
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [Finset.mem_singleton] at hp
    subst hp
    rw [picklistVolSum_cons, picklistVolSum_cons, picklistVolSum_nil, add_zero,
      Warehouse.volVal_def, Warehouse.volVal_def, Josabpp.picklistVolVal_def]
    dsimp only [erratum1Josabpp]
    rw [threeCrossAisleWarehouse_vol, threeCrossAisleWarehouse_vol]
    norm_num
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    dsimp only [erratum1Josabpp]
    simp
  · dsimp only [erratum1Josabpp]
    decide

/-- Under the literal same-location restriction `|{loc(i) | i ∈ p}| ≤ 1`, the consolidated
same-zone plan `({0}, {0, 1}, [⟨{0}, {[0, 1]}⟩])` is not feasible on `erratum1Josabpp`. -/
theorem erratum1_not_literalLoc :
    ¬ erratum1Josabpp.IsFeasiblePlanLiteralLoc {0} {0, 1} [⟨{0}, {[0, 1]}⟩] := by
  intro h
  rw [Josabpp.isFeasiblePlanLiteralLoc_iff] at h
  have hloc : PicklistSameLocLiteral erratum1Josabpp.toWarehouse [0, 1] :=
    h.2 ⟨{0}, {[0, 1]}⟩ List.mem_cons_self [0, 1] (Finset.mem_singleton_self _)
  have heq := picklistSameLocLiteral_iff.mp hloc 0 (by simp) 1 (by simp)
  dsimp only [erratum1Josabpp] at heq
  rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_loc] at heq
  simp at heq

private lemma erratum1_bestOrder_eq :
    (bestOrder erratum1Josabpp.toWarehouse Finset.univ ∅ Finset.univ).1 =
      some (0, Finset.univ) := by
  have hcov : ∀ o ∈ (Finset.univ : Finset (Fin 1)),
      erratum1Josabpp.toWarehouse.orderArticles o ≤
        ∑ i ∈ (Finset.univ : Finset (Fin 2)),
          ({erratum1Josabpp.toWarehouse.art i} : Multiset (Fin 1)) := by
    intro o _
    have ho : o = 0 := Subsingleton.elim _ _
    subst ho
    rw [Fin.sum_univ_two]
    dsimp only [erratum1Josabpp]
    simp [threeCrossAisleWarehouse_orderArticles, threeCrossAisleWarehouse_art]
  obtain ⟨o, s, hbo, _, _, hmult⟩ := bestOrder_spec erratum1Josabpp.toWarehouse
    (O := Finset.univ) (S := ∅) (avail := Finset.univ) Finset.univ_nonempty hcov
  have ho : o = 0 := Subsingleton.elim _ _
  subst ho
  have hcard : s.card = 2 := by
    have hm := congrArg Multiset.card hmult
    rw [card_sum_singleton_multiset] at hm
    dsimp only [erratum1Josabpp] at hm
    simpa [threeCrossAisleWarehouse_orderArticles] using hm
  have hs : s = Finset.univ :=
    Finset.eq_univ_of_card s (by rw [hcard, Fintype.card_fin])
  simpa [hs] using hbo

private lemma erratum1_dgaInner_eq :
    (dgaInner erratum1Josabpp Finset.univ Finset.univ erratum1Josabpp.itemGoal ∅ ∅).1 =
      ({0}, Finset.univ, ∅, ∅) := by
  have hcond1 :
      (∅ : Finset (Fin 1)).card < erratum1Josabpp.maxOrdersPerBatch ∧
        (Finset.univ : Finset (Fin 1)).Nonempty ∧
        (∅ : Finset (Fin 2)).card < erratum1Josabpp.itemGoal := by
    dsimp only [erratum1Josabpp]
    exact ⟨by decide, Finset.univ_nonempty, by decide⟩
  have hstep := dgaInner_step erratum1Josabpp hcond1 erratum1_bestOrder_eq (Finset.mem_univ 0)
  have hstep1 := congrArg Prod.fst hstep
  dsimp only at hstep1
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  have hsdiff : (Finset.univ : Finset (Fin 2)) \ Finset.univ = ∅ := Finset.sdiff_self _
  have hins : insert (0 : Fin 1) (∅ : Finset (Fin 1)) = {0} := by simp
  have hun : ∅ ∪ (Finset.univ : Finset (Fin 2)) = Finset.univ := Finset.empty_union _
  rw [herase, hsdiff, hins, hun] at hstep1
  have hnot : ¬ (({0} : Finset (Fin 1)).card < erratum1Josabpp.maxOrdersPerBatch ∧
      (∅ : Finset (Fin 1)).Nonempty ∧
      (Finset.univ : Finset (Fin 2)).card < erratum1Josabpp.itemGoal) := by
    dsimp only [erratum1Josabpp]
    simp
  rw [dgaInner_of_not erratum1Josabpp hnot] at hstep1
  exact hstep1

private lemma erratum1_computePicklists_eq :
    computePicklists erratum1Josabpp.toWarehouse erratum1Josabpp.picklistVolVal Finset.univ =
      {[0, 1]} := by
  rw [computePicklists_def, fin1_univ_sort_eq, computePicklistsAux_cons, computePicklistsAux_nil,
    List.append_nil]
  have hfilt :
      (Finset.univ : Finset (Fin 2)).filter
          (fun i ↦ erratum1Josabpp.toWarehouse.zoneOf i = 0) =
        Finset.univ := by
    ext i
    simp [Subsingleton.elim (erratum1Josabpp.toWarehouse.zoneOf i) 0]
  have h10 : ¬ aisleRackRel erratum1Josabpp.toWarehouse 1 0 := by
    rw [aisleRackRel_def, Warehouse.aisleOf_def, Warehouse.aisleOf_def,
      Warehouse.rackOf_def, Warehouse.rackOf_def]
    dsimp only [erratum1Josabpp]
    rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_loc]
    simp
  rw [hfilt, fin2_univ_sort_eq h10]
  have hvol0 : erratum1Josabpp.toWarehouse.volVal (erratum1Josabpp.toWarehouse.art 0) = 1 := by
    rw [Warehouse.volVal_def]
    dsimp only [erratum1Josabpp]
    rw [threeCrossAisleWarehouse_art, threeCrossAisleWarehouse_vol]
  have hvol1 : erratum1Josabpp.toWarehouse.volVal (erratum1Josabpp.toWarehouse.art 1) = 1 := by
    rw [Warehouse.volVal_def]
    dsimp only [erratum1Josabpp]
    rw [threeCrossAisleWarehouse_art, threeCrossAisleWarehouse_vol]
  have hV : erratum1Josabpp.picklistVolVal = 2 := by
    rw [Josabpp.picklistVolVal_def]
    rfl
  rw [chunkByVolume_cons]
  dsimp only
  rw [hvol0, hV]
  have hle1 : (1 : ℝ) + 0 ≤ 2 := by norm_num
  simp only [hle1, ↓reduceIte]
  rw [chunkByVolume_cons]
  dsimp only
  rw [hvol1]
  have hle2 : (1 : ℝ) + (1 + 0) ≤ 2 := by norm_num
  simp only [hle2, ↓reduceIte, chunkByVolume_nil]
  simp

/-- `dga erratum1Josabpp` produces a feasible same-zone plan that violates the literal
same-location condition (`IsFeasiblePlanLiteralLoc`). -/
theorem erratum1_dga_violates_literalLoc :
    let res := dga erratum1Josabpp
    erratum1Josabpp.IsFeasiblePlan res.1 res.2.1 res.2.2 ∧
      ¬ erratum1Josabpp.IsFeasiblePlanLiteralLoc res.1 res.2.1 res.2.2 := by
  have hgoal_le : erratum1Josabpp.itemGoal ≤
      (∑ o : Fin 1, erratum1Josabpp.toWarehouse.orderArticles o).card := by
    rw [Fin.sum_univ_one]
    dsimp only [erratum1Josabpp]
    simp [threeCrossAisleWarehouse_orderArticles]
  have hfeas : erratum1Josabpp.IsFeasiblePlan (dga erratum1Josabpp).1 (dga erratum1Josabpp).2.1
      (dga erratum1Josabpp).2.2 :=
    dga_feasible erratum1Josabpp (Or.inr Nat.one_pos) erratum1Josabpp_hasSufficientInventory
      erratum1Josabpp_hasNonemptyOrders erratum1Josabpp_vol_le hgoal_le
  refine ⟨hfeas, ?_⟩
  have houter :
      (dgaOuter erratum1Josabpp Finset.univ Finset.univ erratum1Josabpp.itemGoal).1 =
        [⟨{0}, {[0, 1]}⟩] := by
    have hcond :
        0 < erratum1Josabpp.maxOrdersPerBatch ∧
          0 < erratum1Josabpp.itemGoal ∧
          (Finset.univ : Finset (Fin 1)).Nonempty := by
      dsimp only [erratum1Josabpp]
      exact ⟨by decide, by decide, Finset.univ_nonempty⟩
    have hdec :
        (dgaInner erratum1Josabpp Finset.univ Finset.univ erratum1Josabpp.itemGoal ∅ ∅).1.2.2.1.card
          < (Finset.univ : Finset (Fin 1)).card := by
      rw [erratum1_dgaInner_eq]
      decide
    have hstep := congrArg Prod.fst (dgaOuter_step_rec erratum1Josabpp hcond hdec)
    dsimp only at hstep
    rw [erratum1_dgaInner_eq] at hstep
    have hstop :
        ¬ (0 < erratum1Josabpp.maxOrdersPerBatch ∧
          0 < erratum1Josabpp.itemGoal - (Finset.univ : Finset (Fin 2)).card ∧
          (∅ : Finset (Fin 1)).Nonempty) := by
      simp
    rw [dgaOuter_of_not erratum1Josabpp hstop] at hstep
    rw [erratum1_computePicklists_eq] at hstep
    exact hstep
  have hdga_eq : dga erratum1Josabpp = ({0}, {0, 1}, [⟨{0}, {[0, 1]}⟩]) := by
    rw [dga_def, dgaRun_def]
    dsimp only
    rw [houter]
    ext1
    · ext o
      simp [unionBatchOrders_cons, unionBatchOrders_nil]
    · ext1
      · ext i
        simp only [unionBatchItems_cons, unionBatchItems_nil, Finset.union_empty,
          Batch.mem_items_iff, Finset.mem_singleton, exists_eq_left, Finset.mem_insert]
        fin_cases i <;> simp
      · rfl
  rw [hdga_eq]
  exact erratum1_not_literalLoc

private lemma sum_picklist_length_le_card {Order Item : Type*} (B : List (Batch Order Item))
    (hlen : ∀ b ∈ B, ∀ p ∈ b.picklists, p.length ≤ 1) :
    (B.map (fun b ↦ ∑ p ∈ b.picklists, p.length)).sum ≤
      (B.map (fun b ↦ b.picklists.card)).sum := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hb_le : ∑ p ∈ b.picklists, p.length ≤ b.picklists.card := by
      calc
        ∑ p ∈ b.picklists, p.length ≤ ∑ _ ∈ b.picklists, 1 :=
          Finset.sum_le_sum fun p hp ↦ hlen b List.mem_cons_self p hp
        _ = b.picklists.card := by simp
    have ih' := ih fun b' hb' ↦ hlen b' (List.mem_cons_of_mem b hb')
    omega

/-- Every plan for `erratum1Josabpp` satisfying the literal same-location condition
(`IsFeasiblePlanLiteralLoc`) must split the two items across at least two picklists. -/
theorem erratum1_no_singlePicklist_literalLoc
    {O : Finset (Fin 1)} {I : Finset (Fin 2)} {B : List (Batch (Fin 1) (Fin 2))}
    (h : erratum1Josabpp.IsFeasiblePlanLiteralLoc O I B) :
    2 ≤ (B.map (fun b ↦ b.picklists.card)).sum := by
  rw [Josabpp.isFeasiblePlanLiteralLoc_iff] at h
  rcases h with ⟨hfeas, hloc⟩
  have hgoal : 2 ≤ I.card := by
    have hg := (Josabpp.isFeasiblePlan_iff.mp hfeas).2.2.2.2.2.2.2.2.2.2
    dsimp only [erratum1Josabpp] at hg
    exact hg
  have hnodup : ∀ b ∈ B, ∀ p ∈ b.picklists, p.Nodup :=
    fun b hb p hp ↦ ((Josabpp.isFeasiblePlan_iff.mp hfeas).2.2.1 b hb p hp).2
  have hlen_le_one : ∀ b ∈ B, ∀ p ∈ b.picklists, p.length ≤ 1 := by
    intro b hb p hp
    have hnd := hnodup b hb p hp
    have hsame := picklistSameLocLiteral_iff.mp (hloc b hb p hp)
    rcases p with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp
    · simp
    · rw [List.nodup_cons] at hnd
      have hne : x ≠ y := fun hxy ↦ hnd.1 (hxy ▸ List.mem_cons_self)
      have hloc_eq := hsame x List.mem_cons_self y (List.mem_cons_of_mem x List.mem_cons_self)
      dsimp only [erratum1Josabpp] at hloc_eq
      rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_loc] at hloc_eq
      fin_cases x <;> fin_cases y <;> simp_all
  have hcard_eq := Josabpp.card_items_eq_sum_picklist_length hfeas
  have hsum_le := sum_picklist_length_le_card B hlen_le_one
  omega

/-! ### Algorithm 1 repair: Duplicate-article self-reselection in literal `best_order` -/

/-- Single-zone, single-order, two-item warehouse on the three-cross-aisle grid with duplicate
article request `orderArticles 0 = {0, 0}` and distinct items `0, 1` of article `0` located at
`⟨0, 1, 0⟩` and `⟨0, 2, 0⟩`. -/
def erratum2aWarehouse : Warehouse (Fin 1) (Fin 1) (Fin 1) (Fin 2) :=
  erratum1Josabpp.toWarehouse

/-- `erratum2aWarehouse` satisfies `HasSufficientInventory`. -/
theorem erratum2aWarehouse_hasSufficientInventory :
    erratum2aWarehouse.HasSufficientInventory :=
  erratum1Josabpp_hasSufficientInventory

/-- `erratum2aWarehouse` satisfies `HasNonemptyOrders`. -/
theorem erratum2aWarehouse_hasNonemptyOrders :
    erratum2aWarehouse.HasNonemptyOrders :=
  erratum1Josabpp_hasNonemptyOrders

/-- `erratum2aWarehouse` satisfies `IsMetricZoneDist`. -/
theorem erratum2aWarehouse_isMetricZoneDist :
    erratum2aWarehouse.IsMetricZoneDist :=
  erratum1Josabpp_isMetricZoneDist

private lemma erratum2a_order_sort_eq :
    (erratum2aWarehouse.orderArticles 0).sort (· ≤ ·) = [0, 0] := by
  set l := (erratum2aWarehouse.orderArticles 0).sort (· ≤ ·)
  have hcard : l.length = 2 := by
    rw [Multiset.length_sort]
    dsimp only [erratum2aWarehouse, erratum1Josabpp]
    simp [threeCrossAisleWarehouse_orderArticles]
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hcard
  · simp at hcard
  · have ha : a = 0 := Subsingleton.elim a 0
    have hb : b = 0 := Subsingleton.elim b 0
    simp [ha, hb]
  · simp at hcard

private lemma erratum2a_bestItem_step1 :
    bestItemForArticleLiteral erratum2aWarehouse ∅ ∅ {0, 1} 0 = some (some 1, 0) := by
  rw [bestItemForArticleLiteral_def]
  dsimp only
  have hcands :
      ((({0, 1} : Finset (Fin 2)).filter (fun i ↦ erratum2aWarehouse.art i = 0)).sort (· ≤ ·)) =
        [0, 1] := by
    have hfilt :
        ({0, 1} : Finset (Fin 2)).filter (fun i ↦ erratum2aWarehouse.art i = 0) = Finset.univ := by
      ext i
      dsimp only [erratum2aWarehouse, erratum1Josabpp]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
        threeCrossAisleWarehouse_art, and_true, iff_true]
      fin_cases i <;> simp
    rw [hfilt]
    exact fin2_univ_sort_eq (by decide)
  have hlocs :
      candLocsLiteral erratum2aWarehouse ∅ ∅ = {erratum2aWarehouse.conveyor 0} := by
    rw [candLocsLiteral_def]
    ext l
    simp only [Finset.union_self, Finset.image_empty, Finset.empty_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      rw [Subsingleton.elim z 0]
    · intro h
      exact ⟨0, h.symm⟩
  have hlocs_list :
      (candLocsLiteral erratum2aWarehouse ∅ ∅).toList = [erratum2aWarehouse.conveyor 0] := by
    rw [hlocs, Finset.toList_singleton]
  rw [hcands, hlocs_list]
  have hd0 :
      erratum2aWarehouse.walkDist (erratum2aWarehouse.loc 0) (erratum2aWarehouse.conveyor 0) =
        some 1 := by
    rw [Warehouse.walkDist_of_eq erratum2aWarehouse (Subsingleton.elim _ _), Warehouse.distVal_def,
      Warehouse.conveyor_coords]
    dsimp only [erratum2aWarehouse, erratum1Josabpp]
    rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_depot, threeCrossAisleWarehouse_dist,
      WarehouseLocation.coords_mk, threeCrossAisleDist_of_eq (by decide)]
    norm_num
  have hd1 :
      erratum2aWarehouse.walkDist (erratum2aWarehouse.loc 1) (erratum2aWarehouse.conveyor 0) =
        some 2 := by
    rw [Warehouse.walkDist_of_eq erratum2aWarehouse (Subsingleton.elim _ _), Warehouse.distVal_def,
      Warehouse.conveyor_coords]
    dsimp only [erratum2aWarehouse, erratum1Josabpp]
    rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_depot, threeCrossAisleWarehouse_dist,
      WarehouseLocation.coords_mk, threeCrossAisleDist_of_eq (by decide)]
    norm_num
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  set p0 : Fin 2 × WarehouseLocation (Fin 1) := (0, erratum2aWarehouse.conveyor 0)
  set p1 : Fin 2 × WarehouseLocation (Fin 1) := (1, erratum2aWarehouse.conveyor 0)
  set score : Fin 2 × WarehouseLocation (Fin 1) → WithTop ℝ ×ₗ Fin 2 := fun p ↦
    toLex (Option.elim (erratum2aWarehouse.walkDist (erratum2aWarehouse.loc p.1) p.2) ⊤
      WithTop.some, p.1)
  have harg : [p0, p1].argmin score = some p0 := by
    rw [List.argmin_cons, List.argmin_singleton]
    dsimp only
    have hlt : ¬ score p1 < score p0 := by
      have hs0 : score p0 = toLex (WithTop.some (1 : ℝ), (0 : Fin 2)) := by
        simp [score, p0, hd0]
      have hs1 : score p1 = toLex (WithTop.some (2 : ℝ), (1 : Fin 2)) := by
        simp [score, p1, hd1]
      rw [hs0, hs1]
      intro h
      rw [Prod.Lex.lt_iff] at h
      rcases h with h21 | ⟨h21, _⟩
      · have h21' : (2 : ℝ) < 1 := WithTop.coe_lt_coe.mp h21
        norm_num at h21'
      · have h21' : (2 : ℝ) = 1 := WithTop.coe_eq_coe.mp h21
        norm_num at h21'
    simp only [hlt, ↓reduceIte]
  rw [harg]
  simp [p0, hd0]

private lemma erratum2a_bestItem_step2 :
    bestItemForArticleLiteral erratum2aWarehouse ∅ {0} {0, 1} 0 = some (some 0, 0) := by
  rw [bestItemForArticleLiteral_def]
  dsimp only
  have hcands :
      ((({0, 1} : Finset (Fin 2)).filter (fun i ↦ erratum2aWarehouse.art i = 0)).sort (· ≤ ·)) =
        [0, 1] := by
    have hfilt :
        ({0, 1} : Finset (Fin 2)).filter (fun i ↦ erratum2aWarehouse.art i = 0) = Finset.univ := by
      ext i
      dsimp only [erratum2aWarehouse, erratum1Josabpp]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
        threeCrossAisleWarehouse_art, and_true, iff_true]
      fin_cases i <;> simp
    rw [hfilt]
    exact fin2_univ_sort_eq (by decide)
  rw [hcands]
  set candLocs := (candLocsLiteral erratum2aWarehouse ∅ {0}).toList
  set pairs := ([0, 1] : List (Fin 2)).flatMap (fun i ↦ candLocs.map (fun l ↦ (i, l)))
  set score : Fin 2 × WarehouseLocation (Fin 1) → WithTop ℝ ×ₗ Fin 2 := fun p ↦
    toLex (Option.elim (erratum2aWarehouse.walkDist (erratum2aWarehouse.loc p.1) p.2) ⊤
      WithTop.some, p.1)
  have hloc0_mem : erratum2aWarehouse.loc 0 ∈ candLocs := by
    rw [Finset.mem_toList, candLocsLiteral_def]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _
      (Finset.mem_singleton_self _)))
  have hp00_mem : (0, erratum2aWarehouse.loc 0) ∈ pairs :=
    List.mem_flatMap.mpr ⟨0, List.mem_cons_self, List.mem_map.mpr ⟨_, hloc0_mem, rfl⟩⟩
  have hpairs_ne : pairs ≠ [] := List.ne_nil_of_mem hp00_mem
  have harg_ne : pairs.argmin score ≠ none := by
    intro h
    rw [List.argmin_eq_none] at h
    exact hpairs_ne h
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp harg_ne
  have hq_mem : q ∈ pairs := List.argmin_mem hq
  have hq_le : score q ≤ score (0, erratum2aWarehouse.loc 0) :=
    (List.argmin_eq_some_iff.mp hq).2.1 (0, erratum2aWarehouse.loc 0) hp00_mem
  have hd00 : erratum2aWarehouse.walkDist (erratum2aWarehouse.loc 0) (erratum2aWarehouse.loc 0) =
      some 0 := by
    rw [Warehouse.walkDist_of_eq erratum2aWarehouse rfl, Warehouse.distVal_def]
    dsimp only [erratum2aWarehouse, erratum1Josabpp]
    rw [threeCrossAisleWarehouse_dist, threeCrossAisleDist_self]
    rfl
  have hd0c :
      erratum2aWarehouse.walkDist (erratum2aWarehouse.loc 0) (erratum2aWarehouse.conveyor 0) =
        some 1 := by
    rw [Warehouse.walkDist_of_eq erratum2aWarehouse (Subsingleton.elim _ _), Warehouse.distVal_def,
      Warehouse.conveyor_coords]
    dsimp only [erratum2aWarehouse, erratum1Josabpp]
    rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_depot, threeCrossAisleWarehouse_dist,
      WarehouseLocation.coords_mk, threeCrossAisleDist_of_eq (by decide)]
    norm_num
  have hd10 :
      erratum2aWarehouse.walkDist (erratum2aWarehouse.loc 1) (erratum2aWarehouse.loc 0) =
        some 1 := by
    rw [Warehouse.walkDist_of_eq erratum2aWarehouse (Subsingleton.elim _ _), Warehouse.distVal_def]
    dsimp only [erratum2aWarehouse, erratum1Josabpp]
    rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_dist,
      WarehouseLocation.coords_mk, WarehouseLocation.coords_mk,
      threeCrossAisleDist_of_eq (by decide)]
    norm_num
  have hd1c :
      erratum2aWarehouse.walkDist (erratum2aWarehouse.loc 1) (erratum2aWarehouse.conveyor 0) =
        some 2 := by
    rw [Warehouse.walkDist_of_eq erratum2aWarehouse (Subsingleton.elim _ _), Warehouse.distVal_def,
      Warehouse.conveyor_coords]
    dsimp only [erratum2aWarehouse, erratum1Josabpp]
    rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_depot, threeCrossAisleWarehouse_dist,
      WarehouseLocation.coords_mk, threeCrossAisleDist_of_eq (by decide)]
    norm_num
  have hs00 : score (0, erratum2aWarehouse.loc 0) = toLex (WithTop.some (0 : ℝ), (0 : Fin 2)) := by
    dsimp only [score]
    rw [hd00]
    rfl
  have hq2_cases : q.2 = erratum2aWarehouse.loc 0 ∨ q.2 = erratum2aWarehouse.conveyor 0 := by
    obtain ⟨i', _, hl'⟩ := List.mem_flatMap.mp hq_mem
    obtain ⟨l', hl'_mem, hql⟩ := List.mem_map.mp hl'
    have hq2_eq : q.2 = l' := by rw [← hql]
    rw [hq2_eq]
    rw [Finset.mem_toList, candLocsLiteral_def, Finset.mem_union] at hl'_mem
    rcases hl'_mem with hl1 | hl2
    · rw [Finset.union_empty, Finset.mem_image] at hl1
      obtain ⟨j, hj, rfl⟩ := hl1
      rw [Finset.mem_singleton.mp hj]
      exact Or.inl rfl
    · rw [Finset.mem_image] at hl2
      obtain ⟨z, _, rfl⟩ := hl2
      rw [Subsingleton.elim z 0]
      exact Or.inr rfl
  have hq_eq : q = (0, erratum2aWarehouse.loc 0) := by
    rcases q with ⟨qi, ql⟩
    dsimp only at hq2_cases
    rw [hs00] at hq_le
    have hqi : qi = 0 ∨ qi = 1 := by fin_cases qi <;> simp
    rcases hqi with rfl | rfl <;> rcases hq2_cases with rfl | rfl
    · rfl
    · have hs : score (0, erratum2aWarehouse.conveyor 0) =
          toLex (WithTop.some (1 : ℝ), (0 : Fin 2)) := by
        simp [score, hd0c]
      rw [hs, Prod.Lex.le_iff] at hq_le
      rcases hq_le with hlt | ⟨heq, _⟩
      · have hlt' : (1 : ℝ) < 0 := WithTop.coe_lt_coe.mp hlt
        norm_num at hlt'
      · have heq' : (1 : ℝ) = 0 := WithTop.coe_eq_coe.mp heq
        norm_num at heq'
    · have hs : score (1, erratum2aWarehouse.loc 0) =
          toLex (WithTop.some (1 : ℝ), (1 : Fin 2)) := by
        simp [score, hd10]
      rw [hs, Prod.Lex.le_iff] at hq_le
      rcases hq_le with hlt | ⟨heq, _⟩
      · have hlt' : (1 : ℝ) < 0 := WithTop.coe_lt_coe.mp hlt
        norm_num at hlt'
      · have heq' : (1 : ℝ) = 0 := WithTop.coe_eq_coe.mp heq
        norm_num at heq'
    · have hs : score (1, erratum2aWarehouse.conveyor 0) =
          toLex (WithTop.some (2 : ℝ), (1 : Fin 2)) := by
        simp [score, hd1c]
      rw [hs, Prod.Lex.le_iff] at hq_le
      rcases hq_le with hlt | ⟨heq, _⟩
      · have hlt' : (2 : ℝ) < 0 := WithTop.coe_lt_coe.mp hlt
        norm_num at hlt'
      · have heq' : (2 : ℝ) = 0 := WithTop.coe_eq_coe.mp heq
        norm_num at heq'
  rw [hq_eq] at hq
  rw [hq]
  simp only [Option.map_some, hd00]

/-- Literal `bestOrderLiteral` on `erratum2aWarehouse` fails to exclude `s`, selecting item `0`
twice (`s.card = 1`) and failing article-multiset conservation for order `0`. -/
theorem erratum2a_bestOrderLiteral_card_one :
    ∃ o s, bestOrderLiteral erratum2aWarehouse {0} ∅ {0, 1} = some (o, s) ∧
      s.card = 1 ∧
      (∑ i ∈ s, ({erratum2aWarehouse.art i} : Multiset (Fin 1))) ≠
        erratum2aWarehouse.orderArticles o := by
  have halloc :
      allocOrderItemsLiteral erratum2aWarehouse ∅ {0, 1}
          ((erratum2aWarehouse.orderArticles 0).sort (· ≤ ·)) ∅ 0 =
        some ({0}, (1 : WithTop ℝ)) := by
    rw [erratum2a_order_sort_eq, allocOrderItemsLiteral_cons, erratum2a_bestItem_step1]
    dsimp only
    have hins : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := by simp
    rw [hins, Option.elim_some, zero_add, allocOrderItemsLiteral_cons, erratum2a_bestItem_step2]
    dsimp only
    have hins2 : insert (0 : Fin 2) ({0} : Finset (Fin 2)) = {0} :=
      Finset.insert_eq_self.mpr (Finset.mem_singleton_self (0 : Fin 2))
    rw [hins2, Option.elim_some]
    change allocOrderItemsLiteral erratum2aWarehouse ∅ {0, 1} [] {0}
      ((1 : WithTop ℝ) + 0) = some ({0}, (1 : WithTop ℝ))
    rw [add_zero, allocOrderItemsLiteral_nil]
  have hbo : bestOrderLiteral erratum2aWarehouse {0} ∅ {0, 1} = some (0, {0}) := by
    rw [bestOrderLiteral_def]
    dsimp only
    rw [Finset.sort_singleton, List.foldl_cons, halloc, List.foldl_nil]
    simp
  refine ⟨0, {0}, hbo, Finset.card_singleton 0, ?_⟩
  intro hne
  have hm := congrArg Multiset.card hne
  rw [Finset.sum_singleton, Multiset.card_singleton] at hm
  dsimp only [erratum2aWarehouse, erratum1Josabpp] at hm
  simp [threeCrossAisleWarehouse_orderArticles] at hm

/-- Repaired `bestOrder` on `erratum2aWarehouse` selects `s` of cardinality `2` realizing exact
article-multiset conservation for order `0`. -/
theorem erratum2a_bestOrder_repaired :
    ∃ o s, (bestOrder erratum2aWarehouse {0} ∅ {0, 1}).1 = some (o, s) ∧
      s.card = 2 ∧
      ∑ i ∈ s, ({erratum2aWarehouse.art i} : Multiset (Fin 1)) =
        erratum2aWarehouse.orderArticles o := by
  have hcov : ∀ o ∈ ({0} : Finset (Fin 1)),
      erratum2aWarehouse.orderArticles o ≤
        ∑ i ∈ ({0, 1} : Finset (Fin 2)), ({erratum2aWarehouse.art i} : Multiset (Fin 1)) := by
    intro o ho
    rw [Finset.mem_singleton.mp ho, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    dsimp only [erratum2aWarehouse, erratum1Josabpp]
    simp [threeCrossAisleWarehouse_orderArticles, threeCrossAisleWarehouse_art]
  obtain ⟨o, s, hbo, _, _, hmult⟩ := bestOrder_spec erratum2aWarehouse
    (O := {0}) (S := ∅) (avail := {0, 1}) (Finset.singleton_nonempty 0) hcov
  have hcard : s.card = 2 := by
    have hm := congrArg Multiset.card hmult
    rw [card_sum_singleton_multiset] at hm
    have ho : o = 0 := Subsingleton.elim _ _
    subst ho
    dsimp only [erratum2aWarehouse, erratum1Josabpp] at hm
    simpa [threeCrossAisleWarehouse_orderArticles] using hm
  exact ⟨o, s, hbo, hcard, hmult⟩

/-! ### Comparison: Same-zone vs. cross-zone candidate locations -/

/-- Two-zone, single-order, two-item warehouse on the three-cross-aisle grid (`c₀ = 0`, `c₁ = 50`,
`c₂ = 100`) where `orderArticles 0 = {0}`, `art _ = 0`, item `0` lies in zone `0` at `(0, 1, 0)`,
and item `1` lies in zone `1` at `(1, 1, 0)`. -/
def erratum2bWarehouse : Warehouse (Fin 1) (Fin 2) (Fin 1) (Fin 2) :=
  threeCrossAisleWarehouse 0 50 100
    (fun _ ↦ ⟨1, zero_lt_one⟩)
    (fun _ ↦ {0})
    (fun _ ↦ 0)
    (fun i ↦ match i.1 with
      | 0 => ⟨0, 1, 0⟩
      | _ => ⟨1, 1, 0⟩)

/-- `erratum2bWarehouse` satisfies `HasSufficientInventory`. -/
theorem erratum2bWarehouse_hasSufficientInventory :
    erratum2bWarehouse.HasSufficientInventory := by
  rw [Warehouse.hasSufficientInventory_iff, Fin.sum_univ_one, Fin.sum_univ_two]
  dsimp only [erratum2bWarehouse]
  simp [threeCrossAisleWarehouse_orderArticles, threeCrossAisleWarehouse_art]

/-- `erratum2bWarehouse` satisfies `HasNonemptyOrders`. -/
theorem erratum2bWarehouse_hasNonemptyOrders :
    erratum2bWarehouse.HasNonemptyOrders := by
  rw [Warehouse.hasNonemptyOrders_iff]
  intro o
  dsimp only [erratum2bWarehouse]
  simp [threeCrossAisleWarehouse_orderArticles]

/-- `erratum2bWarehouse` satisfies `IsMetricZoneDist`. -/
theorem erratum2bWarehouse_isMetricZoneDist :
    erratum2bWarehouse.IsMetricZoneDist := by
  dsimp only [erratum2bWarehouse]
  exact threeCrossAisleWarehouse_isMetricZoneDist 0 50 100 _ _ _ _

/-- On `erratum2bWarehouse` with `S = {0}` and `s = ∅`, `candLocsLiteral` admits zone-`0` target
locations `loc 0` and `conveyor 0` whose `walkDist` from zone-`1` item `1` is `none` (`+∞` per
Table 1). Scoring `none` as `⊤ : WithTop ℝ`, `bestItemForArticleLiteral` rejects those cross-zone
pairs and selects same-zone `conveyor 1` at distance `1`, returning `some (some 1, 1)`. -/
theorem erratum2b_crossZone_walkDist_none :
    erratum2bWarehouse.loc 0 ∈ candLocsLiteral erratum2bWarehouse {0} ∅ ∧
      erratum2bWarehouse.conveyor 0 ∈ candLocsLiteral erratum2bWarehouse {0} ∅ ∧
      erratum2bWarehouse.walkDist (erratum2bWarehouse.loc 1) (erratum2bWarehouse.loc 0) =
        none ∧
      erratum2bWarehouse.walkDist (erratum2bWarehouse.loc 1) (erratum2bWarehouse.conveyor 0) =
        none ∧
      bestItemForArticleLiteral erratum2bWarehouse {0} ∅ {1} 0 = some (some 1, 1) := by
  have hloc0_mem : erratum2bWarehouse.loc 0 ∈ candLocsLiteral erratum2bWarehouse {0} ∅ := by
    rw [candLocsLiteral_def]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _
      (Finset.mem_singleton_self _)))
  have hconv0_mem :
      erratum2bWarehouse.conveyor 0 ∈ candLocsLiteral erratum2bWarehouse {0} ∅ := by
    rw [candLocsLiteral_def]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hconv1_mem :
      erratum2bWarehouse.conveyor 1 ∈ candLocsLiteral erratum2bWarehouse {0} ∅ := by
    rw [candLocsLiteral_def]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hnone_loc0 :
      erratum2bWarehouse.walkDist (erratum2bWarehouse.loc 1) (erratum2bWarehouse.loc 0) = none := by
    refine Warehouse.walkDist_of_ne erratum2bWarehouse ?_
    dsimp only [erratum2bWarehouse]
    rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_loc]
    decide
  have hnone_conv0 :
      erratum2bWarehouse.walkDist (erratum2bWarehouse.loc 1) (erratum2bWarehouse.conveyor 0) =
        none := by
    refine Warehouse.walkDist_of_ne erratum2bWarehouse ?_
    rw [Warehouse.conveyor_zone]
    dsimp only [erratum2bWarehouse]
    rw [threeCrossAisleWarehouse_loc]
    decide
  have hd1c :
      erratum2bWarehouse.walkDist (erratum2bWarehouse.loc 1) (erratum2bWarehouse.conveyor 1) =
        some 1 := by
    have hzeq : (erratum2bWarehouse.loc 1).zone = (erratum2bWarehouse.conveyor 1).zone := by
      rw [Warehouse.conveyor_zone]
      dsimp only [erratum2bWarehouse]
      rw [threeCrossAisleWarehouse_loc]
      rfl
    rw [Warehouse.walkDist_of_eq erratum2bWarehouse hzeq, Warehouse.distVal_def,
      Warehouse.conveyor_coords]
    dsimp only [erratum2bWarehouse]
    rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_depot,
      threeCrossAisleWarehouse_dist, WarehouseLocation.coords_mk,
      threeCrossAisleDist_of_eq (by decide)]
    norm_num
  refine ⟨hloc0_mem, hconv0_mem, hnone_loc0, hnone_conv0, ?_⟩
  rw [bestItemForArticleLiteral_def]
  dsimp only
  have hcands :
      (({1} : Finset (Fin 2)).filter
          (fun i ↦ erratum2bWarehouse.art i = 0)).sort (· ≤ ·) = [1] := by
    have hfilt :
        ({1} : Finset (Fin 2)).filter (fun i ↦ erratum2bWarehouse.art i = 0) = {1} := by
      ext i
      dsimp only [erratum2bWarehouse]
      simp [threeCrossAisleWarehouse_art]
    rw [hfilt, Finset.sort_singleton]
  rw [hcands]
  set candLocs := (candLocsLiteral erratum2bWarehouse {0} ∅).toList
  set pairs := ([1] : List (Fin 2)).flatMap (fun i ↦ candLocs.map (fun l ↦ (i, l)))
  set score : Fin 2 × WarehouseLocation (Fin 2) → WithTop ℝ ×ₗ Fin 2 := fun p ↦
    toLex (Option.elim (erratum2bWarehouse.walkDist (erratum2bWarehouse.loc p.1) p.2) ⊤
      WithTop.some, p.1)
  have hp1c_mem : (1, erratum2bWarehouse.conveyor 1) ∈ pairs :=
    List.mem_flatMap.mpr ⟨1, List.mem_cons_self,
      List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hconv1_mem, rfl⟩⟩
  have hpairs_ne : pairs ≠ [] := List.ne_nil_of_mem hp1c_mem
  have harg_ne : pairs.argmin score ≠ none := by
    intro h
    rw [List.argmin_eq_none] at h
    exact hpairs_ne h
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp harg_ne
  have hq_mem : q ∈ pairs := List.argmin_mem hq
  have hq_le : score q ≤ score (1, erratum2bWarehouse.conveyor 1) :=
    (List.argmin_eq_some_iff.mp hq).2.1 (1, erratum2bWarehouse.conveyor 1) hp1c_mem
  have hq1_eq : q.1 = 1 := by
    obtain ⟨i', hi', hl'⟩ := List.mem_flatMap.mp hq_mem
    obtain ⟨l', _, hql⟩ := List.mem_map.mp hl'
    rw [List.mem_singleton] at hi'
    subst hi'
    rw [← hql]
  have hq2_cases :
      q.2 = erratum2bWarehouse.loc 0 ∨
        q.2 = erratum2bWarehouse.conveyor 0 ∨
        q.2 = erratum2bWarehouse.conveyor 1 := by
    obtain ⟨i', _, hl'⟩ := List.mem_flatMap.mp hq_mem
    obtain ⟨l', hl'_mem, hql⟩ := List.mem_map.mp hl'
    have hq2_eq : q.2 = l' := by rw [← hql]
    rw [hq2_eq]
    rw [Finset.mem_toList, candLocsLiteral_def, Finset.mem_union] at hl'_mem
    rcases hl'_mem with hl1 | hl2
    · rw [Finset.empty_union, Finset.mem_image] at hl1
      obtain ⟨j, hj, rfl⟩ := hl1
      rw [Finset.mem_singleton.mp hj]
      exact Or.inl rfl
    · rw [Finset.mem_image] at hl2
      obtain ⟨z, _, rfl⟩ := hl2
      fin_cases z
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hq2_eq : q.2 = erratum2bWarehouse.conveyor 1 := by
    have hs_1c : score (1, erratum2bWarehouse.conveyor 1) =
        toLex (WithTop.some (1 : ℝ), (1 : Fin 2)) := by
      simp [score, hd1c]
    rcases hq2_cases with h | h | h
    · have hs_q : score q = toLex ((⊤ : WithTop ℝ), (1 : Fin 2)) := by
        simp [score, hq1_eq, h, hnone_loc0]
      rw [hs_q, hs_1c, Prod.Lex.le_iff] at hq_le
      rcases hq_le with hlt | ⟨heq, _⟩
      · exact False.elim (not_lt_of_ge le_top hlt)
      · exact False.elim (WithTop.top_ne_coe heq)
    · have hs_q : score q = toLex ((⊤ : WithTop ℝ), (1 : Fin 2)) := by
        simp [score, hq1_eq, h, hnone_conv0]
      rw [hs_q, hs_1c, Prod.Lex.le_iff] at hq_le
      rcases hq_le with hlt | ⟨heq, _⟩
      · exact False.elim (not_lt_of_ge le_top hlt)
      · exact False.elim (WithTop.top_ne_coe heq)
    · exact h
  rw [hq]
  simp only [Option.map_some, hq1_eq, hq2_eq, hd1c]

/-- On `erratum2bWarehouse`, every candidate coordinate in `candLocsSameZone` for item `1` has a
defined `walkDist` from `loc 1`, and repaired `bestItemForArticle` returns `some (1, 1)`. -/
theorem erratum2b_bestItem_repaired :
    (∀ c ∈ candLocsSameZone erratum2bWarehouse {0} ∅ 1,
      ∃ l : WarehouseLocation (Fin 2),
        l.zone = erratum2bWarehouse.zoneOf 1 ∧
        l.coords = c ∧
        (erratum2bWarehouse.walkDist (erratum2bWarehouse.loc 1) l).isSome) ∧
      (bestItemForArticle erratum2bWarehouse {0} ∅ {1} 0).1 = some (1, 1) := by
  have hcand_eq :
      candLocsSameZone erratum2bWarehouse {0} ∅ 1 =
        [erratum2bWarehouse.depot (erratum2bWarehouse.zoneOf 1)] := by
    rw [candLocsSameZone_def]
    have hfilt :
        ((∅ ∪ ({0} : Finset (Fin 2))).filter
            (fun j ↦ erratum2bWarehouse.zoneOf j = erratum2bWarehouse.zoneOf 1)) = ∅ := by
      rw [Finset.empty_union, Finset.filter_singleton]
      have hne : erratum2bWarehouse.zoneOf 0 ≠ erratum2bWarehouse.zoneOf 1 := by
        rw [Warehouse.zoneOf_def, Warehouse.zoneOf_def]
        dsimp only [erratum2bWarehouse]
        rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_loc]
        decide
      simp [hne]
    rw [hfilt, Finset.image_empty, Finset.empty_union, Finset.sort_singleton]
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · rw [hcand_eq, List.mem_singleton] at hc
    subst hc
    refine ⟨erratum2bWarehouse.conveyor (erratum2bWarehouse.zoneOf 1),
      Warehouse.conveyor_zone _ _, Warehouse.conveyor_coords _ _, ?_⟩
    rw [Warehouse.walkDist_isSome_iff, Warehouse.conveyor_zone, Warehouse.zoneOf_def]
  · rw [bestItemForArticle_def]
    dsimp only
    have hfilt :
        ((({1} : Finset (Fin 2)) \ ∅).filter (fun i ↦ erratum2bWarehouse.art i = 0)) = {1} := by
      ext i
      dsimp only [erratum2bWarehouse]
      simp [threeCrossAisleWarehouse_art]
    rw [hfilt, Finset.sort_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hcand_eq, List.map_cons, List.map_nil, List.argmin_singleton, Option.map_some]
    have hd :
        erratum2bWarehouse.distVal (erratum2bWarehouse.zoneOf 1) (erratum2bWarehouse.coords 1)
          (erratum2bWarehouse.depot (erratum2bWarehouse.zoneOf 1)) = 1 := by
      rw [Warehouse.distVal_def, Warehouse.coords_def, Warehouse.zoneOf_def]
      dsimp only [erratum2bWarehouse]
      rw [threeCrossAisleWarehouse_loc, threeCrossAisleWarehouse_depot,
        threeCrossAisleWarehouse_dist, threeCrossAisleDist_of_eq (by decide)]
      norm_num
    rw [hd]

/-- Under Table 1's cross-zone distance `d(x, y) = +∞` (`⊤ : WithTop ℝ`), restricting candidate
locations to the item's own zone (`bestItemForArticle`) produces the exact same result as
searching all locations in `candLocsLiteral` once `s` is excluded from `avail`. -/
theorem bestItemForArticleLiteral_eq_bestItemForArticle
    {Article Zone Order Item : Type*} (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S s avail : Finset Item) (a : Article) :
    bestItemForArticleLiteral W S s (avail \ s) a =
      (bestItemForArticle W S s avail a).1.map fun p ↦ (some p.1, p.2) := by
  rw [bestItemForArticleLiteral_def, bestItemForArticle_def]
  dsimp only
  set candItems := ((avail \ s).filter (fun i ↦ W.art i = a)).sort (· ≤ ·)
  set candLocs := (candLocsLiteral W S s).toList
  set pairs₁ := candItems.flatMap (fun i ↦ (candLocsSameZone W S s i).map (fun j ↦ (i, j)))
  set pairs₂ := candItems.flatMap (fun i ↦ candLocs.map (fun l ↦ (i, l)))
  set score₁ : Item × (ℤ × ℤ) → ℝ ×ₗ Item := fun p ↦
    toLex (W.distVal (W.zoneOf p.1) (W.coords p.1) p.2, p.1)
  set score₂ : Item × WarehouseLocation Zone → WithTop ℝ ×ₗ Item := fun p ↦
    toLex (Option.elim (W.walkDist (W.loc p.1) p.2) ⊤ WithTop.some, p.1)
  by_cases hcand : candItems = []
  · simp [pairs₁, pairs₂, hcand]
  · obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil candItems hcand
    have hp₁_ne : pairs₁ ≠ [] := by
      intro h
      have hmem : (i₀, W.depot (W.zoneOf i₀)) ∈ pairs₁ := by
        refine List.mem_flatMap.mpr
          ⟨i₀, hi₀, List.mem_map.mpr ⟨W.depot (W.zoneOf i₀), ?_, rfl⟩⟩
        rw [candLocsSameZone_def, Finset.mem_sort]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      rw [h] at hmem
      simp at hmem
    have hp₂_ne : pairs₂ ≠ [] := by
      intro h
      have hmem : (i₀, W.conveyor (W.zoneOf i₀)) ∈ pairs₂ := by
        refine List.mem_flatMap.mpr
          ⟨i₀, hi₀, List.mem_map.mpr ⟨W.conveyor (W.zoneOf i₀), ?_, rfl⟩⟩
        rw [Finset.mem_toList, candLocsLiteral_def]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [h] at hmem
      simp at hmem
    have harg₁_ne : pairs₁.argmin score₁ ≠ none := by
      intro h; rw [List.argmin_eq_none] at h; exact hp₁_ne h
    have harg₂_ne : pairs₂.argmin score₂ ≠ none := by
      intro h; rw [List.argmin_eq_none] at h; exact hp₂_ne h
    obtain ⟨p₁, hp₁⟩ := Option.ne_none_iff_exists'.mp harg₁_ne
    obtain ⟨p₂, hp₂⟩ := Option.ne_none_iff_exists'.mp harg₂_ne
    have hp₁_mem : p₁ ∈ pairs₁ := List.argmin_mem hp₁
    have hp₂_mem : p₂ ∈ pairs₂ := List.argmin_mem hp₂
    have hp₁_le : ∀ q ∈ pairs₁, score₁ p₁ ≤ score₁ q := (List.argmin_eq_some_iff.mp hp₁).2.1
    have hp₂_le : ∀ q ∈ pairs₂, score₂ p₂ ≤ score₂ q := (List.argmin_eq_some_iff.mp hp₂).2.1
    obtain ⟨i₁, hi₁, hj₁⟩ := List.mem_flatMap.mp hp₁_mem
    obtain ⟨j₁, hj₁_mem, rfl⟩ := List.mem_map.mp hj₁
    have hl₁_ex : ∃ l₁ ∈ candLocs, l₁.zone = W.zoneOf i₁ ∧ l₁.coords = j₁ := by
      rw [candLocsSameZone_def, Finset.mem_sort, Finset.mem_union] at hj₁_mem
      rcases hj₁_mem with himg | hdep
      · rw [Finset.mem_image] at himg
        obtain ⟨k, hk, rfl⟩ := himg
        rw [Finset.mem_filter] at hk
        refine ⟨W.loc k, ?_, hk.2, rfl⟩
        rw [Finset.mem_toList, candLocsLiteral_def]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk.1)
      · rw [Finset.mem_singleton] at hdep
        subst hdep
        refine ⟨W.conveyor (W.zoneOf i₁), ?_, W.conveyor_zone _, W.conveyor_coords _⟩
        rw [Finset.mem_toList, candLocsLiteral_def]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    obtain ⟨l₁, hl₁_mem, hl₁_zone, hl₁_coords⟩ := hl₁_ex
    have hp₁'_mem : (i₁, l₁) ∈ pairs₂ :=
      List.mem_flatMap.mpr ⟨i₁, hi₁, List.mem_map.mpr ⟨l₁, hl₁_mem, rfl⟩⟩
    have hwd₁ : W.walkDist (W.loc i₁) l₁ =
        some (W.distVal (W.zoneOf i₁) (W.coords i₁) j₁) := by
      rw [Warehouse.walkDist_of_eq W (by rw [← Warehouse.zoneOf_def, hl₁_zone]),
        Warehouse.zoneOf_def, Warehouse.coords_def, hl₁_coords]
    have hle₂ : score₂ p₂ ≤ score₂ (i₁, l₁) := hp₂_le (i₁, l₁) hp₁'_mem
    have hs₁' : score₂ (i₁, l₁) =
        toLex (WithTop.some (W.distVal (W.zoneOf i₁) (W.coords i₁) j₁), i₁) := by
      simp [score₂, hwd₁]
    rw [hs₁'] at hle₂
    have hp₂_zone : (W.loc p₂.1).zone = p₂.2.zone := by
      by_contra hne
      have hnone : W.walkDist (W.loc p₂.1) p₂.2 = none := Warehouse.walkDist_of_ne W hne
      have htop : score₂ p₂ = toLex ((⊤ : WithTop ℝ), p₂.1) := by simp [score₂, hnone]
      rw [htop, Prod.Lex.le_iff] at hle₂
      rcases hle₂ with hlt | ⟨heq, _⟩
      · exact not_lt_of_ge le_top hlt
      · exact WithTop.top_ne_coe heq
    have hp₂_sameZone : p₂.2.coords ∈ candLocsSameZone W S s p₂.1 := by
      obtain ⟨i₂, hi₂, hl₂⟩ := List.mem_flatMap.mp hp₂_mem
      obtain ⟨l₂, hl₂_mem, hpl₂⟩ := List.mem_map.mp hl₂
      have hp₂_fst : p₂.1 = i₂ := by rw [← hpl₂]
      have hp₂_snd : p₂.2 = l₂ := by rw [← hpl₂]
      rw [hp₂_fst, hp₂_snd]
      rw [hp₂_fst, hp₂_snd] at hp₂_zone
      rw [Finset.mem_toList, candLocsLiteral_def, Finset.mem_union] at hl₂_mem
      rw [candLocsSameZone_def, Finset.mem_sort, Finset.mem_union]
      rcases hl₂_mem with hl_img | hl_conv
      · rw [Finset.mem_image] at hl_img
        obtain ⟨k, hk, rfl⟩ := hl_img
        refine Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, ?_⟩, rfl⟩)
        rw [Warehouse.zoneOf_def, Warehouse.zoneOf_def, ← hp₂_zone]
      · rw [Finset.mem_image] at hl_conv
        obtain ⟨z, _, rfl⟩ := hl_conv
        rw [Warehouse.conveyor_zone] at hp₂_zone
        rw [← Warehouse.zoneOf_def] at hp₂_zone
        rw [← hp₂_zone, Warehouse.conveyor_coords]
        exact Or.inr (Finset.mem_singleton_self _)
    have hp₂'_mem : (p₂.1, p₂.2.coords) ∈ pairs₁ := by
      obtain ⟨i₂, hi₂, hl₂⟩ := List.mem_flatMap.mp hp₂_mem
      obtain ⟨_, _, hpl₂⟩ := List.mem_map.mp hl₂
      have hp₂_fst : p₂.1 = i₂ := by rw [← hpl₂]
      rw [hp₂_fst]
      exact List.mem_flatMap.mpr
        ⟨i₂, hi₂, List.mem_map.mpr ⟨p₂.2.coords, by rwa [← hp₂_fst], rfl⟩⟩
    have hle₁ : score₁ (i₁, j₁) ≤ score₁ (p₂.1, p₂.2.coords) := hp₁_le (p₂.1, p₂.2.coords) hp₂'_mem
    have hwd₂ : W.walkDist (W.loc p₂.1) p₂.2 =
        some (W.distVal (W.zoneOf p₂.1) (W.coords p₂.1) p₂.2.coords) := by
      rw [Warehouse.walkDist_of_eq W hp₂_zone, Warehouse.zoneOf_def, Warehouse.coords_def]
    have hs₂ : score₂ p₂ =
        toLex (WithTop.some (W.distVal (W.zoneOf p₂.1) (W.coords p₂.1) p₂.2.coords), p₂.1) := by
      simp [score₂, hwd₂]
    have hle₂' : toLex (WithTop.some (W.distVal (W.zoneOf i₁) (W.coords i₁) j₁), i₁) ≤
        score₂ p₂ := by
      rw [hs₂]
      rw [Prod.Lex.le_iff] at hle₁ ⊢
      rcases hle₁ with hlt | ⟨heq, hle⟩
      · exact Or.inl (WithTop.coe_lt_coe.mpr hlt)
      · exact Or.inr ⟨congrArg WithTop.some heq, hle⟩
    have heq_score : score₂ p₂ =
        toLex (WithTop.some (W.distVal (W.zoneOf i₁) (W.coords i₁) j₁), i₁) :=
      le_antisymm hle₂ hle₂'
    rw [hs₂] at heq_score
    have hd_eq : W.distVal (W.zoneOf p₂.1) (W.coords p₂.1) p₂.2.coords =
        W.distVal (W.zoneOf i₁) (W.coords i₁) j₁ := by
      have h1 := congrArg (fun x : WithTop ℝ ×ₗ Item ↦ (ofLex x).1) heq_score
      exact WithTop.coe_inj.mp h1
    have hi_eq : p₂.1 = i₁ := congrArg (fun x : WithTop ℝ ×ₗ Item ↦ (ofLex x).2) heq_score
    rw [hp₁, hp₂]
    simp only [Option.map_some]
    rw [hwd₂, hd_eq, hi_eq]


/-! ### Tightness lower bound for DGA (`O(n^4)`) -/

/-- Tightness witness confirming Lemma 4.1's `O(n^4)` bound for DGA: for every `n : ℕ`,
`gridCounterexample n` satisfies all standing JOSABPP assumptions, executes
`12 * dgaDistEvals (gridCounterexample n) = n (n + 1)^2 (n + 2)` inner-loop distance
evaluations (`Ω(n^4)`), and rules out any `O(n^3)` bound. -/
theorem erratum3_dga_not_cubic_counterexample :
    (∀ n : ℕ,
      (gridCounterexample n).toWarehouse.HasSufficientInventory ∧
      (gridCounterexample n).toWarehouse.HasNonemptyOrders ∧
      (gridCounterexample n).toWarehouse.IsMetricZoneDist ∧
      (∀ a, (gridCounterexample n).toWarehouse.volVal a ≤ (gridCounterexample n).picklistVolVal) ∧
      (gridCounterexample n).itemGoal ≤
        (∑ o : Fin n, (gridCounterexample n).toWarehouse.orderArticles o).card) ∧
    (∀ n : ℕ, 12 * dgaDistEvals (gridCounterexample n) = n * (n + 1) ^ 2 * (n + 2)) ∧
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (dgaDistEvals (gridCounterexample n) : ℝ) ≤ C * (n : ℝ) ^ 3 :=
  ⟨fun n ↦ ⟨gridCounterexample_hasSufficientInventory n,
      gridCounterexample_hasNonemptyOrders n,
      gridCounterexample_isMetricZoneDist n,
      gridCounterexample_vol_le n,
      gridCounterexample_goal_le n⟩,
    gridCounterexample_dgaDistEvals,
    not_dgaDistEvals_cubic⟩

/-- Upper bound matching Lemma 4.1 for DGA: `dgaSteps` is `O(|I|^3 (|I| + |Z|))` in general and
`O(|I|^4)` whenever `|Z| ≤ c * |I|`. -/
theorem erratum3_dga_repaired_quartic {A Z O I : ℕ → Type*}
    [∀ k, Fintype (Z k)] [∀ k, Fintype (O k)] [∀ k, Fintype (I k)]
    [∀ k, LinearOrder (Z k)] [∀ k, LinearOrder (A k)]
    [∀ k, LinearOrder (O k)] [∀ k, LinearOrder (I k)]
    (J : ∀ k, Josabpp (A k) (Z k) (O k) (I k))
    (hinv : ∀ k, (J k).toWarehouse.HasSufficientInventory)
    (hord : ∀ k, (J k).toWarehouse.HasNonemptyOrders)
    {c : ℕ} (hz : ∀ k, Fintype.card (Z k) ≤ c * Fintype.card (I k)) :
    (fun k ↦ (dgaSteps (J k) : ℝ)) =O[Filter.atTop]
        (fun k ↦ (Fintype.card (I k) : ℝ) ^ 3 *
          ((Fintype.card (I k) : ℝ) + (Fintype.card (Z k) : ℝ))) ∧
      (fun k ↦ (dgaSteps (J k) : ℝ)) =O[Filter.atTop] (fun k ↦ (Fintype.card (I k) : ℝ) ^ 4) :=
  ⟨dgaSteps_isBigO J hinv hord, dgaSteps_isBigO_pow_four J hinv hord hz⟩

/-! ### Tightness lower bound for RDGA (`O(|I|^3)`) and `rdgaFast` (`O(|I|^2)`) -/

/-- Tightness witness confirming Section 4's `O(|I|^3)` bound for RDGA when retaining DGA's
pairwise item-to-`L` search (`rdgaGreedy`):
`6 * rdgaGreedyDistEvals (gridCounterexample n) sel = n (n + 1) (n + 2)` (`Ω(n^3)`) for every
selector `sel`, ruling out any `O(n^2)` upper bound. -/
theorem erratum4_rdgaGreedy_not_quadratic_counterexample :
    (∀ n : ℕ, ∀ sel : (O : Finset (Fin n)) → O.Nonempty → {o : Fin n // o ∈ O},
      6 * rdgaGreedyDistEvals (gridCounterexample n) sel = n * (n + 1) * (n + 2)) ∧
    ∀ sel : (∀ n : ℕ, (O : Finset (Fin n)) → O.Nonempty → {o : Fin n // o ∈ O}),
      ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        (rdgaGreedyDistEvals (gridCounterexample n) (sel n) : ℝ) ≤ C * (n : ℝ) ^ 2 :=
  ⟨gridCounterexample_rdgaGreedyDistEvals, not_rdgaGreedyDistEvals_quadratic⟩

/-- Quadratic-time depot-nearest RDGA variant `rdgaFast`: single-pass depot-nearest item selection
yields a feasible JOSABPP plan in `O(|I| (|I| + |Z|))` steps (`O(|I|^2)` whenever
`|Z| ≤ c * |I|`). -/
theorem erratum4_rdgaFast_repaired_quadratic {A Z O I : ℕ → Type*}
    [∀ k, Fintype (Z k)] [∀ k, Fintype (O k)] [∀ k, Fintype (I k)]
    [∀ k, LinearOrder (Z k)] [∀ k, LinearOrder (A k)]
    [∀ k, DecidableEq (O k)] [∀ k, LinearOrder (I k)]
    (J : ∀ k, Josabpp (A k) (Z k) (O k) (I k))
    (sel : ∀ k, (Oset : Finset (O k)) → Oset.Nonempty → {o : O k // o ∈ Oset})
    (hQ : ∀ k, (J k).itemGoal = 0 ∨ 0 < (J k).maxOrdersPerBatch)
    (hinv : ∀ k, (J k).toWarehouse.HasSufficientInventory)
    (hord : ∀ k, (J k).toWarehouse.HasNonemptyOrders)
    (hvol : ∀ k (a : A k), (J k).toWarehouse.volVal a ≤ (J k).picklistVolVal)
    (hgoal : ∀ k, (J k).itemGoal ≤ (∑ o : O k, (J k).toWarehouse.orderArticles o).card)
    {c : ℕ} (hz : ∀ k, Fintype.card (Z k) ≤ c * Fintype.card (I k)) :
    (∀ k, let res := rdgaFast (J k) (sel k); (J k).IsFeasiblePlan res.1 res.2.1 res.2.2) ∧
      (fun k ↦ (rdgaFastSteps (J k) (sel k) : ℝ)) =O[Filter.atTop]
        (fun k ↦ (Fintype.card (I k) : ℝ) *
          ((Fintype.card (I k) : ℝ) + (Fintype.card (Z k) : ℝ))) ∧
      (fun k ↦ (rdgaFastSteps (J k) (sel k) : ℝ)) =O[Filter.atTop]
        (fun k ↦ (Fintype.card (I k) : ℝ) ^ 2) :=
  ⟨fun k ↦ rdgaFast_feasible (J k) (sel k) (hQ k) (hinv k) (hord k) (hvol k) (hgoal k),
    rdgaFastSteps_isBigO J sel hinv hord,
    rdgaFastSteps_isBigO_pow_two J sel hinv hord hz⟩

end Papers.arxiv_2401_04563
