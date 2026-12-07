module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdoulaye Ndiaye, "Parallel Execution Fee
   Mechanisms", arXiv:2410.09555 (v2), https://arxiv.org/abs/2410.09555. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Section 2 Two-Queue Execution Example

This module formalizes Section 2 (*The Problem of Execution in Standard TFMs: An Example*) and
Figures 1–4 of Abdoulaye Ndiaye, *Parallel Execution Fee Mechanisms* (`arXiv:2410.09555v2`),
comparing raw-value global ordering under a uniform inclusion price against market
value-weighted ordering (`a_i / E[v_a]`, `b_i / E[v_b]`) over exact rational arithmetic (`ℚ`).
Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_09555

/-- Identifier for the two parallel transaction queues (`Queue A` and `Queue B`). -/
inductive QueueId where
  | A | B
  deriving DecidableEq, Repr

/-- Discrete transaction bid with its target queue, arrival/tie-break priority index (smaller
index breaks ties earlier), and valuation over `ℚ`. -/
@[ext]
structure TxBid where
  /-- Target parallel queue (`Queue A` or `Queue B`). -/
  queue : QueueId
  /-- Arrival / tie-breaking priority index (smaller index breaks ties earlier). -/
  priority : ℕ
  /-- Transaction valuation over `ℚ`. -/
  value : ℚ
  deriving DecidableEq, Repr

/-- Normalized bid `tx.value / expectedQueueValue tx.queue` under market value-weighted
ordering. -/
@[expose] def marketValueWeightedBid (expectedQueueValue : QueueId → ℚ) (tx : TxBid) : ℚ :=
  tx.value / expectedQueueValue tx.queue

theorem marketValueWeightedBid_def :
    marketValueWeightedBid =
      fun expectedQueueValue tx ↦ tx.value / expectedQueueValue tx.queue := rfl

@[simp]
theorem marketValueWeightedBid_apply (expectedQueueValue : QueueId → ℚ) (tx : TxBid) :
    marketValueWeightedBid expectedQueueValue tx = tx.value / expectedQueueValue tx.queue := rfl

/-- Transaction record with its value replaced by its market value-weighted bid. -/
@[expose] def normalizedTx (expectedQueueValue : QueueId → ℚ) (tx : TxBid) : TxBid :=
  { tx with value := marketValueWeightedBid expectedQueueValue tx }

@[simp] theorem normalizedTx_queue (expectedQueueValue : QueueId → ℚ) (tx : TxBid) :
    (normalizedTx expectedQueueValue tx).queue = tx.queue := rfl
@[simp] theorem normalizedTx_priority (expectedQueueValue : QueueId → ℚ) (tx : TxBid) :
    (normalizedTx expectedQueueValue tx).priority = tx.priority := rfl
@[simp] theorem normalizedTx_value (expectedQueueValue : QueueId → ℚ) (tx : TxBid) :
    (normalizedTx expectedQueueValue tx).value = marketValueWeightedBid expectedQueueValue tx :=
  rfl

/-- Ordering relation placing `x` before `y` when `score y < score x`, breaking ties by smaller
arrival/priority index `x.priority ≤ y.priority`. -/
@[expose] def txOrder (score : TxBid → ℚ) (x y : TxBid) : Prop :=
  score y < score x ∨ (score x = score y ∧ x.priority ≤ y.priority)

theorem txOrder_def :
    txOrder = fun score x y ↦
      score y < score x ∨ (score x = score y ∧ x.priority ≤ y.priority) := rfl

theorem txOrder_iff (score : TxBid → ℚ) (x y : TxBid) :
    txOrder score x y ↔
      score y < score x ∨ (score x = score y ∧ x.priority ≤ y.priority) := by rfl

/-- Decidable instance for the queue transaction ordering `txOrder score`. -/
scoped instance instDecidableRelTxOrder (score : TxBid → ℚ) :
    DecidableRel (txOrder score) :=
  fun x y ↦
    if hlt : score y < score x then isTrue (Or.inl hlt)
    else if heq : score x = score y then
      if hp : x.priority ≤ y.priority then isTrue (Or.inr ⟨heq, hp⟩)
      else isFalse (by rintro (h | ⟨_, h⟩) <;> contradiction)
    else isFalse (by rintro (h | ⟨h, _⟩) <;> contradiction)

scoped instance instIsTransTxOrder (score : TxBid → ℚ) : IsTrans TxBid (txOrder score) where
  trans x y z := by
    rw [txOrder_iff, txOrder_iff, txOrder_iff]
    rintro (hxy | ⟨hxy, hpxy⟩) (hyz | ⟨hyz, hpyz⟩)
    · exact Or.inl (hyz.trans hxy)
    · exact Or.inl (hyz ▸ hxy)
    · exact Or.inl (hxy.symm ▸ hyz)
    · exact Or.inr ⟨hxy.trans hyz, le_trans hpxy hpyz⟩

scoped instance instTotalTxOrder (score : TxBid → ℚ) : Std.Total (txOrder score) where
  total x y := by
    rw [txOrder_iff, txOrder_iff]
    rcases lt_trichotomy (score x) (score y) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total x.priority y.priority with hp | hp
      · exact Or.inl (Or.inr ⟨heq, hp⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hp⟩)
    · exact Or.inl (Or.inl hgt)

/-- Globally ordered transaction list sorted by descending `score` and ascending `priority`. -/
@[expose] def orderTransactions (score : TxBid → ℚ) (txs : List TxBid) : List TxBid :=
  txs.insertionSort (txOrder score)

theorem orderTransactions_def :
    orderTransactions = fun score txs ↦ txs.insertionSort (txOrder score) := rfl

theorem orderTransactions_pairwise (score : TxBid → ℚ) (txs : List TxBid) :
    (orderTransactions score txs).Pairwise (txOrder score) :=
  List.pairwise_insertionSort (txOrder score) txs

theorem orderTransactions_perm (score : TxBid → ℚ) (txs : List TxBid) :
    (orderTransactions score txs).Perm txs :=
  List.perm_insertionSort (txOrder score) txs

/-- Top-`k` transactions selected for execution under global capacity `k` and scoring rule
`score`. -/
@[expose] def selectTopK (k : ℕ) (score : TxBid → ℚ) (txs : List TxBid) : List TxBid :=
  (orderTransactions score txs).take k

theorem selectTopK_def :
    selectTopK = fun k score txs ↦ (orderTransactions score txs).take k := rfl

@[simp]
theorem selectTopK_zero (score : TxBid → ℚ) (txs : List TxBid) : selectTopK 0 score txs = [] := rfl

theorem selectTopK_length_le (k : ℕ) (score : TxBid → ℚ) (txs : List TxBid) :
    (selectTopK k score txs).length ≤ k :=
  List.length_take_le k (orderTransactions score txs)

/-- Unexecuted transactions remaining in the backlog after selecting the top `k` transactions. -/
@[expose] def remainingBacklog (k : ℕ) (score : TxBid → ℚ) (txs : List TxBid) : List TxBid :=
  (orderTransactions score txs).drop k

theorem remainingBacklog_def :
    remainingBacklog = fun k score txs ↦ (orderTransactions score txs).drop k := rfl

@[simp]
theorem remainingBacklog_zero (score : TxBid → ℚ) (txs : List TxBid) :
    remainingBacklog 0 score txs = orderTransactions score txs := rfl

theorem selectTopK_append_remainingBacklog (k : ℕ) (score : TxBid → ℚ) (txs : List TxBid) :
    selectTopK k score txs ++ remainingBacklog k score txs = orderTransactions score txs :=
  List.take_append_drop k (orderTransactions score txs)

/-- Sublist of transactions belonging to queue `q`. -/
@[expose] def queueSubset (q : QueueId) (txs : List TxBid) : List TxBid :=
  txs.filter (fun tx ↦ decide (tx.queue = q))

@[simp]
theorem queueSubset_nil (q : QueueId) : queueSubset q [] = [] := rfl

/-- Number of transactions in `txs` belonging to queue `q`. -/
@[expose] def queueCount (q : QueueId) (txs : List TxBid) : ℕ :=
  (queueSubset q txs).length

@[simp]
theorem queueCount_nil (q : QueueId) : queueCount q [] = 0 := rfl

@[simp]
theorem queueCount_append (q : QueueId) (xs ys : List TxBid) :
    queueCount q (xs ++ ys) = queueCount q xs + queueCount q ys := by
  simp [queueCount, queueSubset, List.filter_append]

/-- Arithmetic mean of transaction values in a list over `ℚ`. -/
@[expose] def meanValue (txs : List TxBid) : ℚ :=
  (txs.map TxBid.value).sum / (txs.length : ℚ)

theorem meanValue_def :
    meanValue = fun txs ↦ (txs.map TxBid.value).sum / (txs.length : ℚ) := rfl

/-! ### Section 2 Numerical Instance (`FCW_25.tex:72-208`) -/

/-- Global per-period execution capacity (`5` transactions across both queues). -/
@[expose] def exampleCapacity : ℕ := 5

/-- Initial transaction `a₁` in Queue A with value `15`. -/
@[expose] def txA1 : TxBid := ⟨.A, 1, 15⟩
/-- Initial transaction `a₂` in Queue A with value `10`. -/
@[expose] def txA2 : TxBid := ⟨.A, 3, 10⟩
/-- Initial transaction `a₃` in Queue A with value `5`. -/
@[expose] def txA3 : TxBid := ⟨.A, 5, 5⟩
/-- Initial transaction `b₁` in Queue B with value `8`. -/
@[expose] def txB1 : TxBid := ⟨.B, 2, 8⟩
/-- Initial transaction `b₂` in Queue B with value `6`. -/
@[expose] def txB2 : TxBid := ⟨.B, 4, 6⟩
/-- Initial transaction `b₃` in Queue B with value `4`. -/
@[expose] def txB3 : TxBid := ⟨.B, 6, 4⟩
/-- Newly arrived transaction `a₄*` in Queue A with value `12`. -/
@[expose] def txA4Star : TxBid := ⟨.A, 7, 12⟩
/-- Newly arrived transaction `a₅*` in Queue A with value `7`. -/
@[expose] def txA5Star : TxBid := ⟨.A, 9, 7⟩
/-- Newly arrived transaction `b₄*` in Queue B with value `5`. -/
@[expose] def txB4Star : TxBid := ⟨.B, 8, 5⟩
/-- Newly arrived transaction `b₅*` in Queue B with value `7`. -/
@[expose] def txB5Star : TxBid := ⟨.B, 10, 7⟩

/-- Initial transactions `[a₁, a₂, a₃]` in Queue A (`[15, 10, 5]`). -/
@[expose] def queueAInitial : List TxBid := [txA1, txA2, txA3]
/-- Initial transactions `[b₁, b₂, b₃]` in Queue B (`[8, 6, 4]`). -/
@[expose] def queueBInitial : List TxBid := [txB1, txB2, txB3]
/-- Newly arrived transactions `[a₄*, a₅*]` in Queue A (`[12, 7]`). -/
@[expose] def queueAArrivals : List TxBid := [txA4Star, txA5Star]
/-- Newly arrived transactions `[b₄*, b₅*]` in Queue B (`[5, 7]`). -/
@[expose] def queueBArrivals : List TxBid := [txB4Star, txB5Star]

/-- Combined pool of initial and newly arrived transactions across Queues A and B. -/
@[expose] def allExampleTxs : List TxBid :=
  queueAInitial ++ queueBInitial ++ queueAArrivals ++ queueBArrivals

/-- Expected transaction value by queue: `E[v_a] = 10` and `E[v_b] = 6`. -/
@[expose] def exampleExpectedValue : QueueId → ℚ
  | .A => 10
  | .B => 6

@[simp]
theorem exampleExpectedValue_A : exampleExpectedValue .A = 10 := rfl

@[simp]
theorem exampleExpectedValue_B : exampleExpectedValue .B = 6 := rfl

/-- Initial Queue A' normalized bids `[a'₁, a'₂, a'₃]`. -/
@[expose] def queueANormalizedInitial : List TxBid :=
  queueAInitial.map (normalizedTx exampleExpectedValue)

/-- Initial Queue B' normalized bids `[b'₁, b'₂, b'₃]`. -/
@[expose] def queueBNormalizedInitial : List TxBid :=
  queueBInitial.map (normalizedTx exampleExpectedValue)

/-- Verification of initial queue expected values (`E[v_a] = 10`, `E[v_b] = 6`). -/
theorem example_expected_values :
    meanValue queueAInitial = 10 ∧ meanValue queueBInitial = 6 := by
  decide +kernel

/-- Verification of normalized initial and arrival bids (`a'_i = a_i / 10`, `b'_i = b_i / 6`)
and unit normalized expected values (`E[v_{a'}] = 1`, `E[v_{b'}] = 1`). -/
theorem example_normalized_bids :
    queueANormalizedInitial.map TxBid.value = [3 / 2, 1, 1 / 2] ∧
    queueBNormalizedInitial.map TxBid.value = [4 / 3, 1, 2 / 3] ∧
    meanValue queueANormalizedInitial = 1 ∧
    meanValue queueBNormalizedInitial = 1 ∧
    marketValueWeightedBid exampleExpectedValue txA4Star = 6 / 5 ∧
    marketValueWeightedBid exampleExpectedValue txA5Star = 7 / 10 ∧
    marketValueWeightedBid exampleExpectedValue txB4Star = 5 / 6 ∧
    marketValueWeightedBid exampleExpectedValue txB5Star = 7 / 6 := by
  decide +kernel

private theorem orderTransactions_raw :
    orderTransactions TxBid.value allExampleTxs =
      [txA1, txA4Star, txA2, txB1, txA5Star, txB5Star, txB2, txA3, txB4Star, txB3] := by
  simp only [orderTransactions, allExampleTxs, queueAInitial, queueBInitial, queueAArrivals,
    queueBArrivals, List.nil_append, List.cons_append, List.insertionSort_nil,
    List.insertionSort_cons, List.orderedInsert_nil, List.orderedInsert_cons]
  repeat
    first
    | (rw [ite_eq_left_iff.mpr ?_]; swap
       · intro hnc; exfalso; revert hnc
         dsimp only [txOrder, txA1, txA2, txA3, txB1, txB2, txB3, txA4Star, txA5Star, txB4Star,
           txB5Star]; norm_num)
    | (rw [ite_eq_right_iff.mpr ?_]; swap
       · intro hc; exfalso; revert hc
         dsimp only [txOrder, txA1, txA2, txA3, txB1, txB2, txB3, txA4Star, txA5Star, txB4Star,
           txB5Star]; norm_num)
    | simp only [List.orderedInsert_cons, List.orderedInsert_nil]
  rw [ite_eq_left_iff.mpr ?_]
  intro hnc; exfalso; revert hnc; dsimp only [txOrder, txA1, txA4Star]; norm_num

private theorem orderTransactions_mvw :
    orderTransactions (marketValueWeightedBid exampleExpectedValue) allExampleTxs =
      [txA1, txB1, txA4Star, txB5Star, txA2, txB2, txB4Star, txA5Star, txB3, txA3] := by
  simp only [orderTransactions, allExampleTxs, queueAInitial, queueBInitial, queueAArrivals,
    queueBArrivals, List.nil_append, List.cons_append, List.insertionSort_nil,
    List.insertionSort_cons, List.orderedInsert_nil, List.orderedInsert_cons]
  repeat
    first
    | (rw [ite_eq_left_iff.mpr ?_]; swap
       · intro hnc; exfalso; revert hnc
         dsimp only [txOrder, marketValueWeightedBid, exampleExpectedValue, txA1, txA2, txA3, txB1,
           txB2, txB3, txA4Star, txA5Star, txB4Star, txB5Star]; norm_num)
    | (rw [ite_eq_right_iff.mpr ?_]; swap
       · intro hc; exfalso; revert hc
         dsimp only [txOrder, marketValueWeightedBid, exampleExpectedValue, txA1, txA2, txA3, txB1,
           txB2, txB3, txA4Star, txA5Star, txB4Star, txB5Star]; norm_num)
    | simp only [List.orderedInsert_cons, List.orderedInsert_nil]
  rw [ite_eq_left_iff.mpr ?_]
  intro hnc; exfalso; revert hnc
  dsimp only [txOrder, marketValueWeightedBid, exampleExpectedValue, txA1, txB1]; norm_num

/-- Exact execution sequence and remaining per-queue backlogs under raw-value global ordering
with capacity `5` (`fig: global_order`). -/
theorem globalOrdering_execution_sequence :
    selectTopK exampleCapacity TxBid.value allExampleTxs =
      [txA1, txA4Star, txA2, txB1, txA5Star] ∧
    queueSubset .A (remainingBacklog exampleCapacity TxBid.value allExampleTxs) = [txA3] ∧
    queueSubset .B (remainingBacklog exampleCapacity TxBid.value allExampleTxs) =
      [txB5Star, txB2, txB4Star, txB3] := by
  simp only [selectTopK, remainingBacklog, orderTransactions_raw]
  decide

/-- Executed and remaining transaction counts per queue under raw-value global ordering:
`4` executed and `1` remaining in Queue A; `1` executed and `4` remaining in Queue B. -/
theorem globalOrdering_execution_counts :
    queueCount .A (selectTopK exampleCapacity TxBid.value allExampleTxs) = 4 ∧
    queueCount .B (selectTopK exampleCapacity TxBid.value allExampleTxs) = 1 ∧
    queueCount .A (remainingBacklog exampleCapacity TxBid.value allExampleTxs) = 1 ∧
    queueCount .B (remainingBacklog exampleCapacity TxBid.value allExampleTxs) = 4 := by
  simp only [selectTopK, remainingBacklog, orderTransactions_raw]
  decide

/-- Exact execution sequence and remaining per-queue backlogs under market value-weighted
ordering with capacity `5` (`fig: mvw_ordering`). -/
theorem mvwOrdering_execution_sequence :
    let mvwScore := marketValueWeightedBid exampleExpectedValue
    selectTopK exampleCapacity mvwScore allExampleTxs =
      [txA1, txB1, txA4Star, txB5Star, txA2] ∧
    queueSubset .A (remainingBacklog exampleCapacity mvwScore allExampleTxs) =
      [txA5Star, txA3] ∧
    queueSubset .B (remainingBacklog exampleCapacity mvwScore allExampleTxs) =
      [txB2, txB4Star, txB3] := by
  dsimp only
  simp only [selectTopK, remainingBacklog, orderTransactions_mvw]
  decide

/-- Executed and remaining transaction counts per queue under market value-weighted ordering:
`3` executed and `2` remaining in Queue A'; `2` executed and `3` remaining in Queue B',
strictly improving Queue B's throughput (`1 < 2`). -/
theorem mvwOrdering_execution_counts :
    let mvwScore := marketValueWeightedBid exampleExpectedValue
    queueCount .A (selectTopK exampleCapacity mvwScore allExampleTxs) = 3 ∧
    queueCount .B (selectTopK exampleCapacity mvwScore allExampleTxs) = 2 ∧
    queueCount .A (remainingBacklog exampleCapacity mvwScore allExampleTxs) = 2 ∧
    queueCount .B (remainingBacklog exampleCapacity mvwScore allExampleTxs) = 3 ∧
    queueCount .B (selectTopK exampleCapacity TxBid.value allExampleTxs) <
      queueCount .B (selectTopK exampleCapacity mvwScore allExampleTxs) := by
  dsimp only
  simp only [selectTopK, remainingBacklog, orderTransactions_raw, orderTransactions_mvw]
  decide

end Papers.arxiv_2410_09555
