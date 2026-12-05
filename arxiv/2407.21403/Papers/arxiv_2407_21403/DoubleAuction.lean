module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Vieira Fernandes, Nicolas Christin,
   Soummya Kar, "Peer-to-Peer (P2P) Electricity Markets for Low Voltage Networks",
   arXiv:2407.21403, https://arxiv.org/abs/2407.21403. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Double Auction Market Matching for P2P Electricity Markets

Formalization of the peer-to-peer (P2P) electricity market order model and double auction
matching algorithm from `arXiv:2407.21403` (Methods -- System Setup), including both the
literal ascending-bid / descending-ask matching loop (`runDoubleAuction`) and the
descending-bid / ascending-ask ordering described in the surrounding prose
(`runDoubleAuctionOptimalOrder`).

## Main declarations

- **Order and trade structures**: `BuyOrder`, `SellOrder`, `P2PTrade`, `DoubleAuctionResult`.
- **Quantity aggregation**: `totalTradeQty`, `totalBuyQty`, `totalSellQty`, `busSoldQty`,
  `busBoughtQty`, `busBuyQty`, `busSellQty`, `orderSoldQty`, `orderBoughtQty`, `orderBuyQty`,
  `orderSellQty`.
- **Sorting and matching algorithm**: `sortBuysAsc`, `sortSellsDesc`, `sortBuysDesc`,
  `sortSellsAsc`, `matchBuyOrder`, `matchOrdersAux`, `runDoubleAuction`,
  `runDoubleAuctionOptimalOrder`.
- **Correctness, conservation, and compatibility**: sorting permutation and `Pairwise`
  guarantees, trade positivity, residual nonnegativity and upper bounds, exact global,
  per-bus, and per-order quantity conservation, capacity bounds, and price compatibility.
- **Sorting-direction counterexample and partial-fill example**: concrete two-buyer, two-seller
  counterexample demonstrating the divergence between `runDoubleAuction` and
  `runDoubleAuctionOptimalOrder`, and a three-bus partial-fill example.

## Source correspondence

- `methods.tex`.

## Formalization Notes

- In `methods.tex`, the pseudocode sorts buy orders by increasing
  bid price and sell orders by decreasing ask price, whereas the accompanying prose states that
  the ordering scheme pairs the highest willing buyer with the lowest willing seller. The
  counterexample `counterexampleBuys` / `counterexampleSells` proves that these two orderings
  yield distinct matchings and distinct total matched quantities.
-/

@[expose] public section

namespace Papers.arxiv_2407_21403

section Structures

/-- A buy order submitted at a network bus with an order identifier, willing-to-pay bid price,
and desired electricity quantity. -/
@[ext]
structure BuyOrder (V : Type*) where
  /-- Network bus submitting the buy order. -/
  bus : V
  /-- Identifier of the buy order. -/
  orderId : ℕ
  /-- Maximum price per unit the buyer is willing to pay. -/
  bidPrice : ℝ
  /-- Desired electricity quantity. -/
  quantity : ℝ

/-- A sell order submitted at a network bus with an order identifier, asking price, and available
electricity quantity. -/
@[ext]
structure SellOrder (V : Type*) where
  /-- Network bus submitting the sell order. -/
  bus : V
  /-- Identifier of the sell order. -/
  orderId : ℕ
  /-- Minimum price per unit the seller is willing to accept. -/
  askPrice : ℝ
  /-- Available electricity quantity. -/
  quantity : ℝ

/-- A bilateral P2P trade matching a sell order and a buy order with a traded quantity. -/
@[ext]
structure P2PTrade (V : Type*) where
  /-- Bus of the selling participant. -/
  sellerBus : V
  /-- Identifier of the matched sell order. -/
  sellerId : ℕ
  /-- Bus of the buying participant. -/
  buyerBus : V
  /-- Identifier of the matched buy order. -/
  buyerId : ℕ
  /-- Matched electricity quantity. -/
  quantity : ℝ

/-- Output of the double auction matching algorithm: the list of generated trades, updated
residual buy and sell orders, and total matched quantity. -/
@[ext]
structure DoubleAuctionResult (V : Type*) where
  /-- List of bilateral P2P trades produced by the matching pass. -/
  trades : List (P2PTrade V)
  /-- Buy orders with updated remaining unfulfilled quantities. -/
  residualBuy : List (BuyOrder V)
  /-- Sell orders with updated remaining unfulfilled quantities. -/
  residualSell : List (SellOrder V)
  /-- Sum of quantities across all generated trades. -/
  totalQuantity : ℝ

end Structures

section Quantities

variable {V : Type*}

private lemma sum_map_nonneg {α : Type*} {l : List α} {q : α → ℝ}
    (h : ∀ x ∈ l, 0 ≤ q x) : 0 ≤ (l.map q).sum := by
  refine List.sum_nonneg fun y hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact h x hx

private lemma sum_map_ite_nonneg {α : Type*} {l : List α} {p : α → Prop} [DecidablePred p]
    {q : α → ℝ} (h : ∀ x ∈ l, 0 ≤ q x) :
    0 ≤ (l.map fun x ↦ if p x then q x else 0).sum := by
  refine sum_map_nonneg fun x hx ↦ ?_
  split_ifs
  · exact h x hx
  · exact le_rfl

/-- Total traded quantity across a list of P2P trades. -/
def totalTradeQty (ts : List (P2PTrade V)) : ℝ := (ts.map (·.quantity)).sum
theorem totalTradeQty_def (ts : List (P2PTrade V)) :
    totalTradeQty ts = (ts.map (·.quantity)).sum := rfl
@[simp, grind =] theorem totalTradeQty_nil :
    totalTradeQty ([] : List (P2PTrade V)) = 0 := by simp [totalTradeQty]
@[simp, grind =] theorem totalTradeQty_cons (t : P2PTrade V) (ts : List (P2PTrade V)) :
    totalTradeQty (t :: ts) = t.quantity + totalTradeQty ts := by simp [totalTradeQty]
@[simp, grind =] theorem totalTradeQty_append (ts₁ ts₂ : List (P2PTrade V)) :
    totalTradeQty (ts₁ ++ ts₂) = totalTradeQty ts₁ + totalTradeQty ts₂ := by simp [totalTradeQty]
/-- Permutation invariance of `totalTradeQty`. -/
theorem totalTradeQty_perm {ts₁ ts₂ : List (P2PTrade V)} (h : List.Perm ts₁ ts₂) :
    totalTradeQty ts₁ = totalTradeQty ts₂ := (h.map _).sum_eq
/-- Nonnegativity of `totalTradeQty` when every trade quantity is nonnegative. -/
theorem totalTradeQty_nonneg {ts : List (P2PTrade V)} (h : ∀ t ∈ ts, 0 ≤ t.quantity) :
    0 ≤ totalTradeQty ts := sum_map_nonneg h

/-- Total requested quantity across a list of buy orders. -/
def totalBuyQty (D : List (BuyOrder V)) : ℝ := (D.map (·.quantity)).sum
theorem totalBuyQty_def (D : List (BuyOrder V)) :
    totalBuyQty D = (D.map (·.quantity)).sum := rfl
@[simp, grind =] theorem totalBuyQty_nil :
    totalBuyQty ([] : List (BuyOrder V)) = 0 := by simp [totalBuyQty]
@[simp, grind =] theorem totalBuyQty_cons (b : BuyOrder V) (D : List (BuyOrder V)) :
    totalBuyQty (b :: D) = b.quantity + totalBuyQty D := by simp [totalBuyQty]
@[simp, grind =] theorem totalBuyQty_append (D₁ D₂ : List (BuyOrder V)) :
    totalBuyQty (D₁ ++ D₂) = totalBuyQty D₁ + totalBuyQty D₂ := by simp [totalBuyQty]
/-- Permutation invariance of `totalBuyQty`. -/
theorem totalBuyQty_perm {D₁ D₂ : List (BuyOrder V)} (h : List.Perm D₁ D₂) :
    totalBuyQty D₁ = totalBuyQty D₂ := (h.map _).sum_eq
/-- Nonnegativity of `totalBuyQty` when every buy-order quantity is nonnegative. -/
theorem totalBuyQty_nonneg {D : List (BuyOrder V)} (h : ∀ b ∈ D, 0 ≤ b.quantity) :
    0 ≤ totalBuyQty D := sum_map_nonneg h

/-- Total available quantity across a list of sell orders. -/
def totalSellQty (S : List (SellOrder V)) : ℝ := (S.map (·.quantity)).sum
theorem totalSellQty_def (S : List (SellOrder V)) :
    totalSellQty S = (S.map (·.quantity)).sum := rfl
@[simp, grind =] theorem totalSellQty_nil :
    totalSellQty ([] : List (SellOrder V)) = 0 := by simp [totalSellQty]
@[simp, grind =] theorem totalSellQty_cons (s : SellOrder V) (S : List (SellOrder V)) :
    totalSellQty (s :: S) = s.quantity + totalSellQty S := by simp [totalSellQty]
@[simp, grind =] theorem totalSellQty_append (S₁ S₂ : List (SellOrder V)) :
    totalSellQty (S₁ ++ S₂) = totalSellQty S₁ + totalSellQty S₂ := by simp [totalSellQty]
/-- Permutation invariance of `totalSellQty`. -/
theorem totalSellQty_perm {S₁ S₂ : List (SellOrder V)} (h : List.Perm S₁ S₂) :
    totalSellQty S₁ = totalSellQty S₂ := (h.map _).sum_eq
/-- Nonnegativity of `totalSellQty` when every sell-order quantity is nonnegative. -/
theorem totalSellQty_nonneg {S : List (SellOrder V)} (h : ∀ s ∈ S, 0 ≤ s.quantity) :
    0 ≤ totalSellQty S := sum_map_nonneg h

section DecidableBus

variable [DecidableEq V]

/-- Total quantity sold by bus `v` across a list of trades. -/
def busSoldQty (ts : List (P2PTrade V)) (v : V) : ℝ :=
  (ts.map fun t ↦ if t.sellerBus = v then t.quantity else 0).sum
theorem busSoldQty_def (ts : List (P2PTrade V)) (v : V) :
    busSoldQty ts v = (ts.map fun t ↦ if t.sellerBus = v then t.quantity else 0).sum := rfl
@[simp, grind =] theorem busSoldQty_nil (v : V) :
    busSoldQty ([] : List (P2PTrade V)) v = 0 := by simp [busSoldQty]
@[simp, grind =] theorem busSoldQty_cons (t : P2PTrade V) (ts : List (P2PTrade V)) (v : V) :
    busSoldQty (t :: ts) v =
      (if t.sellerBus = v then t.quantity else 0) + busSoldQty ts v := by simp [busSoldQty]
@[simp, grind =] theorem busSoldQty_append (ts₁ ts₂ : List (P2PTrade V)) (v : V) :
    busSoldQty (ts₁ ++ ts₂) v = busSoldQty ts₁ v + busSoldQty ts₂ v := by simp [busSoldQty]
/-- Permutation invariance of `busSoldQty`. -/
theorem busSoldQty_perm {ts₁ ts₂ : List (P2PTrade V)} (h : List.Perm ts₁ ts₂) (v : V) :
    busSoldQty ts₁ v = busSoldQty ts₂ v := (h.map _).sum_eq

/-- Total quantity bought by bus `v` across a list of trades. -/
def busBoughtQty (ts : List (P2PTrade V)) (v : V) : ℝ :=
  (ts.map fun t ↦ if t.buyerBus = v then t.quantity else 0).sum
theorem busBoughtQty_def (ts : List (P2PTrade V)) (v : V) :
    busBoughtQty ts v = (ts.map fun t ↦ if t.buyerBus = v then t.quantity else 0).sum := rfl
@[simp, grind =] theorem busBoughtQty_nil (v : V) :
    busBoughtQty ([] : List (P2PTrade V)) v = 0 := by simp [busBoughtQty]
@[simp, grind =] theorem busBoughtQty_cons (t : P2PTrade V) (ts : List (P2PTrade V)) (v : V) :
    busBoughtQty (t :: ts) v =
      (if t.buyerBus = v then t.quantity else 0) + busBoughtQty ts v := by simp [busBoughtQty]
@[simp, grind =] theorem busBoughtQty_append (ts₁ ts₂ : List (P2PTrade V)) (v : V) :
    busBoughtQty (ts₁ ++ ts₂) v = busBoughtQty ts₁ v + busBoughtQty ts₂ v := by simp [busBoughtQty]
/-- Permutation invariance of `busBoughtQty`. -/
theorem busBoughtQty_perm {ts₁ ts₂ : List (P2PTrade V)} (h : List.Perm ts₁ ts₂) (v : V) :
    busBoughtQty ts₁ v = busBoughtQty ts₂ v := (h.map _).sum_eq

/-- Total buy-order quantity at bus `v`. -/
def busBuyQty (D : List (BuyOrder V)) (v : V) : ℝ :=
  (D.map fun b ↦ if b.bus = v then b.quantity else 0).sum
theorem busBuyQty_def (D : List (BuyOrder V)) (v : V) :
    busBuyQty D v = (D.map fun b ↦ if b.bus = v then b.quantity else 0).sum := rfl
@[simp, grind =] theorem busBuyQty_nil (v : V) :
    busBuyQty ([] : List (BuyOrder V)) v = 0 := by simp [busBuyQty]
@[simp, grind =] theorem busBuyQty_cons (b : BuyOrder V) (D : List (BuyOrder V)) (v : V) :
    busBuyQty (b :: D) v = (if b.bus = v then b.quantity else 0) + busBuyQty D v := by
  simp [busBuyQty]
@[simp, grind =] theorem busBuyQty_append (D₁ D₂ : List (BuyOrder V)) (v : V) :
    busBuyQty (D₁ ++ D₂) v = busBuyQty D₁ v + busBuyQty D₂ v := by simp [busBuyQty]
/-- Permutation invariance of `busBuyQty`. -/
theorem busBuyQty_perm {D₁ D₂ : List (BuyOrder V)} (h : List.Perm D₁ D₂) (v : V) :
    busBuyQty D₁ v = busBuyQty D₂ v := (h.map _).sum_eq
/-- Nonnegativity of `busBuyQty` when all buy-order quantities are nonnegative. -/
theorem busBuyQty_nonneg {D : List (BuyOrder V)} (h : ∀ b ∈ D, 0 ≤ b.quantity) (v : V) :
    0 ≤ busBuyQty D v := sum_map_ite_nonneg h

/-- Total sell-order quantity at bus `v`. -/
def busSellQty (S : List (SellOrder V)) (v : V) : ℝ :=
  (S.map fun s ↦ if s.bus = v then s.quantity else 0).sum
theorem busSellQty_def (S : List (SellOrder V)) (v : V) :
    busSellQty S v = (S.map fun s ↦ if s.bus = v then s.quantity else 0).sum := rfl
@[simp, grind =] theorem busSellQty_nil (v : V) :
    busSellQty ([] : List (SellOrder V)) v = 0 := by simp [busSellQty]
@[simp, grind =] theorem busSellQty_cons (s : SellOrder V) (S : List (SellOrder V)) (v : V) :
    busSellQty (s :: S) v = (if s.bus = v then s.quantity else 0) + busSellQty S v := by
  simp [busSellQty]
@[simp, grind =] theorem busSellQty_append (S₁ S₂ : List (SellOrder V)) (v : V) :
    busSellQty (S₁ ++ S₂) v = busSellQty S₁ v + busSellQty S₂ v := by simp [busSellQty]
/-- Permutation invariance of `busSellQty`. -/
theorem busSellQty_perm {S₁ S₂ : List (SellOrder V)} (h : List.Perm S₁ S₂) (v : V) :
    busSellQty S₁ v = busSellQty S₂ v := (h.map _).sum_eq
/-- Nonnegativity of `busSellQty` when all sell-order quantities are nonnegative. -/
theorem busSellQty_nonneg {S : List (SellOrder V)} (h : ∀ s ∈ S, 0 ≤ s.quantity) (v : V) :
    0 ≤ busSellQty S v := sum_map_ite_nonneg h

/-- Total quantity sold by sell order `(v, id)` across a list of trades. -/
def orderSoldQty (ts : List (P2PTrade V)) (v : V) (id : ℕ) : ℝ :=
  (ts.map fun t ↦ if t.sellerBus = v ∧ t.sellerId = id then t.quantity else 0).sum
theorem orderSoldQty_def (ts : List (P2PTrade V)) (v : V) (id : ℕ) :
    orderSoldQty ts v id =
      (ts.map fun t ↦ if t.sellerBus = v ∧ t.sellerId = id then t.quantity else 0).sum := rfl
@[simp, grind =] theorem orderSoldQty_nil (v : V) (id : ℕ) :
    orderSoldQty ([] : List (P2PTrade V)) v id = 0 := by simp [orderSoldQty]
@[simp, grind =] theorem orderSoldQty_cons (t : P2PTrade V) (ts : List (P2PTrade V))
    (v : V) (id : ℕ) :
    orderSoldQty (t :: ts) v id =
      (if t.sellerBus = v ∧ t.sellerId = id then t.quantity else 0) +
        orderSoldQty ts v id := by simp [orderSoldQty]
@[simp, grind =] theorem orderSoldQty_append (ts₁ ts₂ : List (P2PTrade V)) (v : V) (id : ℕ) :
    orderSoldQty (ts₁ ++ ts₂) v id = orderSoldQty ts₁ v id + orderSoldQty ts₂ v id := by
  simp [orderSoldQty]

/-- Total quantity bought by buy order `(v, id)` across a list of trades. -/
def orderBoughtQty (ts : List (P2PTrade V)) (v : V) (id : ℕ) : ℝ :=
  (ts.map fun t ↦ if t.buyerBus = v ∧ t.buyerId = id then t.quantity else 0).sum
theorem orderBoughtQty_def (ts : List (P2PTrade V)) (v : V) (id : ℕ) :
    orderBoughtQty ts v id =
      (ts.map fun t ↦ if t.buyerBus = v ∧ t.buyerId = id then t.quantity else 0).sum := rfl
@[simp, grind =] theorem orderBoughtQty_nil (v : V) (id : ℕ) :
    orderBoughtQty ([] : List (P2PTrade V)) v id = 0 := by simp [orderBoughtQty]
@[simp, grind =] theorem orderBoughtQty_cons (t : P2PTrade V) (ts : List (P2PTrade V))
    (v : V) (id : ℕ) :
    orderBoughtQty (t :: ts) v id =
      (if t.buyerBus = v ∧ t.buyerId = id then t.quantity else 0) +
        orderBoughtQty ts v id := by simp [orderBoughtQty]
@[simp, grind =] theorem orderBoughtQty_append (ts₁ ts₂ : List (P2PTrade V)) (v : V) (id : ℕ) :
    orderBoughtQty (ts₁ ++ ts₂) v id = orderBoughtQty ts₁ v id + orderBoughtQty ts₂ v id := by
  simp [orderBoughtQty]

/-- Total buy-order quantity for `(v, id)`. -/
def orderBuyQty (D : List (BuyOrder V)) (v : V) (id : ℕ) : ℝ :=
  (D.map fun b ↦ if b.bus = v ∧ b.orderId = id then b.quantity else 0).sum
theorem orderBuyQty_def (D : List (BuyOrder V)) (v : V) (id : ℕ) :
    orderBuyQty D v id =
      (D.map fun b ↦ if b.bus = v ∧ b.orderId = id then b.quantity else 0).sum := rfl
@[simp, grind =] theorem orderBuyQty_nil (v : V) (id : ℕ) :
    orderBuyQty ([] : List (BuyOrder V)) v id = 0 := by simp [orderBuyQty]
@[simp, grind =] theorem orderBuyQty_cons (b : BuyOrder V) (D : List (BuyOrder V))
    (v : V) (id : ℕ) :
    orderBuyQty (b :: D) v id =
      (if b.bus = v ∧ b.orderId = id then b.quantity else 0) + orderBuyQty D v id := by
  simp [orderBuyQty]
@[simp, grind =] theorem orderBuyQty_append (D₁ D₂ : List (BuyOrder V)) (v : V) (id : ℕ) :
    orderBuyQty (D₁ ++ D₂) v id = orderBuyQty D₁ v id + orderBuyQty D₂ v id := by
  simp [orderBuyQty]
/-- Permutation invariance of `orderBuyQty`. -/
theorem orderBuyQty_perm {D₁ D₂ : List (BuyOrder V)} (h : List.Perm D₁ D₂) (v : V) (id : ℕ) :
    orderBuyQty D₁ v id = orderBuyQty D₂ v id := (h.map _).sum_eq

/-- Total sell-order quantity for `(v, id)`. -/
def orderSellQty (S : List (SellOrder V)) (v : V) (id : ℕ) : ℝ :=
  (S.map fun s ↦ if s.bus = v ∧ s.orderId = id then s.quantity else 0).sum
theorem orderSellQty_def (S : List (SellOrder V)) (v : V) (id : ℕ) :
    orderSellQty S v id =
      (S.map fun s ↦ if s.bus = v ∧ s.orderId = id then s.quantity else 0).sum := rfl
@[simp, grind =] theorem orderSellQty_nil (v : V) (id : ℕ) :
    orderSellQty ([] : List (SellOrder V)) v id = 0 := by simp [orderSellQty]
@[simp, grind =] theorem orderSellQty_cons (s : SellOrder V) (S : List (SellOrder V))
    (v : V) (id : ℕ) :
    orderSellQty (s :: S) v id =
      (if s.bus = v ∧ s.orderId = id then s.quantity else 0) + orderSellQty S v id := by
  simp [orderSellQty]
@[simp, grind =] theorem orderSellQty_append (S₁ S₂ : List (SellOrder V)) (v : V) (id : ℕ) :
    orderSellQty (S₁ ++ S₂) v id = orderSellQty S₁ v id + orderSellQty S₂ v id := by
  simp [orderSellQty]
/-- Permutation invariance of `orderSellQty`. -/
theorem orderSellQty_perm {S₁ S₂ : List (SellOrder V)} (h : List.Perm S₁ S₂) (v : V) (id : ℕ) :
    orderSellQty S₁ v id = orderSellQty S₂ v id := (h.map _).sum_eq

end DecidableBus

end Quantities

section Sorting

variable {V : Type*}

private lemma mergeSort_key_pairwise {α : Type*} (k : α → ℝ) (l : List α) :
    (l.mergeSort (fun x y ↦ @decide (k x ≤ k y) (Classical.propDecidable _))).Pairwise
      (fun x y ↦ k x ≤ k y) := by
  classical
  have h := List.pairwise_mergeSort
    (le := fun x y : α ↦ @decide (k x ≤ k y) (Classical.propDecidable _))
    (fun a b c hab hbc ↦ by rw [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (k a) (k b)) l
  exact h.imp fun hab ↦ (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hab

private lemma mergeSort_key_rev_pairwise {α : Type*} (k : α → ℝ) (l : List α) :
    (l.mergeSort (fun x y ↦ @decide (k y ≤ k x) (Classical.propDecidable _))).Pairwise
      (fun x y ↦ k y ≤ k x) := by
  classical
  have h := List.pairwise_mergeSort
    (le := fun x y : α ↦ @decide (k y ≤ k x) (Classical.propDecidable _))
    (fun a b c hab hbc ↦ by rw [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (k b) (k a)) l
  exact h.imp fun hab ↦ (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hab

/-- Sort buy orders by nondecreasing bid price. -/
noncomputable def sortBuysAsc (D : List (BuyOrder V)) : List (BuyOrder V) :=
  D.mergeSort (fun b₁ b₂ ↦ @decide (b₁.bidPrice ≤ b₂.bidPrice) (Classical.propDecidable _))
theorem sortBuysAsc_def (D : List (BuyOrder V)) :
    sortBuysAsc D =
      D.mergeSort (fun b₁ b₂ ↦ @decide (b₁.bidPrice ≤ b₂.bidPrice) (Classical.propDecidable _)) :=
  rfl
/-- `sortBuysAsc D` is a permutation of `D`. -/
theorem sortBuysAsc_perm (D : List (BuyOrder V)) : List.Perm (sortBuysAsc D) D :=
  List.mergeSort_perm D _
/-- `sortBuysAsc D` is ordered by nondecreasing bid price. -/
theorem sortBuysAsc_pairwise (D : List (BuyOrder V)) :
    (sortBuysAsc D).Pairwise (fun b₁ b₂ ↦ b₁.bidPrice ≤ b₂.bidPrice) :=
  mergeSort_key_pairwise (·.bidPrice) D

/-- Sort sell orders by nonincreasing ask price. -/
noncomputable def sortSellsDesc (S : List (SellOrder V)) : List (SellOrder V) :=
  S.mergeSort (fun s₁ s₂ ↦ @decide (s₂.askPrice ≤ s₁.askPrice) (Classical.propDecidable _))
theorem sortSellsDesc_def (S : List (SellOrder V)) :
    sortSellsDesc S =
      S.mergeSort (fun s₁ s₂ ↦ @decide (s₂.askPrice ≤ s₁.askPrice) (Classical.propDecidable _)) :=
  rfl
/-- `sortSellsDesc S` is a permutation of `S`. -/
theorem sortSellsDesc_perm (S : List (SellOrder V)) : List.Perm (sortSellsDesc S) S :=
  List.mergeSort_perm S _
/-- `sortSellsDesc S` is ordered by nonincreasing ask price. -/
theorem sortSellsDesc_pairwise (S : List (SellOrder V)) :
    (sortSellsDesc S).Pairwise (fun s₁ s₂ ↦ s₂.askPrice ≤ s₁.askPrice) :=
  mergeSort_key_rev_pairwise (·.askPrice) S

/-- Sort buy orders by nonincreasing bid price. -/
noncomputable def sortBuysDesc (D : List (BuyOrder V)) : List (BuyOrder V) :=
  D.mergeSort (fun b₁ b₂ ↦ @decide (b₂.bidPrice ≤ b₁.bidPrice) (Classical.propDecidable _))
theorem sortBuysDesc_def (D : List (BuyOrder V)) :
    sortBuysDesc D =
      D.mergeSort (fun b₁ b₂ ↦ @decide (b₂.bidPrice ≤ b₁.bidPrice) (Classical.propDecidable _)) :=
  rfl
/-- `sortBuysDesc D` is a permutation of `D`. -/
theorem sortBuysDesc_perm (D : List (BuyOrder V)) : List.Perm (sortBuysDesc D) D :=
  List.mergeSort_perm D _
/-- `sortBuysDesc D` is ordered by nonincreasing bid price. -/
theorem sortBuysDesc_pairwise (D : List (BuyOrder V)) :
    (sortBuysDesc D).Pairwise (fun b₁ b₂ ↦ b₂.bidPrice ≤ b₁.bidPrice) :=
  mergeSort_key_rev_pairwise (·.bidPrice) D

/-- Sort sell orders by nondecreasing ask price. -/
noncomputable def sortSellsAsc (S : List (SellOrder V)) : List (SellOrder V) :=
  S.mergeSort (fun s₁ s₂ ↦ @decide (s₁.askPrice ≤ s₂.askPrice) (Classical.propDecidable _))
theorem sortSellsAsc_def (S : List (SellOrder V)) :
    sortSellsAsc S =
      S.mergeSort (fun s₁ s₂ ↦ @decide (s₁.askPrice ≤ s₂.askPrice) (Classical.propDecidable _)) :=
  rfl
/-- `sortSellsAsc S` is a permutation of `S`. -/
theorem sortSellsAsc_perm (S : List (SellOrder V)) : List.Perm (sortSellsAsc S) S :=
  List.mergeSort_perm S _
/-- `sortSellsAsc S` is ordered by nondecreasing ask price. -/
theorem sortSellsAsc_pairwise (S : List (SellOrder V)) :
    (sortSellsAsc S).Pairwise (fun s₁ s₂ ↦ s₁.askPrice ≤ s₂.askPrice) :=
  mergeSort_key_pairwise (·.askPrice) S

end Sorting

section MatchingAlgorithm

variable {V : Type*}

/-- Match a single buy order sequentially against a list of sell orders, returning the generated
trades, the updated buy order, and the updated sell-order list. When `b.quantity ≤ 0`, no trades
are formed and the inputs are returned unchanged, matching the zero-quantity skip/break behavior
on nonnegative orders. -/
noncomputable def matchBuyOrder (b : BuyOrder V) :
    List (SellOrder V) → List (P2PTrade V) × BuyOrder V × List (SellOrder V)
  | [] => ([], b, [])
  | s :: rest =>
    @ite _ (b.quantity ≤ 0) (Classical.propDecidable _)
      ([], b, s :: rest)
      (@ite _ (0 < s.quantity ∧ s.askPrice ≤ b.bidPrice) (Classical.propDecidable _)
        (let qt := min b.quantity s.quantity
         let trade : P2PTrade V :=
           { sellerBus := s.bus, sellerId := s.orderId,
             buyerBus := b.bus, buyerId := b.orderId, quantity := qt }
         let b' : BuyOrder V := { b with quantity := b.quantity - qt }
         let s' : SellOrder V := { s with quantity := s.quantity - qt }
         let res := matchBuyOrder b' rest
         (trade :: res.1, res.2.1, s' :: res.2.2))
        (let res := matchBuyOrder b rest
         (res.1, res.2.1, s :: res.2.2)))

@[simp, grind =] theorem matchBuyOrder_nil (b : BuyOrder V) :
    matchBuyOrder b [] = ([], b, []) := rfl

@[simp] theorem matchBuyOrder_of_nonpos {b : BuyOrder V} {S : List (SellOrder V)}
    (hb : b.quantity ≤ 0) : matchBuyOrder b S = ([], b, S) := by
  cases S with
  | nil => rfl
  | cons s rest => simp only [matchBuyOrder]; rw [ite_eq_left hb]

/-- Zero-quantity buy orders generate no trades and leave `S` unchanged. -/
theorem matchBuyOrder_of_zero {b : BuyOrder V} {S : List (SellOrder V)}
    (hb : b.quantity = 0) : matchBuyOrder b S = ([], b, S) :=
  matchBuyOrder_of_nonpos (le_of_eq hb)

/-- Unfolding `matchBuyOrder` on a matching sell order. -/
theorem matchBuyOrder_cons_of_pos_of_match {b : BuyOrder V} {s : SellOrder V}
    {rest : List (SellOrder V)} (hb : 0 < b.quantity) (hs : 0 < s.quantity)
    (hp : s.askPrice ≤ b.bidPrice) :
    matchBuyOrder b (s :: rest) =
      let qt := min b.quantity s.quantity
      let trade : P2PTrade V :=
        { sellerBus := s.bus, sellerId := s.orderId,
          buyerBus := b.bus, buyerId := b.orderId, quantity := qt }
      let b' : BuyOrder V := { b with quantity := b.quantity - qt }
      let s' : SellOrder V := { s with quantity := s.quantity - qt }
      let res := matchBuyOrder b' rest
      (trade :: res.1, res.2.1, s' :: res.2.2) := by
  simp only [matchBuyOrder]; rw [ite_eq_right (not_le_of_gt hb), ite_eq_left ⟨hs, hp⟩]

/-- Unfolding `matchBuyOrder` when a sell order is skipped due to nonpositive supply or high ask
price. -/
theorem matchBuyOrder_cons_of_pos_of_not_match {b : BuyOrder V} {s : SellOrder V}
    {rest : List (SellOrder V)} (hb : 0 < b.quantity)
    (h : ¬ (0 < s.quantity ∧ s.askPrice ≤ b.bidPrice)) :
    matchBuyOrder b (s :: rest) =
      let res := matchBuyOrder b rest
      (res.1, res.2.1, s :: res.2.2) := by
  simp only [matchBuyOrder]; rw [ite_eq_right (not_le_of_gt hb), ite_eq_right h]

/-- Full-fill early termination when `b.quantity ≤ s.quantity` on a compatible sell order. -/
theorem matchBuyOrder_break_of_le {b : BuyOrder V} {s : SellOrder V}
    {rest : List (SellOrder V)} (hb : 0 < b.quantity) (hs : 0 < s.quantity)
    (hp : s.askPrice ≤ b.bidPrice) (hle : b.quantity ≤ s.quantity) :
    matchBuyOrder b (s :: rest) =
      ([{ sellerBus := s.bus, sellerId := s.orderId,
          buyerBus := b.bus, buyerId := b.orderId, quantity := b.quantity }],
       { b with quantity := 0 },
       { s with quantity := s.quantity - b.quantity } :: rest) := by
  rw [matchBuyOrder_cons_of_pos_of_match hb hs hp]
  have hmin : min b.quantity s.quantity = b.quantity := min_eq_left hle
  simp only [hmin, sub_self]; rw [matchBuyOrder_of_zero rfl]

/-- On nonnegative buy orders, positivity `0 < b.quantity` agrees with `b.quantity ≠ 0`,
matching the literal zero-quantity skip condition. -/
theorem matchBuyOrder_nonneg_pos_iff_ne_zero {b : BuyOrder V} (hb : 0 ≤ b.quantity) :
    0 < b.quantity ↔ b.quantity ≠ 0 :=
  lt_iff_le_and_ne.trans (and_iff_right hb |>.trans (by simp [eq_comm]))

/-- Sequential double-auction matching loop over a pre-ordered list of buy orders `D` and
sell orders `S`. -/
noncomputable def matchOrdersAux :
    List (BuyOrder V) → List (SellOrder V) → DoubleAuctionResult V
  | [], S => { trades := [], residualBuy := [], residualSell := S, totalQuantity := 0 }
  | b :: D, S =>
    let step := matchBuyOrder b S
    let rest := matchOrdersAux D step.2.2
    { trades := step.1 ++ rest.trades, residualBuy := step.2.1 :: rest.residualBuy,
      residualSell := rest.residualSell, totalQuantity := totalTradeQty (step.1 ++ rest.trades) }

@[simp, grind =] theorem matchOrdersAux_nil (S : List (SellOrder V)) :
    matchOrdersAux ([] : List (BuyOrder V)) S =
      { trades := [], residualBuy := [], residualSell := S, totalQuantity := 0 } := rfl
@[simp, grind =] theorem matchOrdersAux_cons_trades (b : BuyOrder V) (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    (matchOrdersAux (b :: D) S).trades =
      (matchBuyOrder b S).1 ++ (matchOrdersAux D (matchBuyOrder b S).2.2).trades := rfl
@[simp, grind =] theorem matchOrdersAux_cons_residualBuy (b : BuyOrder V) (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    (matchOrdersAux (b :: D) S).residualBuy =
      (matchBuyOrder b S).2.1 :: (matchOrdersAux D (matchBuyOrder b S).2.2).residualBuy := rfl
@[simp, grind =] theorem matchOrdersAux_cons_residualSell (b : BuyOrder V)
    (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    (matchOrdersAux (b :: D) S).residualSell =
      (matchOrdersAux D (matchBuyOrder b S).2.2).residualSell := rfl
@[simp, grind =] theorem matchOrdersAux_totalQuantity (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    (matchOrdersAux D S).totalQuantity = totalTradeQty (matchOrdersAux D S).trades := by
  cases D <;> simp [matchOrdersAux]

/-- Market matching algorithm sorting buy orders by increasing bid price and sell orders by
decreasing ask price before executing the sequential double auction loop. -/
noncomputable def runDoubleAuction (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    DoubleAuctionResult V :=
  matchOrdersAux (sortBuysAsc D) (sortSellsDesc S)
theorem runDoubleAuction_def (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    runDoubleAuction D S = matchOrdersAux (sortBuysAsc D) (sortSellsDesc S) := rfl
@[simp, grind =] theorem runDoubleAuction_totalQuantity (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    (runDoubleAuction D S).totalQuantity = totalTradeQty (runDoubleAuction D S).trades :=
  matchOrdersAux_totalQuantity _ _

/-- Greedy high-bid / low-ask double auction sorting buy orders by decreasing bid price and sell
orders by increasing ask price before executing the sequential matching loop. -/
noncomputable def runDoubleAuctionOptimalOrder (D : List (BuyOrder V))
    (S : List (SellOrder V)) : DoubleAuctionResult V :=
  matchOrdersAux (sortBuysDesc D) (sortSellsAsc S)
theorem runDoubleAuctionOptimalOrder_def (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    runDoubleAuctionOptimalOrder D S = matchOrdersAux (sortBuysDesc D) (sortSellsAsc S) := rfl
@[simp, grind =] theorem runDoubleAuctionOptimalOrder_totalQuantity (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    (runDoubleAuctionOptimalOrder D S).totalQuantity =
      totalTradeQty (runDoubleAuctionOptimalOrder D S).trades :=
  matchOrdersAux_totalQuantity _ _

end MatchingAlgorithm

section Invariants

variable {V : Type*}

private lemma forall₂_sell_refl (S : List (SellOrder V)) :
    List.Forall₂
      (fun s' s ↦ s'.bus = s.bus ∧ s'.orderId = s.orderId ∧
        s'.askPrice = s.askPrice ∧ s'.quantity ≤ s.quantity) S S := by
  induction S with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons ⟨rfl, rfl, rfl, le_rfl⟩ ih

private lemma matchBuyOrder_rec_inv (b : BuyOrder V) (S : List (SellOrder V)) :
    (∀ t ∈ (matchBuyOrder b S).1, 0 < t.quantity) ∧
    (∀ t ∈ (matchBuyOrder b S).1,
      t.buyerBus = b.bus ∧ t.buyerId = b.orderId ∧
        ∃ s ∈ S, t.sellerBus = s.bus ∧ t.sellerId = s.orderId ∧
          s.askPrice ≤ b.bidPrice ∧ t.quantity ≤ b.quantity ∧ t.quantity ≤ s.quantity) ∧
    (matchBuyOrder b S).2.1.bus = b.bus ∧
    (matchBuyOrder b S).2.1.orderId = b.orderId ∧
    (matchBuyOrder b S).2.1.bidPrice = b.bidPrice ∧
    (matchBuyOrder b S).2.1.quantity ≤ b.quantity ∧
    (0 ≤ b.quantity → 0 ≤ (matchBuyOrder b S).2.1.quantity) ∧
    List.Forall₂
      (fun s' s ↦ s'.bus = s.bus ∧ s'.orderId = s.orderId ∧
        s'.askPrice = s.askPrice ∧ s'.quantity ≤ s.quantity)
      (matchBuyOrder b S).2.2 S ∧
    ((∀ s ∈ S, 0 ≤ s.quantity) → ∀ s' ∈ (matchBuyOrder b S).2.2, 0 ≤ s'.quantity) ∧
    totalTradeQty (matchBuyOrder b S).1 + (matchBuyOrder b S).2.1.quantity = b.quantity ∧
    totalTradeQty (matchBuyOrder b S).1 + totalSellQty (matchBuyOrder b S).2.2 =
      totalSellQty S := by
  induction S generalizing b with
  | nil => simp [matchBuyOrder_nil]
  | cons s rest ih =>
    by_cases hb : b.quantity ≤ 0
    · rw [matchBuyOrder_of_nonpos hb]
      refine ⟨by simp, by simp, rfl, rfl, rfl, le_rfl, fun h ↦ h,
        forall₂_sell_refl _, fun hs ↦ hs, by simp, by simp⟩
    · have hbpos : 0 < b.quantity := lt_of_not_ge hb
      by_cases hm : 0 < s.quantity ∧ s.askPrice ≤ b.bidPrice
      · rw [matchBuyOrder_cons_of_pos_of_match hbpos hm.1 hm.2]
        set qt := min b.quantity s.quantity
        let b' : BuyOrder V := { b with quantity := b.quantity - qt }
        let s' : SellOrder V := { s with quantity := s.quantity - qt }
        have hqt_pos : 0 < qt := lt_min hbpos hm.1
        have hqt_le_b : qt ≤ b.quantity := min_le_left _ _
        have hqt_le_s : qt ≤ s.quantity := min_le_right _ _
        have hb'_nonneg : 0 ≤ b'.quantity := sub_nonneg.mpr hqt_le_b
        have hs'_nonneg : 0 ≤ s'.quantity := sub_nonneg.mpr hqt_le_s
        have hb'_le_b : b'.quantity ≤ b.quantity := sub_le_self _ hqt_pos.le
        rcases ih b' with
          ⟨ih_pos, ih_compat, ih_bus, ih_id, ih_price, ih_ble, ih_bnn, ih_srel, ih_snn,
           ih_bcons, ih_scons⟩
        refine ⟨?_, ?_, ih_bus, ih_id, ih_price, ih_ble.trans hb'_le_b, fun _ ↦ ih_bnn hb'_nonneg,
          ?_, ?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hqt_pos
          · exact ih_pos t ht
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨rfl, rfl, s, List.mem_cons_self, rfl, rfl, hm.2, hqt_le_b, hqt_le_s⟩
          · rcases ih_compat t ht with ⟨htbus, htid, s₀, hs₀, hsb, hsi, hsp, htb, hts⟩
            exact ⟨htbus, htid, s₀, List.mem_cons_of_mem s hs₀, hsb, hsi, hsp,
              htb.trans hb'_le_b, hts⟩
        · exact List.Forall₂.cons ⟨rfl, rfl, rfl, sub_le_self _ hqt_pos.le⟩ ih_srel
        · intro hS s'' hs''
          rcases List.mem_cons.mp hs'' with rfl | hs''
          · exact hs'_nonneg
          · exact ih_snn (fun u hu ↦ hS u (List.mem_cons_of_mem s hu)) s'' hs''
        · rw [totalTradeQty_cons]
          change qt + totalTradeQty (matchBuyOrder b' rest).1 +
            (matchBuyOrder b' rest).2.1.quantity = b.quantity
          have hb'eq : b'.quantity = b.quantity - qt := rfl
          linarith
        · rw [totalTradeQty_cons, totalSellQty_cons, totalSellQty_cons]
          change qt + totalTradeQty (matchBuyOrder b' rest).1 +
            (s'.quantity + totalSellQty (matchBuyOrder b' rest).2.2) =
            s.quantity + totalSellQty rest
          have hs'eq : s'.quantity = s.quantity - qt := rfl
          linarith
      · rw [matchBuyOrder_cons_of_pos_of_not_match hbpos hm]
        rcases ih b with
          ⟨ih_pos, ih_compat, ih_bus, ih_id, ih_price, ih_ble, ih_bnn, ih_srel, ih_snn,
           ih_bcons, ih_scons⟩
        refine ⟨ih_pos, ?_, ih_bus, ih_id, ih_price, ih_ble, ih_bnn,
          List.Forall₂.cons ⟨rfl, rfl, rfl, le_rfl⟩ ih_srel, ?_, ih_bcons, ?_⟩
        · intro t ht
          rcases ih_compat t ht with ⟨htbus, htid, s₀, hs₀, hsb, hsi, hsp, htb, hts⟩
          exact ⟨htbus, htid, s₀, List.mem_cons_of_mem s hs₀, hsb, hsi, hsp, htb, hts⟩
        · intro hS s'' hs''
          rcases List.mem_cons.mp hs'' with rfl | hs''
          · exact hS s'' List.mem_cons_self
          · exact ih_snn (fun u hu ↦ hS u (List.mem_cons_of_mem s hu)) s'' hs''
        · rw [totalSellQty_cons, totalSellQty_cons]; linarith

/-- Every trade produced by `matchBuyOrder` has strictly positive quantity. -/
theorem matchBuyOrder_trades_pos (b : BuyOrder V) (S : List (SellOrder V)) :
    ∀ t ∈ (matchBuyOrder b S).1, 0 < t.quantity := (matchBuyOrder_rec_inv b S).1

/-- Every trade produced by `matchBuyOrder` originates from a compatible sell order in `S` with
`s.askPrice ≤ b.bidPrice` and quantity bounded by both `b` and `s`. -/
theorem matchBuyOrder_mem_trades_price_compatible (b : BuyOrder V) (S : List (SellOrder V)) :
    ∀ t ∈ (matchBuyOrder b S).1,
      t.buyerBus = b.bus ∧ t.buyerId = b.orderId ∧
        ∃ s ∈ S, t.sellerBus = s.bus ∧ t.sellerId = s.orderId ∧
          s.askPrice ≤ b.bidPrice ∧ t.quantity ≤ b.quantity ∧ t.quantity ≤ s.quantity :=
  (matchBuyOrder_rec_inv b S).2.1

/-- `matchBuyOrder` preserves the bus, identifier, and bid price of the buy order. -/
theorem matchBuyOrder_buy_metadata (b : BuyOrder V) (S : List (SellOrder V)) :
    (matchBuyOrder b S).2.1.bus = b.bus ∧
      (matchBuyOrder b S).2.1.orderId = b.orderId ∧
      (matchBuyOrder b S).2.1.bidPrice = b.bidPrice :=
  ⟨(matchBuyOrder_rec_inv b S).2.2.1,
   (matchBuyOrder_rec_inv b S).2.2.2.1,
   (matchBuyOrder_rec_inv b S).2.2.2.2.1⟩

/-- The residual buy-order quantity after `matchBuyOrder` never exceeds the initial quantity. -/
theorem matchBuyOrder_buy_le (b : BuyOrder V) (S : List (SellOrder V)) :
    (matchBuyOrder b S).2.1.quantity ≤ b.quantity := (matchBuyOrder_rec_inv b S).2.2.2.2.2.1

/-- `matchBuyOrder` preserves nonnegativity of the buy-order quantity. -/
theorem matchBuyOrder_buy_nonneg {b : BuyOrder V} (hb : 0 ≤ b.quantity) (S : List (SellOrder V)) :
    0 ≤ (matchBuyOrder b S).2.1.quantity := (matchBuyOrder_rec_inv b S).2.2.2.2.2.2.1 hb

/-- Elementwise correspondence between updated sell orders from `matchBuyOrder` and `S`. -/
theorem matchBuyOrder_sell_forall₂ (b : BuyOrder V) (S : List (SellOrder V)) :
    List.Forall₂
      (fun s' s ↦ s'.bus = s.bus ∧ s'.orderId = s.orderId ∧
        s'.askPrice = s.askPrice ∧ s'.quantity ≤ s.quantity)
      (matchBuyOrder b S).2.2 S :=
  (matchBuyOrder_rec_inv b S).2.2.2.2.2.2.2.1

/-- `matchBuyOrder` preserves nonnegativity of all sell-order quantities. -/
theorem matchBuyOrder_sell_nonneg (b : BuyOrder V) {S : List (SellOrder V)}
    (hS : ∀ s ∈ S, 0 ≤ s.quantity) : ∀ s' ∈ (matchBuyOrder b S).2.2, 0 ≤ s'.quantity :=
  (matchBuyOrder_rec_inv b S).2.2.2.2.2.2.2.2.1 hS

/-- Exact buy-side quantity conservation across a single `matchBuyOrder` pass. -/
theorem matchBuyOrder_totalBuy_conservation (b : BuyOrder V) (S : List (SellOrder V)) :
    totalTradeQty (matchBuyOrder b S).1 + (matchBuyOrder b S).2.1.quantity = b.quantity :=
  (matchBuyOrder_rec_inv b S).2.2.2.2.2.2.2.2.2.1

/-- Exact sell-side quantity conservation across a single `matchBuyOrder` pass. -/
theorem matchBuyOrder_totalSell_conservation (b : BuyOrder V) (S : List (SellOrder V)) :
    totalTradeQty (matchBuyOrder b S).1 + totalSellQty (matchBuyOrder b S).2.2 =
      totalSellQty S :=
  (matchBuyOrder_rec_inv b S).2.2.2.2.2.2.2.2.2.2

private lemma matchBuyOrder_buyFilter_conservation (p : V → ℕ → Bool)
    (b : BuyOrder V) (S : List (SellOrder V)) :
    ((matchBuyOrder b S).1.map
        fun t ↦ if p t.buyerBus t.buyerId then t.quantity else 0).sum +
      (if p (matchBuyOrder b S).2.1.bus (matchBuyOrder b S).2.1.orderId
       then (matchBuyOrder b S).2.1.quantity else 0) =
      (if p b.bus b.orderId then b.quantity else 0) := by
  have hcompat := matchBuyOrder_mem_trades_price_compatible b S
  have hmeta := matchBuyOrder_buy_metadata b S
  have hcons := matchBuyOrder_totalBuy_conservation b S
  have hsum : ∀ ts : List (P2PTrade V),
      (∀ t ∈ ts, t.buyerBus = b.bus ∧ t.buyerId = b.orderId) →
        (ts.map fun t ↦ if p t.buyerBus t.buyerId then t.quantity else 0).sum =
          if p b.bus b.orderId then totalTradeQty ts else 0 := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht := hts t List.mem_cons_self
      have hts' := ih fun u hu ↦ hts u (List.mem_cons_of_mem t hu)
      simp only [List.map_cons, List.sum_cons, totalTradeQty_cons, ht.1, ht.2, hts']
      split_ifs <;> ring
  rw [hsum _ fun t ht ↦ ⟨(hcompat t ht).1, (hcompat t ht).2.1⟩, hmeta.1, hmeta.2.1]
  split_ifs
  · exact hcons
  · ring

private lemma matchBuyOrder_sellFilter_conservation (p : V → ℕ → Bool)
    (b : BuyOrder V) (S : List (SellOrder V)) :
    ((matchBuyOrder b S).1.map
        fun t ↦ if p t.sellerBus t.sellerId then t.quantity else 0).sum +
      ((matchBuyOrder b S).2.2.map
        fun s ↦ if p s.bus s.orderId then s.quantity else 0).sum =
      (S.map fun s ↦ if p s.bus s.orderId then s.quantity else 0).sum := by
  induction S generalizing b with
  | nil => simp [matchBuyOrder_nil]
  | cons s rest ih =>
    by_cases hb : b.quantity ≤ 0
    · rw [matchBuyOrder_of_nonpos hb]; simp
    · have hbpos : 0 < b.quantity := lt_of_not_ge hb
      by_cases hm : 0 < s.quantity ∧ s.askPrice ≤ b.bidPrice
      · rw [matchBuyOrder_cons_of_pos_of_match hbpos hm.1 hm.2]
        set qt := min b.quantity s.quantity
        let b' : BuyOrder V := { b with quantity := b.quantity - qt }
        have ihb := ih b'
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons]
        change (if p s.bus s.orderId then qt else 0) +
            ((matchBuyOrder b' rest).1.map
              fun t ↦ if p t.sellerBus t.sellerId then t.quantity else 0).sum +
            ((if p s.bus s.orderId then s.quantity - qt else 0) +
              ((matchBuyOrder b' rest).2.2.map
                fun u ↦ if p u.bus u.orderId then u.quantity else 0).sum) =
          (if p s.bus s.orderId then s.quantity else 0) +
            (rest.map fun u ↦ if p u.bus u.orderId then u.quantity else 0).sum
        split_ifs <;> linarith
      · rw [matchBuyOrder_cons_of_pos_of_not_match hbpos hm]
        have ihb := ih b
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        linarith

section DecidableBusInvariants

variable [DecidableEq V]

/-- Per-bus buy conservation across `matchBuyOrder`. -/
theorem matchBuyOrder_busBought_conservation (b : BuyOrder V) (S : List (SellOrder V)) (v : V) :
    busBoughtQty (matchBuyOrder b S).1 v +
        (if (matchBuyOrder b S).2.1.bus = v then (matchBuyOrder b S).2.1.quantity else 0) =
      (if b.bus = v then b.quantity else 0) := by
  simpa [busBoughtQty_def] using
    matchBuyOrder_buyFilter_conservation (fun u _ ↦ decide (u = v)) b S

/-- Per-bus sell conservation across `matchBuyOrder`. -/
theorem matchBuyOrder_busSold_conservation (b : BuyOrder V) (S : List (SellOrder V)) (v : V) :
    busSoldQty (matchBuyOrder b S).1 v + busSellQty (matchBuyOrder b S).2.2 v =
      busSellQty S v := by
  simpa [busSoldQty_def, busSellQty_def] using
    matchBuyOrder_sellFilter_conservation (fun u _ ↦ decide (u = v)) b S

/-- Per-order buy conservation across `matchBuyOrder`. -/
theorem matchBuyOrder_orderBought_conservation (b : BuyOrder V) (S : List (SellOrder V))
    (v : V) (id : ℕ) :
    orderBoughtQty (matchBuyOrder b S).1 v id +
        (if (matchBuyOrder b S).2.1.bus = v ∧ (matchBuyOrder b S).2.1.orderId = id
         then (matchBuyOrder b S).2.1.quantity else 0) =
      (if b.bus = v ∧ b.orderId = id then b.quantity else 0) := by
  simpa [orderBoughtQty_def] using
    matchBuyOrder_buyFilter_conservation (fun u k ↦ decide (u = v ∧ k = id)) b S

/-- Per-order sell conservation across `matchBuyOrder`. -/
theorem matchBuyOrder_orderSold_conservation (b : BuyOrder V) (S : List (SellOrder V))
    (v : V) (id : ℕ) :
    orderSoldQty (matchBuyOrder b S).1 v id + orderSellQty (matchBuyOrder b S).2.2 v id =
      orderSellQty S v id := by
  simpa [orderSoldQty_def, orderSellQty_def] using
    matchBuyOrder_sellFilter_conservation (fun u k ↦ decide (u = v ∧ k = id)) b S

end DecidableBusInvariants

private lemma forall₂_sell_trans {S₂ S₁ S₀ : List (SellOrder V)}
    (h₂₁ : List.Forall₂
      (fun s' s ↦ s'.bus = s.bus ∧ s'.orderId = s.orderId ∧
        s'.askPrice = s.askPrice ∧ s'.quantity ≤ s.quantity) S₂ S₁)
    (h₁₀ : List.Forall₂
      (fun s' s ↦ s'.bus = s.bus ∧ s'.orderId = s.orderId ∧
        s'.askPrice = s.askPrice ∧ s'.quantity ≤ s.quantity) S₁ S₀) :
    List.Forall₂
      (fun s' s ↦ s'.bus = s.bus ∧ s'.orderId = s.orderId ∧
        s'.askPrice = s.askPrice ∧ s'.quantity ≤ s.quantity) S₂ S₀ := by
  induction h₂₁ generalizing S₀ with
  | nil => cases h₁₀; exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h₁₀ with
    | cons hcd hde =>
      exact List.Forall₂.cons ⟨hab.1.trans hcd.1, hab.2.1.trans hcd.2.1,
        hab.2.2.1.trans hcd.2.2.1, hab.2.2.2.trans hcd.2.2.2⟩ (ih hde)

private lemma exists_mem_of_forall₂ {α : Type*} {r : α → α → Prop} {l₁ l₂ : List α}
    (h : List.Forall₂ r l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, r x y := by
  induction h with
  | nil => simp at hx
  | cons hab _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · rcases ih hx with ⟨y, hy, hxy⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- Every trade generated by `matchOrdersAux` has strictly positive quantity. -/
theorem matchOrdersAux_trades_pos (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    ∀ t ∈ (matchOrdersAux D S).trades, 0 < t.quantity := by
  induction D generalizing S with
  | nil => simp
  | cons b D ih =>
    intro t ht; rw [matchOrdersAux_cons_trades] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact matchBuyOrder_trades_pos b S t ht
    · exact ih _ t ht

/-- Elementwise correspondence between residual buy orders from `matchOrdersAux` and `D`. -/
theorem matchOrdersAux_residualBuy_forall₂ (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    List.Forall₂
      (fun b' b ↦ b'.bus = b.bus ∧ b'.orderId = b.orderId ∧
        b'.bidPrice = b.bidPrice ∧ b'.quantity ≤ b.quantity)
      (matchOrdersAux D S).residualBuy D := by
  induction D generalizing S with
  | nil => simp
  | cons b D ih =>
    rw [matchOrdersAux_cons_residualBuy]
    have hm := matchBuyOrder_buy_metadata b S
    exact List.Forall₂.cons ⟨hm.1, hm.2.1, hm.2.2, matchBuyOrder_buy_le b S⟩ (ih _)

/-- Elementwise correspondence between residual sell orders from `matchOrdersAux` and `S`. -/
theorem matchOrdersAux_residualSell_forall₂ (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    List.Forall₂
      (fun s' s ↦ s'.bus = s.bus ∧ s'.orderId = s.orderId ∧
        s'.askPrice = s.askPrice ∧ s'.quantity ≤ s.quantity)
      (matchOrdersAux D S).residualSell S := by
  induction D generalizing S with
  | nil => exact forall₂_sell_refl S
  | cons b D ih =>
    rw [matchOrdersAux_cons_residualSell]
    exact forall₂_sell_trans (ih _) (matchBuyOrder_sell_forall₂ b S)

/-- `matchOrdersAux` preserves nonnegativity of buy-order quantities. -/
theorem matchOrdersAux_residualBuy_nonneg {D : List (BuyOrder V)} (S : List (SellOrder V))
    (hD : ∀ b ∈ D, 0 ≤ b.quantity) :
    ∀ b' ∈ (matchOrdersAux D S).residualBuy, 0 ≤ b'.quantity := by
  induction D generalizing S with
  | nil => simp
  | cons b D ih =>
    intro b' hb'; rw [matchOrdersAux_cons_residualBuy] at hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact matchBuyOrder_buy_nonneg (hD b List.mem_cons_self) S
    · exact ih _ (fun u hu ↦ hD u (List.mem_cons_of_mem b hu)) b' hb'

/-- `matchOrdersAux` preserves nonnegativity of sell-order quantities. -/
theorem matchOrdersAux_residualSell_nonneg (D : List (BuyOrder V)) {S : List (SellOrder V)}
    (hS : ∀ s ∈ S, 0 ≤ s.quantity) :
    ∀ s' ∈ (matchOrdersAux D S).residualSell, 0 ≤ s'.quantity := by
  induction D generalizing S with
  | nil => simpa using hS
  | cons b D ih => rw [matchOrdersAux_cons_residualSell]; exact ih (matchBuyOrder_sell_nonneg b hS)

/-- Exact total buy-side quantity conservation for `matchOrdersAux`. -/
theorem matchOrdersAux_totalBuy_conservation (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    (matchOrdersAux D S).totalQuantity + totalBuyQty (matchOrdersAux D S).residualBuy =
      totalBuyQty D := by
  induction D generalizing S with
  | nil => simp
  | cons b D ih =>
    rw [matchOrdersAux_totalQuantity, matchOrdersAux_cons_trades,
      matchOrdersAux_cons_residualBuy, totalTradeQty_append, totalBuyQty_cons, totalBuyQty_cons]
    have h1 := matchBuyOrder_totalBuy_conservation b S
    have h2 := ih (matchBuyOrder b S).2.2
    rw [matchOrdersAux_totalQuantity] at h2; linarith

/-- Exact total sell-side quantity conservation for `matchOrdersAux`. -/
theorem matchOrdersAux_totalSell_conservation (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    (matchOrdersAux D S).totalQuantity + totalSellQty (matchOrdersAux D S).residualSell =
      totalSellQty S := by
  induction D generalizing S with
  | nil => simp
  | cons b D ih =>
    rw [matchOrdersAux_totalQuantity, matchOrdersAux_cons_trades,
      matchOrdersAux_cons_residualSell, totalTradeQty_append]
    have h1 := matchBuyOrder_totalSell_conservation b S
    have h2 := ih (matchBuyOrder b S).2.2
    rw [matchOrdersAux_totalQuantity] at h2; linarith

/-- Total matched quantity of `matchOrdersAux` never exceeds total initial demand. -/
theorem matchOrdersAux_totalQuantity_le_totalBuyQty {D : List (BuyOrder V)}
    (S : List (SellOrder V)) (hD : ∀ b ∈ D, 0 ≤ b.quantity) :
    (matchOrdersAux D S).totalQuantity ≤ totalBuyQty D := by
  have hcons := matchOrdersAux_totalBuy_conservation D S
  have hnn := totalBuyQty_nonneg (matchOrdersAux_residualBuy_nonneg S hD)
  linarith

/-- Total matched quantity of `matchOrdersAux` never exceeds total initial supply. -/
theorem matchOrdersAux_totalQuantity_le_totalSellQty (D : List (BuyOrder V))
    {S : List (SellOrder V)} (hS : ∀ s ∈ S, 0 ≤ s.quantity) :
    (matchOrdersAux D S).totalQuantity ≤ totalSellQty S := by
  have hcons := matchOrdersAux_totalSell_conservation D S
  have hnn := totalSellQty_nonneg (matchOrdersAux_residualSell_nonneg D hS)
  linarith

/-- Every trade generated by `matchOrdersAux` pairs a buy order `b ∈ D` and sell order `s ∈ S`
with `s.askPrice ≤ b.bidPrice` and trade quantity bounded by both orders. -/
theorem matchOrdersAux_mem_trades_price_compatible (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    ∀ t ∈ (matchOrdersAux D S).trades,
      ∃ b ∈ D, ∃ s ∈ S,
        t.buyerBus = b.bus ∧ t.buyerId = b.orderId ∧
          t.sellerBus = s.bus ∧ t.sellerId = s.orderId ∧
          s.askPrice ≤ b.bidPrice ∧ t.quantity ≤ b.quantity ∧ t.quantity ≤ s.quantity := by
  induction D generalizing S with
  | nil => simp
  | cons b D ih =>
    intro t ht; rw [matchOrdersAux_cons_trades] at ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases matchBuyOrder_mem_trades_price_compatible b S t ht with
        ⟨htb, htid, s, hs, hsb, hsi, hsp, htbq, htsq⟩
      exact ⟨b, List.mem_cons_self, s, hs, htb, htid, hsb, hsi, hsp, htbq, htsq⟩
    · rcases ih (matchBuyOrder b S).2.2 t ht with
        ⟨b₀, hb₀, s', hs', htb, htid, hsb, hsi, hsp, htbq, htsq⟩
      rcases exists_mem_of_forall₂ (matchBuyOrder_sell_forall₂ b S) hs' with
        ⟨s, hs, hbus, hid, hask, hqle⟩
      exact ⟨b₀, List.mem_cons_of_mem b hb₀, s, hs, htb, htid,
        hsb.trans hbus, hsi.trans hid, hask ▸ hsp, htbq, htsq.trans hqle⟩

section DecidableBusAux

variable [DecidableEq V]

/-- Per-bus buy conservation across `matchOrdersAux`. -/
theorem matchOrdersAux_busBought_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) (v : V) :
    busBoughtQty (matchOrdersAux D S).trades v +
        busBuyQty (matchOrdersAux D S).residualBuy v = busBuyQty D v := by
  induction D generalizing S with
  | nil => simp
  | cons b D ih =>
    rw [matchOrdersAux_cons_trades, matchOrdersAux_cons_residualBuy,
      busBoughtQty_append, busBuyQty_cons, busBuyQty_cons]
    have h1 := matchBuyOrder_busBought_conservation b S v
    have h2 := ih (matchBuyOrder b S).2.2; linarith

/-- Per-bus sell conservation across `matchOrdersAux`. -/
theorem matchOrdersAux_busSold_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) (v : V) :
    busSoldQty (matchOrdersAux D S).trades v +
        busSellQty (matchOrdersAux D S).residualSell v = busSellQty S v := by
  induction D generalizing S with
  | nil => simp
  | cons b D ih =>
    rw [matchOrdersAux_cons_trades, matchOrdersAux_cons_residualSell, busSoldQty_append]
    have h1 := matchBuyOrder_busSold_conservation b S v
    have h2 := ih (matchBuyOrder b S).2.2; linarith

/-- Per-order buy conservation across `matchOrdersAux`. -/
theorem matchOrdersAux_orderBought_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) (v : V) (id : ℕ) :
    orderBoughtQty (matchOrdersAux D S).trades v id +
        orderBuyQty (matchOrdersAux D S).residualBuy v id = orderBuyQty D v id := by
  induction D generalizing S with
  | nil => simp
  | cons b D ih =>
    rw [matchOrdersAux_cons_trades, matchOrdersAux_cons_residualBuy,
      orderBoughtQty_append, orderBuyQty_cons, orderBuyQty_cons]
    have h1 := matchBuyOrder_orderBought_conservation b S v id
    have h2 := ih (matchBuyOrder b S).2.2; linarith

/-- Per-order sell conservation across `matchOrdersAux`. -/
theorem matchOrdersAux_orderSold_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) (v : V) (id : ℕ) :
    orderSoldQty (matchOrdersAux D S).trades v id +
        orderSellQty (matchOrdersAux D S).residualSell v id = orderSellQty S v id := by
  induction D generalizing S with
  | nil => simp
  | cons b D ih =>
    rw [matchOrdersAux_cons_trades, matchOrdersAux_cons_residualSell, orderSoldQty_append]
    have h1 := matchBuyOrder_orderSold_conservation b S v id
    have h2 := ih (matchBuyOrder b S).2.2; linarith

/-- Total bought quantity at bus `v` never exceeds total demand at bus `v`. -/
theorem matchOrdersAux_busBoughtQty_le {D : List (BuyOrder V)} (S : List (SellOrder V))
    (hD : ∀ b ∈ D, 0 ≤ b.quantity) (v : V) :
    busBoughtQty (matchOrdersAux D S).trades v ≤ busBuyQty D v := by
  have hcons := matchOrdersAux_busBought_conservation D S v
  have hnn := busBuyQty_nonneg (matchOrdersAux_residualBuy_nonneg S hD) v; linarith

/-- Total sold quantity at bus `v` never exceeds total supply at bus `v`. -/
theorem matchOrdersAux_busSoldQty_le (D : List (BuyOrder V)) {S : List (SellOrder V)}
    (hS : ∀ s ∈ S, 0 ≤ s.quantity) (v : V) :
    busSoldQty (matchOrdersAux D S).trades v ≤ busSellQty S v := by
  have hcons := matchOrdersAux_busSold_conservation D S v
  have hnn := busSellQty_nonneg (matchOrdersAux_residualSell_nonneg D hS) v; linarith

end DecidableBusAux

/-- Every trade generated by `runDoubleAuction` has strictly positive quantity. -/
theorem runDoubleAuction_trades_pos (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    ∀ t ∈ (runDoubleAuction D S).trades, 0 < t.quantity := matchOrdersAux_trades_pos _ _

/-- `runDoubleAuction` preserves the number of buy orders in `residualBuy`. -/
theorem runDoubleAuction_residualBuy_length (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    (runDoubleAuction D S).residualBuy.length = D.length :=
  (matchOrdersAux_residualBuy_forall₂ _ _).length_eq.trans (sortBuysAsc_perm D).length_eq

/-- `runDoubleAuction` preserves the number of sell orders in `residualSell`. -/
theorem runDoubleAuction_residualSell_length (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    (runDoubleAuction D S).residualSell.length = S.length :=
  (matchOrdersAux_residualSell_forall₂ _ _).length_eq.trans (sortSellsDesc_perm S).length_eq

/-- `runDoubleAuction` preserves nonnegativity of buy-order quantities. -/
theorem runDoubleAuction_residualBuy_nonneg {D : List (BuyOrder V)} (S : List (SellOrder V))
    (hD : ∀ b ∈ D, 0 ≤ b.quantity) :
    ∀ b' ∈ (runDoubleAuction D S).residualBuy, 0 ≤ b'.quantity :=
  matchOrdersAux_residualBuy_nonneg _ fun b hb ↦ hD b ((sortBuysAsc_perm D).mem_iff.mp hb)

/-- `runDoubleAuction` preserves nonnegativity of sell-order quantities. -/
theorem runDoubleAuction_residualSell_nonneg (D : List (BuyOrder V)) {S : List (SellOrder V)}
    (hS : ∀ s ∈ S, 0 ≤ s.quantity) :
    ∀ s' ∈ (runDoubleAuction D S).residualSell, 0 ≤ s'.quantity :=
  matchOrdersAux_residualSell_nonneg _ fun s hs ↦ hS s ((sortSellsDesc_perm S).mem_iff.mp hs)

/-- Exact total buy-side quantity conservation for `runDoubleAuction`. -/
theorem runDoubleAuction_totalBuy_conservation (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    (runDoubleAuction D S).totalQuantity + totalBuyQty (runDoubleAuction D S).residualBuy =
      totalBuyQty D := by
  rw [runDoubleAuction_def, matchOrdersAux_totalBuy_conservation]
  exact totalBuyQty_perm (sortBuysAsc_perm D)

/-- Exact total sell-side quantity conservation for `runDoubleAuction`. -/
theorem runDoubleAuction_totalSell_conservation (D : List (BuyOrder V)) (S : List (SellOrder V)) :
    (runDoubleAuction D S).totalQuantity + totalSellQty (runDoubleAuction D S).residualSell =
      totalSellQty S := by
  rw [runDoubleAuction_def, matchOrdersAux_totalSell_conservation]
  exact totalSellQty_perm (sortSellsDesc_perm S)

/-- Total matched quantity in `runDoubleAuction` is bounded above by total initial demand. -/
theorem runDoubleAuction_totalQuantity_le_totalBuyQty {D : List (BuyOrder V)}
    (S : List (SellOrder V)) (hD : ∀ b ∈ D, 0 ≤ b.quantity) :
    (runDoubleAuction D S).totalQuantity ≤ totalBuyQty D := by
  rw [runDoubleAuction_def, ← totalBuyQty_perm (sortBuysAsc_perm D)]
  exact matchOrdersAux_totalQuantity_le_totalBuyQty _ fun b hb ↦
    hD b ((sortBuysAsc_perm D).mem_iff.mp hb)

/-- Total matched quantity in `runDoubleAuction` is bounded above by total initial supply. -/
theorem runDoubleAuction_totalQuantity_le_totalSellQty (D : List (BuyOrder V))
    {S : List (SellOrder V)} (hS : ∀ s ∈ S, 0 ≤ s.quantity) :
    (runDoubleAuction D S).totalQuantity ≤ totalSellQty S := by
  rw [runDoubleAuction_def, ← totalSellQty_perm (sortSellsDesc_perm S)]
  exact matchOrdersAux_totalQuantity_le_totalSellQty _ fun s hs ↦
    hS s ((sortSellsDesc_perm S).mem_iff.mp hs)

/-- Every trade generated by `runDoubleAuction` pairs compatible `b ∈ D` and `s ∈ S` with
`s.askPrice ≤ b.bidPrice` and quantity bounded by both orders. -/
theorem runDoubleAuction_mem_trades_price_compatible (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    ∀ t ∈ (runDoubleAuction D S).trades,
      ∃ b ∈ D, ∃ s ∈ S,
        t.buyerBus = b.bus ∧ t.buyerId = b.orderId ∧
          t.sellerBus = s.bus ∧ t.sellerId = s.orderId ∧
          s.askPrice ≤ b.bidPrice ∧ t.quantity ≤ b.quantity ∧ t.quantity ≤ s.quantity := by
  intro t ht
  rcases matchOrdersAux_mem_trades_price_compatible _ _ t ht with ⟨b, hb, s, hs, hrest⟩
  exact ⟨b, (sortBuysAsc_perm D).mem_iff.mp hb, s, (sortSellsDesc_perm S).mem_iff.mp hs, hrest⟩

section DecidableBusRun

variable [DecidableEq V]

/-- Per-bus buy conservation for `runDoubleAuction`. -/
theorem runDoubleAuction_busBought_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) (v : V) :
    busBoughtQty (runDoubleAuction D S).trades v +
        busBuyQty (runDoubleAuction D S).residualBuy v = busBuyQty D v := by
  rw [runDoubleAuction_def, matchOrdersAux_busBought_conservation]
  exact busBuyQty_perm (sortBuysAsc_perm D) v

/-- Per-bus sell conservation for `runDoubleAuction`. -/
theorem runDoubleAuction_busSold_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) (v : V) :
    busSoldQty (runDoubleAuction D S).trades v +
        busSellQty (runDoubleAuction D S).residualSell v = busSellQty S v := by
  rw [runDoubleAuction_def, matchOrdersAux_busSold_conservation]
  exact busSellQty_perm (sortSellsDesc_perm S) v

/-- Per-order buy conservation for `runDoubleAuction`. -/
theorem runDoubleAuction_orderBought_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) (v : V) (id : ℕ) :
    orderBoughtQty (runDoubleAuction D S).trades v id +
        orderBuyQty (runDoubleAuction D S).residualBuy v id = orderBuyQty D v id := by
  rw [runDoubleAuction_def, matchOrdersAux_orderBought_conservation]
  exact orderBuyQty_perm (sortBuysAsc_perm D) v id

/-- Per-order sell conservation for `runDoubleAuction`. -/
theorem runDoubleAuction_orderSold_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) (v : V) (id : ℕ) :
    orderSoldQty (runDoubleAuction D S).trades v id +
        orderSellQty (runDoubleAuction D S).residualSell v id = orderSellQty S v id := by
  rw [runDoubleAuction_def, matchOrdersAux_orderSold_conservation]
  exact orderSellQty_perm (sortSellsDesc_perm S) v id

/-- Total quantity bought at bus `v` under `runDoubleAuction` never exceeds bus demand. -/
theorem runDoubleAuction_busBoughtQty_le {D : List (BuyOrder V)} (S : List (SellOrder V))
    (hD : ∀ b ∈ D, 0 ≤ b.quantity) (v : V) :
    busBoughtQty (runDoubleAuction D S).trades v ≤ busBuyQty D v := by
  have hcons := runDoubleAuction_busBought_conservation D S v
  have hnn := busBuyQty_nonneg (runDoubleAuction_residualBuy_nonneg S hD) v; linarith

/-- Total quantity sold at bus `v` under `runDoubleAuction` never exceeds bus supply. -/
theorem runDoubleAuction_busSoldQty_le (D : List (BuyOrder V)) {S : List (SellOrder V)}
    (hS : ∀ s ∈ S, 0 ≤ s.quantity) (v : V) :
    busSoldQty (runDoubleAuction D S).trades v ≤ busSellQty S v := by
  have hcons := runDoubleAuction_busSold_conservation D S v
  have hnn := busSellQty_nonneg (runDoubleAuction_residualSell_nonneg D hS) v; linarith

end DecidableBusRun

/-- Every trade generated by `runDoubleAuctionOptimalOrder` has strictly positive quantity. -/
theorem runDoubleAuctionOptimalOrder_trades_pos (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    ∀ t ∈ (runDoubleAuctionOptimalOrder D S).trades, 0 < t.quantity :=
  matchOrdersAux_trades_pos _ _

/-- `runDoubleAuctionOptimalOrder` preserves nonnegativity of buy-order quantities. -/
theorem runDoubleAuctionOptimalOrder_residualBuy_nonneg {D : List (BuyOrder V)}
    (S : List (SellOrder V)) (hD : ∀ b ∈ D, 0 ≤ b.quantity) :
    ∀ b' ∈ (runDoubleAuctionOptimalOrder D S).residualBuy, 0 ≤ b'.quantity :=
  matchOrdersAux_residualBuy_nonneg _ fun b hb ↦ hD b ((sortBuysDesc_perm D).mem_iff.mp hb)

/-- `runDoubleAuctionOptimalOrder` preserves nonnegativity of sell-order quantities. -/
theorem runDoubleAuctionOptimalOrder_residualSell_nonneg (D : List (BuyOrder V))
    {S : List (SellOrder V)} (hS : ∀ s ∈ S, 0 ≤ s.quantity) :
    ∀ s' ∈ (runDoubleAuctionOptimalOrder D S).residualSell, 0 ≤ s'.quantity :=
  matchOrdersAux_residualSell_nonneg _ fun s hs ↦ hS s ((sortSellsAsc_perm S).mem_iff.mp hs)

/-- Exact total buy-side quantity conservation for `runDoubleAuctionOptimalOrder`. -/
theorem runDoubleAuctionOptimalOrder_totalBuy_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    (runDoubleAuctionOptimalOrder D S).totalQuantity +
        totalBuyQty (runDoubleAuctionOptimalOrder D S).residualBuy = totalBuyQty D := by
  rw [runDoubleAuctionOptimalOrder_def, matchOrdersAux_totalBuy_conservation]
  exact totalBuyQty_perm (sortBuysDesc_perm D)

/-- Exact total sell-side quantity conservation for `runDoubleAuctionOptimalOrder`. -/
theorem runDoubleAuctionOptimalOrder_totalSell_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    (runDoubleAuctionOptimalOrder D S).totalQuantity +
        totalSellQty (runDoubleAuctionOptimalOrder D S).residualSell = totalSellQty S := by
  rw [runDoubleAuctionOptimalOrder_def, matchOrdersAux_totalSell_conservation]
  exact totalSellQty_perm (sortSellsAsc_perm S)

/-- Total matched quantity in `runDoubleAuctionOptimalOrder` never exceeds total demand. -/
theorem runDoubleAuctionOptimalOrder_totalQuantity_le_totalBuyQty {D : List (BuyOrder V)}
    (S : List (SellOrder V)) (hD : ∀ b ∈ D, 0 ≤ b.quantity) :
    (runDoubleAuctionOptimalOrder D S).totalQuantity ≤ totalBuyQty D := by
  rw [runDoubleAuctionOptimalOrder_def, ← totalBuyQty_perm (sortBuysDesc_perm D)]
  exact matchOrdersAux_totalQuantity_le_totalBuyQty _ fun b hb ↦
    hD b ((sortBuysDesc_perm D).mem_iff.mp hb)

/-- Total matched quantity in `runDoubleAuctionOptimalOrder` never exceeds total supply. -/
theorem runDoubleAuctionOptimalOrder_totalQuantity_le_totalSellQty (D : List (BuyOrder V))
    {S : List (SellOrder V)} (hS : ∀ s ∈ S, 0 ≤ s.quantity) :
    (runDoubleAuctionOptimalOrder D S).totalQuantity ≤ totalSellQty S := by
  rw [runDoubleAuctionOptimalOrder_def, ← totalSellQty_perm (sortSellsAsc_perm S)]
  exact matchOrdersAux_totalQuantity_le_totalSellQty _ fun s hs ↦
    hS s ((sortSellsAsc_perm S).mem_iff.mp hs)

/-- Every trade generated by `runDoubleAuctionOptimalOrder` pairs compatible `b ∈ D` and `s ∈ S`
with `s.askPrice ≤ b.bidPrice` and quantity bounded by both orders. -/
theorem runDoubleAuctionOptimalOrder_mem_trades_price_compatible (D : List (BuyOrder V))
    (S : List (SellOrder V)) :
    ∀ t ∈ (runDoubleAuctionOptimalOrder D S).trades,
      ∃ b ∈ D, ∃ s ∈ S,
        t.buyerBus = b.bus ∧ t.buyerId = b.orderId ∧
          t.sellerBus = s.bus ∧ t.sellerId = s.orderId ∧
          s.askPrice ≤ b.bidPrice ∧ t.quantity ≤ b.quantity ∧ t.quantity ≤ s.quantity := by
  intro t ht
  rcases matchOrdersAux_mem_trades_price_compatible _ _ t ht with ⟨b, hb, s, hs, hrest⟩
  exact ⟨b, (sortBuysDesc_perm D).mem_iff.mp hb, s, (sortSellsAsc_perm S).mem_iff.mp hs, hrest⟩

section DecidableBusOpt

variable [DecidableEq V]

/-- Per-bus buy conservation for `runDoubleAuctionOptimalOrder`. -/
theorem runDoubleAuctionOptimalOrder_busBought_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) (v : V) :
    busBoughtQty (runDoubleAuctionOptimalOrder D S).trades v +
        busBuyQty (runDoubleAuctionOptimalOrder D S).residualBuy v = busBuyQty D v := by
  rw [runDoubleAuctionOptimalOrder_def, matchOrdersAux_busBought_conservation]
  exact busBuyQty_perm (sortBuysDesc_perm D) v

/-- Per-bus sell conservation for `runDoubleAuctionOptimalOrder`. -/
theorem runDoubleAuctionOptimalOrder_busSold_conservation (D : List (BuyOrder V))
    (S : List (SellOrder V)) (v : V) :
    busSoldQty (runDoubleAuctionOptimalOrder D S).trades v +
        busSellQty (runDoubleAuctionOptimalOrder D S).residualSell v = busSellQty S v := by
  rw [runDoubleAuctionOptimalOrder_def, matchOrdersAux_busSold_conservation]
  exact busSellQty_perm (sortSellsAsc_perm S) v

end DecidableBusOpt

end Invariants

section Examples

/-- Two buy orders for the sorting-direction counterexample: bus `0` bids `3` for `1` unit and
bus `1` bids `5` for `1` unit. -/
def counterexampleBuys : List (BuyOrder ℕ) :=
  [ { bus := 0, orderId := 0, bidPrice := 3, quantity := 1 },
    { bus := 1, orderId := 1, bidPrice := 5, quantity := 1 } ]

/-- Two sell orders for the sorting-direction counterexample: bus `2` asks `4` for `1` unit and
bus `3` asks `2` for `1` unit. -/
def counterexampleSells : List (SellOrder ℕ) :=
  [ { bus := 2, orderId := 2, askPrice := 4, quantity := 1 },
    { bus := 3, orderId := 3, askPrice := 2, quantity := 1 } ]

private lemma sortBuysAsc_counterexample :
    sortBuysAsc counterexampleBuys = counterexampleBuys := by
  rw [sortBuysAsc_def, counterexampleBuys, List.mergeSort_pair]
  exact ite_eq_left (by simp only [decide_eq_true_eq]; norm_num)

private lemma sortSellsDesc_counterexample :
    sortSellsDesc counterexampleSells = counterexampleSells := by
  rw [sortSellsDesc_def, counterexampleSells, List.mergeSort_pair]
  exact ite_eq_left (by simp only [decide_eq_true_eq]; norm_num)

private lemma sortBuysDesc_counterexample :
    sortBuysDesc counterexampleBuys =
      [ { bus := 1, orderId := 1, bidPrice := 5, quantity := 1 },
        { bus := 0, orderId := 0, bidPrice := 3, quantity := 1 } ] := by
  rw [sortBuysDesc_def, counterexampleBuys, List.mergeSort_pair]
  exact ite_eq_right (by simp only [decide_eq_true_eq]; norm_num)

private lemma sortSellsAsc_counterexample :
    sortSellsAsc counterexampleSells =
      [ { bus := 3, orderId := 3, askPrice := 2, quantity := 1 },
        { bus := 2, orderId := 2, askPrice := 4, quantity := 1 } ] := by
  rw [sortSellsAsc_def, counterexampleSells, List.mergeSort_pair]
  exact ite_eq_right (by simp only [decide_eq_true_eq]; norm_num)

/-- Under ascending bid prices and descending ask prices, the matching algorithm pairs bus `0`
with bus `3` and bus `1` with bus `2`. -/
theorem runDoubleAuction_counterexample_trades :
    (runDoubleAuction counterexampleBuys counterexampleSells).trades =
      [ { sellerBus := 3, sellerId := 3, buyerBus := 0, buyerId := 0, quantity := 1 },
        { sellerBus := 2, sellerId := 2, buyerBus := 1, buyerId := 1, quantity := 1 } ] := by
  rw [runDoubleAuction_def, sortBuysAsc_counterexample, sortSellsDesc_counterexample]
  dsimp only [counterexampleBuys, counterexampleSells]
  rw [matchOrdersAux_cons_trades,
    matchBuyOrder_cons_of_pos_of_not_match (by norm_num) (by norm_num),
    matchBuyOrder_break_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  dsimp only
  rw [matchOrdersAux_cons_trades,
    matchBuyOrder_break_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp

/-- On the counterexample instance, `runDoubleAuction` clears a total quantity of `2`. -/
theorem runDoubleAuction_counterexample_totalQuantity :
    (runDoubleAuction counterexampleBuys counterexampleSells).totalQuantity = 2 := by
  rw [runDoubleAuction_totalQuantity, runDoubleAuction_counterexample_trades]
  norm_num [totalTradeQty]

/-- On the counterexample instance, `runDoubleAuction` does not pair the highest buyer (bus `1`)
with the lowest seller (bus `3`). -/
theorem runDoubleAuction_counterexample_not_highest_lowest :
    ∀ t ∈ (runDoubleAuction counterexampleBuys counterexampleSells).trades,
      ¬ (t.sellerBus = 3 ∧ t.buyerBus = 1) := by
  rw [runDoubleAuction_counterexample_trades]
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · norm_num
  · rcases List.mem_cons.mp ht with rfl | ht
    · norm_num
    · simp at ht

/-- Under descending bid prices and ascending ask prices, the greedy matching pairs the highest
buyer (bus `1`) with the lowest seller (bus `3`), leaving the other pair unmatched. -/
theorem runDoubleAuctionOptimalOrder_counterexample_trades :
    (runDoubleAuctionOptimalOrder counterexampleBuys counterexampleSells).trades =
      [ { sellerBus := 3, sellerId := 3, buyerBus := 1, buyerId := 1, quantity := 1 } ] := by
  rw [runDoubleAuctionOptimalOrder_def, sortBuysDesc_counterexample, sortSellsAsc_counterexample]
  rw [matchOrdersAux_cons_trades,
    matchBuyOrder_break_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  dsimp only
  rw [matchOrdersAux_cons_trades,
    matchBuyOrder_cons_of_pos_of_not_match (by norm_num) (by norm_num),
    matchBuyOrder_cons_of_pos_of_not_match (by norm_num) (by norm_num)]
  simp

/-- On the counterexample instance, `runDoubleAuctionOptimalOrder` clears `1` unit. -/
theorem runDoubleAuctionOptimalOrder_counterexample_totalQuantity :
    (runDoubleAuctionOptimalOrder counterexampleBuys counterexampleSells).totalQuantity = 1 := by
  rw [runDoubleAuctionOptimalOrder_totalQuantity,
    runDoubleAuctionOptimalOrder_counterexample_trades]
  norm_num [totalTradeQty]

/-- On the counterexample instance, the two sorting conventions produce strictly different total
matched quantities (`1 < 2`). -/
theorem runDoubleAuctionOptimalOrder_counterexample_lt :
    (runDoubleAuctionOptimalOrder counterexampleBuys counterexampleSells).totalQuantity <
      (runDoubleAuction counterexampleBuys counterexampleSells).totalQuantity := by
  rw [runDoubleAuctionOptimalOrder_counterexample_totalQuantity,
    runDoubleAuction_counterexample_totalQuantity]
  norm_num

/-- Three-bus buy-order list exhibiting multi-trade matching and partial fill: bus `0` bids `6`
for `5` units and bus `1` bids `4` for `3` units. -/
def partialFillBuys : List (BuyOrder ℕ) :=
  [ { bus := 0, orderId := 1, bidPrice := 6, quantity := 5 },
    { bus := 1, orderId := 2, bidPrice := 4, quantity := 3 } ]

/-- Three-bus sell-order list for the partial-fill benchmark: bus `1` asks `5` for `2` units,
bus `2` asks `3` for `4` units, and bus `0` asks `7` for `2` units. -/
def partialFillSells : List (SellOrder ℕ) :=
  [ { bus := 1, orderId := 1, askPrice := 5, quantity := 2 },
    { bus := 2, orderId := 2, askPrice := 3, quantity := 4 },
    { bus := 0, orderId := 3, askPrice := 7, quantity := 2 } ]

private lemma sortBuysAsc_partialFill :
    sortBuysAsc partialFillBuys =
      [ { bus := 1, orderId := 2, bidPrice := 4, quantity := 3 },
        { bus := 0, orderId := 1, bidPrice := 6, quantity := 5 } ] := by
  rw [sortBuysAsc_def, partialFillBuys, List.mergeSort_pair]
  exact ite_eq_right (by simp only [decide_eq_true_eq]; norm_num)

private lemma sortSellsDesc_partialFill :
    sortSellsDesc partialFillSells =
      [ { bus := 0, orderId := 3, askPrice := 7, quantity := 2 },
        { bus := 1, orderId := 1, askPrice := 5, quantity := 2 },
        { bus := 2, orderId := 2, askPrice := 3, quantity := 4 } ] := by
  let s₀ : SellOrder ℕ := { bus := 1, orderId := 1, askPrice := 5, quantity := 2 }
  let s₁ : SellOrder ℕ := { bus := 2, orderId := 2, askPrice := 3, quantity := 4 }
  let s₂ : SellOrder ℕ := { bus := 0, orderId := 3, askPrice := 7, quantity := 2 }
  rw [sortSellsDesc_def]
  change ([s₀, s₁] ++ [s₂]).mergeSort _ = [s₂, s₀, s₁]
  rw [List.mergeSort_append [s₀, s₁] [s₂] (by simp) (by simp), List.mergeSort_pair,
    List.mergeSort_singleton]
  rw [ite_eq_left (by simp only [s₀, s₁, decide_eq_true_eq]; norm_num)]
  rw [List.cons_merge_cons_neg _ _ _ (by simp only [s₀, s₂, decide_eq_true_eq]; norm_num)]
  simp [s₀, s₁, s₂]

/-- Exact trade list produced by `runDoubleAuction` on the three-bus partial-fill example. -/
theorem runDoubleAuction_partialFill_trades :
    (runDoubleAuction partialFillBuys partialFillSells).trades =
      [ { sellerBus := 2, sellerId := 2, buyerBus := 1, buyerId := 2, quantity := 3 },
        { sellerBus := 1, sellerId := 1, buyerBus := 0, buyerId := 1, quantity := 2 },
        { sellerBus := 2, sellerId := 2, buyerBus := 0, buyerId := 1, quantity := 1 } ] := by
  rw [runDoubleAuction_def, sortBuysAsc_partialFill, sortSellsDesc_partialFill]
  rw [matchOrdersAux_cons_trades,
    matchBuyOrder_cons_of_pos_of_not_match (by norm_num) (by norm_num),
    matchBuyOrder_cons_of_pos_of_not_match (by norm_num) (by norm_num),
    matchBuyOrder_break_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  dsimp only
  have h43 : (4 : ℝ) - 3 = 1 := by norm_num
  rw [h43, matchOrdersAux_cons_trades,
    matchBuyOrder_cons_of_pos_of_not_match (by norm_num) (by norm_num),
    matchBuyOrder_cons_of_pos_of_match (by norm_num) (by norm_num) (by norm_num)]
  have hmin1 : min (5 : ℝ) 2 = 2 := by norm_num
  have h52 : (5 : ℝ) - 2 = 3 := by norm_num
  simp only [hmin1, h52]
  rw [matchBuyOrder_cons_of_pos_of_match (by norm_num) (by norm_num) (by norm_num)]
  have hmin2 : min (3 : ℝ) 1 = 1 := by norm_num
  simp only [hmin2]; simp

/-- Total matched quantity on the three-bus partial-fill example equals `6`. -/
theorem runDoubleAuction_partialFill_totalQuantity :
    (runDoubleAuction partialFillBuys partialFillSells).totalQuantity = 6 := by
  rw [runDoubleAuction_totalQuantity, runDoubleAuction_partialFill_trades]
  norm_num [totalTradeQty]

/-- On the three-bus partial-fill example, matching is strictly positive and leaves strictly
positive unsatisfied demand and supply (`0 < Q < 8`). -/
theorem runDoubleAuction_partialFill_strict_bounds :
    0 < (runDoubleAuction partialFillBuys partialFillSells).totalQuantity ∧
      (runDoubleAuction partialFillBuys partialFillSells).totalQuantity <
        totalBuyQty partialFillBuys ∧
      (runDoubleAuction partialFillBuys partialFillSells).totalQuantity <
        totalSellQty partialFillSells := by
  rw [runDoubleAuction_partialFill_totalQuantity]
  norm_num [partialFillBuys, partialFillSells, totalBuyQty, totalSellQty]

end Examples

end Papers.arxiv_2407_21403
