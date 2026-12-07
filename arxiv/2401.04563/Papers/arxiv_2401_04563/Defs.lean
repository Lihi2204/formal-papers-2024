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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.AddSub

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Joint Order Selection, Allocation, Batching and Picking Problem

Foundational types, cost functionals, and feasibility predicates for the Joint Order Selection,
Allocation, Batching and Picking Problem (JOSABPP) introduced in Sections 2 and 3 of
`arXiv:2401.04563`.

## Main declarations

- **Locations and warehouse instances**: `Papers.arxiv_2401_04563.WarehouseLocation`,
  `Papers.arxiv_2401_04563.Warehouse`, `Papers.arxiv_2401_04563.Warehouse.zoneOf`,
  `Papers.arxiv_2401_04563.Warehouse.coords`, `Papers.arxiv_2401_04563.Warehouse.conveyor`,
  `Papers.arxiv_2401_04563.Warehouse.walkDist`,
  `Papers.arxiv_2401_04563.Warehouse.HasSufficientInventory`,
  `Papers.arxiv_2401_04563.Warehouse.HasNonemptyOrders`,
  `Papers.arxiv_2401_04563.Warehouse.IsMetricZoneDist`, `Papers.arxiv_2401_04563.Josabpp`.
- **Picklists and tour costs**: `Papers.arxiv_2401_04563.walkChainCost`,
  `Papers.arxiv_2401_04563.walkTourCost`, `Papers.arxiv_2401_04563.picklistCost`,
  `Papers.arxiv_2401_04563.picklistCost_eq_sum_fin`, `Papers.arxiv_2401_04563.picklistVolSum`,
  `Papers.arxiv_2401_04563.PicklistSameZone`, `Papers.arxiv_2401_04563.PicklistSameLocLiteral`.
- **Batches, plans, and objective**: `Papers.arxiv_2401_04563.Batch`,
  `Papers.arxiv_2401_04563.Batch.items`, `Papers.arxiv_2401_04563.Batch.orderMultiset`,
  `Papers.arxiv_2401_04563.Batch.picklistMultiset`, `Papers.arxiv_2401_04563.Batch.cost`,
  `Papers.arxiv_2401_04563.totalCost`, `Papers.arxiv_2401_04563.pcpi`,
  `Papers.arxiv_2401_04563.IsFeasiblePlan`, `Papers.arxiv_2401_04563.IsFeasiblePlanLiteralLoc`,
  `Papers.arxiv_2401_04563.IsAllOrdersFeasiblePlan`.

## Source correspondence

- `sections/problemdefinition.tex` (Table 1):
  `Papers.arxiv_2401_04563.WarehouseLocation`, `Papers.arxiv_2401_04563.Warehouse`,
  `Papers.arxiv_2401_04563.Josabpp`, `Papers.arxiv_2401_04563.Warehouse.HasSufficientInventory`.
- `sections/problemdefinition.tex`, Section 3, Definition 1:
  `Papers.arxiv_2401_04563.walkChainCost`, `Papers.arxiv_2401_04563.walkTourCost`,
  `Papers.arxiv_2401_04563.picklistCost`, `Papers.arxiv_2401_04563.picklistCost_eq_sum_fin`.
- `sections/problemdefinition.tex`, Section 3, Definition 2:
  `Papers.arxiv_2401_04563.Batch`, `Papers.arxiv_2401_04563.totalCost`,
  `Papers.arxiv_2401_04563.pcpi`, `Papers.arxiv_2401_04563.IsFeasiblePlan`.
- `sections/experiments.tex`: `Papers.arxiv_2401_04563.IsAllOrdersFeasiblePlan`.
-/

public section

namespace Papers.arxiv_2401_04563

open scoped BigOperators
open NNReal

/-! ### Warehouse locations and problem parameters -/

/-- A physical shelf or depot location `(zone, rack, aisle)` in the zoned warehouse. -/
@[ext]
structure WarehouseLocation (Zone : Type*) where
  /-- Zone identifier containing this location. -/
  zone : Zone
  /-- Rack coordinate within the zone. -/
  rack : ℤ
  /-- Aisle coordinate within the zone. -/
  aisle : ℤ
deriving DecidableEq

/-- Two-dimensional `(rack, aisle)` coordinates within a zone. -/
@[expose] def WarehouseLocation.coords {Zone : Type*} (l : WarehouseLocation Zone) : ℤ × ℤ :=
  (l.rack, l.aisle)

/-- Definitional formula for `WarehouseLocation.coords`. -/
theorem WarehouseLocation.coords_def {Zone : Type*} (l : WarehouseLocation Zone) :
    l.coords = (l.rack, l.aisle) := rfl

@[simp, grind =]
theorem WarehouseLocation.coords_mk {Zone : Type*} (z : Zone) (r a : ℤ) :
    (WarehouseLocation.mk z r a).coords = (r, a) := rfl

/-- Sorting key `(aisle, rack)` used to order items within a zone. -/
@[expose] def WarehouseLocation.aisleRackKey {Zone : Type*} (l : WarehouseLocation Zone) : ℤ × ℤ :=
  (l.aisle, l.rack)

/-- Definitional formula for `WarehouseLocation.aisleRackKey`. -/
theorem WarehouseLocation.aisleRackKey_def {Zone : Type*} (l : WarehouseLocation Zone) :
    l.aisleRackKey = (l.aisle, l.rack) := rfl

@[simp, grind =]
theorem WarehouseLocation.aisleRackKey_mk {Zone : Type*} (z : Zone) (r a : ℤ) :
    (WarehouseLocation.mk z r a).aisleRackKey = (a, r) := rfl

/-- Warehouse layout, inventory, article volumes, customer orders, and same-zone walking
distances. Positive article volumes are typed in `{r : ℝ // 0 < r}` and nonnegative distances in
`ℝ≥0`. -/
@[ext]
structure Warehouse (Article Zone Order Item : Type*) where
  /-- Positive physical volume `vol(a) ∈ ℝ_{>0}` of each article. -/
  vol : Article → {r : ℝ // 0 < r}
  /-- Multiset of articles requested by each customer order. -/
  orderArticles : Order → Multiset Article
  /-- Article SKU of each warehouse item. -/
  art : Item → Article
  /-- Physical location `(zone, rack, aisle)` of each warehouse item. -/
  loc : Item → WarehouseLocation Zone
  /-- Coordinates `(rack, aisle)` of the unique conveyor station `C_z` in zone `z`. -/
  depot : Zone → ℤ × ℤ
  /-- Walking distance `d(x, y) ∈ ℝ_{≥0}` between two coordinate pairs within the same zone. -/
  dist : Zone → (ℤ × ℤ) → (ℤ × ℤ) → ℝ≥0

section WarehouseAPI

variable {Article Zone Order Item : Type*} (W : Warehouse Article Zone Order Item)

/-- Real-valued article volume `vol(a) > 0`. -/
@[expose] def Warehouse.volVal (a : Article) : ℝ := (W.vol a).1

/-- Definitional formula for `Warehouse.volVal`. -/
theorem Warehouse.volVal_def (a : Article) : W.volVal a = (W.vol a).1 := rfl

/-- Every article has strictly positive volume. -/
theorem Warehouse.volVal_pos (a : Article) : 0 < W.volVal a := (W.vol a).2

/-- Real-valued same-zone walking distance `d(x, y) ≥ 0`. -/
@[expose] def Warehouse.distVal (z : Zone) (x y : ℤ × ℤ) : ℝ := (W.dist z x y : ℝ)

/-- Definitional formula for `Warehouse.distVal`. -/
theorem Warehouse.distVal_def (z : Zone) (x y : ℤ × ℤ) : W.distVal z x y = (W.dist z x y : ℝ) :=
  rfl

/-- Same-zone walking distance is always nonnegative. -/
theorem Warehouse.distVal_nonneg (z : Zone) (x y : ℤ × ℤ) : 0 ≤ W.distVal z x y :=
  NNReal.coe_nonneg _

/-- Zone containing warehouse item `i`. -/
@[expose] def Warehouse.zoneOf (i : Item) : Zone := (W.loc i).zone

/-- Definitional formula for `Warehouse.zoneOf`. -/
theorem Warehouse.zoneOf_def (i : Item) : W.zoneOf i = (W.loc i).zone := rfl

/-- Rack coordinate of warehouse item `i`. -/
@[expose] def Warehouse.rackOf (i : Item) : ℤ := (W.loc i).rack

/-- Definitional formula for `Warehouse.rackOf`. -/
theorem Warehouse.rackOf_def (i : Item) : W.rackOf i = (W.loc i).rack := rfl

/-- Aisle coordinate of warehouse item `i`. -/
@[expose] def Warehouse.aisleOf (i : Item) : ℤ := (W.loc i).aisle

/-- Definitional formula for `Warehouse.aisleOf`. -/
theorem Warehouse.aisleOf_def (i : Item) : W.aisleOf i = (W.loc i).aisle := rfl

/-- Two-dimensional `(rack, aisle)` coordinates of warehouse item `i`. -/
@[expose] def Warehouse.coords (i : Item) : ℤ × ℤ := (W.loc i).coords

/-- Definitional formula for `Warehouse.coords`. -/
theorem Warehouse.coords_def (i : Item) : W.coords i = (W.loc i).coords := rfl

@[simp, grind =]
theorem Warehouse.coords_eq (i : Item) : W.coords i = (W.rackOf i, W.aisleOf i) := rfl

/-- Unique conveyor station location `C_z` for zone `z`. -/
@[expose] def Warehouse.conveyor (z : Zone) : WarehouseLocation Zone :=
  ⟨z, (W.depot z).1, (W.depot z).2⟩

/-- Definitional formula for `Warehouse.conveyor`. -/
theorem Warehouse.conveyor_def (z : Zone) :
    W.conveyor z = ⟨z, (W.depot z).1, (W.depot z).2⟩ := rfl

@[simp, grind =]
theorem Warehouse.conveyor_zone (z : Zone) : (W.conveyor z).zone = z := rfl

@[simp, grind =]
theorem Warehouse.conveyor_coords (z : Zone) : (W.conveyor z).coords = W.depot z := rfl

/-- Partial walking distance `d(x, y)` on `WarehouseLocation Zone`, defined (`some`) if and only
if `x` and `y` lie in the same zone. -/
@[expose] def Warehouse.walkDist [DecidableEq Zone] (x y : WarehouseLocation Zone) : Option ℝ :=
  if x.zone = y.zone then some (W.distVal x.zone x.coords y.coords) else none

/-- Definitional formula for `Warehouse.walkDist`. -/
theorem Warehouse.walkDist_def [DecidableEq Zone] (x y : WarehouseLocation Zone) :
    W.walkDist x y =
      if x.zone = y.zone then some (W.distVal x.zone x.coords y.coords) else none := rfl

@[simp, grind =]
theorem Warehouse.walkDist_of_eq [DecidableEq Zone] {x y : WarehouseLocation Zone}
    (h : x.zone = y.zone) :
    W.walkDist x y = some (W.distVal x.zone x.coords y.coords) := by
  simp [Warehouse.walkDist_def, h]

@[simp, grind =]
theorem Warehouse.walkDist_of_ne [DecidableEq Zone] {x y : WarehouseLocation Zone}
    (h : x.zone ≠ y.zone) : W.walkDist x y = none := by
  simp [Warehouse.walkDist_def, h]

@[simp, grind =]
theorem Warehouse.walkDist_isSome_iff [DecidableEq Zone] (x y : WarehouseLocation Zone) :
    (W.walkDist x y).isSome ↔ x.zone = y.zone := by
  rw [Warehouse.walkDist_def]; split_ifs with h <;> simp [h]

/-- Standing inventory guarantee: the warehouse holds at least as many items of every article as
requested across all customer orders combined. -/
@[expose] def Warehouse.HasSufficientInventory [Fintype Order] [Fintype Item] : Prop :=
  (∑ o : Order, W.orderArticles o) ≤ ∑ i : Item, ({W.art i} : Multiset Article)

/-- Definitional formula for `Warehouse.HasSufficientInventory`. -/
theorem Warehouse.HasSufficientInventory_def [Fintype Order] [Fintype Item] :
    W.HasSufficientInventory =
      ((∑ o : Order, W.orderArticles o) ≤ ∑ i : Item, ({W.art i} : Multiset Article)) := rfl

@[simp, grind =]
theorem Warehouse.hasSufficientInventory_iff [Fintype Order] [Fintype Item] :
    W.HasSufficientInventory ↔
      (∑ o : Order, W.orderArticles o) ≤ ∑ i : Item, ({W.art i} : Multiset Article) := Iff.rfl

/-- Every customer order requests at least one article. -/
@[expose] def Warehouse.HasNonemptyOrders : Prop :=
  ∀ o : Order, W.orderArticles o ≠ 0

/-- Definitional formula for `Warehouse.HasNonemptyOrders`. -/
theorem Warehouse.hasNonemptyOrders_def :
    W.HasNonemptyOrders = (∀ o : Order, W.orderArticles o ≠ 0) := rfl

@[simp, grind =]
theorem Warehouse.hasNonemptyOrders_iff :
    W.HasNonemptyOrders ↔ ∀ o : Order, W.orderArticles o ≠ 0 := Iff.rfl

/-- Metricity of the per-zone walking distance: zero self-distance, symmetry, and the triangle
inequality inside every zone. -/
@[expose] def Warehouse.IsMetricZoneDist : Prop :=
  (∀ z x, W.dist z x x = 0) ∧
  (∀ z x y, W.dist z x y = W.dist z y x) ∧
  (∀ z x y u, W.dist z x u ≤ W.dist z x y + W.dist z y u)

/-- Definitional formula for `Warehouse.IsMetricZoneDist`. -/
theorem Warehouse.isMetricZoneDist_def :
    W.IsMetricZoneDist =
      ((∀ z x, W.dist z x x = 0) ∧
        (∀ z x y, W.dist z x y = W.dist z y x) ∧
        (∀ z x y u, W.dist z x u ≤ W.dist z x y + W.dist z y u)) := rfl

@[simp, grind =]
theorem Warehouse.isMetricZoneDist_iff :
    W.IsMetricZoneDist ↔
      (∀ z x, W.dist z x x = 0) ∧
      (∀ z x y, W.dist z x y = W.dist z y x) ∧
      (∀ z x y u, W.dist z x u ≤ W.dist z x y + W.dist z y u) := Iff.rfl

end WarehouseAPI

/-- Complete JOSABPP instance consisting of a `Warehouse` together with item goal `IG`, positive
picklist volume bound `V`, and maximum orders per batch `Q`. -/
@[ext]
structure Josabpp (Article Zone Order Item : Type*) extends
    Warehouse Article Zone Order Item where
  /-- Minimum total number of items required to be batched (`IG`). -/
  itemGoal : ℕ
  /-- Maximum total article volume permitted in a single picklist (`V ∈ ℝ_{>0}`). -/
  picklistVol : {r : ℝ // 0 < r}
  /-- Maximum number of orders allowed in a single batch (`Q`). -/
  maxOrdersPerBatch : ℕ

/-- Real-valued picklist volume capacity `V > 0`. -/
@[expose] def Josabpp.picklistVolVal {Article Zone Order Item : Type*}
    (J : Josabpp Article Zone Order Item) : ℝ := J.picklistVol.1

/-- Definitional formula for `Josabpp.picklistVolVal`. -/
theorem Josabpp.picklistVolVal_def {Article Zone Order Item : Type*}
    (J : Josabpp Article Zone Order Item) : J.picklistVolVal = J.picklistVol.1 := rfl

/-- Picklist volume capacity is strictly positive. -/
theorem Josabpp.picklistVolVal_pos {Article Zone Order Item : Type*}
    (J : Josabpp Article Zone Order Item) : 0 < J.picklistVolVal := J.picklistVol.2

/-! ### Picklists and tour cost (Definition 3.1) -/

section Picklist

variable {Article Zone Order Item : Type*}

/-- Walking cost from `prev` through a sequence of coordinates `xs` and back to depot `c`. -/
@[expose] def walkChainCost (d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (c prev : ℤ × ℤ) : List (ℤ × ℤ) → ℝ
  | [] => d prev c
  | y :: ys => d prev y + walkChainCost d c y ys

@[simp, grind =]
theorem walkChainCost_nil (d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (c prev : ℤ × ℤ) :
    walkChainCost d c prev [] = d prev c := rfl

@[simp, grind =]
theorem walkChainCost_cons (d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (c prev y : ℤ × ℤ)
    (ys : List (ℤ × ℤ)) :
    walkChainCost d c prev (y :: ys) = d prev y + walkChainCost d c y ys := rfl

/-- Nonnegativity of `walkChainCost` when `d` is nonnegative. -/
theorem walkChainCost_nonneg {d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (c prev : ℤ × ℤ) (xs : List (ℤ × ℤ)) : 0 ≤ walkChainCost d c prev xs := by
  induction xs generalizing prev with
  | nil => exact hd prev c
  | cons y ys ih => exact add_nonneg (hd prev y) (ih y)

/-- Closed walking tour cost starting at depot `c`, visiting `xs` in order, and returning to `c`
(with `0` for an empty list). -/
@[expose] def walkTourCost (d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (c : ℤ × ℤ) : List (ℤ × ℤ) → ℝ
  | [] => 0
  | x :: xs => d c x + walkChainCost d c x xs

@[simp, grind =]
theorem walkTourCost_nil (d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (c : ℤ × ℤ) :
    walkTourCost d c [] = 0 := rfl

@[simp, grind =]
theorem walkTourCost_cons (d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (c x : ℤ × ℤ) (xs : List (ℤ × ℤ)) :
    walkTourCost d c (x :: xs) = d c x + walkChainCost d c x xs := rfl

/-- Nonnegativity of `walkTourCost` when `d` is nonnegative. -/
theorem walkTourCost_nonneg {d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (c : ℤ × ℤ) (xs : List (ℤ × ℤ)) : 0 ≤ walkTourCost d c xs := by
  cases xs with
  | nil => simp
  | cons x xs => exact add_nonneg (hd c x) (walkChainCost_nonneg hd c x xs)

private lemma walkChainCost_eq_sum_fin (d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (c x : ℤ × ℤ)
    (xs : List (ℤ × ℤ)) :
    walkChainCost d c x xs =
      (∑ k : Fin xs.length, d ((x :: xs)[k.1]) ((x :: xs)[k.1 + 1])) +
        d ((x :: xs)[xs.length]) c := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [walkChainCost_cons, ih y]
    have hsum :
        (∑ k : Fin (y :: ys).length, d ((x :: y :: ys)[k.1]) ((x :: y :: ys)[k.1 + 1])) =
          d x y + ∑ k : Fin ys.length, d ((y :: ys)[k.1]) ((y :: ys)[k.1 + 1]) := by
      simpa [List.length_cons] using
        (Fin.sum_univ_succ (n := ys.length)
          (f := fun k : Fin (ys.length + 1) ↦
            d ((x :: y :: ys)[k.1]) ((x :: y :: ys)[k.1 + 1])))
    rw [hsum]
    simp only [List.length_cons, List.getElem_cons_succ]
    ring

/-- Closed-form indexed sum formula for `walkTourCost` on a nonempty list `xs`. -/
theorem walkTourCost_eq_sum_fin (d : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (c : ℤ × ℤ) {xs : List (ℤ × ℤ)}
    (hxs : xs ≠ []) :
    walkTourCost d c xs =
      d c (xs[0]'(List.length_pos_of_ne_nil hxs)) +
        (∑ k : Fin (xs.length - 1),
          d (xs[k.1]'(by omega)) (xs[k.1 + 1]'(by omega))) +
        d (xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hxs) Nat.one_pos)) c := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons x ys =>
    rw [walkTourCost_cons, walkChainCost_eq_sum_fin]
    have hlen : (x :: ys).length - 1 = ys.length := by simp
    have hsum :
        (∑ k : Fin ((x :: ys).length - 1),
          d ((x :: ys)[k.1]'(by omega)) ((x :: ys)[k.1 + 1]'(by omega))) =
          ∑ k : Fin ys.length, d ((x :: ys)[k.1]) ((x :: ys)[k.1 + 1]) := by
      cases hlen
      rfl
    rw [hsum]
    simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero]
    ring

/-- Tour cost `cost(p)` of a picklist `p` in warehouse `W`. For nonempty `p`, uses the zone `z_p`
of `p`'s head item and starts and ends at `W.depot z_p`. -/
@[expose] def picklistCost (W : Warehouse Article Zone Order Item) : List Item → ℝ
  | [] => 0
  | i :: is =>
    let z := W.zoneOf i
    walkTourCost (W.distVal z) (W.depot z) ((i :: is).map W.coords)

/-- Definitional formula for `picklistCost`. -/
theorem picklistCost_def (W : Warehouse Article Zone Order Item) (p : List Item) :
    picklistCost W p = match p with
      | [] => 0
      | i :: is =>
        let z := W.zoneOf i
        walkTourCost (W.distVal z) (W.depot z) ((i :: is).map W.coords) := rfl

@[simp, grind =]
theorem picklistCost_nil (W : Warehouse Article Zone Order Item) : picklistCost W [] = 0 := rfl

@[simp, grind =]
theorem picklistCost_cons (W : Warehouse Article Zone Order Item) (i : Item) (is : List Item) :
    picklistCost W (i :: is) =
      walkTourCost (W.distVal (W.zoneOf i)) (W.depot (W.zoneOf i)) ((i :: is).map W.coords) :=
  rfl

/-- Closed-form tour cost of a single-item picklist `[i]`. -/
theorem picklistCost_singleton (W : Warehouse Article Zone Order Item) (i : Item) :
    picklistCost W [i] =
      W.distVal (W.zoneOf i) (W.depot (W.zoneOf i)) (W.coords i) +
        W.distVal (W.zoneOf i) (W.coords i) (W.depot (W.zoneOf i)) := by
  simp [picklistCost_cons W i []]

/-- Nonnegativity of `picklistCost`. -/
theorem picklistCost_nonneg (W : Warehouse Article Zone Order Item) (p : List Item) :
    0 ≤ picklistCost W p := by
  cases p with
  | nil => simp
  | cons i is =>
    rw [picklistCost_cons]
    exact walkTourCost_nonneg (W.distVal_nonneg (W.zoneOf i)) _ _

/-- Exact indexed tour-sum formula for `picklistCost W p` when `p ≠ []` and every item in `p`
belongs to zone `z`. -/
theorem picklistCost_eq_sum_fin (W : Warehouse Article Zone Order Item) {z : Zone}
    {p : List Item} (hp : p ≠ []) (hz : ∀ i ∈ p, W.zoneOf i = z) :
    picklistCost W p =
      W.distVal z (W.depot z) (W.coords (p[0]'(List.length_pos_of_ne_nil hp))) +
        (∑ k : Fin (p.length - 1),
          W.distVal z (W.coords (p[k.1]'(by omega))) (W.coords (p[k.1 + 1]'(by omega)))) +
        W.distVal z
          (W.coords (p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hp) Nat.one_pos)))
          (W.depot z) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons i is =>
    have hzi : W.zoneOf i = z := hz i List.mem_cons_self
    rw [picklistCost_cons, hzi, walkTourCost_eq_sum_fin _ _ (by simp)]
    have hlen : ((i :: is).map W.coords).length - 1 = (i :: is).length - 1 := by simp
    have hsum :
        (∑ k : Fin (((i :: is).map W.coords).length - 1),
          W.distVal z (((i :: is).map W.coords)[k.1]'(by omega))
            (((i :: is).map W.coords)[k.1 + 1]'(by omega))) =
          ∑ k : Fin ((i :: is).length - 1),
            W.distVal z (W.coords ((i :: is)[k.1]'(by omega)))
              (W.coords ((i :: is)[k.1 + 1]'(by omega))) := by
      refine Finset.sum_equiv (Fin.castOrderIso hlen).toEquiv (by simp) fun k _ ↦ ?_
      rw [List.getElem_map, List.getElem_map]
      rfl
    rw [hsum]
    simp only [List.length_map, List.length_cons, Nat.add_sub_cancel, List.getElem_map,
      List.getElem_cons_zero]

/-- Total article volume `∑_{i ∈ p} vol(art(i))` of a picklist `p`. -/
@[expose] def picklistVolSum (W : Warehouse Article Zone Order Item) (p : List Item) : ℝ :=
  (p.map (fun i ↦ W.volVal (W.art i))).sum

/-- Definitional formula for `picklistVolSum`. -/
theorem picklistVolSum_def (W : Warehouse Article Zone Order Item) (p : List Item) :
    picklistVolSum W p = (p.map (fun i ↦ W.volVal (W.art i))).sum := rfl

@[simp, grind =]
theorem picklistVolSum_nil (W : Warehouse Article Zone Order Item) :
    picklistVolSum W [] = 0 := rfl

@[simp, grind =]
theorem picklistVolSum_cons (W : Warehouse Article Zone Order Item) (i : Item) (is : List Item) :
    picklistVolSum W (i :: is) = W.volVal (W.art i) + picklistVolSum W is := rfl

/-- Picklist volume is always nonnegative. -/
theorem picklistVolSum_nonneg (W : Warehouse Article Zone Order Item) (p : List Item) :
    0 ≤ picklistVolSum W p := by
  induction p with
  | nil => simp
  | cons i is ih =>
    rw [picklistVolSum_cons]
    exact add_nonneg (W.volVal_pos (W.art i)).le ih

/-- Same-zone picklist condition: all items in picklist `p` lie in at most one zone. -/
@[expose] def PicklistSameZone [DecidableEq Zone] (W : Warehouse Article Zone Order Item)
    (p : List Item) : Prop :=
  (p.map W.zoneOf).toFinset.card ≤ 1

/-- Definitional formula for `PicklistSameZone`. -/
theorem picklistSameZone_def [DecidableEq Zone] (W : Warehouse Article Zone Order Item)
    (p : List Item) :
    PicklistSameZone W p = ((p.map W.zoneOf).toFinset.card ≤ 1) := rfl

@[simp]
theorem picklistSameZone_nil [DecidableEq Zone] (W : Warehouse Article Zone Order Item) :
    PicklistSameZone W [] := by
  simp [picklistSameZone_def W []]

@[simp]
theorem picklistSameZone_singleton [DecidableEq Zone] (W : Warehouse Article Zone Order Item)
    (i : Item) : PicklistSameZone W [i] := by
  simp [picklistSameZone_def W [i]]

/-- Characterization of `PicklistSameZone` by pairwise zone equality. -/
theorem picklistSameZone_iff [DecidableEq Zone] {W : Warehouse Article Zone Order Item}
    {p : List Item} :
    PicklistSameZone W p ↔ ∀ i ∈ p, ∀ j ∈ p, W.zoneOf i = W.zoneOf j := by
  rw [picklistSameZone_def, Finset.card_le_one]
  constructor
  · intro h i hi j hj
    exact h (W.zoneOf i) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))
      (W.zoneOf j) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hj, rfl⟩))
  · intro h z₁ hz₁ z₂ hz₂
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz₁)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz₂)
    exact h i hi j hj

/-- Existence characterization of `PicklistSameZone`. -/
theorem picklistSameZone_iff_exists_zone [DecidableEq Zone]
    {W : Warehouse Article Zone Order Item} {p : List Item} (hp : p ≠ []) :
    PicklistSameZone W p ↔ ∃ z : Zone, ∀ i ∈ p, W.zoneOf i = z := by
  rw [picklistSameZone_iff]
  cases p with
  | nil => exact absurd rfl hp
  | cons i₀ is =>
    refine ⟨fun h ↦ ⟨W.zoneOf i₀, fun i hi ↦ h i hi i₀ List.mem_cons_self⟩, ?_⟩
    rintro ⟨z, hz⟩ i hi j hj
    rw [hz i hi, hz j hj]

/-- Strict same-location picklist condition: all items in `p` share at most one full location
`(zone, rack, aisle)`. -/
@[expose] def PicklistSameLocLiteral [DecidableEq Zone] (W : Warehouse Article Zone Order Item)
    (p : List Item) : Prop :=
  (p.map W.loc).toFinset.card ≤ 1

/-- Definitional formula for `PicklistSameLocLiteral`. -/
theorem picklistSameLocLiteral_def [DecidableEq Zone] (W : Warehouse Article Zone Order Item)
    (p : List Item) :
    PicklistSameLocLiteral W p = ((p.map W.loc).toFinset.card ≤ 1) := rfl

/-- Characterization of `PicklistSameLocLiteral` by pairwise location equality. -/
theorem picklistSameLocLiteral_iff [DecidableEq Zone] {W : Warehouse Article Zone Order Item}
    {p : List Item} :
    PicklistSameLocLiteral W p ↔ ∀ i ∈ p, ∀ j ∈ p, W.loc i = W.loc j := by
  rw [picklistSameLocLiteral_def, Finset.card_le_one]
  constructor
  · intro h i hi j hj
    exact h (W.loc i) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))
      (W.loc j) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hj, rfl⟩))
  · intro h l₁ hl₁ l₂ hl₂
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl₁)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl₂)
    exact h i hi j hj

/-- Sharing the same full location implies sharing the same zone. -/
theorem PicklistSameZone.of_picklistSameLocLiteral [DecidableEq Zone]
    {W : Warehouse Article Zone Order Item} {p : List Item} (h : PicklistSameLocLiteral W p) :
    PicklistSameZone W p := by
  rw [picklistSameZone_iff]
  intro i hi j hj
  have hloc := picklistSameLocLiteral_iff.mp h i hi j hj
  rw [Warehouse.zoneOf_def, Warehouse.zoneOf_def, hloc]

end Picklist

/-! ### Batches, objective functionals, and JOSABPP feasibility (Definition 3.2) -/

/-- A batch `(O_b, P_b)` consisting of a set of customer orders and a set of picklists. -/
@[ext]
structure Batch (Order Item : Type*) where
  /-- Customer orders assigned to this batch (`O_b`). -/
  orders : Finset Order
  /-- Picklists constructed to pick all articles of `orders` (`P_b`). -/
  picklists : Finset (List Item)
deriving DecidableEq

section BatchAndProblem

variable {Article Zone Order Item : Type*}

/-- Finite set of all warehouse items appearing across the picklists of batch `b`. -/
@[expose] def Batch.items [DecidableEq Item] (b : Batch Order Item) : Finset Item :=
  b.picklists.biUnion List.toFinset

/-- Definitional formula for `Batch.items`. -/
theorem Batch.items_def [DecidableEq Item] (b : Batch Order Item) :
    b.items = b.picklists.biUnion List.toFinset := rfl

@[simp, grind =]
theorem Batch.mem_items_iff [DecidableEq Item] {b : Batch Order Item} {i : Item} :
    i ∈ b.items ↔ ∃ p ∈ b.picklists, i ∈ p := by
  simp [Batch.items_def]

@[simp, grind =]
theorem Batch.items_empty [DecidableEq Item] (O_b : Finset Order) :
    (Batch.mk O_b (∅ : Finset (List Item))).items = ∅ := by
  simp [Batch.items_def]

/-- Combined multiset of requested articles across all orders in batch `b`. -/
@[expose] def Batch.orderMultiset (W : Warehouse Article Zone Order Item)
    (b : Batch Order Item) : Multiset Article :=
  ∑ o ∈ b.orders, W.orderArticles o

/-- Definitional formula for `Batch.orderMultiset`. -/
theorem Batch.orderMultiset_def (W : Warehouse Article Zone Order Item)
    (b : Batch Order Item) :
    b.orderMultiset W = ∑ o ∈ b.orders, W.orderArticles o := rfl

/-- Combined multiset of picked articles across all picklists in batch `b`. -/
@[expose] def Batch.picklistMultiset (W : Warehouse Article Zone Order Item)
    (b : Batch Order Item) : Multiset Article :=
  ∑ p ∈ b.picklists, (p.map W.art : Multiset Article)

/-- Definitional formula for `Batch.picklistMultiset`. -/
theorem Batch.picklistMultiset_def (W : Warehouse Article Zone Order Item)
    (b : Batch Order Item) :
    b.picklistMultiset W = ∑ p ∈ b.picklists, (p.map W.art : Multiset Article) := rfl

/-- Total tour cost of all picklists in batch `b`. -/
@[expose] def Batch.cost (W : Warehouse Article Zone Order Item) (b : Batch Order Item) : ℝ :=
  ∑ p ∈ b.picklists, picklistCost W p

/-- Definitional formula for `Batch.cost`. -/
theorem Batch.cost_def (W : Warehouse Article Zone Order Item) (b : Batch Order Item) :
    b.cost W = ∑ p ∈ b.picklists, picklistCost W p := rfl

/-- Nonnegativity of `Batch.cost`. -/
theorem Batch.cost_nonneg (W : Warehouse Article Zone Order Item) (b : Batch Order Item) :
    0 ≤ b.cost W := by
  rw [Batch.cost_def W b]
  exact Finset.sum_nonneg fun p _ ↦ picklistCost_nonneg W p

/-- Total picklist tour cost across a list of batches `B`. -/
@[expose] def totalCost (W : Warehouse Article Zone Order Item) (B : List (Batch Order Item)) : ℝ :=
  (B.map (Batch.cost W)).sum

/-- Definitional formula for `totalCost`. -/
theorem totalCost_def (W : Warehouse Article Zone Order Item)
    (B : List (Batch Order Item)) :
    totalCost W B = (B.map (Batch.cost W)).sum := rfl

@[simp, grind =]
theorem totalCost_nil (W : Warehouse Article Zone Order Item) : totalCost W [] = 0 := rfl

@[simp, grind =]
theorem totalCost_cons (W : Warehouse Article Zone Order Item) (b : Batch Order Item)
    (bs : List (Batch Order Item)) :
    totalCost W (b :: bs) = b.cost W + totalCost W bs := rfl

/-- Nonnegativity of `totalCost`. -/
theorem totalCost_nonneg (W : Warehouse Article Zone Order Item)
    (B : List (Batch Order Item)) : 0 ≤ totalCost W B := by
  induction B with
  | nil => simp
  | cons b bs ih => rw [totalCost_cons]; exact add_nonneg (b.cost_nonneg W) ih

/-- Picklist cost per item `pcpi(B, I)` (guarded to `0` when `I.card = 0`). -/
@[expose]
noncomputable def pcpi (W : Warehouse Article Zone Order Item) (B : List (Batch Order Item))
    (I : Finset Item) : ℝ :=
  if I.card = 0 then 0 else totalCost W B / (I.card : ℝ)

/-- Definitional formula for `pcpi`. -/
theorem pcpi_def (W : Warehouse Article Zone Order Item) (B : List (Batch Order Item))
    (I : Finset Item) :
    pcpi W B I = if I.card = 0 then 0 else totalCost W B / (I.card : ℝ) := rfl

/-- Explicit division formula for `pcpi` when `0 < I.card`. -/
theorem pcpi_eq_div (W : Warehouse Article Zone Order Item) (B : List (Batch Order Item))
    {I : Finset Item} (hI : 0 < I.card) :
    pcpi W B I = totalCost W B / (I.card : ℝ) := by
  simp [pcpi_def W B I, Nat.ne_of_gt hI]

/-- Nonnegativity of `pcpi`. -/
theorem pcpi_nonneg (W : Warehouse Article Zone Order Item) (B : List (Batch Order Item))
    (I : Finset Item) : 0 ≤ pcpi W B I := by
  rw [pcpi_def]
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (totalCost_nonneg W B) (Nat.cast_nonneg _)

/-- Union of batch order sets across a list of batches `B`. -/
@[expose] def unionBatchOrders [DecidableEq Order] (B : List (Batch Order Item)) : Finset Order :=
  B.foldr (fun b acc ↦ b.orders ∪ acc) ∅

/-- Definitional formula for `unionBatchOrders`. -/
theorem unionBatchOrders_def [DecidableEq Order] (B : List (Batch Order Item)) :
    unionBatchOrders B = B.foldr (fun b acc ↦ b.orders ∪ acc) ∅ := rfl

@[simp, grind =]
theorem unionBatchOrders_nil [DecidableEq Order] :
    (unionBatchOrders ([] : List (Batch Order Item))) = ∅ := rfl

@[simp, grind =]
theorem unionBatchOrders_cons [DecidableEq Order] (b : Batch Order Item)
    (B : List (Batch Order Item)) :
    unionBatchOrders (b :: B) = b.orders ∪ unionBatchOrders B := rfl

@[simp, grind =]
theorem mem_unionBatchOrders_iff [DecidableEq Order] {B : List (Batch Order Item)} {o : Order} :
    o ∈ unionBatchOrders B ↔ ∃ b ∈ B, o ∈ b.orders := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    simp only [unionBatchOrders_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (ho | ⟨b', hb', ho⟩)
      · exact ⟨b, Or.inl rfl, ho⟩
      · exact ⟨b', Or.inr hb', ho⟩
    · rintro ⟨b', rfl | hb', ho⟩
      · exact Or.inl ho
      · exact Or.inr ⟨b', hb', ho⟩

/-- Union of picked item sets across a list of batches `B`. -/
@[expose] def unionBatchItems [DecidableEq Item] (B : List (Batch Order Item)) : Finset Item :=
  B.foldr (fun b acc ↦ b.items ∪ acc) ∅

/-- Definitional formula for `unionBatchItems`. -/
theorem unionBatchItems_def [DecidableEq Item] (B : List (Batch Order Item)) :
    unionBatchItems B = B.foldr (fun b acc ↦ b.items ∪ acc) ∅ := rfl

@[simp, grind =]
theorem unionBatchItems_nil [DecidableEq Item] :
    (unionBatchItems ([] : List (Batch Order Item))) = ∅ := rfl

@[simp, grind =]
theorem unionBatchItems_cons [DecidableEq Item] (b : Batch Order Item)
    (B : List (Batch Order Item)) :
    unionBatchItems (b :: B) = b.items ∪ unionBatchItems B := rfl

@[simp, grind =]
theorem mem_unionBatchItems_iff [DecidableEq Item] {B : List (Batch Order Item)} {i : Item} :
    i ∈ unionBatchItems B ↔ ∃ b ∈ B, ∃ p ∈ b.picklists, i ∈ p := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    simp only [unionBatchItems_cons, Finset.mem_union, Batch.mem_items_iff, ih, List.mem_cons]
    constructor
    · rintro (⟨p, hp, hi⟩ | ⟨b', hb', p, hp, hi⟩)
      · exact ⟨b, Or.inl rfl, p, hp, hi⟩
      · exact ⟨b', Or.inr hb', p, hp, hi⟩
    · rintro ⟨b', rfl | hb', p, hp, hi⟩
      · exact Or.inl ⟨p, hp, hi⟩
      · exact Or.inr ⟨b', hb', p, hp, hi⟩

/-- Feasibility of `(O, I, B)` for JOSABPP instance `J`: disjoint order partitioning across
batches, disjoint nonempty `Nodup` picklists partitioning `I`, per-batch article-multiset
conservation, same-zone picklists, picklist volume limits, per-batch order limits, and item goal
satisfaction. -/
@[expose] def Josabpp.IsFeasiblePlan [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    (J : Josabpp Article Zone Order Item) (O : Finset Order) (I : Finset Item)
    (B : List (Batch Order Item)) : Prop :=
  B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.orders b₂.orders) ∧
  O = unionBatchOrders B ∧
  (∀ b ∈ B, ∀ p ∈ b.picklists, p ≠ [] ∧ p.Nodup) ∧
  (∀ b ∈ B, (b.picklists : Set (List Item)).Pairwise
    (fun p₁ p₂ ↦ Disjoint p₁.toFinset p₂.toFinset)) ∧
  B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.items b₂.items) ∧
  I = unionBatchItems B ∧
  (∀ b ∈ B, b.orderMultiset J.toWarehouse = b.picklistMultiset J.toWarehouse) ∧
  (∀ b ∈ B, ∀ p ∈ b.picklists, PicklistSameZone J.toWarehouse p) ∧
  (∀ b ∈ B, ∀ p ∈ b.picklists, picklistVolSum J.toWarehouse p ≤ J.picklistVolVal) ∧
  (∀ b ∈ B, b.orders.card ≤ J.maxOrdersPerBatch) ∧
  J.itemGoal ≤ I.card

/-- Definitional formula for `Josabpp.IsFeasiblePlan`. -/
theorem Josabpp.isFeasiblePlan_def [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    (J : Josabpp Article Zone Order Item) (O : Finset Order) (I : Finset Item)
    (B : List (Batch Order Item)) :
    J.IsFeasiblePlan O I B =
      (B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.orders b₂.orders) ∧
      O = unionBatchOrders B ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, p ≠ [] ∧ p.Nodup) ∧
      (∀ b ∈ B, (b.picklists : Set (List Item)).Pairwise
        (fun p₁ p₂ ↦ Disjoint p₁.toFinset p₂.toFinset)) ∧
      B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.items b₂.items) ∧
      I = unionBatchItems B ∧
      (∀ b ∈ B, b.orderMultiset J.toWarehouse = b.picklistMultiset J.toWarehouse) ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, PicklistSameZone J.toWarehouse p) ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, picklistVolSum J.toWarehouse p ≤ J.picklistVolVal) ∧
      (∀ b ∈ B, b.orders.card ≤ J.maxOrdersPerBatch) ∧
      J.itemGoal ≤ I.card) := rfl

/-- Characterization of `Josabpp.IsFeasiblePlan`. -/
@[simp, grind =]
theorem Josabpp.isFeasiblePlan_iff [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    {J : Josabpp Article Zone Order Item} {O : Finset Order} {I : Finset Item}
    {B : List (Batch Order Item)} :
    J.IsFeasiblePlan O I B ↔
      B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.orders b₂.orders) ∧
      O = unionBatchOrders B ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, p ≠ [] ∧ p.Nodup) ∧
      (∀ b ∈ B, (b.picklists : Set (List Item)).Pairwise
        (fun p₁ p₂ ↦ Disjoint p₁.toFinset p₂.toFinset)) ∧
      B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.items b₂.items) ∧
      I = unionBatchItems B ∧
      (∀ b ∈ B, b.orderMultiset J.toWarehouse = b.picklistMultiset J.toWarehouse) ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, PicklistSameZone J.toWarehouse p) ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, picklistVolSum J.toWarehouse p ≤ J.picklistVolVal) ∧
      (∀ b ∈ B, b.orders.card ≤ J.maxOrdersPerBatch) ∧
      J.itemGoal ≤ I.card := Iff.rfl

/-- Feasibility under the literal same-location picklist restriction `|{loc(i) | i ∈ p}| ≤ 1`. -/
@[expose]
def Josabpp.IsFeasiblePlanLiteralLoc [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    (J : Josabpp Article Zone Order Item) (O : Finset Order) (I : Finset Item)
    (B : List (Batch Order Item)) : Prop :=
  J.IsFeasiblePlan O I B ∧
  ∀ b ∈ B, ∀ p ∈ b.picklists, PicklistSameLocLiteral J.toWarehouse p

/-- Definitional formula for `Josabpp.IsFeasiblePlanLiteralLoc`. -/
theorem Josabpp.isFeasiblePlanLiteralLoc_def [DecidableEq Order] [DecidableEq Item]
    [DecidableEq Zone] (J : Josabpp Article Zone Order Item) (O : Finset Order) (I : Finset Item)
    (B : List (Batch Order Item)) :
    J.IsFeasiblePlanLiteralLoc O I B =
      (J.IsFeasiblePlan O I B ∧
        ∀ b ∈ B, ∀ p ∈ b.picklists, PicklistSameLocLiteral J.toWarehouse p) := rfl

@[simp, grind =]
theorem Josabpp.isFeasiblePlanLiteralLoc_iff [DecidableEq Order] [DecidableEq Item]
    [DecidableEq Zone] {J : Josabpp Article Zone Order Item} {O : Finset Order} {I : Finset Item}
    {B : List (Batch Order Item)} :
    J.IsFeasiblePlanLiteralLoc O I B ↔
      J.IsFeasiblePlan O I B ∧
      ∀ b ∈ B, ∀ p ∈ b.picklists, PicklistSameLocLiteral J.toWarehouse p := Iff.rfl

/-- Literal same-location feasibility implies repaired same-zone feasibility. -/
theorem Josabpp.isFeasiblePlan_of_literalLoc [DecidableEq Order] [DecidableEq Item]
    [DecidableEq Zone] {J : Josabpp Article Zone Order Item} {O : Finset Order} {I : Finset Item}
    {B : List (Batch Order Item)} (h : J.IsFeasiblePlanLiteralLoc O I B) :
    J.IsFeasiblePlan O I B := h.1

/-- Restricted feasibility requiring all customer orders `O = Finset.univ` to be batched. -/
@[expose]
def Josabpp.IsAllOrdersFeasiblePlan [DecidableEq Order] [DecidableEq Item] [DecidableEq Zone]
    [Fintype Order] (J : Josabpp Article Zone Order Item) (O : Finset Order) (I : Finset Item)
    (B : List (Batch Order Item)) : Prop :=
  J.IsFeasiblePlan O I B ∧ O = Finset.univ

/-- Definitional formula for `Josabpp.IsAllOrdersFeasiblePlan`. -/
theorem Josabpp.isAllOrdersFeasiblePlan_def [DecidableEq Order] [DecidableEq Item]
    [DecidableEq Zone] [Fintype Order] (J : Josabpp Article Zone Order Item) (O : Finset Order)
    (I : Finset Item) (B : List (Batch Order Item)) :
    J.IsAllOrdersFeasiblePlan O I B = (J.IsFeasiblePlan O I B ∧ O = Finset.univ) := rfl

@[simp, grind =]
theorem Josabpp.isAllOrdersFeasiblePlan_iff [DecidableEq Order] [DecidableEq Item]
    [DecidableEq Zone] [Fintype Order] {J : Josabpp Article Zone Order Item} {O : Finset Order}
    {I : Finset Item} {B : List (Batch Order Item)} :
    J.IsAllOrdersFeasiblePlan O I B ↔ J.IsFeasiblePlan O I B ∧ O = Finset.univ := Iff.rfl

/-- When `J.itemGoal = 0`, the empty plan `(∅, ∅, [])` is feasible. -/
theorem Josabpp.isFeasiblePlan_empty_of_itemGoal_zero [DecidableEq Order] [DecidableEq Item]
    [DecidableEq Zone] {J : Josabpp Article Zone Order Item} (h0 : J.itemGoal = 0) :
    J.IsFeasiblePlan ∅ ∅ [] := by
  simp [Josabpp.isFeasiblePlan_iff, h0]

private lemma card_unionBatchItems_eq_sum_items [DecidableEq Item]
    {B : List (Batch Order Item)}
    (hbdisj : B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.items b₂.items)) :
    (unionBatchItems B).card = (B.map (fun b ↦ b.items.card)).sum := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    simp only [List.pairwise_cons] at hbdisj
    have hdisj_union : Disjoint b.items (unionBatchItems bs) := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      obtain ⟨b', hb', p', hp', hip'⟩ := mem_unionBatchItems_iff.mp hi₂
      have hbd := hbdisj.1 b' hb'
      rw [Finset.disjoint_left] at hbd
      exact hbd hi₁ (Batch.mem_items_iff.mpr ⟨p', hp', hip'⟩)
    rw [unionBatchItems_cons, Finset.card_union_of_disjoint hdisj_union, List.map_cons,
      List.sum_cons, ih hbdisj.2]

private lemma card_batch_items_eq_sum_length [DecidableEq Item] {b : Batch Order Item}
    (hnodup : ∀ p ∈ b.picklists, p.Nodup)
    (hpdisj : (b.picklists : Set (List Item)).Pairwise
      (fun p₁ p₂ ↦ Disjoint p₁.toFinset p₂.toFinset)) :
    b.items.card = ∑ p ∈ b.picklists, p.length := by
  rw [Batch.items_def, Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne ↦ hpdisj hp₁ hp₂ hne)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  exact List.toFinset_card_of_nodup (hnodup p hp)

/-- In any feasible plan, `I.card` equals the sum of picklist lengths across all batches. -/
theorem Josabpp.card_items_eq_sum_picklist_length [DecidableEq Order] [DecidableEq Item]
    [DecidableEq Zone] {J : Josabpp Article Zone Order Item} {O : Finset Order} {I : Finset Item}
    {B : List (Batch Order Item)} (h : J.IsFeasiblePlan O I B) :
    I.card = (B.map (fun b ↦ ∑ p ∈ b.picklists, p.length)).sum := by
  rcases h with ⟨_, _, hnodup, hpdisj, hbdisj, rfl, _⟩
  rw [card_unionBatchItems_eq_sum_items hbdisj]
  congr 1
  refine List.map_congr_left fun b hb ↦ ?_
  exact card_batch_items_eq_sum_length (fun p hp ↦ (hnodup b hb p hp).2) (hpdisj b hb)

end BatchAndProblem

end Papers.arxiv_2401_04563
