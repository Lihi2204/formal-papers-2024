module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Joshua L. Pulsipher, Yixin
   Ye, Kyle Harshbarger, Scott Bury, Carl D. Laird, Ignacio E. Grossmann, "Optimal Reactive
   Operation of General Topology Supply Chain and Manufacturing Networks under Disruptions",
   arXiv:2412.08046, https://arxiv.org/abs/2412.08046. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Network.Basic
public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.Tactic.Linarith

/-!
# Supply Chain Network Topology, Material Encoding, and Schedule Carriers

Formalizes the general-topology multi-material supply chain and manufacturing network carrier,
node-role partitioning (`S ∪ P ∪ W ∪ C`), incoming/outgoing arc sets, material-node and
material-arc subsets, recipe stoichiometry, `TauCeti.Network` capacity bridge, and schedule/
parameter carriers for `arXiv:2412.08046v1`.

## Main declarations

- `Papers.arxiv_2412_08046.NodeRole`, `Papers.arxiv_2412_08046.SupplyChainNetwork`:
  general-topology multi-material supply chain network with supplier, plant, warehouse, and
  customer roles, multigraph arcs, SLA-eligible suppliers, node/arc material sets, plant recipes,
  and mass-based bill of materials `φ_{rm}`.
- `Papers.arxiv_2412_08046.SupplyChainNetwork.inArcs`,
  `Papers.arxiv_2412_08046.SupplyChainNetwork.outArcs`,
  `Papers.arxiv_2412_08046.SupplyChainNetwork.sum_inArcs_eq_sum_univ`,
  `Papers.arxiv_2412_08046.SupplyChainNetwork.sum_outArcs_eq_sum_univ`,
  `Papers.arxiv_2412_08046.SupplyChainNetwork.sum_node_partition`:
  incoming/outgoing arc partition sums and four-role node decomposition.
- `Papers.arxiv_2412_08046.SupplyChainNetwork.toTauCetiNetwork`:
  projection onto `TauCeti.Network ℝ N` for any material and nonnegative arc capacities.
- `Papers.arxiv_2412_08046.IsArcMatConsistent`,
  `Papers.arxiv_2412_08046.IsMassBalancedRecipe`:
  structural well-formedness and stoichiometric mass conservation predicates.
- `Papers.arxiv_2412_08046.boolIndicator`, `Papers.arxiv_2412_08046.BaseParams`,
  `Papers.arxiv_2412_08046.BaseSchedule`:
  GDP indicator map `y = 𝟙{Y}`, base-model parameters over discrete horizon `Fin (T + 1)`, and
  continuous/binary schedule variables.

## Source correspondence

- `sections/base_model.tex`: material-node/material-arc set
  encoding, GDP indicator mapping `y = 𝟙{Y}` (`\eqref{eq:unmet_mip}`), and decision
  variables/parameters.
- `sections/nomenclature.tex`: complete sets, variables, and
  parameter inventory.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08046

/-! ### GDP Boolean-to-binary indicator mapping -/

/-- Indicator function `𝟙{b}` mapping a Boolean GDP decision `b` into `{0, 1} ⊆ ℝ`. -/
def boolIndicator (b : Bool) : ℝ := if b then 1 else 0

lemma boolIndicator_def (b : Bool) : boolIndicator b = if b then 1 else 0 := rfl

@[simp, grind =]
lemma boolIndicator_true : boolIndicator true = 1 := rfl

@[simp, grind =]
lemma boolIndicator_false : boolIndicator false = 0 := rfl

/-- Every Boolean indicator is binary in the sense of `Optimization.IsBinary`. -/
theorem isBinary_boolIndicator (b : Bool) : Optimization.IsBinary (boolIndicator b) := by
  cases b <;> simp [Optimization.isBinary_iff]

/-- Every binary scalar `y : ℝ` arises from a unique Boolean GDP indicator. -/
theorem exists_unique_boolIndicator_eq {y : ℝ} (hy : Optimization.IsBinary y) :
    ∃! b : Bool, boolIndicator b = y := by
  rcases (Optimization.isBinary_iff y).mp hy with rfl | rfl
  · refine ⟨false, rfl, fun b hb ↦ ?_⟩
    cases b <;> simp_all
  · refine ⟨true, rfl, fun b hb ↦ ?_⟩
    cases b <;> simp_all

/-! ### Node roles and general-topology supply chain network -/

/-- Role of a node in the supply chain and manufacturing network: supplier (`S`), plant (`P`),
warehouse (`W`), or customer (`C`). -/
inductive NodeRole where
  | supplier
  | plant
  | warehouse
  | customer
  deriving DecidableEq, Repr

/-- General-topology multi-material supply chain and manufacturing network over finite types of
nodes `N`, arcs `A`, materials `M`, and plant recipes `R`. Multiple parallel arcs between the same
pair of nodes represent distinct transportation modes. -/
@[ext]
structure SupplyChainNetwork (N A M R : Type*) where
  /-- Role partition of `N` into suppliers, plants, warehouses, and customers. -/
  role : N → NodeRole
  /-- Origin node of each arc `a ∈ A`. -/
  src : A → N
  /-- Destination node of each arc `a ∈ A`. -/
  dst : A → N
  /-- Subset of suppliers with service level agreements (`S^{SLA} ⊆ S`). -/
  slaSupplier : N → Prop
  /-- Materials existing at node `n` (`M_n`). -/
  nodeMat : N → Finset M
  /-- Materials capable of traversing arc `a` (`M_a`). -/
  arcMat : A → Finset M
  /-- Manufacturing recipes available at plant `p` (`R_p`). -/
  recipes : N → Finset R
  /-- Mass-based bill of materials `φ_{rm}`: positive for net production, negative for
  consumption. -/
  bom : R → M → ℝ

namespace SupplyChainNetwork

section RolesAndArcs

variable {N A M R : Type*} (net : SupplyChainNetwork N A M R)

/-- Predicate indicating `n ∈ S` (supplier node). -/
def isSupplier (n : N) : Prop := net.role n = NodeRole.supplier

/-- Predicate indicating `n ∈ P` (plant node). -/
def isPlant (n : N) : Prop := net.role n = NodeRole.plant

/-- Predicate indicating `n ∈ W` (warehouse node). -/
def isWarehouse (n : N) : Prop := net.role n = NodeRole.warehouse

/-- Predicate indicating `n ∈ C` (customer node). -/
def isCustomer (n : N) : Prop := net.role n = NodeRole.customer

/-- Predicate indicating `n ∈ P ∪ W` (inventory-holding facility). -/
def isStorageNode (n : N) : Prop := net.role n = NodeRole.plant ∨ net.role n = NodeRole.warehouse

/-- Predicate indicating `n ∈ S^{SLA}` (supplier requiring service level agreements). -/
def isSlaSupplier (n : N) : Prop := net.isSupplier n ∧ net.slaSupplier n

@[simp, grind =] lemma isSupplier_iff (n : N) : net.isSupplier n ↔ net.role n = .supplier :=
  Iff.rfl
@[simp, grind =] lemma isPlant_iff (n : N) : net.isPlant n ↔ net.role n = .plant := Iff.rfl
@[simp, grind =] lemma isWarehouse_iff (n : N) : net.isWarehouse n ↔ net.role n = .warehouse :=
  Iff.rfl
@[simp, grind =] lemma isCustomer_iff (n : N) : net.isCustomer n ↔ net.role n = .customer :=
  Iff.rfl
@[simp, grind =] lemma isStorageNode_iff (n : N) :
    net.isStorageNode n ↔ net.isPlant n ∨ net.isWarehouse n := Iff.rfl
@[simp, grind =] lemma isSlaSupplier_iff (n : N) :
    net.isSlaSupplier n ↔ net.isSupplier n ∧ net.slaSupplier n := Iff.rfl

section Finsets

variable [Fintype N]

/-- Finset of supplier nodes `S`. -/
def suppliers : Finset N := Finset.univ.filter fun n ↦ net.role n = NodeRole.supplier

/-- Finset of plant nodes `P`. -/
def plants : Finset N := Finset.univ.filter fun n ↦ net.role n = NodeRole.plant

/-- Finset of warehouse nodes `W`. -/
def warehouses : Finset N := Finset.univ.filter fun n ↦ net.role n = NodeRole.warehouse

/-- Finset of customer nodes `C`. -/
def customers : Finset N := Finset.univ.filter fun n ↦ net.role n = NodeRole.customer

/-- Finset of storage nodes `P ∪ W`. -/
def storageNodes : Finset N :=
  Finset.univ.filter fun n ↦ net.role n = NodeRole.plant ∨ net.role n = NodeRole.warehouse

@[simp, grind =] lemma mem_suppliers_iff {n : N} : n ∈ net.suppliers ↔ net.isSupplier n := by
  simp [suppliers, isSupplier]
@[simp, grind =] lemma mem_plants_iff {n : N} : n ∈ net.plants ↔ net.isPlant n := by
  simp [plants, isPlant]
@[simp, grind =] lemma mem_warehouses_iff {n : N} : n ∈ net.warehouses ↔ net.isWarehouse n := by
  simp [warehouses, isWarehouse]
@[simp, grind =] lemma mem_customers_iff {n : N} : n ∈ net.customers ↔ net.isCustomer n := by
  simp [customers, isCustomer]
@[simp, grind =] lemma mem_storageNodes_iff {n : N} :
    n ∈ net.storageNodes ↔ net.isStorageNode n := by
  simp [storageNodes, isStorageNode]

/-- Storage nodes decompose disjointly into plants and warehouses. -/
theorem storageNodes_eq_plants_union_warehouses [DecidableEq N] :
    net.storageNodes = net.plants ∪ net.warehouses := by
  ext n; simp

/-- Plants and warehouses are disjoint. -/
theorem disjoint_plants_warehouses : Disjoint net.plants net.warehouses := by
  rw [Finset.disjoint_left]
  intro n hp hw
  simp only [mem_plants_iff, isPlant_iff, mem_warehouses_iff, isWarehouse_iff] at hp hw
  rw [hp] at hw
  cases hw

/-- Summing any quantity over `P ∪ W` splits into sums over plants and warehouses. -/
theorem sum_storageNodes_eq_plants_add_warehouses {α : Type*} [AddCommMonoid α] (f : N → α) :
    ∑ n ∈ net.storageNodes, f n = (∑ p ∈ net.plants, f p) + ∑ w ∈ net.warehouses, f w := by
  classical
  rw [net.storageNodes_eq_plants_union_warehouses,
    Finset.sum_union net.disjoint_plants_warehouses]

/-- Partition identity: summing over all nodes splits into suppliers, plants, warehouses, and
customers. -/
theorem sum_node_partition {α : Type*} [AddCommMonoid α] (f : N → α) :
    ∑ n : N, f n =
      (∑ s ∈ net.suppliers, f s) + (∑ p ∈ net.plants, f p) +
        (∑ w ∈ net.warehouses, f w) + ∑ c ∈ net.customers, f c := by
  classical
  have huniv : (Finset.univ : Finset N) =
      net.suppliers ∪ (net.plants ∪ (net.warehouses ∪ net.customers)) := by
    ext n
    simp only [Finset.mem_univ, Finset.mem_union, mem_suppliers_iff, mem_plants_iff,
      mem_warehouses_iff, mem_customers_iff, isSupplier_iff, isPlant_iff, isWarehouse_iff,
      isCustomer_iff, true_iff]
    cases net.role n <;> simp
  have hdisjWC : Disjoint net.warehouses net.customers := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp_all
  have hdisjPWC : Disjoint net.plants (net.warehouses ∪ net.customers) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp_all
  have hdisjSPWC : Disjoint net.suppliers (net.plants ∪ (net.warehouses ∪ net.customers)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp_all
  change ∑ n ∈ (Finset.univ : Finset N), f n = _
  rw [huniv, Finset.sum_union hdisjSPWC, Finset.sum_union hdisjPWC, Finset.sum_union hdisjWC]
  simp only [add_assoc]

end Finsets

section IncidentArcs

variable [Fintype A] [DecidableEq N]

/-- Arcs incoming to node `n` (`A^{In}_n := {a ∈ A : dst a = n}`). -/
def inArcs (n : N) : Finset A := Finset.univ.filter fun a ↦ net.dst a = n

/-- Arcs outgoing from node `n` (`A^{Out}_n := {a ∈ A : src a = n}`). -/
def outArcs (n : N) : Finset A := Finset.univ.filter fun a ↦ net.src a = n

lemma inArcs_def (n : N) : net.inArcs n = Finset.univ.filter fun a ↦ net.dst a = n := rfl
lemma outArcs_def (n : N) : net.outArcs n = Finset.univ.filter fun a ↦ net.src a = n := rfl

@[simp, grind =] lemma mem_inArcs_iff {n : N} {a : A} : a ∈ net.inArcs n ↔ net.dst a = n := by
  simp [inArcs]
@[simp, grind =] lemma mem_outArcs_iff {n : N} {a : A} : a ∈ net.outArcs n ↔ net.src a = n := by
  simp [outArcs]

/-- Distinct nodes have disjoint incoming arc sets. -/
theorem disjoint_inArcs {n₁ n₂ : N} (h : n₁ ≠ n₂) :
    Disjoint (net.inArcs n₁) (net.inArcs n₂) := by
  rw [Finset.disjoint_left]
  intro a h1 h2
  simp only [mem_inArcs_iff] at h1 h2
  exact h (h1.symm.trans h2)

/-- Distinct nodes have disjoint outgoing arc sets. -/
theorem disjoint_outArcs {n₁ n₂ : N} (h : n₁ ≠ n₂) :
    Disjoint (net.outArcs n₁) (net.outArcs n₂) := by
  rw [Finset.disjoint_left]
  intro a h1 h2
  simp only [mem_outArcs_iff] at h1 h2
  exact h (h1.symm.trans h2)

/-- Summing a function over `inArcs n` across all nodes `n` equals the total sum over all arcs. -/
theorem sum_inArcs_eq_sum_univ [Fintype N] {α : Type*} [AddCommMonoid α] (f : A → α) :
    ∑ n : N, ∑ a ∈ net.inArcs n, f a = ∑ a : A, f a := by
  have hfiber := Finset.sum_fiberwise (s := (Finset.univ : Finset A))
    (g := net.dst) (f := f)
  refine Eq.trans ?_ hfiber
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a; simp

/-- Summing a function over `outArcs n` across all nodes `n` equals the total sum over all arcs. -/
theorem sum_outArcs_eq_sum_univ [Fintype N] {α : Type*} [AddCommMonoid α] (f : A → α) :
    ∑ n : N, ∑ a ∈ net.outArcs n, f a = ∑ a : A, f a := by
  have hfiber := Finset.sum_fiberwise (s := (Finset.univ : Finset A))
    (g := net.src) (f := f)
  refine Eq.trans ?_ hfiber
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a; simp

end IncidentArcs

end RolesAndArcs

/-! ### Bridge to `TauCeti.Network` -/

/-- Arrow family from `i` to `j` in `net` eligible to transport material `m`. -/
abbrev MaterialArcHom {N A M R : Type*} (net : SupplyChainNetwork N A M R)
    (m : M) (i j : N) : Type _ :=
  {a : A // net.src a = i ∧ net.dst a = j ∧ m ∈ net.arcMat a}

/-- Canonical `TauCeti.Network ℝ N` associated to material `m` and nonnegative arc capacities
`fU : A → ℝ`. -/
@[reducible] def toTauCetiNetwork {N A M R : Type*} (net : SupplyChainNetwork N A M R)
    (m : M) (fU : A → ℝ) (hfU : ∀ a, m ∈ net.arcMat a → 0 ≤ fU a) : TauCeti.Network ℝ N :=
  TauCeti.Network.ofCapacity (net.MaterialArcHom m) (fun {_ _} a ↦ fU a.1)
    (fun a ↦ hfU a.1 a.2.2.2)

end SupplyChainNetwork

/-! ### Structural consistency predicates -/

/-- Material-arc consistency: every material `m` allowed on arc `a` exists at both endpoints
`src a` and `dst a`. -/
def IsArcMatConsistent {N A M R : Type*} (net : SupplyChainNetwork N A M R) : Prop :=
  ∀ a : A, ∀ m ∈ net.arcMat a, m ∈ net.nodeMat (net.src a) ∧ m ∈ net.nodeMat (net.dst a)

lemma isArcMatConsistent_def {N A M R : Type*} (net : SupplyChainNetwork N A M R) :
    IsArcMatConsistent net =
      (∀ a : A, ∀ m ∈ net.arcMat a, m ∈ net.nodeMat (net.src a) ∧ m ∈ net.nodeMat (net.dst a)) :=
  rfl

@[simp, grind =]
lemma isArcMatConsistent_iff {N A M R : Type*} (net : SupplyChainNetwork N A M R) :
    IsArcMatConsistent net ↔
      ∀ a : A, ∀ m ∈ net.arcMat a, m ∈ net.nodeMat (net.src a) ∧ m ∈ net.nodeMat (net.dst a) :=
  Iff.rfl

/-- Mass-balanced plant recipes: for each plant `p` and recipe `r ∈ R_p`, total net mass
production across `M_p` vanishes (`∑ m ∈ M_p, φ_{rm} = 0`). -/
def IsMassBalancedRecipe {N A M R : Type*} (net : SupplyChainNetwork N A M R) : Prop :=
  ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∑ m ∈ net.nodeMat p, net.bom r m = 0

lemma isMassBalancedRecipe_def {N A M R : Type*} (net : SupplyChainNetwork N A M R) :
    IsMassBalancedRecipe net =
      (∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∑ m ∈ net.nodeMat p, net.bom r m = 0) := rfl

@[simp, grind =]
lemma isMassBalancedRecipe_iff {N A M R : Type*} (net : SupplyChainNetwork N A M R) :
    IsMassBalancedRecipe net ↔
      ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∑ m ∈ net.nodeMat p, net.bom r m = 0 :=
  Iff.rfl

/-! ### Base-model parameters and schedule carriers -/

/-- Parameters of the base multiperiod MILP reactive operation model over discrete time horizon
`Fin (T + 1)` (`t = 0` is the disruption awareness instant and `t = T = |T|` is the terminal
recovery period). -/
structure BaseParams (N A M R : Type*) (T : ℕ) where
  /-- Customer order quantity `δ_{mct}`. -/
  order : N → M → Fin (T + 1) → ℝ
  /-- Safety/buffer stock `SS_{mnt}`. -/
  bufferStock : N → M → Fin (T + 1) → ℝ
  /-- Fraction `α_{mnt} ∈ [0, 1]` of buffer stock enforced regardless of disruption. -/
  bufferFrac : N → M → Fin (T + 1) → ℝ
  /-- Arc shipping duration `τ_{mat}`. -/
  shipDelay : A → M → Fin (T + 1) → ℕ
  /-- Upper bound `F^U_{mat}` on arc flow. -/
  flowUpper : A → M → Fin (T + 1) → ℝ
  /-- Upper bound `P^U_{prt}` on plant recipe production. -/
  prodUpper : N → R → Fin (T + 1) → ℝ
  /-- Upper bound `I^U_{mnt}` on facility inventory. -/
  invUpper : N → M → Fin (T + 1) → ℝ
  /-- Upper bound `B^U_{mst}` on supplier purchases. -/
  buyUpper : N → M → Fin (T + 1) → ℝ
  /-- Upper bound `D^U_{mct}` on satisfied customer demand. -/
  demUpper : N → M → Fin (T + 1) → ℝ
  /-- Upper bound `U^U_{mct}` on accumulated unmet demand. -/
  unmetUpper : N → M → Fin (T + 1) → ℝ
  /-- Initial pre-planned inflow `F^{In,0}_{ma}`. -/
  fInInit : A → M → ℝ
  /-- Initial pre-planned outflow `F^{Out,0}_{ma}`. -/
  fOutInit : A → M → ℝ
  /-- Initial pre-planned recipe production `P^0_{pr}`. -/
  prodInit : N → R → ℝ
  /-- Initial facility inventory `I^0_{mn}` at the moment of disruption. -/
  invInit : N → M → ℝ
  /-- Initial pre-planned supplier purchase `B^0_{ms}`. -/
  buyInit : N → M → ℝ
  /-- Initial pre-planned demand satisfaction `D^0_{mc}`. -/
  demInit : N → M → ℝ
  /-- Initial pre-disruption unmet demand carry-in `U_{mc,-1}` (typically `0`). -/
  unmetPrevInit : N → M → ℝ
  /-- Selling price `λ^D_{mct}` per unit delivered. -/
  priceDem : N → M → Fin (T + 1) → ℝ
  /-- Late delivery cost penalty `λ^U_{mct}` per unit of unmet demand per period. -/
  costUnmet : N → M → Fin (T + 1) → ℝ
  /-- Fixed order cancellation penalty `λ^δ_{mct}`. -/
  costCancel : N → M → Fin (T + 1) → ℝ
  /-- Unit transportation cost `λ^F_{mat}`. -/
  costFlow : A → M → Fin (T + 1) → ℝ
  /-- Unit purchasing cost `λ^B_{mst}`. -/
  costBuy : N → M → Fin (T + 1) → ℝ
  /-- Unit production cost `λ^P_{prt}`. -/
  costProd : N → R → Fin (T + 1) → ℝ
  /-- Unit inventory holding cost `λ^I_{mnt}`. -/
  costInv : N → M → Fin (T + 1) → ℝ

/-- Lower bound `I^L_{mnt} = α_{mnt} * SS_{mnt}` on facility inventory (`eq:inv_bound_lower_hard`).
-/
def BaseParams.invLower {N A M R : Type*} {T : ℕ} (p : BaseParams N A M R T)
    (n : N) (m : M) (t : Fin (T + 1)) : ℝ :=
  p.bufferFrac n m t * p.bufferStock n m t

lemma BaseParams.invLower_def {N A M R : Type*} {T : ℕ} (p : BaseParams N A M R T)
    (n : N) (m : M) (t : Fin (T + 1)) :
    p.invLower n m t = p.bufferFrac n m t * p.bufferStock n m t := rfl

/-- Decision variables for the base multiperiod MILP reactive operation model. -/
@[ext]
structure BaseSchedule (N A M R : Type*) (T : ℕ) where
  /-- Flow `F^{In}_{mat}` entering arc `a` at period `t`. -/
  fIn : A → M → Fin (T + 1) → ℝ
  /-- Flow `F^{Out}_{mat}` emerging from arc `a` at period `t`. -/
  fOut : A → M → Fin (T + 1) → ℝ
  /-- Production `P_{prt}` of recipe `r` at plant `p` at period `t`. -/
  prod : N → R → Fin (T + 1) → ℝ
  /-- Inventory `I_{mnt}` of material `m` at node `n` at period `t`. -/
  inv : N → M → Fin (T + 1) → ℝ
  /-- Purchase `B_{mst}` of material `m` from supplier `s` at period `t`. -/
  buy : N → M → Fin (T + 1) → ℝ
  /-- Satisfied demand `D_{mct}` of material `m` for customer `c` at period `t`. -/
  dem : N → M → Fin (T + 1) → ℝ
  /-- Accumulated unmet demand `U_{mct}` of material `m` for customer `c` at period `t`. -/
  unmet : N → M → Fin (T + 1) → ℝ
  /-- Order cancellation indicator `y_{mct} ∈ {0, 1}` (relaxed to `[0, 1]` in LP relaxation). -/
  cancel : N → M → Fin (T + 1) → ℝ

end Papers.arxiv_2412_08046
