module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Influential Slot and Tag Selection in Billboard Advertisement", arXiv:2401.10601,
   https://arxiv.org/abs/2401.10601. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Billboard Influence Models and Problem Formulation

Core definitions and structural properties from Section 2 ("Background and Problem Definition")
of *Influential Slot and Tag Selection in Billboard Advertisement* (`arXiv:2401.10601`,
`main.tex:75-125`).

## Main definitions

* `TrajectoryEntry`, `TrajectoryDatabase`, `BillboardEntry`, `BillboardSlot`, `TagEntry`:
  database carriers for trajectories, billboards, slots, and tags (`main.tex:76-78`).
* `slotInfluence`: single-set influence function `φ(S)` (Definition 1, `Def:Influence`,
  `main.tex:79-85`).
* `panelSizeInfluenceProb`: panel-size probability model (`main.tex:87`).
* `independentTagAggProb`, `tagAggProb`: independent tag aggregation probability
  `Pr(u, S | H')` (Definition 2, `Def:tag_aggregation`, `main.tex:89-95`).
* `aggregatedInfluence`: bi-set aggregated influence `Φ(S, H')` (Definition 3,
  `Def:Aggregated_Influence`, `main.tex:98-105`).
* `ContextDependentBillboardInstance`, `IsFeasibleSelection`, `IsOptimalSelection`:
  the Context-Dependent Influential Billboard Slot Selection Problem (Definition 4,
  `Def:Problem1`, `main.tex:109-115`).
* `IsJointlyBisubmodular`: joint lattice (Fujishige) bisubmodularity on disjoint ground sets.

## Main results

* `slotInfluence_empty`, `slotInfluence_nonneg`, `monotone_slotInfluence`,
  `isSubmodular_slotInfluence`: non-negativity, monotonicity, and submodularity of `φ`.
* `aggregatedInfluence_empty_right`, `aggregatedInfluence_empty_left`,
  `aggregatedInfluence_nonneg`, `aggregatedInfluence_mono`,
  `isSubmodular_aggregatedInfluence_slots`, `isSubmodular_aggregatedInfluence_tags`:
  non-negativity, bi-monotonicity, and coordinate-wise submodularity of `Φ`.
* `not_isJointlyBisubmodular_aggregatedInfluence`: refutation showing `Φ` is not jointly
  bisubmodular (even with strictly positive probabilities in `(0, 1)` and default elements).
* `exists_optimalSelection`, `card_feasibleSelections`: existence of an optimal `(k, ℓ)` pair
  and the exhaustive-search count `(|BS| choose k) * (|H| choose ℓ)` (`main.tex:124-125`).
-/

public section

namespace Papers.arxiv_2401_10601

open Cslib.Algorithms.Lean.Submodular
open scoped BigOperators

/-! ### Section 2.1: Trajectory, Billboard, and Tag Databases -/

section Databases

/-- A trajectory database entry `(U', loc, [t₁, t₂])` recording that user set `users` was at
location `loc` during time interval `[startTime, endTime]` (`main.tex:77`). -/
@[ext]
structure TrajectoryEntry (U Loc Time : Type*) where
  /-- Set of people associated with this trajectory tuple. -/
  users : Finset U
  /-- Location identifier of this trajectory tuple. -/
  loc : Loc
  /-- Start timestamp of the stay interval. -/
  startTime : Time
  /-- End timestamp of the stay interval. -/
  endTime : Time

/-- A finite trajectory database `𝒟` (`main.tex:77`). -/
@[ext]
structure TrajectoryDatabase (U Loc Time : Type*) where
  /-- Finite collection of trajectory tuples in `𝒟`. -/
  entries : Finset (TrajectoryEntry U Loc Time)

/-- The set of people `𝒰 = ⋃_{p ∈ 𝒟} p_u` covered by a trajectory database (`main.tex:77`). -/
def TrajectoryDatabase.coveredUsers {U Loc Time : Type*} [DecidableEq U]
    (D : TrajectoryDatabase U Loc Time) : Finset U :=
  D.entries.biUnion TrajectoryEntry.users

/-- The set of locations `ℒ` covered by a trajectory database (`main.tex:77`). -/
def TrajectoryDatabase.coveredLocations {U Loc Time : Type*} [DecidableEq Loc]
    (D : TrajectoryDatabase U Loc Time) : Finset Loc :=
  D.entries.image TrajectoryEntry.loc

/-- Membership characterization for `TrajectoryDatabase.coveredUsers`. -/
theorem TrajectoryDatabase.mem_coveredUsers {U Loc Time : Type*} [DecidableEq U]
    {D : TrajectoryDatabase U Loc Time} {u : U} :
    u ∈ D.coveredUsers ↔ ∃ p ∈ D.entries, u ∈ p.users := by
  simp [TrajectoryDatabase.coveredUsers]

/-- Membership characterization for `TrajectoryDatabase.coveredLocations`. -/
theorem TrajectoryDatabase.mem_coveredLocations {U Loc Time : Type*} [DecidableEq Loc]
    {D : TrajectoryDatabase U Loc Time} {l : Loc} :
    l ∈ D.coveredLocations ↔ ∃ p ∈ D.entries, p.loc = l := by
  simp [TrajectoryDatabase.coveredLocations]

/-- A billboard database entry `(b_id, loc, slot_duration, cost)` (`main.tex:77`). -/
@[ext]
structure BillboardEntry (BId Loc : Type*) where
  /-- Unique billboard identifier. -/
  billboardId : BId
  /-- Location of the billboard. -/
  loc : Loc
  /-- Slot duration `Δ`. -/
  slotDuration : ℕ
  /-- Cost of displaying on this billboard. -/
  cost : ℝ

/-- A billboard slot `(b_i, [t_j, t_j + Δ])` (`main.tex:77`). -/
@[ext]
structure BillboardSlot (BId : Type*) where
  /-- Billboard identifier. -/
  billboardId : BId
  /-- Slot start time. -/
  startTime : ℕ
  /-- Slot duration `Δ`. -/
  duration : ℕ
  deriving DecidableEq

/-- A tag database entry `(tag_id, tag_cost)` (`main.tex:77`). -/
@[ext]
structure TagEntry (TagId : Type*) where
  /-- Unique tag identifier. -/
  tagId : TagId
  /-- Cost associated with the tag. -/
  cost : ℝ

/-- All billboard slots generated by `billboards` over `startTimes` with fixed duration `Δ`
(`main.tex:77`). -/
def allBillboardSlots {BId : Type*} [DecidableEq BId]
    (billboards : Finset BId) (startTimes : Finset ℕ) (duration : ℕ) :
    Finset (BillboardSlot BId) :=
  (billboards ×ˢ startTimes).image fun p => ⟨p.1, p.2, duration⟩

/-- The cardinality of `allBillboardSlots` is `billboards.card * startTimes.card`
(`main.tex:125`). -/
theorem card_allBillboardSlots {BId : Type*} [DecidableEq BId]
    (billboards : Finset BId) (startTimes : Finset ℕ) (duration : ℕ) :
    (allBillboardSlots billboards startTimes duration).card =
      billboards.card * startTimes.card := by
  unfold allBillboardSlots
  rw [Finset.card_image_of_injective, Finset.card_product]
  intro p q h
  cases p
  cases q
  cases h
  rfl

end Databases

/-! ### Definition 1: Influence of Billboard Slots -/

section SlotInfluence

variable {U B : Type*}

/-- **Definition 1 (`Def:Influence`, `Eq:Equation_Inf`, `main.tex:79-85`)**:
Expected influence `φ(S) = ∑_{u ∈ U} (1 - ∏_{b ∈ S} (1 - Pr(b, u)))` of a subset of billboard
slots `S` over user set `users`. -/
def slotInfluence (users : Finset U) (pr : B → U → ℝ) (S : Finset B) : ℝ :=
  ∑ u ∈ users, (1 - ∏ b ∈ S, (1 - pr b u))

/-- Evaluating `slotInfluence` on the empty set yields `0` (`main.tex:87`). -/
@[simp]
theorem slotInfluence_empty (users : Finset U) (pr : B → U → ℝ) :
    slotInfluence users pr ∅ = 0 := by
  simp [slotInfluence]

/-- Single-user influence `1 - ∏_{b ∈ S} (1 - p b)` is nonnegative when `p b ∈ [0, 1]`. -/
theorem one_sub_prod_nonneg {p : B → ℝ} (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1)
    (S : Finset B) : 0 ≤ 1 - ∏ b ∈ S, (1 - p b) := by
  have hle : ∏ b ∈ S, (1 - p b) ≤ 1 :=
    Finset.prod_le_one₀ (fun b _ => sub_nonneg.mpr (hp1 b)) (fun b _ => sub_le_self 1 (hp0 b))
  linarith

/-- Single-user influence `1 - ∏_{b ∈ S} (1 - p b)` is at most `1` when `p b ≤ 1`. -/
theorem one_sub_prod_le_one {p : B → ℝ} (hp1 : ∀ b, p b ≤ 1) (S : Finset B) :
    1 - ∏ b ∈ S, (1 - p b) ≤ 1 := by
  have hnonneg : 0 ≤ ∏ b ∈ S, (1 - p b) :=
    Finset.prod_nonneg fun b _ => sub_nonneg.mpr (hp1 b)
  linarith

/-- Single-user influence `1 - ∏_{b ∈ S} (1 - p b)` is monotone in `S` when `p b ∈ [0, 1]`. -/
theorem monotone_one_sub_prod {p : B → ℝ} (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1) :
    Monotone (fun S : Finset B => 1 - ∏ b ∈ S, (1 - p b)) := by
  classical
  intro A B hAB
  have hprod : ∏ b ∈ B, (1 - p b) ≤ ∏ b ∈ A, (1 - p b) := by
    rw [← Finset.prod_sdiff hAB]
    have hdiff : ∏ b ∈ B \ A, (1 - p b) ≤ 1 :=
      Finset.prod_le_one₀ (fun b _ => sub_nonneg.mpr (hp1 b)) (fun b _ => sub_le_self 1 (hp0 b))
    have hA : 0 ≤ ∏ b ∈ A, (1 - p b) :=
      Finset.prod_nonneg fun b _ => sub_nonneg.mpr (hp1 b)
    exact mul_le_of_le_one_left hA hdiff
  linarith

/-- Marginal gain formula for `S ↦ 1 - ∏_{b ∈ S} (1 - p b)` when `x ∉ S`. -/
theorem marginalGain_one_sub_prod [DecidableEq B] {p : B → ℝ} {S : Finset B} {x : B}
    (hx : x ∉ S) :
    marginalGain (fun T : Finset B => 1 - ∏ b ∈ T, (1 - p b)) S x =
      p x * ∏ b ∈ S, (1 - p b) := by
  simp only [marginalGain, Finset.prod_insert hx]
  ring

/-- Single-user influence `1 - ∏_{b ∈ S} (1 - p b)` is submodular when `p b ∈ [0, 1]`. -/
theorem isSubmodular_one_sub_prod [DecidableEq B] {p : B → ℝ}
    (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1) :
    IsSubmodular (fun S : Finset B => 1 - ∏ b ∈ S, (1 - p b)) := by
  rw [isSubmodular_iff_marginalGain_le]
  intro A B x hAB hxB
  have hxA : x ∉ A := fun h => hxB (hAB h)
  rw [marginalGain_one_sub_prod hxB, marginalGain_one_sub_prod hxA]
  have hprod : ∏ b ∈ B, (1 - p b) ≤ ∏ b ∈ A, (1 - p b) := by
    have hmono := monotone_one_sub_prod hp0 hp1 hAB
    linarith
  exact mul_le_mul_of_nonneg_left hprod (hp0 x)

/-- Non-negativity of `slotInfluence` when all probabilities lie in `[0, 1]` (`main.tex:87`). -/
theorem slotInfluence_nonneg {users : Finset U} {pr : B → U → ℝ}
    (h0 : ∀ b u, 0 ≤ pr b u) (h1 : ∀ b u, pr b u ≤ 1) (S : Finset B) :
    0 ≤ slotInfluence users pr S :=
  Finset.sum_nonneg fun u _ => one_sub_prod_nonneg (fun b => h0 b u) (fun b => h1 b u) S

/-- Upper bound `slotInfluence users pr S ≤ users.card` when `pr b u ≤ 1`. -/
theorem slotInfluence_le_card {users : Finset U} {pr : B → U → ℝ}
    (h1 : ∀ b u, pr b u ≤ 1) (S : Finset B) :
    slotInfluence users pr S ≤ users.card := by
  calc
    slotInfluence users pr S ≤ ∑ _u ∈ users, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ => one_sub_prod_le_one (fun b => h1 b u) S
    _ = users.card := by simp

/-- Monotonicity of `slotInfluence` when all probabilities lie in `[0, 1]`. -/
theorem monotone_slotInfluence {users : Finset U} {pr : B → U → ℝ}
    (h0 : ∀ b u, 0 ≤ pr b u) (h1 : ∀ b u, pr b u ≤ 1) :
    Monotone (slotInfluence users pr) := by
  intro A B hAB
  exact Finset.sum_le_sum fun u _ =>
    monotone_one_sub_prod (fun b => h0 b u) (fun b => h1 b u) hAB

/-- Submodularity of `slotInfluence` when all probabilities lie in `[0, 1]`. -/
theorem isSubmodular_slotInfluence [DecidableEq B] {users : Finset U} {pr : B → U → ℝ}
    (h0 : ∀ b u, 0 ≤ pr b u) (h1 : ∀ b u, pr b u ≤ 1) :
    IsSubmodular (slotInfluence users pr) :=
  isSubmodular_sum users fun u _ =>
    isSubmodular_one_sub_prod (fun b => h0 b u) (fun b => h1 b u)

/-- Panel-size-based influence probability `Size(b) / max_{b' ∈ BS} Size(b')` (`main.tex:87`). -/
noncomputable def panelSizeInfluenceProb (BS : Finset B) (hBS : BS.Nonempty)
    (size : B → ℝ) (b : B) : ℝ :=
  size b / (BS.image size).max' (hBS.image size)

/-- For nonnegative sizes with positive maximum, `panelSizeInfluenceProb` lies in `[0, 1]` on
`BS`. -/
theorem panelSizeInfluenceProb_mem_Icc {BS : Finset B} (hBS : BS.Nonempty) {size : B → ℝ}
    (h0 : ∀ b ∈ BS, 0 ≤ size b)
    (hmax : 0 < (BS.image size).max' (hBS.image size))
    {b : B} (hb : b ∈ BS) :
    0 ≤ panelSizeInfluenceProb BS hBS size b ∧ panelSizeInfluenceProb BS hBS size b ≤ 1 := by
  unfold panelSizeInfluenceProb
  refine ⟨div_nonneg (h0 b hb) hmax.le, ?_⟩
  exact (div_le_one hmax).mpr (Finset.le_max' _ _ (Finset.mem_image_of_mem size hb))

end SlotInfluence

/-! ### Definitions 2 & 3: Independent Tag Aggregation and Aggregated Influence -/

section AggregatedInfluence

variable {U B H : Type*}

/-- **Definition 2 (`Def:tag_aggregation`, `Eq:Inf_1`, `main.tex:89-95`)**:
Independent tag aggregation probability `1 - ∏_{(b, c) ∈ f} (1 - Pr(u, b | c))` for user `u`
under a finite set `f` of slot-tag pairs. -/
def independentTagAggProb (pr : U → B → H → ℝ) (u : U) (f : Finset (B × H)) : ℝ :=
  1 - ∏ p ∈ f, (1 - pr u p.1 p.2)

/-- Independent tag aggregation probability `Pr(u, S | H')` for the full slot-tag product
`S ×ˢ H'` (`Def:tag_aggregation`, `main.tex:89-95`). -/
def tagAggProb (pr : U → B → H → ℝ) (u : U) (S : Finset B) (H' : Finset H) : ℝ :=
  independentTagAggProb pr u (S ×ˢ H')

/-- Product-over-pairs representation of `tagAggProb`. -/
theorem tagAggProb_eq_one_sub_prod_product (pr : U → B → H → ℝ) (u : U)
    (S : Finset B) (H' : Finset H) :
    tagAggProb pr u S H' = 1 - ∏ p ∈ S ×ˢ H', (1 - pr u p.1 p.2) := by
  rfl

/-- Product-of-products expansion of `tagAggProb`. -/
theorem tagAggProb_eq_one_sub_prod_prod (pr : U → B → H → ℝ) (u : U)
    (S : Finset B) (H' : Finset H) :
    tagAggProb pr u S H' = 1 - ∏ b ∈ S, ∏ c ∈ H', (1 - pr u b c) := by
  simp only [tagAggProb, independentTagAggProb, Finset.prod_product]

/-- Swapped product-of-products expansion of `tagAggProb`. -/
theorem tagAggProb_eq_one_sub_prod_prod_comm (pr : U → B → H → ℝ) (u : U)
    (S : Finset B) (H' : Finset H) :
    tagAggProb pr u S H' = 1 - ∏ c ∈ H', ∏ b ∈ S, (1 - pr u b c) := by
  rw [tagAggProb_eq_one_sub_prod_prod, Finset.prod_comm]

/-- `tagAggProb` vanishes when the tag set is empty. -/
@[simp]
theorem tagAggProb_empty_right (pr : U → B → H → ℝ) (u : U) (S : Finset B) :
    tagAggProb pr u S ∅ = 0 := by
  simp [tagAggProb_eq_one_sub_prod_prod]

/-- `tagAggProb` vanishes when the slot set is empty. -/
@[simp]
theorem tagAggProb_empty_left (pr : U → B → H → ℝ) (u : U) (H' : Finset H) :
    tagAggProb pr u ∅ H' = 0 := by
  simp [tagAggProb_eq_one_sub_prod_prod]

/-- `tagAggProb` lies in `[0, 1]` whenever all pairwise probabilities lie in `[0, 1]`. -/
theorem tagAggProb_nonneg {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    (u : U) (S : Finset B) (H' : Finset H) :
    0 ≤ tagAggProb pr u S H' :=
  one_sub_prod_nonneg (p := fun p : B × H => pr u p.1 p.2)
    (fun p => h0 u p.1 p.2) (fun p => h1 u p.1 p.2) (S ×ˢ H')

/-- `tagAggProb` is bounded above by `1` whenever all pairwise probabilities are at most `1`. -/
theorem tagAggProb_le_one {pr : U → B → H → ℝ}
    (h1 : ∀ u b c, pr u b c ≤ 1) (u : U) (S : Finset B) (H' : Finset H) :
    tagAggProb pr u S H' ≤ 1 :=
  one_sub_prod_le_one (p := fun p : B × H => pr u p.1 p.2)
    (fun p => h1 u p.1 p.2) (S ×ˢ H')

/-- **Definition 3 (`Def:Aggregated_Influence`, `Eq:Aggregated_Influence`, `main.tex:98-105`)**:
Aggregated influence `Φ(S, H') = ∑_{u ∈ users} Pr(u, S | H')` of billboard slot subset `S`
and tag subset `H'`. -/
def aggregatedInfluence (users : Finset U) (pr : U → B → H → ℝ)
    (S : Finset B) (H' : Finset H) : ℝ :=
  ∑ u ∈ users, tagAggProb pr u S H'

/-- Sum representation of `aggregatedInfluence`. -/
theorem aggregatedInfluence_eq_sum (users : Finset U) (pr : U → B → H → ℝ)
    (S : Finset B) (H' : Finset H) :
    aggregatedInfluence users pr S H' = ∑ u ∈ users, tagAggProb pr u S H' := by
  rfl

/-- For any slot set `S`, `Φ(S, ∅) = 0` (`main.tex:104`). -/
@[simp]
theorem aggregatedInfluence_empty_right (users : Finset U) (pr : U → B → H → ℝ) (S : Finset B) :
    aggregatedInfluence users pr S ∅ = 0 := by
  simp [aggregatedInfluence]

/-- For any tag set `H'`, `Φ(∅, H') = 0`. -/
@[simp]
theorem aggregatedInfluence_empty_left (users : Finset U) (pr : U → B → H → ℝ) (H' : Finset H) :
    aggregatedInfluence users pr ∅ H' = 0 := by
  simp [aggregatedInfluence]

/-- Non-negativity of `aggregatedInfluence` (`main.tex:61, 104, 388`). -/
theorem aggregatedInfluence_nonneg {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    (S : Finset B) (H' : Finset H) :
    0 ≤ aggregatedInfluence users pr S H' :=
  Finset.sum_nonneg fun u _ => tagAggProb_nonneg h0 h1 u S H'

/-- Upper bound `Φ(S, H') ≤ users.card`. -/
theorem aggregatedInfluence_le_card {users : Finset U} {pr : U → B → H → ℝ}
    (h1 : ∀ u b c, pr u b c ≤ 1) (S : Finset B) (H' : Finset H) :
    aggregatedInfluence users pr S H' ≤ users.card := by
  calc
    aggregatedInfluence users pr S H' ≤ ∑ _u ∈ users, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ => tagAggProb_le_one h1 u S H'
    _ = users.card := by simp

/-- **Bi-monotonicity** of `aggregatedInfluence` (`main.tex:61, 388`): enlarging `S` or `H'`
cannot decrease `Φ(S, H')`. -/
theorem aggregatedInfluence_mono {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    {S₁ S₂ : Finset B} {H₁ H₂ : Finset H} (hS : S₁ ⊆ S₂) (hH : H₁ ⊆ H₂) :
    aggregatedInfluence users pr S₁ H₁ ≤ aggregatedInfluence users pr S₂ H₂ := by
  refine Finset.sum_le_sum fun u _ => ?_
  exact monotone_one_sub_prod (fun p => h0 u p.1 p.2) (fun p => h1 u p.1 p.2)
    (Finset.product_subset_product hS hH)

/-- Slot-coordinate monotonicity of `Φ(·, H')` for fixed `H'`. -/
theorem monotone_aggregatedInfluence_slots {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1) (H' : Finset H) :
    Monotone (fun S => aggregatedInfluence users pr S H') :=
  fun _ _ hS => aggregatedInfluence_mono h0 h1 hS (Finset.Subset.refl _)

/-- Tag-coordinate monotonicity of `Φ(S, ·)` for fixed `S`. -/
theorem monotone_aggregatedInfluence_tags {users : Finset U} {pr : U → B → H → ℝ}
    (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1) (S : Finset B) :
    Monotone (fun H' => aggregatedInfluence users pr S H') :=
  fun _ _ hH => aggregatedInfluence_mono h0 h1 (Finset.Subset.refl _) hH

/-- With a fixed tag set `H'`, `aggregatedInfluence` reduces to `slotInfluence` with effective
slot-user probability `1 - ∏_{c ∈ H'} (1 - pr u b c)`. -/
theorem aggregatedInfluence_eq_slotInfluence_slots (users : Finset U) (pr : U → B → H → ℝ)
    (S : Finset B) (H' : Finset H) :
    aggregatedInfluence users pr S H' =
      slotInfluence users (fun b u => 1 - ∏ c ∈ H', (1 - pr u b c)) S := by
  simp only [aggregatedInfluence, slotInfluence, tagAggProb_eq_one_sub_prod_prod, sub_sub_cancel]

/-- With a fixed slot set `S`, `aggregatedInfluence` reduces to `slotInfluence` on tags with
effective tag-user probability `1 - ∏_{b ∈ S} (1 - pr u b c)`. -/
theorem aggregatedInfluence_eq_slotInfluence_tags (users : Finset U) (pr : U → B → H → ℝ)
    (S : Finset B) (H' : Finset H) :
    aggregatedInfluence users pr S H' =
      slotInfluence users (fun c u => 1 - ∏ b ∈ S, (1 - pr u b c)) H' := by
  simp only [aggregatedInfluence, slotInfluence, tagAggProb_eq_one_sub_prod_prod_comm,
    sub_sub_cancel]

/-- **Slot-coordinate submodularity** of `aggregatedInfluence`: for any fixed tag set `H'`,
`S ↦ Φ(S, H')` is submodular (`main.tex:61, 147, 212, 388`). -/
theorem isSubmodular_aggregatedInfluence_slots [DecidableEq B] {users : Finset U}
    {pr : U → B → H → ℝ} (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    (H' : Finset H) :
    IsSubmodular (fun S => aggregatedInfluence users pr S H') := by
  have hfun : (fun S => aggregatedInfluence users pr S H') =
      slotInfluence users (fun b u => 1 - ∏ c ∈ H', (1 - pr u b c)) :=
    funext fun S => aggregatedInfluence_eq_slotInfluence_slots users pr S H'
  rw [hfun]
  exact isSubmodular_slotInfluence
    (fun b u => one_sub_prod_nonneg (fun c => h0 u b c) (fun c => h1 u b c) H')
    (fun b u => one_sub_prod_le_one (fun c => h1 u b c) H')

/-- **Tag-coordinate submodularity** of `aggregatedInfluence`: for any fixed slot set `S`,
`H' ↦ Φ(S, H')` is submodular (`main.tex:61, 388`). -/
theorem isSubmodular_aggregatedInfluence_tags [DecidableEq H] {users : Finset U}
    {pr : U → B → H → ℝ} (h0 : ∀ u b c, 0 ≤ pr u b c) (h1 : ∀ u b c, pr u b c ≤ 1)
    (S : Finset B) :
    IsSubmodular (fun H' => aggregatedInfluence users pr S H') := by
  have hfun : (fun H' => aggregatedInfluence users pr S H') =
      slotInfluence users (fun c u => 1 - ∏ b ∈ S, (1 - pr u b c)) :=
    funext fun H' => aggregatedInfluence_eq_slotInfluence_tags users pr S H'
  rw [hfun]
  exact isSubmodular_slotInfluence
    (fun c u => one_sub_prod_nonneg (fun b => h0 u b c) (fun b => h1 u b c) S)
    (fun c u => one_sub_prod_le_one (fun b => h1 u b c) S)

/-- Joint lattice / Fujishige bisubmodularity on disjoint ground sets `B` and `H`:
`F(S₁ ∪ S₂, H₁ ∪ H₂) + F(S₁ ∩ S₂, H₁ ∩ H₂) ≤ F(S₁, H₁) + F(S₂, H₂)`. -/
def IsJointlyBisubmodular [DecidableEq B] [DecidableEq H]
    (F : Finset B → Finset H → ℝ) : Prop :=
  ∀ S₁ S₂ H₁ H₂, F (S₁ ∪ S₂) (H₁ ∪ H₂) + F (S₁ ∩ S₂) (H₁ ∩ H₂) ≤ F S₁ H₁ + F S₂ H₂

/-- **Refutation of joint bisubmodularity**: `aggregatedInfluence` is **not** jointly
bisubmodular on `2^{BS} × 2^H`, even with strictly positive probabilities in `(0, 1)` and
even on pairs containing a nonempty default slot and default tag (`main.tex:61, 66, 388`).
In contrast, `aggregatedInfluence` is coordinate-wise submodular
(`isSubmodular_aggregatedInfluence_slots` and `isSubmodular_aggregatedInfluence_tags`). -/
theorem not_isJointlyBisubmodular_aggregatedInfluence :
    ∃ (users : Finset Unit) (pr : Unit → Fin 2 → Fin 2 → ℝ),
      users.Nonempty ∧
      (∀ u b c, 0 < pr u b c ∧ pr u b c < 1) ∧
      ¬ IsJointlyBisubmodular (aggregatedInfluence users pr) ∧
      ¬ (aggregatedInfluence users pr ({0, 1} : Finset (Fin 2)) ({0, 1} : Finset (Fin 2)) +
          aggregatedInfluence users pr ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) ≤
          aggregatedInfluence users pr ({0, 1} : Finset (Fin 2)) ({0} : Finset (Fin 2)) +
          aggregatedInfluence users pr ({0} : Finset (Fin 2)) ({0, 1} : Finset (Fin 2))) := by
  let users : Finset Unit := {()}
  let pr : Unit → Fin 2 → Fin 2 → ℝ := fun _ b c =>
    if b = 1 ∧ c = 1 then (1 : ℝ) / 2 else (1 : ℝ) / 10
  have hpos : ∀ u b c, 0 < pr u b c ∧ pr u b c < 1 := by
    intro u b c
    dsimp only [pr]
    split_ifs <;> constructor <;> norm_num
  have hstrict :
      aggregatedInfluence users pr ({0, 1} : Finset (Fin 2)) ({0} : Finset (Fin 2)) +
        aggregatedInfluence users pr ({0} : Finset (Fin 2)) ({0, 1} : Finset (Fin 2)) <
      aggregatedInfluence users pr ({0, 1} : Finset (Fin 2)) ({0, 1} : Finset (Fin 2)) +
        aggregatedInfluence users pr ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) := by
    simp only [aggregatedInfluence, tagAggProb_eq_one_sub_prod_prod, users, pr,
      Finset.sum_singleton, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), Finset.prod_singleton]
    norm_num
  refine ⟨users, pr, ⟨(), Finset.mem_singleton_self ()⟩, hpos, ?_, not_le.mpr hstrict⟩
  intro hbi
  have hspec := hbi ({0, 1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
    ({0} : Finset (Fin 2)) ({0, 1} : Finset (Fin 2))
  have hu1 : ({0, 1} : Finset (Fin 2)) ∪ {0} = {0, 1} := by decide
  have hi1 : ({0, 1} : Finset (Fin 2)) ∩ {0} = {0} := by decide
  have hu2 : ({0} : Finset (Fin 2)) ∪ {0, 1} = {0, 1} := by decide
  have hi2 : ({0} : Finset (Fin 2)) ∩ {0, 1} = {0} := by decide
  rw [hu1, hi1, hu2, hi2] at hspec
  linarith

end AggregatedInfluence

/-! ### Definition 4: Context-Dependent Influential Billboard Slot Selection Problem -/

section ProblemDefinition

/-- **Definition 4 (`Def:Problem1`, `Eq:4`, `main.tex:109-115`)**:
An instance of the Context-Dependent Influential Billboard Slot Selection Problem with finite
user set `users`, selectable slot set `slots`, selectable tag set `tags`, tag-specific influence
probabilities `pr : U → B → H → ℝ` in `[0, 1]`, and budgets `k` (slots) and `ℓ` (tags). -/
@[ext]
structure ContextDependentBillboardInstance (U B H : Type*) where
  /-- User set `𝒰` covered by the trajectory database. -/
  users : Finset U
  /-- Ground set of billboard slots `ℬ𝒮`. -/
  slots : Finset B
  /-- Ground set of tags `ℋ`. -/
  tags : Finset H
  /-- Context-specific influence probability `Pr(u, b | c)`. -/
  pr : U → B → H → ℝ
  /-- Lower probability bound `0 ≤ Pr(u, b | c)`. -/
  pr_nonneg : ∀ u b c, 0 ≤ pr u b c
  /-- Upper probability bound `Pr(u, b | c) ≤ 1`. -/
  pr_le_one : ∀ u b c, pr u b c ≤ 1
  /-- Slot cardinality budget `k`. -/
  k : ℕ
  /-- Tag cardinality budget `ℓ`. -/
  ℓ : ℕ

/-- Objective value `Φ(S, H')` of a slot-tag selection `(S, H')` for an instance `I`. -/
def ContextDependentBillboardInstance.influence {U B H : Type*}
    (I : ContextDependentBillboardInstance U B H) (S : Finset B) (H' : Finset H) : ℝ :=
  aggregatedInfluence I.users I.pr S H'

/-- Semantic evaluation equation for `ContextDependentBillboardInstance.influence`. -/
theorem ContextDependentBillboardInstance.influence_eq {U B H : Type*}
    (I : ContextDependentBillboardInstance U B H) (S : Finset B) (H' : Finset H) :
    I.influence S H' = aggregatedInfluence I.users I.pr S H' := by
  rfl

/-- Feasibility predicate for a `(k, ℓ)`-sized selection `(S, H')` (`Def:Problem1`,
`main.tex:109-115`). -/
def IsFeasibleSelection {U B H : Type*} (I : ContextDependentBillboardInstance U B H)
    (S : Finset B) (H' : Finset H) : Prop :=
  S ⊆ I.slots ∧ S.card = I.k ∧ H' ⊆ I.tags ∧ H'.card = I.ℓ

/-- Characterization of `IsFeasibleSelection`. -/
theorem isFeasibleSelection_iff {U B H : Type*} {I : ContextDependentBillboardInstance U B H}
    {S : Finset B} {H' : Finset H} :
    IsFeasibleSelection I S H' ↔ S ⊆ I.slots ∧ S.card = I.k ∧ H' ⊆ I.tags ∧ H'.card = I.ℓ := by
  rfl

/-- Optimality predicate for `(S^OPT, H^OPT)` maximizing `Φ(S, H')` over all feasible
`(k, ℓ)`-sized selections (`Eq:4`, `main.tex:112-115`). -/
def IsOptimalSelection {U B H : Type*} (I : ContextDependentBillboardInstance U B H)
    (Sopt : Finset B) (Hopt : Finset H) : Prop :=
  IsFeasibleSelection I Sopt Hopt ∧
    ∀ S H', IsFeasibleSelection I S H' → I.influence S H' ≤ I.influence Sopt Hopt

/-- Characterization of `IsOptimalSelection`. -/
theorem isOptimalSelection_iff {U B H : Type*} {I : ContextDependentBillboardInstance U B H}
    {Sopt : Finset B} {Hopt : Finset H} :
    IsOptimalSelection I Sopt Hopt ↔
      IsFeasibleSelection I Sopt Hopt ∧
        ∀ S H', IsFeasibleSelection I S H' → I.influence S H' ≤ I.influence Sopt Hopt := by
  rfl

/-- The finite set of all feasible `(k, ℓ)`-sized slot-tag pairs enumerated by Exhaustive Search
(`main.tex:124-125`). -/
def feasibleSelections {U B H : Type*} (I : ContextDependentBillboardInstance U B H) :
    Finset (Finset B × Finset H) :=
  I.slots.powersetCard I.k ×ˢ I.tags.powersetCard I.ℓ

/-- Membership in `feasibleSelections` characterizes `IsFeasibleSelection`. -/
theorem mem_feasibleSelections_iff {U B H : Type*}
    {I : ContextDependentBillboardInstance U B H} {p : Finset B × Finset H} :
    p ∈ feasibleSelections I ↔ IsFeasibleSelection I p.1 p.2 := by
  simp only [feasibleSelections, IsFeasibleSelection, Finset.mem_product,
    Finset.mem_powersetCard, and_assoc]

/-- **Exhaustive Search enumeration count (`main.tex:124-125`)**: the number of feasible
`(k, ℓ)`-sized slot-tag pairs is `(|slots| choose k) * (|tags| choose ℓ)`. -/
theorem card_feasibleSelections {U B H : Type*} (I : ContextDependentBillboardInstance U B H) :
    (feasibleSelections I).card = I.slots.card.choose I.k * I.tags.card.choose I.ℓ := by
  simp only [feasibleSelections, Finset.card_product, Finset.card_powersetCard]

/-- Existence of an optimal `(k, ℓ)`-sized selection whenever `k ≤ |slots|` and `ℓ ≤ |tags|`. -/
theorem exists_optimalSelection {U B H : Type*}
    (I : ContextDependentBillboardInstance U B H)
    (hk : I.k ≤ I.slots.card) (hℓ : I.ℓ ≤ I.tags.card) :
    ∃ Sopt Hopt, IsOptimalSelection I Sopt Hopt := by
  have hne : (feasibleSelections I).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_feasibleSelections]
    exact Nat.mul_pos (Nat.choose_pos hk) (Nat.choose_pos hℓ)
  obtain ⟨⟨Sopt, Hopt⟩, hmem, hmax⟩ :=
    (feasibleSelections I).exists_max_image (fun p => I.influence p.1 p.2) hne
  refine ⟨Sopt, Hopt, (mem_feasibleSelections_iff.mp hmem), fun S H' hfeas => ?_⟩
  exact hmax (S, H') (mem_feasibleSelections_iff.mpr hfeas)

/-- Non-degenerate joint-hypothesis witness for `ContextDependentBillboardInstance` and
`IsOptimalSelection` with multiple users, slots, tags, and strictly positive probabilities
in `(0, 1)`. -/
theorem exists_nondegenerate_instance_and_optimal :
    ∃ (I : ContextDependentBillboardInstance (Fin 2) (Fin 3) (Fin 3))
      (Sopt : Finset (Fin 3)) (Hopt : Finset (Fin 3)),
      2 ≤ I.users.card ∧ 2 ≤ I.slots.card ∧ 2 ≤ I.tags.card ∧
      0 < I.k ∧ 0 < I.ℓ ∧
      (∀ u b c, 0 < I.pr u b c ∧ I.pr u b c < 1) ∧
      IsOptimalSelection I Sopt Hopt ∧
      0 < I.influence Sopt Hopt := by
  let pr : Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ b c =>
    if b = 0 ∧ c = 0 then (3 : ℝ) / 4 else (1 : ℝ) / 4
  have h0 : ∀ u b c, 0 < pr u b c ∧ pr u b c < 1 := by
    intro u b c
    dsimp only [pr]
    split_ifs <;> constructor <;> norm_num
  let I : ContextDependentBillboardInstance (Fin 2) (Fin 3) (Fin 3) :=
    { users := Finset.univ
      slots := Finset.univ
      tags := Finset.univ
      pr := pr
      pr_nonneg := fun u b c => (h0 u b c).1.le
      pr_le_one := fun u b c => (h0 u b c).2.le
      k := 2
      ℓ := 2 }
  obtain ⟨Sopt, Hopt, hopt⟩ :=
    exists_optimalSelection I (by simp [I]) (by simp [I])
  have hpos : 0 < I.influence Sopt Hopt := by
    have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hfeas : IsFeasibleSelection I ({0, 1} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
      ⟨Finset.subset_univ _, hcard, Finset.subset_univ _, hcard⟩
    have hge := hopt.2 {0, 1} {0, 1} hfeas
    have hval : 0 < I.influence ({0, 1} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
      simp only [ContextDependentBillboardInstance.influence, aggregatedInfluence,
        tagAggProb_eq_one_sub_prod_prod, I, pr, Fin.sum_univ_two,
        Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
      norm_num
    linarith
  exact ⟨I, Sopt, Hopt, by simp [I], by simp [I], by simp [I], by simp [I], by simp [I],
    h0, hopt, hpos⟩

end ProblemDefinition

end Papers.arxiv_2401_10601
