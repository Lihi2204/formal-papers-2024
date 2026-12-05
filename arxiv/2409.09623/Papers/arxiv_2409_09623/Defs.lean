module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Multi-Slot Tag Assignment Problem in Billboard Advertisement", arXiv:2409.09623,
   https://arxiv.org/abs/2409.09623. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multi-Slot Tag Assignment in Billboard Advertisement

This module formalizes Section 2 (`main.tex`, `arXiv:2409.09623`)
of Ali, Banerjee, and Prasad, *Multi-Slot Tag Assignment Problem in Billboard Advertisement*:

- Definition 1 (`Def:Billboard-slot`, `main.tex:90-93`): billboard slots `(b_i, [t, t + Δ])`,
  contiguous and gap-1 time schedules, and exact slot-count identities.
- Definition 2 (`Def:Influence`, `Eq:Influence`, `main.tex:95-102`): the probabilistic influence
  function `I(S) = ∑_{τ ∈ T} (1 - ∏_{s ∈ S} (1 - Pr(s, τ)))`, together with non-negativity,
  monotonicity, submodularity (in both `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and
  `TauCeti.IsSubmodular`), and the 0-1 coverage specialization.
- Zonal influence, budget constraints, MSTA problem instances (`MSTAInstance`), feasible
  allocations (`MSTAAllocation`), and optimal handled-tag count (`optHandledCount`,
  `main.tex:126-150`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_09623

/-! ### Definition 1: Billboard Slots (`Def:Billboard-slot`, `main.tex:90-93`) -/

/-- A billboard slot `(b_i, [t, t + Δ])` of duration `Δ` starting at time `t` on billboard `b_i`
(Definition 1, `Def:Billboard-slot`, `main.tex:90-92`). -/
@[ext]
structure BillboardSlot (Billboard : Type*) where
  /-- The physical billboard `b_i ∈ B'`. -/
  billboard : Billboard
  /-- The slot start time `t`. -/
  startTime : ℕ
  /-- The slot duration `Δ`. -/
  duration : ℕ
  deriving DecidableEq, Repr

/-- The end time `t + Δ` of a billboard slot `(b_i, [t, t + Δ])`. -/
def BillboardSlot.endTime {Billboard : Type*} (bs : BillboardSlot Billboard) : ℕ :=
  bs.startTime + bs.duration

/-- Contiguous start times `{T₁ + r · Δ | 0 ≤ r < (T₂ - T₁) / Δ}` on `[T₁, T₂]` with stride `Δ`,
yielding `(T₂ - T₁) / Δ` slots per billboard (`main.tex:93`). -/
def contiguousStartTimes (T₁ T₂ Δ : ℕ) : Finset ℕ :=
  (Finset.range ((T₂ - T₁) / Δ)).image (fun r ↦ T₁ + r * Δ)

/-- Gap-1 start times `{T₁ + r · (Δ + 1) | 0 ≤ r < (T₂ - T₁ + 1) / (Δ + 1)}` with stride `Δ + 1`
as literally written in `Def:Billboard-slot` (`main.tex:91`). -/
def gappedStartTimes (T₁ T₂ Δ : ℕ) : Finset ℕ :=
  (Finset.range ((T₂ - T₁ + 1) / (Δ + 1))).image (fun r ↦ T₁ + r * (Δ + 1))

/-- The set `BS` of all billboard slots formed from a finite set of billboards and valid start
times for a fixed duration `Δ`. -/
def allBillboardSlots {Billboard : Type*} [DecidableEq Billboard]
    (billboards : Finset Billboard) (starts : Finset ℕ) (Δ : ℕ) :
    Finset (BillboardSlot Billboard) :=
  (billboards ×ˢ starts).image (fun p ↦ ⟨p.1, p.2, Δ⟩)

/-- Membership characterization for `allBillboardSlots`. -/
theorem mem_allBillboardSlots {Billboard : Type*} [DecidableEq Billboard]
    {billboards : Finset Billboard} {starts : Finset ℕ} {Δ : ℕ}
    {bs : BillboardSlot Billboard} :
    bs ∈ allBillboardSlots billboards starts Δ ↔
      bs.billboard ∈ billboards ∧ bs.startTime ∈ starts ∧ bs.duration = Δ := by
  simp only [allBillboardSlots, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨b, t, ⟨hb, ht⟩, rfl⟩
    exact ⟨hb, ht, rfl⟩
  · rintro ⟨hb, ht, hΔ⟩
    refine ⟨bs.billboard, bs.startTime, ⟨hb, ht⟩, ?_⟩
    cases bs
    simp only at hΔ
    subst hΔ
    rfl

/-- Exact cardinality of `contiguousStartTimes` when `Δ > 0`. -/
theorem card_contiguousStartTimes {T₁ T₂ Δ : ℕ} (hΔ : 0 < Δ) :
    (contiguousStartTimes T₁ T₂ Δ).card = (T₂ - T₁) / Δ := by
  rw [contiguousStartTimes, Finset.card_image_of_injective, Finset.card_range]
  intro r₁ r₂ h
  have hmul : r₁ * Δ = r₂ * Δ := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_right hΔ hmul

/-- Exact cardinality of `gappedStartTimes`. -/
theorem card_gappedStartTimes (T₁ T₂ Δ : ℕ) :
    (gappedStartTimes T₁ T₂ Δ).card = (T₂ - T₁ + 1) / (Δ + 1) := by
  rw [gappedStartTimes, Finset.card_image_of_injective, Finset.card_range]
  intro r₁ r₂ h
  have hmul : r₁ * (Δ + 1) = r₂ * (Δ + 1) := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos Δ) hmul

/-- Exact cardinality of `allBillboardSlots`: `|BS| = |billboards| * |starts|`. -/
theorem card_allBillboardSlots {Billboard : Type*} [DecidableEq Billboard]
    (billboards : Finset Billboard) (starts : Finset ℕ) (Δ : ℕ) :
    (allBillboardSlots billboards starts Δ).card = billboards.card * starts.card := by
  rw [allBillboardSlots, Finset.card_image_of_injective, Finset.card_product]
  intro p₁ p₂ h
  have h1 : p₁.1 = p₂.1 := congrArg BillboardSlot.billboard h
  have h2 : p₁.2 = p₂.2 := congrArg BillboardSlot.startTime h
  exact Prod.ext h1 h2

/-- Under contiguous stride `Δ > 0`, the total number of billboard slots on `[T₁, T₂]` with `n`
billboards equals `((T₂ - T₁) / Δ) * n` (`main.tex:93`). -/
theorem card_allBillboardSlots_contiguous {Billboard : Type*} [DecidableEq Billboard]
    (billboards : Finset Billboard) {T₁ T₂ Δ : ℕ} (hΔ : 0 < Δ) :
    (allBillboardSlots billboards (contiguousStartTimes T₁ T₂ Δ) Δ).card =
      ((T₂ - T₁) / Δ) * billboards.card := by
  rw [card_allBillboardSlots, card_contiguousStartTimes hΔ, Nat.mul_comm]

/-- Witness to the stride discrepancy between `Def:Billboard-slot` (`main.tex:91`, stride `Δ + 1`)
and the slot count observation `m = ((T₂ - T₁) / Δ) * n` (`main.tex:93`): for `T₁ = 0`, `T₂ = 6`,
`Δ = 2`, and `n = 1` billboard, `gappedStartTimes 0 6 2` yields `2` slots rather than
`((6 - 0) / 2) * 1 = 3`. -/
theorem gapped_slot_count_ne_quotient :
    (allBillboardSlots ({0} : Finset ℕ) (gappedStartTimes 0 6 2) 2).card ≠
      ((6 - 0) / 2) * ({0} : Finset ℕ).card := by
  rw [card_allBillboardSlots, card_gappedStartTimes]
  norm_num

/-! ### Definition 2: Influence of Billboard Slots (`Def:Influence`, `main.tex:95-102`) -/

/-- Aggregated probabilistic influence `I(S) = ∑_{τ ∈ T} (1 - ∏_{s ∈ S} (1 - Pr(s, τ)))` of a
subset `S` of billboard slots over a trajectory database `trajs`
(Definition 2, `Def:Influence`, `Eq:Influence`, `main.tex:95-100`). -/
def influence {Slot Traj : Type*} (prob : Slot → Traj → ℝ)
    (trajs : Finset Traj) (S : Finset Slot) : ℝ :=
  ∑ τ ∈ trajs, (1 - ∏ s ∈ S, (1 - prob s τ))

/-- The empty subset of billboard slots has zero influence (`I(∅) = 0`, `main.tex:102`). -/
@[simp]
theorem influence_empty {Slot Traj : Type*} (prob : Slot → Traj → ℝ) (trajs : Finset Traj) :
    influence prob trajs ∅ = 0 := by
  simp [influence]

/-- Influence over an empty trajectory database is zero. -/
@[simp]
theorem influence_empty_trajs {Slot Traj : Type*} (prob : Slot → Traj → ℝ) (S : Finset Slot) :
    influence prob ∅ S = 0 := by
  simp [influence]

/-- Influence of a single slot equals the sum of its probabilities across trajectories. -/
theorem influence_singleton {Slot Traj : Type*} (prob : Slot → Traj → ℝ)
    (trajs : Finset Traj) (s : Slot) :
    influence prob trajs {s} = ∑ τ ∈ trajs, prob s τ := by
  simp [influence]

/-- Closed-form influence when every slot in `S` has the same probability `q` on every trajectory
in `trajs`. -/
theorem influence_const_prob {Slot Traj : Type*} {prob : Slot → Traj → ℝ}
    {trajs : Finset Traj} {S : Finset Slot} {q : ℝ}
    (hq : ∀ s ∈ S, ∀ τ ∈ trajs, prob s τ = q) :
    influence prob trajs S = (trajs.card : ℝ) * (1 - (1 - q) ^ S.card) := by
  have hprod : ∀ τ ∈ trajs, ∏ s ∈ S, (1 - prob s τ) = (1 - q) ^ S.card := by
    intro τ hτ
    calc
      ∏ s ∈ S, (1 - prob s τ) = ∏ _s ∈ S, (1 - q) :=
        Finset.prod_congr rfl fun s hs ↦ by rw [hq s hs τ hτ]
      _ = (1 - q) ^ S.card := Finset.prod_const _
  calc
    influence prob trajs S = ∑ τ ∈ trajs, (1 - ∏ s ∈ S, (1 - prob s τ)) := rfl
    _ = ∑ _τ ∈ trajs, (1 - (1 - q) ^ S.card) :=
          Finset.sum_congr rfl fun τ hτ ↦ by rw [hprod τ hτ]
    _ = (trajs.card : ℝ) * (1 - (1 - q) ^ S.card) := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- Exact marginal gain identity for inserting a new slot `s ∉ S` into `S`. -/
theorem influence_insert {Slot Traj : Type*} [DecidableEq Slot]
    (prob : Slot → Traj → ℝ) (trajs : Finset Traj) {S : Finset Slot} {s : Slot} (hs : s ∉ S) :
    influence prob trajs (insert s S) =
      influence prob trajs S + ∑ τ ∈ trajs, prob s τ * ∏ b ∈ S, (1 - prob b τ) := by
  simp only [influence, Finset.prod_insert hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  ring

private lemma prod_one_sub_nonneg {Slot : Type*} {p : Slot → ℝ} {S : Finset Slot}
    (hle : ∀ s ∈ S, p s ≤ 1) :
    0 ≤ ∏ s ∈ S, (1 - p s) :=
  Finset.prod_nonneg fun s hs ↦ sub_nonneg.mpr (hle s hs)

private lemma prod_one_sub_le_one {Slot : Type*} {p : Slot → ℝ} {S : Finset Slot}
    (h0 : ∀ s ∈ S, 0 ≤ p s) (hle : ∀ s ∈ S, p s ≤ 1) :
    ∏ s ∈ S, (1 - p s) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 - p a ≤ 1 := sub_le_self 1 (h0 a (Finset.mem_insert_self a s))
    have hs0 : 0 ≤ ∏ b ∈ s, (1 - p b) :=
      prod_one_sub_nonneg fun b hb ↦ hle b (Finset.mem_insert_of_mem hb)
    have hs1 : ∏ b ∈ s, (1 - p b) ≤ 1 :=
      ih (fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hle b (Finset.mem_insert_of_mem hb))
    exact (mul_le_mul_of_nonneg_right ha1 hs0).trans (by linarith)

private lemma prod_one_sub_anti {Slot : Type*} {p : Slot → ℝ} {A B : Finset Slot}
    (h0 : ∀ s ∈ B, 0 ≤ p s) (hle : ∀ s ∈ B, p s ≤ 1) (hAB : A ⊆ B) :
    ∏ s ∈ B, (1 - p s) ≤ ∏ s ∈ A, (1 - p s) := by
  classical
  have hsplit : ∏ s ∈ B, (1 - p s) =
      (∏ s ∈ A, (1 - p s)) * ∏ s ∈ B \ A, (1 - p s) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAB]
  rw [hsplit]
  exact mul_le_of_le_one_right
    (prod_one_sub_nonneg fun s hs ↦ hle s (hAB hs))
    (prod_one_sub_le_one (fun s hs ↦ h0 s (Finset.sdiff_subset hs))
      (fun s hs ↦ hle s (Finset.sdiff_subset hs)))

/-- The influence function is non-negative (`I : 2^{BS} → ℝ_{≥ 0}`, `main.tex:102`). -/
theorem influence_nonneg {Slot Traj : Type*} {prob : Slot → Traj → ℝ}
    (h0 : ∀ s τ, 0 ≤ prob s τ) (h1 : ∀ s τ, prob s τ ≤ 1)
    (trajs : Finset Traj) (S : Finset Slot) :
    0 ≤ influence prob trajs S := by
  refine Finset.sum_nonneg fun τ _ ↦ sub_nonneg.mpr ?_
  exact prod_one_sub_le_one (fun s _ ↦ h0 s τ) (fun s _ ↦ h1 s τ)

/-- The influence of any subset of slots is bounded above by the number of trajectories `|T|`. -/
theorem influence_le_card {Slot Traj : Type*} {prob : Slot → Traj → ℝ}
    (h1 : ∀ s τ, prob s τ ≤ 1) (trajs : Finset Traj) (S : Finset Slot) :
    influence prob trajs S ≤ trajs.card := by
  calc
    influence prob trajs S ≤ ∑ _τ ∈ trajs, (1 : ℝ) := by
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      linarith [prod_one_sub_nonneg (S := S) (p := fun s ↦ prob s τ) (fun s _ ↦ h1 s τ)]
    _ = trajs.card := by simp

/-- The influence function is monotone with respect to slot-set inclusion. -/
theorem influence_monotone {Slot Traj : Type*} {prob : Slot → Traj → ℝ}
    (h0 : ∀ s τ, 0 ≤ prob s τ) (h1 : ∀ s τ, prob s τ ≤ 1) (trajs : Finset Traj) :
    Monotone (influence prob trajs) := by
  intro A B hAB
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  linarith [prod_one_sub_anti (p := fun s ↦ prob s τ)
    (fun s _ ↦ h0 s τ) (fun s _ ↦ h1 s τ) hAB]

/-- The influence function is submodular (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`). -/
theorem influence_isSubmodular {Slot Traj : Type*} [DecidableEq Slot]
    {prob : Slot → Traj → ℝ} (h0 : ∀ s τ, 0 ≤ prob s τ) (h1 : ∀ s τ, prob s τ ≤ 1)
    (trajs : Finset Traj) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (influence prob trajs) := by
  refine Cslib.Algorithms.Lean.Submodular.isSubmodular_of_insert_add_le fun A B s hAB hsB ↦ ?_
  have hsA : s ∉ A := fun h ↦ hsB (hAB h)
  rw [influence_insert prob trajs hsB, influence_insert prob trajs hsA]
  have hsum :
      ∑ τ ∈ trajs, prob s τ * ∏ b ∈ B, (1 - prob b τ) ≤
        ∑ τ ∈ trajs, prob s τ * ∏ b ∈ A, (1 - prob b τ) := by
    refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ (h0 s τ)
    exact prod_one_sub_anti (p := fun b ↦ prob b τ)
      (fun b _ ↦ h0 b τ) (fun b _ ↦ h1 b τ) hAB
  linarith

/-- The influence function is submodular in the `TauCeti` lattice sense (`TauCeti.IsSubmodular`). -/
theorem influence_isSubmodular_tauceti {Slot Traj : Type*} [DecidableEq Slot]
    {prob : Slot → Traj → ℝ} (h0 : ∀ s τ, 0 ≤ prob s τ) (h1 : ∀ s τ, prob s τ ≤ 1)
    (trajs : Finset Traj) :
    TauCeti.IsSubmodular (influence prob trajs) := by
  rw [TauCeti.isSubmodular_def]
  exact influence_isSubmodular h0 h1 trajs

/-- When every influence probability is `0` or `1`, `influence prob trajs S` equals the exact
number of trajectories covered by at least one slot in `S`. -/
theorem influence_eq_card_covered_of_zero_one {Slot Traj : Type*}
    {prob : Slot → Traj → ℝ} (hzo : ∀ s τ, prob s τ = 0 ∨ prob s τ = 1)
    (trajs : Finset Traj) (S : Finset Slot) [DecidablePred fun τ ↦ ∃ s ∈ S, prob s τ = 1] :
    influence prob trajs S =
      ((trajs.filter fun τ ↦ ∃ s ∈ S, prob s τ = 1).card : ℝ) := by
  rw [influence, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hcov : ∃ s ∈ S, prob s τ = 1
  · obtain ⟨s, hsS, hs1⟩ := hcov
    have hprod : ∏ b ∈ S, (1 - prob b τ) = 0 :=
      Finset.prod_eq_zero hsS (by rw [hs1, sub_self])
    simp [hprod, show ∃ s ∈ S, prob s τ = 1 from ⟨s, hsS, hs1⟩]
  · have hall : ∀ b ∈ S, prob b τ = 0 := by
      intro b hb
      rcases hzo b τ with h0 | h1
      · exact h0
      · exact False.elim (hcov ⟨b, hb, h1⟩)
    have hprod : ∏ b ∈ S, (1 - prob b τ) = 1 :=
      Finset.prod_eq_one fun b hb ↦ by rw [hall b hb, sub_zero]
    simp [hprod, hcov]

/-! ### MSTA Problem Instance, Zonal Influence, and Feasible Allocations (`main.tex:126-150`) -/

/-- A Multi-Slot Tag Assignment (MSTA) problem instance `(A, S, T, V, C, B)` (`main.tex:126-150`).
Slots in `slots` are partitioned into demographic zones `zones` via `zoneOf`, each zone `z` carries
its trajectories `zoneTrajs z` and influence probabilities `prob s τ ∈ [0, 1]`, each slot-tag pair
has a non-negative allocation cost `cost s t`, each tag `t` has non-negative zonal influence demands
`demand t z`, and the advertiser has non-negative total budget `budget`. -/
@[ext]
structure MSTAInstance (Slot Tag Zone Traj : Type*) where
  /-- Available billboard slots `S = {bs_1, ..., bs_m}`. -/
  slots : Finset Slot
  /-- Advertiser's tags `T = {t_1, ..., t_k}`. -/
  tags : Finset Tag
  /-- Demographic zones `Z = {z_1, ..., z_ℓ}`. -/
  zones : Finset Zone
  /-- Zone membership map assigning each slot to its demographic zone. -/
  zoneOf : Slot → Zone
  /-- Trajectory database `T_z` associated with each zone `z`. -/
  zoneTrajs : Zone → Finset Traj
  /-- Influence probability `Pr(bs_i, τ_j) ∈ [0, 1]`. -/
  prob : Slot → Traj → ℝ
  /-- Non-negative cost `c_{ij}` for allocating tag `t_j` to slot `bs_i`. -/
  cost : Slot → Tag → ℝ
  /-- Zone-specific influence demand `t_i(σ_j)` of tag `t_i` in zone `z_j`. -/
  demand : Tag → Zone → ℝ
  /-- Total advertiser budget `B ≥ 0`. -/
  budget : ℝ
  /-- Every available slot belongs to one of the declared zones. -/
  slot_zone_mem : ∀ s ∈ slots, zoneOf s ∈ zones
  /-- Influence probabilities are non-negative. -/
  prob_nonneg : ∀ s τ, 0 ≤ prob s τ
  /-- Influence probabilities are at most `1`. -/
  prob_le_one : ∀ s τ, prob s τ ≤ 1
  /-- Slot-tag allocation costs are non-negative. -/
  cost_nonneg : ∀ s t, 0 ≤ cost s t
  /-- Zonal influence demands are non-negative. -/
  demand_nonneg : ∀ t z, 0 ≤ demand t z
  /-- Total budget is non-negative. -/
  budget_nonneg : 0 ≤ budget

section MSTAAPI

variable {Slot Tag Zone Traj : Type*}

/-- The subset `S_z` of available slots belonging to zone `z`. -/
def MSTAInstance.zoneSlots [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) (z : Zone) : Finset Slot :=
  inst.slots.filter fun s ↦ inst.zoneOf s = z

/-- Zonal influence `I_z(S)` confined to zone `z` (`main.tex:127`): influence over `zoneTrajs z`
generated by the slots of `S` lying in `zoneSlots z`. -/
def MSTAInstance.zonalInfluence [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) (z : Zone) (S : Finset Slot) : ℝ :=
  influence inst.prob (inst.zoneTrajs z) (S ∩ inst.zoneSlots z)

/-- Total allocation cost `∑_{s ∈ S} c(s, t)` of assigning tag `t` to slot subset `S`. -/
def MSTAInstance.allocCost
    (inst : MSTAInstance Slot Tag Zone Traj) (t : Tag) (S : Finset Slot) : ℝ :=
  ∑ s ∈ S, inst.cost s t

/-- Slots in `zoneSlots z` form a subset of `inst.slots`. -/
theorem MSTAInstance.zoneSlots_subset [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) (z : Zone) :
    inst.zoneSlots z ⊆ inst.slots :=
  Finset.filter_subset _ _

/-- Membership in `zoneSlots z`. -/
theorem MSTAInstance.mem_zoneSlots [DecidableEq Zone]
    {inst : MSTAInstance Slot Tag Zone Traj} {z : Zone} {s : Slot} :
    s ∈ inst.zoneSlots z ↔ s ∈ inst.slots ∧ inst.zoneOf s = z :=
  Finset.mem_filter

/-- Distinct zones have disjoint slot sets. -/
theorem MSTAInstance.zoneSlots_disjoint [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) {z₁ z₂ : Zone} (hne : z₁ ≠ z₂) :
    Disjoint (inst.zoneSlots z₁) (inst.zoneSlots z₂) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  rw [MSTAInstance.mem_zoneSlots] at hs₁ hs₂
  exact hne (hs₁.2.symm.trans hs₂.2)

/-- The zonal slot sets partition `inst.slots`. -/
theorem MSTAInstance.biUnion_zoneSlots [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) :
    inst.zones.biUnion inst.zoneSlots = inst.slots := by
  ext s
  simp only [Finset.mem_biUnion, MSTAInstance.mem_zoneSlots]
  constructor
  · rintro ⟨_, _, hs, _⟩; exact hs
  · intro hs; exact ⟨inst.zoneOf s, inst.slot_zone_mem s hs, hs, rfl⟩

/-- Any subset `S ⊆ inst.slots` decomposes as the disjoint union of its zonal slices. -/
theorem MSTAInstance.biUnion_inter_zoneSlots [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) {S : Finset Slot} (hS : S ⊆ inst.slots) :
    inst.zones.biUnion (fun z ↦ S ∩ inst.zoneSlots z) = S := by
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_inter, MSTAInstance.mem_zoneSlots]
  constructor
  · rintro ⟨_, _, hsS, _, _⟩; exact hsS
  · intro hsS
    exact ⟨inst.zoneOf s, inst.slot_zone_mem s (hS hsS), hsS, hS hsS, rfl⟩

/-- Zonal influence of the empty slot set is zero. -/
@[simp]
theorem MSTAInstance.zonalInfluence_empty [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) (z : Zone) :
    inst.zonalInfluence z ∅ = 0 := by
  simp [MSTAInstance.zonalInfluence]

/-- Zonal influence is non-negative. -/
theorem MSTAInstance.zonalInfluence_nonneg [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) (z : Zone) (S : Finset Slot) :
    0 ≤ inst.zonalInfluence z S :=
  influence_nonneg inst.prob_nonneg inst.prob_le_one (inst.zoneTrajs z) (S ∩ inst.zoneSlots z)

/-- Zonal influence depends only on `S ∩ inst.zoneSlots z`. -/
theorem MSTAInstance.zonalInfluence_inter_zoneSlots [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) (z : Zone) (S : Finset Slot) :
    inst.zonalInfluence z (S ∩ inst.zoneSlots z) = inst.zonalInfluence z S := by
  simp [MSTAInstance.zonalInfluence]

/-- For a slot subset contained in zone `z`, zonal influence coincides with `influence` over
`inst.zoneTrajs z`. -/
theorem MSTAInstance.zonalInfluence_eq_influence_of_subset [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) {z : Zone} {S : Finset Slot}
    (hS : S ⊆ inst.zoneSlots z) :
    inst.zonalInfluence z S = influence inst.prob (inst.zoneTrajs z) S := by
  rw [MSTAInstance.zonalInfluence, Finset.inter_eq_left.mpr hS]

/-- Zonal influence of a single slot belonging to zone `z`. -/
theorem MSTAInstance.zonalInfluence_singleton_of_mem [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) {z : Zone} {s : Slot} (hs : s ∈ inst.zoneSlots z) :
    inst.zonalInfluence z {s} = ∑ τ ∈ inst.zoneTrajs z, inst.prob s τ := by
  rw [inst.zonalInfluence_eq_influence_of_subset (Finset.singleton_subset_iff.mpr hs),
    influence_singleton]

/-- Zonal influence vanishes on slot subsets disjoint from `inst.zoneSlots z`. -/
theorem MSTAInstance.zonalInfluence_eq_zero_of_disjoint [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) {z : Zone} {S : Finset Slot}
    (hdisj : Disjoint S (inst.zoneSlots z)) :
    inst.zonalInfluence z S = 0 := by
  rw [MSTAInstance.zonalInfluence, Finset.disjoint_iff_inter_eq_empty.mp hdisj, influence_empty]

/-- Zonal influence is monotone. -/
theorem MSTAInstance.zonalInfluence_monotone [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) (z : Zone) :
    Monotone (inst.zonalInfluence z) := by
  intro A B hAB
  exact influence_monotone inst.prob_nonneg inst.prob_le_one (inst.zoneTrajs z)
    (Finset.inter_subset_inter_right hAB)

/-- Zonal influence is submodular (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`). -/
theorem MSTAInstance.zonalInfluence_isSubmodular [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) (z : Zone) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (inst.zonalInfluence z) := by
  intro A B
  simp only [MSTAInstance.zonalInfluence]
  rw [Finset.union_inter_distrib_right, Finset.inter_inter_distrib_right]
  exact influence_isSubmodular inst.prob_nonneg inst.prob_le_one (inst.zoneTrajs z)
    (A ∩ inst.zoneSlots z) (B ∩ inst.zoneSlots z)

/-- Zonal influence is submodular (`TauCeti.IsSubmodular`). -/
theorem MSTAInstance.zonalInfluence_isSubmodular_tauceti [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) (z : Zone) :
    TauCeti.IsSubmodular (inst.zonalInfluence z) := by
  rw [TauCeti.isSubmodular_def]
  exact inst.zonalInfluence_isSubmodular z

/-- Empty slot allocation costs zero. -/
@[simp]
theorem MSTAInstance.allocCost_empty (inst : MSTAInstance Slot Tag Zone Traj) (t : Tag) :
    inst.allocCost t ∅ = 0 := by
  simp [MSTAInstance.allocCost]

/-- Allocation cost of a single slot `{s}` for tag `t`. -/
@[simp]
theorem MSTAInstance.allocCost_singleton (inst : MSTAInstance Slot Tag Zone Traj)
    (t : Tag) (s : Slot) :
    inst.allocCost t {s} = inst.cost s t := by
  simp [MSTAInstance.allocCost]

/-- Allocation cost of inserting a new slot `s ∉ S`. -/
theorem MSTAInstance.allocCost_insert [DecidableEq Slot]
    (inst : MSTAInstance Slot Tag Zone Traj) (t : Tag) {s : Slot} {S : Finset Slot}
    (hs : s ∉ S) :
    inst.allocCost t (insert s S) = inst.cost s t + inst.allocCost t S :=
  Finset.sum_insert hs

/-- Allocation cost of a filtered slot subset as an indicator sum. -/
theorem MSTAInstance.allocCost_filter (inst : MSTAInstance Slot Tag Zone Traj)
    (t : Tag) (S : Finset Slot) (p : Slot → Prop) [DecidablePred p] :
    inst.allocCost t (S.filter p) = ∑ s ∈ S, if p s then inst.cost s t else 0 :=
  Finset.sum_filter p (fun s ↦ inst.cost s t)

/-- Allocation cost of a pairwise disjoint indexed union of slot subsets. -/
theorem MSTAInstance.allocCost_biUnion {ι : Type*} [DecidableEq Slot]
    (inst : MSTAInstance Slot Tag Zone Traj) (t : Tag) (I : Finset ι) (f : ι → Finset Slot)
    (hdisj : (I : Set ι).PairwiseDisjoint f) :
    inst.allocCost t (I.biUnion f) = ∑ i ∈ I, inst.allocCost t (f i) :=
  Finset.sum_biUnion hdisj

/-- Allocation cost is non-negative. -/
theorem MSTAInstance.allocCost_nonneg (inst : MSTAInstance Slot Tag Zone Traj)
    (t : Tag) (S : Finset Slot) :
    0 ≤ inst.allocCost t S :=
  Finset.sum_nonneg fun s _ ↦ inst.cost_nonneg s t

/-- Allocation cost is additive on disjoint unions. -/
theorem MSTAInstance.allocCost_union_disjoint [DecidableEq Slot]
    (inst : MSTAInstance Slot Tag Zone Traj) (t : Tag) {A B : Finset Slot} (h : Disjoint A B) :
    inst.allocCost t (A ∪ B) = inst.allocCost t A + inst.allocCost t B :=
  Finset.sum_union h

/-- Allocation cost is monotone with respect to slot-set inclusion. -/
@[gcongr]
theorem MSTAInstance.allocCost_mono (inst : MSTAInstance Slot Tag Zone Traj)
    (t : Tag) {A B : Finset Slot} (hAB : A ⊆ B) :
    inst.allocCost t A ≤ inst.allocCost t B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun s _ _ ↦ inst.cost_nonneg s t

/-- Allocation cost decomposes additively across demographic zones. -/
theorem MSTAInstance.allocCost_eq_sum_zones [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) (t : Tag) {S : Finset Slot} (hS : S ⊆ inst.slots) :
    inst.allocCost t S = ∑ z ∈ inst.zones, inst.allocCost t (S ∩ inst.zoneSlots z) := by
  have hdisj : (inst.zones : Set Zone).PairwiseDisjoint (fun z ↦ S ∩ inst.zoneSlots z) := by
    intro z₁ _ z₂ _ hne
    exact (inst.zoneSlots_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
  calc
    inst.allocCost t S = inst.allocCost t (inst.zones.biUnion fun z ↦ S ∩ inst.zoneSlots z) := by
      rw [inst.biUnion_inter_zoneSlots hS]
    _ = ∑ z ∈ inst.zones, inst.allocCost t (S ∩ inst.zoneSlots z) :=
      Finset.sum_biUnion hdisj

/-- A feasible allocation for an MSTA instance (`main.tex:141-150`): a subset `handled ⊆ inst.tags`
of handled tags and pairwise disjoint slot subsets `assigned t ⊆ inst.slots` meeting every zonal
influence demand and respecting the total advertiser budget `inst.budget`. -/
@[ext]
structure MSTAAllocation [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) where
  /-- The subset of handled tags. -/
  handled : Finset Tag
  /-- For each tag `t`, the subset `p_t` of billboard slots assigned to `t`. -/
  assigned : Tag → Finset Slot
  /-- Every handled tag belongs to `inst.tags`. -/
  handled_subset : handled ⊆ inst.tags
  /-- Every slot assigned to a handled tag belongs to `inst.slots`. -/
  assigned_subset : ∀ t ∈ handled, assigned t ⊆ inst.slots
  /-- Unhandled tags receive no slots. -/
  assigned_empty_of_not_mem : ∀ t, t ∉ handled → assigned t = ∅
  /-- At most one handled tag may be allocated to any slot (`main.tex:141`). -/
  pairwise_disjoint : (handled : Set Tag).PairwiseDisjoint assigned
  /-- Every handled tag meets its influence demand in every zone (`main.tex:132, 141`). -/
  zonal_satisfied :
    ∀ t ∈ handled, ∀ z ∈ inst.zones, inst.demand t z ≤ inst.zonalInfluence z (assigned t)
  /-- Total allocation cost does not exceed the budget `B` (`main.tex:131, 142`). -/
  budget_satisfied : (∑ t ∈ handled, inst.allocCost t (assigned t)) ≤ inst.budget

/-- Total cost of a feasible MSTA allocation. -/
def MSTAAllocation.totalCost [DecidableEq Slot] [DecidableEq Zone]
    {inst : MSTAInstance Slot Tag Zone Traj} (A : MSTAAllocation inst) : ℝ :=
  ∑ t ∈ A.handled, inst.allocCost t (A.assigned t)

/-- Total cost of a feasible allocation is non-negative. -/
theorem MSTAAllocation.totalCost_nonneg [DecidableEq Slot] [DecidableEq Zone]
    {inst : MSTAInstance Slot Tag Zone Traj} (A : MSTAAllocation inst) :
    0 ≤ A.totalCost :=
  Finset.sum_nonneg fun t _ ↦ inst.allocCost_nonneg t (A.assigned t)

/-- Total cost of a feasible allocation does not exceed the budget. -/
theorem MSTAAllocation.totalCost_le_budget [DecidableEq Slot] [DecidableEq Zone]
    {inst : MSTAInstance Slot Tag Zone Traj} (A : MSTAAllocation inst) :
    A.totalCost ≤ inst.budget :=
  A.budget_satisfied

/-- The empty allocation handling zero tags is always feasible. -/
def emptyAllocation [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) : MSTAAllocation inst where
  handled := ∅
  assigned := fun _ ↦ ∅
  handled_subset := Finset.empty_subset _
  assigned_subset := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  assigned_empty_of_not_mem := fun _ _ ↦ rfl
  pairwise_disjoint := by simp
  zonal_satisfied := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  budget_satisfied := by simpa using inst.budget_nonneg

/-- The number of handled tags in any feasible allocation is at most `|inst.tags|`. -/
theorem MSTAAllocation.card_handled_le_tags [DecidableEq Slot] [DecidableEq Zone]
    {inst : MSTAInstance Slot Tag Zone Traj} (A : MSTAAllocation inst) :
    A.handled.card ≤ inst.tags.card :=
  Finset.card_le_card A.handled_subset

/-- The optimal (maximum) number of handled tags achievable by any feasible MSTA allocation. -/
noncomputable def optHandledCount [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) : ℕ :=
  sSup { n : ℕ | ∃ A : MSTAAllocation inst, A.handled.card = n }

private lemma bddAbove_handledCards [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) :
    BddAbove { n : ℕ | ∃ A : MSTAAllocation inst, A.handled.card = n } :=
  ⟨inst.tags.card, by rintro n ⟨A, rfl⟩; exact A.card_handled_le_tags⟩

private lemma nonempty_handledCards [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) :
    { n : ℕ | ∃ A : MSTAAllocation inst, A.handled.card = n }.Nonempty :=
  ⟨0, emptyAllocation inst, rfl⟩

/-- Every feasible allocation handles at most `optHandledCount inst` tags. -/
theorem card_le_optHandledCount [DecidableEq Slot] [DecidableEq Zone]
    {inst : MSTAInstance Slot Tag Zone Traj} (A : MSTAAllocation inst) :
    A.handled.card ≤ optHandledCount inst :=
  le_csSup (bddAbove_handledCards inst) ⟨A, rfl⟩

/-- `optHandledCount inst` is bounded above by the total number of tags. -/
theorem optHandledCount_le_tags [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) :
    optHandledCount inst ≤ inst.tags.card :=
  csSup_le (nonempty_handledCards inst) (by rintro n ⟨A, rfl⟩; exact A.card_handled_le_tags)

/-- Every MSTA instance admits a feasible allocation attaining `optHandledCount inst`. -/
theorem exists_optAllocation [DecidableEq Slot] [DecidableEq Zone]
    (inst : MSTAInstance Slot Tag Zone Traj) :
    ∃ A : MSTAAllocation inst, A.handled.card = optHandledCount inst :=
  Nat.sSup_mem (nonempty_handledCards inst) (bddAbove_handledCards inst)

/-- Characterization of upper bounds on `optHandledCount inst`. -/
theorem optHandledCount_le_iff [DecidableEq Slot] [DecidableEq Zone]
    {inst : MSTAInstance Slot Tag Zone Traj} {k : ℕ} :
    optHandledCount inst ≤ k ↔ ∀ A : MSTAAllocation inst, A.handled.card ≤ k := by
  constructor
  · intro h A
    exact (card_le_optHandledCount A).trans h
  · intro h
    obtain ⟨A, hA⟩ := exists_optAllocation inst
    exact hA ▸ h A

/-- Characterization of lower bounds on `optHandledCount inst`. -/
theorem le_optHandledCount_iff [DecidableEq Slot] [DecidableEq Zone]
    {inst : MSTAInstance Slot Tag Zone Traj} {k : ℕ} :
    k ≤ optHandledCount inst ↔ ∃ A : MSTAAllocation inst, k ≤ A.handled.card := by
  constructor
  · intro h
    obtain ⟨A, hA⟩ := exists_optAllocation inst
    exact ⟨A, hA ▸ h⟩
  · rintro ⟨A, hA⟩
    exact hA.trans (card_le_optHandledCount A)

end MSTAAPI

end Papers.arxiv_2409_09623
