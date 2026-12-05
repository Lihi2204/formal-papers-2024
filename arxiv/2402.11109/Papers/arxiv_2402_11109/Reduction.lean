module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2402_11109.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Machine-Type Reductions and Power-of-Two Normalization (Section 3.1)

This module formalizes Section 3.1 of *Online Flexible Busy Time Scheduling on Heterogeneous
Machines* (`arXiv:2402.11109`):

- Proposition `prop: cost-ratios` (`scaledCost`, `pow2Exp`, `prop_cost_ratios`): scaling by
  `1 / c_0` and rounding machine costs up to powers of 2 loses at most a factor of 2 in the
  competitive ratio.
- Assumption `assm: cost-ratios` and the virtual power-of-2 machine reduction
  (`MachineSpec.toPow2Spec`, `OnlineAlgorithm.liftFromPow2`): any `α`-competitive online
  algorithm on `Pow2MachineSpec` lifts online to a `2 * α`-competitive online algorithm on any
  `MachineSpec`.
- Proposition `prop: cost-per-person` (`prop_cost_per_person`): under power-of-2 costs `c_k = 2^k`,
  any type `k + 1` with `c_k / B_k < c_{k+1} / B_{k+1}` can be replaced by two type-`k` machines
  without increasing schedule cost.
- Proposition `prop:UB-K` (`prop_UB_K_le_log_add_one`, `prop_UB_K_relevant_le_clog_add_one`,
  plus compiling counterexamples `prop_UB_K_literal_counterexample` and
  `prop_UB_K_above_n_relevant_counterexample` documenting the exact `+1` / `B_k > n` boundary
  behavior noted in `README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2402_11109

/-! ### Proposition `prop: cost-ratios` -/

section CostRatios

/-- Cost of machine type `k` scaled by `1 / c_0`. -/
noncomputable def scaledCost (M : MachineSpec) (k : Fin M.numTypes) : ℝ :=
  M.cost k / M.cost M.typeZero

/-- `scaledCost M M.typeZero = 1`. -/
@[simp]
theorem scaledCost_typeZero (M : MachineSpec) : scaledCost M M.typeZero = 1 :=
  div_self (ne_of_gt (M.cost_pos M.typeZero))

/-- `1 ≤ scaledCost M k` for every machine type `k`. -/
theorem one_le_scaledCost (M : MachineSpec) (k : Fin M.numTypes) : 1 ≤ scaledCost M k := by
  unfold scaledCost
  rw [one_le_div (M.cost_pos M.typeZero)]
  exact M.cost_typeZero_le k

/-- Smallest exponent `p ∈ ℕ` such that `scaledCost M k ≤ 2 ^ p`. -/
noncomputable def pow2Exp (M : MachineSpec) (k : Fin M.numTypes) : ℕ :=
  Nat.clog 2 ⌈scaledCost M k⌉₊

/-- Rounded power-of-2 cost `c'_k = 2 ^ (pow2Exp M k)`. -/
noncomputable def roundedCost (M : MachineSpec) (k : Fin M.numTypes) : ℝ :=
  (2 : ℝ) ^ (pow2Exp M k)

/-- `pow2Exp M M.typeZero = 0`. -/
@[simp]
theorem pow2Exp_typeZero (M : MachineSpec) : pow2Exp M M.typeZero = 0 := by
  simp [pow2Exp]

/-- `roundedCost M M.typeZero = 1`. -/
@[simp]
theorem roundedCost_typeZero (M : MachineSpec) : roundedCost M M.typeZero = 1 := by
  simp [roundedCost]

/-- `scaledCost M k ≤ 2 ^ (pow2Exp M k) ≤ 2 * scaledCost M k`. -/
theorem scaledCost_le_roundedCost_and_le_two_mul (M : MachineSpec) (k : Fin M.numTypes) :
    scaledCost M k ≤ roundedCost M k ∧ roundedCost M k ≤ 2 * scaledCost M k := by
  have h1 : 1 ≤ scaledCost M k := one_le_scaledCost M k
  have hceil_ge : 1 ≤ ⌈scaledCost M k⌉₊ := Nat.one_le_iff_ne_zero.mpr <| by
    intro h0
    have : scaledCost M k ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith
  constructor
  · unfold roundedCost pow2Exp
    have hle : (⌈scaledCost M k⌉₊ : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 ⌈scaledCost M k⌉₊ := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) ⌈scaledCost M k⌉₊
    exact le_trans (Nat.le_ceil _) hle
  · unfold roundedCost pow2Exp
    rcases Nat.eq_or_lt_of_le hceil_ge with hce1 | hce_gt
    · rw [← hce1]
      simp only [Nat.clog_one_right, pow_zero]
      linarith
    · have hpos_p : 0 < Nat.clog 2 ⌈scaledCost M k⌉₊ :=
        Nat.clog_pos (by omega : 1 < 2) hce_gt
      have hpred_lt : 2 ^ (Nat.clog 2 ⌈scaledCost M k⌉₊ - 1) < ⌈scaledCost M k⌉₊ :=
        Nat.pow_pred_clog_lt_self (b := 2) hce_gt
      have hreal_lt : ((2 ^ (Nat.clog 2 ⌈scaledCost M k⌉₊ - 1) : ℕ) : ℝ) < scaledCost M k := by
        by_contra hge
        push Not at hge
        have hcle : ⌈scaledCost M k⌉₊ ≤ 2 ^ (Nat.clog 2 ⌈scaledCost M k⌉₊ - 1) :=
          Nat.ceil_le.mpr hge
        omega
      have hpow : (2 : ℝ) ^ Nat.clog 2 ⌈scaledCost M k⌉₊ =
          2 * ((2 ^ (Nat.clog 2 ⌈scaledCost M k⌉₊ - 1) : ℕ) : ℝ) := by
        push_cast
        rw [← pow_succ', Nat.sub_add_cancel hpos_p]
      linarith

/-- Any schedule's rounded power-of-2 cost lies between `1 / c_0` and `2 / c_0` times its
original cost. -/
theorem scheduleCost_roundedCost_bounds {ι : Type*} (M : MachineSpec)
    (S : List (Batch ι (Fin M.numTypes))) :
    scheduleCost M.cost S ≤ M.cost M.typeZero * scheduleCost (roundedCost M) S ∧
    M.cost M.typeZero * scheduleCost (roundedCost M) S ≤ 2 * scheduleCost M.cost S := by
  have hc0 : 0 < M.cost M.typeZero := M.cost_pos M.typeZero
  induction S with
  | nil => simp
  | cons X tl ih =>
    obtain ⟨h1, h2⟩ := scaledCost_le_roundedCost_and_le_two_mul M X.machineType
    have h1' : M.cost X.machineType ≤ M.cost M.typeZero * roundedCost M X.machineType := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hc0)
      rwa [scaledCost, mul_div_cancel₀ _ (ne_of_gt hc0)] at this
    have h2' : M.cost M.typeZero * roundedCost M X.machineType ≤ 2 * M.cost X.machineType := by
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt hc0)
      rw [scaledCost, mul_left_comm, mul_div_cancel₀ _ (ne_of_gt hc0)] at this
      exact this
    simp only [scheduleCost_cons, mul_add]
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- Proposition `prop: cost-ratios`: rounding scaled costs up to powers of 2 satisfies
`c_0 = 1`, `c'_k = 2 ^ p_k`, and every schedule's rounded cost lies between `1/c_0` and `2/c_0`
times its original cost, so an `α`-competitive algorithm under rounded costs is `2α`-competitive
under the original costs. -/
theorem prop_cost_ratios (M : MachineSpec) :
    roundedCost M M.typeZero = 1 ∧
    (∀ k, ∃ p : ℕ, roundedCost M k = (2 : ℝ) ^ p) ∧
    (∀ (S : List (Batch ℕ (Fin M.numTypes))),
      scheduleCost M.cost S ≤ M.cost M.typeZero * scheduleCost (roundedCost M) S ∧
      M.cost M.typeZero * scheduleCost (roundedCost M) S ≤ 2 * scheduleCost M.cost S) ∧
    ∀ {A : OnlineAlgorithm (Fin M.numTypes)} {P : (ℕ → Job) → Finset ℕ → Prop} {α : ℝ},
      0 ≤ α →
      A.IsCompetitiveOn M.capacity (roundedCost M) P α →
      A.IsCompetitiveOn M.capacity M.cost P (2 * α) := by
  refine ⟨roundedCost_typeZero M, fun k ↦ ⟨pow2Exp M k, rfl⟩,
    fun S ↦ scheduleCost_roundedCost_bounds M S, ?_⟩
  intro A P α hα hcomp
  rw [OnlineAlgorithm.isCompetitiveOn_iff] at hcomp ⊢
  intro job J hP
  obtain ⟨hval, hcost⟩ := hcomp job J hP
  refine ⟨hval, ?_⟩
  have hc0 : 0 < M.cost M.typeZero := M.cost_pos M.typeZero
  have hrc_nonneg : ∀ k, 0 ≤ roundedCost M k := fun k ↦ by unfold roundedCost; positivity
  have hopt_le : M.cost M.typeZero * optCost M.capacity (roundedCost M) job J ≤
      2 * optCost M.capacity M.cost job J := by
    have h1 : optCost M.capacity (roundedCost M) job J ≤
        (2 / M.cost M.typeZero) * optCost M.capacity M.cost job J := by
      have hle_all : ∀ S : List (Batch ℕ (Fin M.numTypes)), IsValidSchedule M.capacity job J S →
          (M.cost M.typeZero / 2) * optCost M.capacity (roundedCost M) job J ≤
            scheduleCost M.cost S := by
        intro S hS
        have hS1 := optCost_le hrc_nonneg hS
        have hS2 := (scheduleCost_roundedCost_bounds M S).2
        have hmul : M.cost M.typeZero * optCost M.capacity (roundedCost M) job J ≤
            2 * scheduleCost M.cost S :=
          le_trans (mul_le_mul_of_nonneg_left hS1 (le_of_lt hc0)) hS2
        linarith
      have hopt := le_optCost M.typeZero (M.capacity_pos M.typeZero) hle_all
      have := mul_le_mul_of_nonneg_left hopt (by positivity : (0 : ℝ) ≤ 2 / M.cost M.typeZero)
      have hcancel : (2 / M.cost M.typeZero) * (M.cost M.typeZero / 2) = 1 := by
        field_simp [ne_of_gt hc0]
      linarith [show (2 / M.cost M.typeZero) *
          ((M.cost M.typeZero / 2) * optCost M.capacity (roundedCost M) job J) =
          optCost M.capacity (roundedCost M) job J by rw [← mul_assoc, hcancel, one_mul]]
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hc0)
    have hcancel : M.cost M.typeZero * (2 / M.cost M.typeZero) = 2 := by
      field_simp [ne_of_gt hc0]
    rwa [← mul_assoc, hcancel] at hmul
  calc
    scheduleCost M.cost (A.run job J)
        ≤ M.cost M.typeZero * scheduleCost (roundedCost M) (A.run job J) :=
          (scheduleCost_roundedCost_bounds M _).1
    _ ≤ M.cost M.typeZero * (α * optCost M.capacity (roundedCost M) job J) :=
          mul_le_mul_of_nonneg_left hcost (le_of_lt hc0)
    _ = α * (M.cost M.typeZero * optCost M.capacity (roundedCost M) job J) := by ring
    _ ≤ α * (2 * optCost M.capacity M.cost job J) := mul_le_mul_of_nonneg_left hopt_le hα
    _ = 2 * α * optCost M.capacity M.cost job J := by ring

end CostRatios

/-! ### Virtual `Pow2MachineSpec` Construction & Online Lifting -/

section VirtualPow2

/-- Maximum capacity among original machine types whose rounded exponent equals `p`
(returning `0` if no original type has exponent `p`). -/
noncomputable def maxOrigCapAtPow (M : MachineSpec) (p : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin M.numTypes ↦ pow2Exp M k = p).sup M.capacity

/-- If `pow2Exp M k = p`, then `M.capacity k ≤ maxOrigCapAtPow M p`. -/
theorem capacity_le_maxOrigCapAtPow (M : MachineSpec) (k : Fin M.numTypes) :
    M.capacity k ≤ maxOrigCapAtPow M (pow2Exp M k) :=
  Finset.le_sup (f := M.capacity) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩)

/-- Whenever `0 < maxOrigCapAtPow M p`, there exists an original machine type `k` with
`pow2Exp M k = p` and `M.capacity k = maxOrigCapAtPow M p`. -/
theorem exists_orig_eq_maxOrigCapAtPow (M : MachineSpec) {p : ℕ}
    (hpos : 0 < maxOrigCapAtPow M p) :
    ∃ k : Fin M.numTypes, pow2Exp M k = p ∧ M.capacity k = maxOrigCapAtPow M p := by
  set s := Finset.univ.filter fun k : Fin M.numTypes ↦ pow2Exp M k = p
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [maxOrigCapAtPow, s, hemp] at hpos
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup s hne M.capacity
  exact ⟨k, (Finset.mem_filter.mp hk).2, hkeq.symm⟩

/-- Virtual capacity sequence `B'_p` for `p ∈ ℕ`:
`B'_0 = maxOrigCapAtPow M 0`, `B'_{p+1} = max (2 * B'_p) (maxOrigCapAtPow M (p + 1))`. -/
noncomputable def virtualCap (M : MachineSpec) : ℕ → ℕ
  | 0 => maxOrigCapAtPow M 0
  | p + 1 => max (2 * virtualCap M p) (maxOrigCapAtPow M (p + 1))

theorem virtualCap_pos (M : MachineSpec) : ∀ p, 1 ≤ virtualCap M p
  | 0 => by
    have h0 := capacity_le_maxOrigCapAtPow M M.typeZero
    rw [pow2Exp_typeZero] at h0
    exact le_trans (M.capacity_pos M.typeZero) h0
  | p + 1 => by
    rw [virtualCap]
    exact le_trans (by have := virtualCap_pos M p; omega) (le_max_left _ _)

theorem capacity_le_virtualCap (M : MachineSpec) (k : Fin M.numTypes) :
    M.capacity k ≤ virtualCap M (pow2Exp M k) := by
  have h := capacity_le_maxOrigCapAtPow M k
  cases hp : pow2Exp M k with
  | zero => simpa [virtualCap, hp] using h
  | succ p =>
    rw [hp] at h
    exact le_trans h (le_max_right _ _)

/-- Normalized `Pow2MachineSpec` associated with any heterogeneous `MachineSpec` (combining
Proposition `prop: cost-ratios`, Assumption `assm: cost-ratios`, and
Proposition `prop: cost-per-person`). -/
noncomputable def MachineSpec.toPow2Spec (M : MachineSpec) : Pow2MachineSpec where
  capacity := virtualCap M
  capacity_pos := virtualCap_pos M
  two_mul_capacity_le p := le_max_left (2 * virtualCap M p) (maxOrigCapAtPow M (p + 1))

/-- Realization of virtual machine type `p` as a finite multiset (list) of original machine types
whose total capacity equals `virtualCap M p` and whose total original cost is at most
`M.cost M.typeZero * 2 ^ p`. -/
noncomputable def virtualPlan (M : MachineSpec) : ℕ → List (Fin M.numTypes)
  | 0 =>
    let hpos : 0 < maxOrigCapAtPow M 0 := virtualCap_pos M 0
    [(exists_orig_eq_maxOrigCapAtPow M hpos).choose]
  | p + 1 =>
    if h : 2 * virtualCap M p < maxOrigCapAtPow M (p + 1) then
      let hpos : 0 < maxOrigCapAtPow M (p + 1) := by
        have := virtualCap_pos M p; omega
      [(exists_orig_eq_maxOrigCapAtPow M hpos).choose]
    else
      virtualPlan M p ++ virtualPlan M p

/-- `virtualPlan M p` has total capacity equal to `virtualCap M p` and total original cost at most
`M.cost M.typeZero * 2 ^ p`. -/
theorem virtualPlan_spec (M : MachineSpec) :
    ∀ p,
      ((virtualPlan M p).map M.capacity).sum = virtualCap M p ∧
      ((virtualPlan M p).map M.cost).sum ≤ M.cost M.typeZero * Pow2MachineSpec.cost p
  | 0 => by
    have hpos : 0 < maxOrigCapAtPow M 0 := virtualCap_pos M 0
    have hch := (exists_orig_eq_maxOrigCapAtPow M hpos).choose_spec
    have hle := (scaledCost_le_roundedCost_and_le_two_mul M
      (exists_orig_eq_maxOrigCapAtPow M hpos).choose).1
    have hc0 : 0 < M.cost M.typeZero := M.cost_pos M.typeZero
    refine ⟨by simp [virtualPlan, virtualCap, hch.2], ?_⟩
    simp only [virtualPlan, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Pow2MachineSpec.cost_zero, mul_one]
    have hrc : roundedCost M (exists_orig_eq_maxOrigCapAtPow M hpos).choose = 1 := by
      simp [roundedCost, hch.1]
    rw [hrc, scaledCost, div_le_one hc0] at hle
    exact hle
  | p + 1 => by
    obtain ⟨ih_cap, ih_cost⟩ := virtualPlan_spec M p
    simp only [virtualPlan]
    split_ifs with hlt
    · have hpos : 0 < maxOrigCapAtPow M (p + 1) := by have := virtualCap_pos M p; omega
      have hch := (exists_orig_eq_maxOrigCapAtPow M hpos).choose_spec
      have hle := (scaledCost_le_roundedCost_and_le_two_mul M
        (exists_orig_eq_maxOrigCapAtPow M hpos).choose).1
      have hc0 : 0 < M.cost M.typeZero := M.cost_pos M.typeZero
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, virtualCap,
          hch.2]
        exact (max_eq_right (le_of_lt hlt)).symm
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hrc : roundedCost M (exists_orig_eq_maxOrigCapAtPow M hpos).choose =
            Pow2MachineSpec.cost (p + 1) := by
          simp [roundedCost, Pow2MachineSpec.cost_eq_pow, hch.1]
        rw [hrc, scaledCost, div_le_iff₀ hc0] at hle
        linarith
    · push Not at hlt
      refine ⟨?_, ?_⟩
      · simp only [List.map_append, List.sum_append, ih_cap, virtualCap]
        rw [max_eq_left hlt]
        omega
      · simp only [List.map_append, List.sum_append, Pow2MachineSpec.cost_succ] at ih_cost ⊢
        linarith

/-- Single original machine type realizing virtual type `p` (via `virtualOrigCount M p` copies). -/
noncomputable def MachineSpec.virtualOrigType (M : MachineSpec) : ℕ → Fin M.numTypes
  | 0 => (exists_orig_eq_maxOrigCapAtPow M (virtualCap_pos M 0)).choose
  | p + 1 =>
    if h : 2 * virtualCap M p < maxOrigCapAtPow M (p + 1) then
      (exists_orig_eq_maxOrigCapAtPow M (lt_of_le_of_lt (Nat.zero_le _) h)).choose
    else
      M.virtualOrigType p

/-- Number of copies of `M.virtualOrigType p` needed to realize `M.toPow2Spec.capacity p`. -/
noncomputable def MachineSpec.virtualOrigCount (M : MachineSpec) : ℕ → ℕ
  | 0 => 1
  | p + 1 =>
    if 2 * virtualCap M p < maxOrigCapAtPow M (p + 1) then 1
    else 2 * M.virtualOrigCount p

private theorem virtualPlan_eq_replicate (M : MachineSpec) :
    ∀ p, virtualPlan M p = List.replicate (M.virtualOrigCount p) (M.virtualOrigType p)
  | 0 => rfl
  | p + 1 => by
    simp only [virtualPlan, MachineSpec.virtualOrigCount, MachineSpec.virtualOrigType]
    split_ifs
    · rfl
    · rw [virtualPlan_eq_replicate M p, ← List.replicate_add, two_mul]

/-- `M.virtualOrigCount p` copies of `M.virtualOrigType p` match `M.toPow2Spec.capacity p` with
total original cost at most `M.cost M.typeZero * 2 ^ p`. -/
theorem MachineSpec.virtualOrig_spec (M : MachineSpec) (p : ℕ) :
    M.virtualOrigCount p * M.capacity (M.virtualOrigType p) = M.toPow2Spec.capacity p ∧
    (M.virtualOrigCount p : ℝ) * M.cost (M.virtualOrigType p) ≤
      M.cost M.typeZero * Pow2MachineSpec.cost p := by
  have h := virtualPlan_spec M p
  rw [virtualPlan_eq_replicate M p, List.map_replicate, List.map_replicate,
    List.sum_replicate, List.sum_replicate, smul_eq_mul, nsmul_eq_mul] at h
  exact h

/-- Split a job list across a list of original machine types at execution time `τ`. -/
def packAlongPlan (M : MachineSpec) (τ : ℕ) :
    List (Fin M.numTypes) → List ℕ → List (Batch ℕ (Fin M.numTypes))
  | [], _ => []
  | k :: ks, l =>
    ⟨(l.take (M.capacity k)).toFinset, k, τ⟩ :: packAlongPlan M τ ks (l.drop (M.capacity k))

private theorem packAlongPlan_spec (M : MachineSpec) {job : ℕ → Job} (τ : ℕ) :
    ∀ (plan : List (Fin M.numTypes)) (l : List ℕ),
      l.Nodup → l.length ≤ (plan.map M.capacity).sum →
      (∀ j ∈ l, (job j).release ≤ τ ∧ τ ≤ (job j).deadline) →
      IsValidSchedule M.capacity job l.toFinset (packAlongPlan M τ plan l) ∧
      scheduleCost M.cost (packAlongPlan M τ plan l) = (plan.map M.cost).sum
  | [], l, _, hlen, _ => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (by simpa using hlen))
    subst hl
    exact ⟨by simpa [packAlongPlan] using isValidSchedule_empty M.capacity job,
      by simp [packAlongPlan]⟩
  | k :: ks, l, hnd, hlen, hwin => by
    let cap := M.capacity k
    have hlen_drop : (l.drop cap).length ≤ (ks.map M.capacity).sum := by
      simp only [List.length_drop, List.map_cons, List.sum_cons] at hlen ⊢
      omega
    have hnd_drop : (l.drop cap).Nodup := hnd.sublist (List.drop_sublist cap l)
    have hwin_drop : ∀ j ∈ l.drop cap, (job j).release ≤ τ ∧ τ ≤ (job j).deadline :=
      fun j hj ↦ hwin j (List.mem_of_mem_drop hj)
    obtain ⟨ih_val, ih_cost⟩ := packAlongPlan_spec M τ ks (l.drop cap) hnd_drop hlen_drop hwin_drop
    have hdisj_td : Disjoint (l.take cap).toFinset (l.drop cap).toFinset := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [List.mem_toFinset] at hj1 hj2
      have hnd' : (l.take cap ++ l.drop cap).Nodup := by simpa [List.take_append_drop] using hnd
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 j hj1 j hj2 rfl
    have hhead : IsValidSchedule M.capacity job (l.take cap).toFinset
        [⟨(l.take cap).toFinset, k, τ⟩] := by
      refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
      · intro X hX; simp only [List.mem_singleton] at hX; subst hX; exact Finset.Subset.refl _
      · intro X hX; simp only [List.mem_singleton] at hX; subst hX
        exact le_trans (List.toFinset_card_le _) (List.length_take_le cap l)
      · intro X hX j hj; simp only [List.mem_singleton] at hX; subst hX
        exact hwin j (List.mem_of_mem_take (List.mem_toFinset.mp hj))
      · intro j hj; exact ⟨_, List.mem_singleton_self _, hj⟩
    have hunion : (l.take cap).toFinset ∪ (l.drop cap).toFinset = l.toFinset := by
      rw [← List.toFinset_append, List.take_append_drop]
    refine ⟨?_, ?_⟩
    · rw [packAlongPlan, ← hunion]
      exact hhead.append ih_val hdisj_td
    · rw [packAlongPlan, scheduleCost_cons, List.map_cons, List.sum_cons]
      exact congrArg (M.cost k + ·) ih_cost

private theorem mem_foldr_batch_union_iff {ι κ : Type*} [DecidableEq ι]
    (L : List (Batch ι κ)) (j : ι) :
    j ∈ L.foldr (fun X acc ↦ X.jobs ∪ acc) ∅ ↔ ∃ X ∈ L, j ∈ X.jobs := by
  induction L with
  | nil => simp
  | cons X tl ih => simp [ih]

/-- Translate a single virtual batch `X` (of virtual type `p : ℕ`) online into original batches
at the same execution time `X.time`. -/
noncomputable def MachineSpec.translateBatch (M : MachineSpec) (X : Batch ℕ ℕ) :
    List (Batch ℕ (Fin M.numTypes)) :=
  packAlongPlan M X.time (virtualPlan M X.machineType) (X.jobs.sort (· ≤ ·))

/-- Translating a valid schedule for `M.toPow2Spec` batch-by-batch yields a valid schedule for `M`
with original cost at most `M.cost M.typeZero` times the virtual cost. -/
theorem MachineSpec.translateSchedule_spec (M : MachineSpec) {job : ℕ → Job} {J : Finset ℕ}
    {S : List (Batch ℕ ℕ)} (hS : IsValidSchedule M.toPow2Spec.capacity job J S) :
    IsValidSchedule M.capacity job J (S.flatMap M.translateBatch) ∧
    scheduleCost M.cost (S.flatMap M.translateBatch) ≤
      M.cost M.typeZero * scheduleCost Pow2MachineSpec.cost S := by
  have haux : ∀ (L : List (Batch ℕ ℕ)),
      (∀ X ∈ L, X.jobs.card ≤ virtualCap M X.machineType) →
      (∀ X ∈ L, ∀ j ∈ X.jobs, (job j).release ≤ X.time ∧ X.time ≤ (job j).deadline) →
      L.Pairwise (fun X Y ↦ Disjoint X.jobs Y.jobs) →
      IsValidSchedule M.capacity job (L.foldr (fun X acc ↦ X.jobs ∪ acc) ∅)
          (L.flatMap M.translateBatch) ∧
      scheduleCost M.cost (L.flatMap M.translateBatch) ≤
        M.cost M.typeZero * scheduleCost Pow2MachineSpec.cost L := by
    intro L
    induction L with
    | nil =>
      intro _ _ _
      exact ⟨isValidSchedule_empty M.capacity job, by simp⟩
    | cons X tl ih =>
      intro hcard hwin hpw
      rw [List.pairwise_cons] at hpw
      obtain ⟨ih_val, ih_cost⟩ := ih
        (fun Y hY ↦ hcard Y (List.mem_cons_of_mem X hY))
        (fun Y hY ↦ hwin Y (List.mem_cons_of_mem X hY))
        hpw.2
      have hplan := virtualPlan_spec M X.machineType
      have hnd : (X.jobs.sort (· ≤ ·)).Nodup := Finset.sort_nodup X.jobs (· ≤ ·)
      have hlen : (X.jobs.sort (· ≤ ·)).length ≤
          ((virtualPlan M X.machineType).map M.capacity).sum := by
        rw [Finset.length_sort, hplan.1]
        exact hcard X List.mem_cons_self
      have hwinX : ∀ j ∈ X.jobs.sort (· ≤ ·),
          (job j).release ≤ X.time ∧ X.time ≤ (job j).deadline :=
        fun j hj ↦ hwin X List.mem_cons_self j ((Finset.mem_sort (· ≤ ·)).mp hj)
      obtain ⟨hX_val, hX_cost⟩ := packAlongPlan_spec M X.time (virtualPlan M X.machineType)
        (X.jobs.sort (· ≤ ·)) hnd hlen hwinX
      have hto : (X.jobs.sort (· ≤ ·)).toFinset = X.jobs := by ext j; simp
      rw [hto] at hX_val
      change IsValidSchedule M.capacity job X.jobs (M.translateBatch X) at hX_val
      have hdisj : Disjoint X.jobs (tl.foldr (fun Y acc ↦ Y.jobs ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro j hjX hjtl
        obtain ⟨Y, hY, hjY⟩ := (mem_foldr_batch_union_iff tl j).mp hjtl
        exact Finset.disjoint_left.mp (hpw.1 Y hY) hjX hjY
      refine ⟨?_, ?_⟩
      · simpa only [List.flatMap_cons, List.foldr_cons] using hX_val.append ih_val hdisj
      · simp only [List.flatMap_cons, scheduleCost_append, scheduleCost_cons, mul_add]
        have hXc : scheduleCost M.cost (M.translateBatch X) ≤
            M.cost M.typeZero * Pow2MachineSpec.cost X.machineType := by
          rw [MachineSpec.translateBatch, hX_cost]
          exact hplan.2
        linarith
  have hfold_eq : S.foldr (fun X acc ↦ X.jobs ∪ acc) ∅ = J := by
    ext j
    rw [mem_foldr_batch_union_iff]
    exact ⟨fun ⟨X, hX, hjX⟩ ↦ hS.subset X hX hjX, fun hj ↦ hS.covers j hj⟩
  have hres := haux S hS.card_le hS.in_window hS.pairwise_disjoint
  rw [hfold_eq] at hres
  exact hres

private theorem packAlongPlan_time (M : MachineSpec) (τ : ℕ) :
    ∀ (plan : List (Fin M.numTypes)) (l : List ℕ),
      ∀ Y ∈ packAlongPlan M τ plan l, Y.time = τ
  | [], _, _, hY => by simp [packAlongPlan] at hY
  | k :: rest, l, Y, hY => by
    simp only [packAlongPlan, List.mem_cons] at hY
    rcases hY with rfl | hrest
    · rfl
    · exact packAlongPlan_time M τ rest (l.drop (M.capacity k)) Y hrest

/-- Lift any deterministic online algorithm `A` for `M.toPow2Spec` to a deterministic online
algorithm for `M` by translating each emitted virtual batch online via `M.translateBatch`. -/
@[expose]
noncomputable def OnlineAlgorithm.liftFromPow2 (M : MachineSpec) (A : OnlineAlgorithm ℕ) :
    OnlineAlgorithm (Fin M.numTypes) where
  State := A.State
  init := A.init
  step st τ arrivals :=
    let (st', bs) := A.step st τ arrivals
    (st', bs.flatMap M.translateBatch)
  time_eq st τ arrivals Y hY := by
    dsimp only at hY
    rcases List.mem_flatMap.mp hY with ⟨X, hX, hYX⟩
    exact (packAlongPlan_time M X.time _ _ Y hYX).trans (A.time_eq st τ arrivals X hX)

theorem OnlineAlgorithm.liftFromPow2_runUntilState (M : MachineSpec) (A : OnlineAlgorithm ℕ)
    (arrivals : ℕ → Finset (ℕ × ℕ)) :
    ∀ T, (A.liftFromPow2 M).runUntilState arrivals T =
      ((A.runUntilState arrivals T).1, (A.runUntilState arrivals T).2.flatMap M.translateBatch)
  | 0 => by
    simp [OnlineAlgorithm.runUntilState_zero, OnlineAlgorithm.liftFromPow2]
  | T + 1 => by
    rw [OnlineAlgorithm.runUntilState_succ, OnlineAlgorithm.runUntilState_succ,
      OnlineAlgorithm.liftFromPow2_runUntilState M A arrivals T]
    simp [OnlineAlgorithm.liftFromPow2]

theorem OnlineAlgorithm.liftFromPow2_run (M : MachineSpec) (A : OnlineAlgorithm ℕ)
    (job : ℕ → Job) (J : Finset ℕ) :
    (A.liftFromPow2 M).run job J = (A.run job J).flatMap M.translateBatch := by
  simp only [OnlineAlgorithm.run_eq_runUntilState_snd,
    OnlineAlgorithm.liftFromPow2_runUntilState]

/-- Relating `optCost` of `M.toPow2Spec` to `optCost` of `M`:
`M.cost M.typeZero * optCost M.toPow2Spec ≤ 2 * optCost M`. -/
theorem MachineSpec.toPow2Spec_optCost_le (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    M.cost M.typeZero * optCost M.toPow2Spec.capacity Pow2MachineSpec.cost job J ≤
      2 * optCost M.capacity M.cost job J := by
  have hc0 : 0 < M.cost M.typeZero := M.cost_pos M.typeZero
  have hle_all : ∀ S : List (Batch ℕ (Fin M.numTypes)), IsValidSchedule M.capacity job J S →
      (M.cost M.typeZero / 2) * optCost M.toPow2Spec.capacity Pow2MachineSpec.cost job J ≤
        scheduleCost M.cost S := by
    intro S hS
    let S' : List (Batch ℕ ℕ) := S.map fun X ↦ ⟨X.jobs, pow2Exp M X.machineType, X.time⟩
    have hS' : IsValidSchedule M.toPow2Spec.capacity job J S' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro X hX; rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩; exact hS.subset Y hY
      · intro X hX; rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩
        exact le_trans (hS.card_le Y hY) (capacity_le_virtualCap M Y.machineType)
      · intro X hX j hj; rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩
        exact hS.in_window Y hY j hj
      · rw [List.pairwise_map]; exact hS.pairwise_disjoint
      · intro j hj
        obtain ⟨Y, hY, hjY⟩ := hS.covers j hj
        exact ⟨⟨Y.jobs, pow2Exp M Y.machineType, Y.time⟩, List.mem_map.mpr ⟨Y, hY, rfl⟩, hjY⟩
    have hopt_S' : optCost M.toPow2Spec.capacity Pow2MachineSpec.cost job J ≤
        scheduleCost Pow2MachineSpec.cost S' :=
      optCost_le Pow2MachineSpec.cost_nonneg hS'
    have hcost_S' : M.cost M.typeZero * scheduleCost Pow2MachineSpec.cost S' ≤
        2 * scheduleCost M.cost S := by
      have hrc : scheduleCost Pow2MachineSpec.cost S' = scheduleCost (roundedCost M) S := by
        simp [S', scheduleCost_eq_sum, List.map_map, Function.comp_def,
          Pow2MachineSpec.cost_eq_pow, roundedCost]
      rw [hrc]
      exact (scheduleCost_roundedCost_bounds M S).2
    have hmul := le_trans (mul_le_mul_of_nonneg_left hopt_S' (le_of_lt hc0)) hcost_S'
    linarith
  have hopt := le_optCost M.typeZero (M.capacity_pos M.typeZero) hle_all
  linarith

/-- Any `α`-competitive online algorithm for `M.toPow2Spec` lifts online to a `2 * α`-competitive
online algorithm for `M`. -/
theorem OnlineAlgorithm.liftFromPow2_competitive (M : MachineSpec) {A : OnlineAlgorithm ℕ}
    {P : (ℕ → Job) → Finset ℕ → Prop} {α : ℝ} (hα : 0 ≤ α)
    (hcomp : A.IsCompetitiveOn M.toPow2Spec.capacity Pow2MachineSpec.cost P α) :
    (A.liftFromPow2 M).IsCompetitiveOn M.capacity M.cost P (2 * α) := by
  rw [OnlineAlgorithm.isCompetitiveOn_iff] at hcomp ⊢
  intro job J hP
  obtain ⟨hval, hcost⟩ := hcomp job J hP
  obtain ⟨hval', hcost'⟩ := M.translateSchedule_spec hval
  rw [OnlineAlgorithm.liftFromPow2_run]
  refine ⟨hval', ?_⟩
  have hc0 : 0 ≤ M.cost M.typeZero := M.cost_nonneg M.typeZero
  have hopt := M.toPow2Spec_optCost_le job J
  calc
    scheduleCost M.cost ((A.run job J).flatMap M.translateBatch)
        ≤ M.cost M.typeZero * scheduleCost Pow2MachineSpec.cost (A.run job J) := hcost'
    _ ≤ M.cost M.typeZero * (α * optCost M.toPow2Spec.capacity Pow2MachineSpec.cost job J) :=
          mul_le_mul_of_nonneg_left hcost hc0
    _ = α * (M.cost M.typeZero *
          optCost M.toPow2Spec.capacity Pow2MachineSpec.cost job J) := by ring
    _ ≤ α * (2 * optCost M.capacity M.cost job J) := mul_le_mul_of_nonneg_left hopt hα
    _ = 2 * α * optCost M.capacity M.cost job J := by ring

end VirtualPow2

/-! ### Proposition `prop: cost-per-person` -/

section CostPerPerson

/-- Proposition `prop: cost-per-person`: under Assumption `assm: cost-ratios` (`c_k = 2^k`), if
`c_k / B_k < c_{k+1} / B_{k+1}`, then every valid schedule `S` can be transformed into a valid
schedule `S'` of identical cost that uses no machines of type `k + 1` (replacing each batch of
type `k + 1` by two batches of type `k`). -/
theorem prop_cost_per_person {ι : Type*} {cap : ℕ → ℕ} (hcap_pos : ∀ k, 1 ≤ cap k)
    {k : ℕ} (hbad : Pow2MachineSpec.cost k / (cap k : ℝ) <
      Pow2MachineSpec.cost (k + 1) / (cap (k + 1) : ℝ))
    {job : ι → Job} {J : Finset ι} {S : List (Batch ι ℕ)}
    (hS : IsValidSchedule cap job J S) :
    ∃ S' : List (Batch ι ℕ),
      IsValidSchedule cap job J S' ∧
      scheduleCost Pow2MachineSpec.cost S' = scheduleCost Pow2MachineSpec.cost S ∧
      ∀ X ∈ S', X.machineType ≠ k + 1 := by
  classical
  have h2cap : cap (k + 1) < 2 * cap k := by
    have h1 : (0 : ℝ) < cap k := Nat.cast_pos.mpr (hcap_pos k)
    have h2 : (0 : ℝ) < cap (k + 1) := Nat.cast_pos.mpr (hcap_pos (k + 1))
    rw [div_lt_div_iff₀ h1 h2] at hbad
    have hpow : Pow2MachineSpec.cost (k + 1) = 2 * Pow2MachineSpec.cost k :=
      Pow2MachineSpec.cost_succ k
    rw [hpow] at hbad
    have hck : 0 < Pow2MachineSpec.cost k := Pow2MachineSpec.cost_pos k
    have hlt : (cap (k + 1) : ℝ) < (2 * cap k : ℝ) := by nlinarith
    exact_mod_cast hlt
  let replaceOne (X : Batch ι ℕ) : List (Batch ι ℕ) :=
    if X.machineType = k + 1 then
      let l := X.jobs.toList
      [⟨(l.take (cap k)).toFinset, k, X.time⟩, ⟨(l.drop (cap k)).toFinset, k, X.time⟩]
    else [X]
  refine ⟨S.flatMap replaceOne, ?_, ?_, ?_⟩
  · -- Validity: proved by induction on a pairwise-disjoint batch list.
    have haux : ∀ L : List (Batch ι ℕ),
        (∀ X ∈ L, X.jobs.card ≤ cap X.machineType) →
        (∀ X ∈ L, ∀ j ∈ X.jobs, (job j).release ≤ X.time ∧ X.time ≤ (job j).deadline) →
        L.Pairwise (fun X Y ↦ Disjoint X.jobs Y.jobs) →
        IsValidSchedule cap job (L.foldr (fun X acc ↦ X.jobs ∪ acc) ∅) (L.flatMap replaceOne) := by
      intro L
      induction L with
      | nil => intro _ _ _; exact isValidSchedule_empty cap job
      | cons X tl ih =>
        intro hcard hwin hpw
        rw [List.pairwise_cons] at hpw
        have ihtl := ih (fun Y hY ↦ hcard Y (List.mem_cons_of_mem X hY))
          (fun Y hY ↦ hwin Y (List.mem_cons_of_mem X hY)) hpw.2
        have hdisj : Disjoint X.jobs (tl.foldr (fun Y acc ↦ Y.jobs ∪ acc) ∅) := by
          rw [Finset.disjoint_left]
          intro j hjX hjtl
          obtain ⟨Y, hY, hjY⟩ := (mem_foldr_batch_union_iff tl j).mp hjtl
          exact Finset.disjoint_left.mp (hpw.1 Y hY) hjX hjY
        have hX_val : IsValidSchedule cap job X.jobs (replaceOne X) := by
          simp only [replaceOne]
          split_ifs with hty
          · set l := X.jobs.toList
            have hnd : l.Nodup := Finset.nodup_toList X.jobs
            have hlen : l.length ≤ cap (k + 1) := by
              rw [Finset.length_toList, ← hty]; exact hcard X List.mem_cons_self
            have hdisj_td : Disjoint (l.take (cap k)).toFinset (l.drop (cap k)).toFinset := by
              rw [Finset.disjoint_left]
              intro j hj1 hj2
              rw [List.mem_toFinset] at hj1 hj2
              have hnd' : (l.take (cap k) ++ l.drop (cap k)).Nodup := by
                simpa [List.take_append_drop] using hnd
              rw [List.nodup_append] at hnd'
              exact hnd'.2.2 j hj1 j hj2 rfl
            have hunion : (l.take (cap k)).toFinset ∪ (l.drop (cap k)).toFinset = X.jobs := by
              rw [← List.toFinset_append, List.take_append_drop]
              exact Finset.toList_toFinset X.jobs
            have h1 : IsValidSchedule cap job (l.take (cap k)).toFinset
                [⟨(l.take (cap k)).toFinset, k, X.time⟩] := by
              refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
              · intro Y hY; rcases List.mem_singleton.mp hY with rfl; exact Finset.Subset.refl _
              · intro Y hY; rcases List.mem_singleton.mp hY with rfl
                exact le_trans (List.toFinset_card_le _) (List.length_take_le _ _)
              · intro Y hY j hj; rcases List.mem_singleton.mp hY with rfl
                exact hwin X List.mem_cons_self j
                  (Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hj)))
              · intro j hj; exact ⟨_, List.mem_singleton_self _, hj⟩
            have h2 : IsValidSchedule cap job (l.drop (cap k)).toFinset
                [⟨(l.drop (cap k)).toFinset, k, X.time⟩] := by
              refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
              · intro Y hY; rcases List.mem_singleton.mp hY with rfl; exact Finset.Subset.refl _
              · intro Y hY; rcases List.mem_singleton.mp hY with rfl
                refine le_trans (List.toFinset_card_le _) ?_
                dsimp only; rw [List.length_drop]; omega
              · intro Y hY j hj; rcases List.mem_singleton.mp hY with rfl
                exact hwin X List.mem_cons_self j
                  (Finset.mem_toList.mp (List.mem_of_mem_drop (List.mem_toFinset.mp hj)))
              · intro j hj; exact ⟨_, List.mem_singleton_self _, hj⟩
            rw [← hunion]
            exact h1.append h2 hdisj_td
          · refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
            · intro Y hY; rcases List.mem_singleton.mp hY with rfl; exact Finset.Subset.refl _
            · intro Y hY; rcases List.mem_singleton.mp hY with rfl
              exact hcard Y List.mem_cons_self
            · intro Y hY j hj; rcases List.mem_singleton.mp hY with rfl
              exact hwin Y List.mem_cons_self j hj
            · intro j hj; exact ⟨_, List.mem_singleton_self _, hj⟩
        simpa only [List.flatMap_cons, List.foldr_cons] using hX_val.append ihtl hdisj
    have hfold_eq : S.foldr (fun X acc ↦ X.jobs ∪ acc) ∅ = J := by
      ext j
      rw [mem_foldr_batch_union_iff]
      exact ⟨fun ⟨X, hX, hjX⟩ ↦ hS.subset X hX hjX, fun hj ↦ hS.covers j hj⟩
    rw [← hfold_eq]
    exact haux S hS.card_le hS.in_window hS.pairwise_disjoint
  · clear hS
    induction S with
    | nil => simp
    | cons X tl ih =>
      simp only [List.flatMap_cons, scheduleCost_append, scheduleCost_cons, ih]
      congr 1
      simp only [replaceOne]
      split_ifs with hty
      · simp only [scheduleCost_cons, scheduleCost_nil, add_zero, hty, Pow2MachineSpec.cost_succ]
        ring
      · simp
  · intro X hX
    rcases List.mem_flatMap.mp hX with ⟨Y, _, hXY⟩
    simp only [replaceOne] at hXY
    split_ifs at hXY with hty
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hXY
      rcases hXY with rfl | rfl <;> (dsimp only; omega)
    · rcases List.mem_singleton.mp hXY with rfl
      exact hty

end CostPerPerson

/-! ### Proposition `prop:UB-K` (Sharp Repaired Bounds and Boundary Counterexamples) -/

section UpperBoundK

/-- Sharp repaired Proposition `prop:UB-K` (types with `B_k ≤ n`):
under Assumption `assm: cost-ratios` and Proposition `prop: cost-per-person`, every machine type
`k` with `B_k ≤ n` satisfies `k ≤ Nat.log 2 n`, so there are at most `Nat.log 2 n + 1` such
machine types (for `n ≥ 1`). -/
theorem prop_UB_K_le_log_add_one (M : Pow2MachineSpec) {n : ℕ} (hn : 1 ≤ n) :
    (∀ k, M.capacity k ≤ n → k ≤ Nat.log 2 n) ∧
    ((Finset.range (n + 1)).filter fun k ↦ M.capacity k ≤ n).card ≤ Nat.log 2 n + 1 := by
  have hbound : ∀ k, M.capacity k ≤ n → k ≤ Nat.log 2 n := by
    intro k hk
    have hpow : 2 ^ k ≤ n := le_trans (M.pow_two_le_capacity k) hk
    exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega)).mpr hpow
  refine ⟨hbound, ?_⟩
  have hsub : ((Finset.range (n + 1)).filter fun k ↦ M.capacity k ≤ n) ⊆
      Finset.range (Nat.log 2 n + 1) := by
    intro k hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hbound k (Finset.mem_filter.mp hk).2)
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Sharp repaired Proposition `prop:UB-K` (all non-dominated relevant types, including at most
one type with `B_k ≥ n`):
every type `k` with `k = 0 ∨ M.capacity (k - 1) < n` satisfies `k ≤ Nat.clog 2 n` (so there are
at most `Nat.clog 2 n + 1` relevant machine types for `n ≥ 1`), and any type `k + 1` with
`n ≤ M.capacity k` is strictly dominated by type `k` on every instance of size `≤ n`. -/
theorem prop_UB_K_relevant_le_clog_add_one (M : Pow2MachineSpec) (n : ℕ) :
    (∀ k, (k = 0 ∨ M.capacity (k - 1) < n) → k ≤ Nat.clog 2 n) ∧
    ((Finset.range (n + 1)).filter fun k ↦ k = 0 ∨ M.capacity (k - 1) < n).card ≤
      Nat.clog 2 n + 1 ∧
    ∀ {ι : Type*} {job : ι → Job} {J : Finset ι} {S : List (Batch ι ℕ)},
      J.card ≤ n → IsValidSchedule M.capacity job J S →
      ∀ k, n ≤ M.capacity k →
        ∃ S' : List (Batch ι ℕ),
          IsValidSchedule M.capacity job J S' ∧
          scheduleCost Pow2MachineSpec.cost S' ≤ scheduleCost Pow2MachineSpec.cost S ∧
          ∀ X ∈ S', X.machineType ≤ k := by
  have hbound : ∀ k, (k = 0 ∨ M.capacity (k - 1) < n) → k ≤ Nat.clog 2 n := by
    intro k hk
    rcases hk with rfl | hlt
    · exact Nat.zero_le _
    · cases k with
      | zero => exact Nat.zero_le _
      | succ m =>
        have hpow : 2 ^ m < n := lt_of_le_of_lt (M.pow_two_le_capacity m) hlt
        by_contra hgt
        push Not at hgt
        have hclog_le : Nat.clog 2 n ≤ m := Nat.lt_succ_iff.mp hgt
        have hn_le : n ≤ 2 ^ m :=
          le_trans (Nat.le_pow_clog (by omega : 1 < 2) n) (Nat.pow_le_pow_right (by omega) hclog_le)
        omega
  refine ⟨hbound, ?_, ?_⟩
  · have hsub : ((Finset.range (n + 1)).filter fun k ↦ k = 0 ∨ M.capacity (k - 1) < n) ⊆
        Finset.range (Nat.clog 2 n + 1) := by
      intro k hk
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (hbound k (Finset.mem_filter.mp hk).2)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · intro ι job J S hJcard hS k hkcap
    let capAt (X : Batch ι ℕ) : Batch ι ℕ := ⟨X.jobs, min X.machineType k, X.time⟩
    refine ⟨S.map capAt, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro X hX; rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩; exact hS.subset Y hY
      · intro X hX
        rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩
        by_cases hle : Y.machineType ≤ k
        · simpa [capAt, min_eq_left hle] using hS.card_le Y hY
        · simp only [capAt, min_eq_right (le_of_not_ge hle)]
          exact le_trans (Finset.card_le_card (hS.subset Y hY)) (le_trans hJcard hkcap)
      · intro X hX j hj; rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩
        exact hS.in_window Y hY j hj
      · rw [List.pairwise_map]; exact hS.pairwise_disjoint
      · intro j hj
        obtain ⟨Y, hY, hjY⟩ := hS.covers j hj
        exact ⟨capAt Y, List.mem_map.mpr ⟨Y, hY, rfl⟩, hjY⟩
    · clear hS hJcard hkcap
      induction S with
      | nil => simp
      | cons X tl ih =>
        simp only [List.map_cons, scheduleCost_cons]
        have hle : Pow2MachineSpec.cost (min X.machineType k) ≤
            Pow2MachineSpec.cost X.machineType := by
          rw [Pow2MachineSpec.cost_eq_pow, Pow2MachineSpec.cost_eq_pow]
          exact pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
        linarith
    · intro X hX
      rcases List.mem_map.mp hX with ⟨Y, _, rfl⟩
      exact min_le_right _ _

/-- Compiling counterexample to the literal inequality `K ≤ log₂ n` in Proposition `prop:UB-K`
(`main.tex:550-559`): with `n = 4` jobs and `K = 3` machine types `(B_k, c_k) = (2^k, 2^k)` for
`k ∈ {0, 1, 2}`, Assumption `assm: cost-ratios`, Proposition `prop: cost-per-person`, and
`B_k ≤ n` all hold, yet `K = 3 > 2 = log₂ 4`. -/
theorem prop_UB_K_literal_counterexample :
    ∃ (M : MachineSpec) (n : ℕ),
      n = 4 ∧ M.numTypes = 3 ∧
      (∀ k : Fin M.numTypes, M.cost k = (2 : ℝ) ^ k.val) ∧
      (∀ (k : Fin M.numTypes) (h : k.val + 1 < M.numTypes),
        M.cost ⟨k.val + 1, h⟩ / (M.capacity ⟨k.val + 1, h⟩ : ℝ) ≤
          M.cost k / (M.capacity k : ℝ)) ∧
      (∀ k : Fin M.numTypes, M.capacity k ≤ n) ∧
      Real.logb 2 (n : ℝ) < (M.numTypes : ℝ) := by
  let M : MachineSpec :=
    { numTypes := 3
      numTypes_pos := by omega
      capacity := fun k ↦ 2 ^ k.val
      cost := fun k ↦ (2 : ℝ) ^ k.val
      capacity_pos := fun k ↦ Nat.one_le_pow k.val 2 (by omega)
      capacity_strictMono := fun a b hab ↦ Nat.pow_lt_pow_right (by omega) hab
      cost_ge_one := fun k ↦ one_le_pow₀ (by norm_num)
      cost_strictMono := fun a b hab ↦ pow_lt_pow_right₀ (by norm_num) hab }
  refine ⟨M, 4, rfl, rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro k h
    simp only [M]
    have h1 : ((2 : ℝ) ^ (k.val + 1)) / ((2 ^ (k.val + 1) : ℕ) : ℝ) = 1 := by
      push_cast; exact div_self (by positivity)
    have h2 : ((2 : ℝ) ^ k.val) / ((2 ^ k.val : ℕ) : ℝ) = 1 := by
      push_cast; exact div_self (by positivity)
    rw [h1, h2]
  · intro k
    fin_cases k <;> norm_num [M]
  · have hlog : Real.logb 2 (4 : ℝ) = 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    simpa [M, hlog] using (by norm_num : (2 : ℝ) < 3)

/-- Compiling counterexample showing that a machine type with `B_k > n` can still be uniquely
optimal under Assumption `assm: cost-ratios` and Proposition `prop: cost-per-person`:
with `n = 5` simultaneous jobs and types `(B_0, c_0) = (1, 1)`, `(B_1, c_1) = (2, 2)`,
`(B_2, c_2) = (10, 4)`, using type 2 achieves cost `4`, whereas every valid schedule avoiding
type 2 has cost at least `5`. -/
theorem prop_UB_K_above_n_relevant_counterexample :
    ∃ (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ),
      J.card = 5 ∧ M.numTypes = 3 ∧
      (∀ k : Fin M.numTypes, M.cost k = (2 : ℝ) ^ k.val) ∧
      (∀ (k : Fin M.numTypes) (h : k.val + 1 < M.numTypes),
        M.cost ⟨k.val + 1, h⟩ / (M.capacity ⟨k.val + 1, h⟩ : ℝ) ≤
          M.cost k / (M.capacity k : ℝ)) ∧
      (∃ h2 : 2 < M.numTypes, J.card < M.capacity ⟨2, h2⟩) ∧
      optCost M.capacity M.cost job J ≤ 4 ∧
      ∀ S : List (Batch ℕ (Fin M.numTypes)),
        IsValidSchedule M.capacity job J S →
        (∀ X ∈ S, M.capacity X.machineType ≤ J.card) →
        5 ≤ scheduleCost M.cost S := by
  let capFn : Fin 3 → ℕ
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 10
  let M : MachineSpec :=
    { numTypes := 3
      numTypes_pos := by omega
      capacity := capFn
      cost := fun k ↦ (2 : ℝ) ^ k.val
      capacity_pos := fun k ↦ by fin_cases k <;> simp [capFn]
      capacity_strictMono := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [capFn]
      cost_ge_one := fun k ↦ one_le_pow₀ (by norm_num)
      cost_strictMono := fun a b hab ↦ pow_lt_pow_right₀ (by norm_num) hab }
  let job : ℕ → Job := fun _ ↦ ⟨0, 0, le_rfl⟩
  let J : Finset ℕ := Finset.range 5
  have h2lt : 2 < M.numTypes := by simp [M]
  refine ⟨M, job, J, by simp [J], rfl, fun _ ↦ rfl, ?_, ⟨h2lt, by simp [M, capFn, J]⟩, ?_, ?_⟩
  · intro k h
    fin_cases k
    · norm_num [M, capFn]
    · norm_num [M, capFn]
    · simp [M] at h
  · have hvalid : IsValidSchedule M.capacity job J [⟨J, ⟨2, h2lt⟩, 0⟩] := by
      refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
      · intro X hX; simp only [List.mem_singleton] at hX; subst hX; exact Finset.Subset.refl _
      · intro X hX; simp only [List.mem_singleton] at hX; subst hX; simp [M, capFn, J]
      · intro X hX j _; simp only [List.mem_singleton] at hX; subst hX; simp [job]
      · intro j hj; exact ⟨_, List.mem_singleton_self _, hj⟩
    calc
      optCost M.capacity M.cost job J ≤ scheduleCost M.cost [⟨J, ⟨2, h2lt⟩, 0⟩] :=
        optCost_le M.cost_nonneg hvalid
      _ = 4 := by norm_num [M]
  · intro S hS hcap_le
    -- Every batch in `S` has capacity `≤ 5`, hence type `0` or `1`, where `cost = capacity`.
    have hcost_eq_cap : ∀ X ∈ S, M.cost X.machineType = (M.capacity X.machineType : ℝ) := by
      intro X hX
      have hle := hcap_le X hX
      rcases X with ⟨jobs, t, time⟩
      fin_cases t
      · norm_num [M, capFn]
      · norm_num [M, capFn]
      · simp [M, capFn, J] at hle
    have hcard_sum : ∀ (L : List (Batch ℕ (Fin M.numTypes))) (U : Finset ℕ),
        (∀ j ∈ U, ∃ X ∈ L, j ∈ X.jobs) →
        (∀ X ∈ L, X.jobs.card ≤ M.capacity X.machineType) →
        (∀ X ∈ L, M.cost X.machineType = (M.capacity X.machineType : ℝ)) →
        (U.card : ℝ) ≤ scheduleCost M.cost L := by
      intro L
      induction L with
      | nil =>
        intro U hcov _ _
        have hU : U = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj; obtain ⟨X, hX, _⟩ := hcov j hj; simp at hX
        subst hU; simp
      | cons X tl ih =>
        intro U hcov hcard hce
        have htl := ih (U \ X.jobs)
          (fun j hj ↦ by
            rw [Finset.mem_sdiff] at hj
            obtain ⟨Y, hY, hjY⟩ := hcov j hj.1
            rcases List.mem_cons.mp hY with rfl | hYtl
            · exact absurd hjY hj.2
            · exact ⟨Y, hYtl, hjY⟩)
          (fun Y hY ↦ hcard Y (List.mem_cons_of_mem X hY))
          (fun Y hY ↦ hce Y (List.mem_cons_of_mem X hY))
        have hsplit : U.card ≤ X.jobs.card + (U \ X.jobs).card := by
          calc
            U.card ≤ (X.jobs ∪ (U \ X.jobs)).card :=
              Finset.card_le_card fun j hj ↦ by
                by_cases h : j ∈ X.jobs
                · exact Finset.mem_union_left _ h
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, h⟩)
            _ ≤ X.jobs.card + (U \ X.jobs).card := Finset.card_union_le _ _
        have hsplitR : (U.card : ℝ) ≤ (X.jobs.card : ℝ) + ((U \ X.jobs).card : ℝ) := by
          exact_mod_cast hsplit
        have hXc : (X.jobs.card : ℝ) ≤ M.cost X.machineType := by
          rw [hce X List.mem_cons_self]
          exact_mod_cast hcard X List.mem_cons_self
        rw [scheduleCost_cons]
        linarith
    have h := hcard_sum S J hS.covers hS.card_le hcost_eq_cap
    simpa [J] using h

end UpperBoundK

end Papers.arxiv_2402_11109
