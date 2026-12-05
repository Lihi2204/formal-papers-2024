module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Mengshi Lu, Pengyi Shi, "Patient
   Assignment and Prioritization for Multi-Stage Care with Reentrance", arXiv:2406.12135,
   https://arxiv.org/abs/2406.12135. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12135.Priority
public import Papers.arxiv_2406_12135.TwoPatient

import Mathlib.Topology.Order.IntermediateValue

/-!
# Cost Threshold Theorem and Counterexample for Two-Patient Clearing (`arXiv:2406.12135v1`)

Formalization of Theorem 3 and its Appendix B.2 proof from
Section 3.1 of `arXiv:2406.12135v1` (*Patient Assignment and Prioritization for Multi-Stage Care
with Reentrance* by Wei Liu, Mengshi Lu, and Pengyi Shi), proven under standard Lean axioms:

1. Monotonicity and convexity of `totalCost1` and `totalCost2` in the holding-cost exponent `a`.
2. The exact departure-sum formula `runSystem_departNeedy2_eq_sum`, Lemma 2 wait-sum inequality
   `sum_waitNeedy2_s2_le_s1`, and the `a = 0` and `a = 1` inequalities under `WaitingSwaps`
   (together with `waitingSwaps_ofConst` showing `WaitingSwaps` holds for all constant
   schedules with `0 < sCs`).
3. A counterexample `counterexampleSched` refuting Equation (3),
   `c_2(1) ≤ c_1(1)`, and global threshold existence for general stage-dependent schedules.
4. The complete sharp threshold theorem (`theorem3_const_threshold` and
   `theorem3_const_threshold_strict`) for constant stage-duration schedules
   `TwoPatientSchedule.ofConst i j sNs sCs`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_12135

open Finset
open scoped BigOperators

/-! ### 1. Monotonicity and Convexity of `totalCost1` and `totalCost2` -/

section CostRegularity

private lemma runTotalCost_eq_sum_rpow {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (run : TwoPatientRun i j) (a : ℝ) :
    runTotalCost sched hij run a =
      ∑ x : Fin i ⊕ Fin j,
        (Sum.elim (fun l : Fin i ↦ ((i - l.val : ℕ) : ℝ))
          (fun l : Fin j ↦ ((j - l.val : ℕ) : ℝ)) x) ^ a *
        (Sum.elim
          (fun l : Fin i ↦
            sched.serviceNeedy ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ + run.waitNeedy₁ l)
          (fun l : Fin j ↦ sched.serviceNeedy l + run.waitNeedy₂ l) x) := by
  rw [runTotalCost_def, Fintype.sum_sum_type]; simp

/-- Weighted-exponential sum decomposition of `totalCost1`. -/
lemma totalCost1_eq_sum_rpow {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (a : ℝ) :
    totalCost1 sched hij a =
      ∑ x : Fin i ⊕ Fin j,
        (Sum.elim (fun l : Fin i ↦ ((i - l.val : ℕ) : ℝ))
          (fun l : Fin j ↦ ((j - l.val : ℕ) : ℝ)) x) ^ a *
        (Sum.elim
          (fun l : Fin i ↦
            sched.serviceNeedy ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ +
              (runSystem1 sched hij).waitNeedy₁ l)
          (fun l : Fin j ↦ sched.serviceNeedy l + (runSystem1 sched hij).waitNeedy₂ l) x) :=
  runTotalCost_eq_sum_rpow sched hij (runSystem1 sched hij) a

/-- Weighted-exponential sum decomposition of `totalCost2`. -/
lemma totalCost2_eq_sum_rpow {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (a : ℝ) :
    totalCost2 sched hij a =
      ∑ x : Fin i ⊕ Fin j,
        (Sum.elim (fun l : Fin i ↦ ((i - l.val : ℕ) : ℝ))
          (fun l : Fin j ↦ ((j - l.val : ℕ) : ℝ)) x) ^ a *
        (Sum.elim
          (fun l : Fin i ↦
            sched.serviceNeedy ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ +
              (runSystem2 sched hij).waitNeedy₁ l)
          (fun l : Fin j ↦ sched.serviceNeedy l + (runSystem2 sched hij).waitNeedy₂ l) x) :=
  runTotalCost_eq_sum_rpow sched hij (runSystem2 sched hij) a

private lemma one_le_stageRem (i j : ℕ) (x : Fin i ⊕ Fin j) :
    1 ≤ Sum.elim (fun l : Fin i ↦ ((i - l.val : ℕ) : ℝ))
      (fun l : Fin j ↦ ((j - l.val : ℕ) : ℝ)) x := by
  rcases x with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    exact_mod_cast Nat.sub_pos_of_lt l.isLt

private lemma runSystem_weight_nonneg {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (prioP1 : Bool) (x : Fin i ⊕ Fin j) :
    0 ≤ Sum.elim
      (fun l : Fin i ↦
        sched.serviceNeedy ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ +
          (simStep sched hij prioP1 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)).waitNeedy₁ l)
      (fun l : Fin j ↦
        sched.serviceNeedy l +
          (simStep sched hij prioP1 0 0 0 0 0
            (Nat.zero_le _) (Nat.zero_le _)).waitNeedy₂ l) x := by
  rcases x with l | l
  · exact add_nonneg (hns _) (simStep_waitNeedy1_nonneg sched hij hns prioP1 0 0 0 0 0
      (Nat.zero_le _) (Nat.zero_le _) l (Nat.zero_le _))
  · exact add_nonneg (hns _) (simStep_waitNeedy2_nonneg sched hij hns prioP1 0 0 0 0 0
      (Nat.zero_le _) (Nat.zero_le _) l (Nat.zero_le _))

private lemma simStep_cost_reg {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (prioP1 : Bool) :
    let f : ℝ → ℝ := fun a ↦ runTotalCost sched hij
      (simStep sched hij prioP1 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)) a
    Monotone f ∧ ConvexOn ℝ Set.univ f := by
  have hfun : (fun a ↦ runTotalCost sched hij
      (simStep sched hij prioP1 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)) a) =
      fun a ↦ ∑ x : Fin i ⊕ Fin j, _ :=
    funext fun a ↦ runTotalCost_eq_sum_rpow sched hij _ a
  dsimp only; rw [hfun]
  exact ⟨monotone_finset_sum_mul_rpow Finset.univ (fun x _ ↦ one_le_stageRem i j x)
      (fun x _ ↦ runSystem_weight_nonneg sched hij hns prioP1 x),
    convexOn_finset_sum_mul_rpow Finset.univ
      (fun x _ ↦ lt_of_lt_of_le zero_lt_one (one_le_stageRem i j x))
      (fun x _ ↦ runSystem_weight_nonneg sched hij hns prioP1 x)⟩

/-- Monotonicity of `totalCost1` in the holding-cost exponent `a` on `ℝ`. -/
theorem monotone_totalCost1 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) : Monotone (totalCost1 sched hij) :=
  (simStep_cost_reg sched hij hns true).1

/-- Monotonicity of `totalCost1` in the holding-cost exponent `a` on `Set.Ici 0`. -/
theorem monotoneOn_totalCost1_Ici_zero {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) : MonotoneOn (totalCost1 sched hij) (Set.Ici 0) :=
  (monotone_totalCost1 sched hij hns).monotoneOn _

/-- Convexity of `totalCost1` in the holding-cost exponent `a` on `ℝ`. -/
theorem convexOn_totalCost1 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) : ConvexOn ℝ Set.univ (totalCost1 sched hij) :=
  (simStep_cost_reg sched hij hns true).2

/-- Convexity of `totalCost1` in the holding-cost exponent `a` on `Set.Ici 0`. -/
theorem convexOn_totalCost1_Ici_zero {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) : ConvexOn ℝ (Set.Ici 0) (totalCost1 sched hij) :=
  (convexOn_totalCost1 sched hij hns).subset (Set.subset_univ _) (convex_Ici 0)

/-- Monotonicity of `totalCost2` in the holding-cost exponent `a` on `ℝ`. -/
theorem monotone_totalCost2 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) : Monotone (totalCost2 sched hij) :=
  (simStep_cost_reg sched hij hns false).1

/-- Monotonicity of `totalCost2` in the holding-cost exponent `a` on `Set.Ici 0`. -/
theorem monotoneOn_totalCost2_Ici_zero {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) : MonotoneOn (totalCost2 sched hij) (Set.Ici 0) :=
  (monotone_totalCost2 sched hij hns).monotoneOn _

/-- Convexity of `totalCost2` in the holding-cost exponent `a` on `ℝ`. -/
theorem convexOn_totalCost2 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) : ConvexOn ℝ Set.univ (totalCost2 sched hij) :=
  (simStep_cost_reg sched hij hns false).2

/-- Convexity of `totalCost2` in the holding-cost exponent `a` on `Set.Ici 0`. -/
theorem convexOn_totalCost2_Ici_zero {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) : ConvexOn ℝ (Set.Ici 0) (totalCost2 sched hij) :=
  (convexOn_totalCost2 sched hij hns).subset (Set.subset_univ _) (convex_Ici 0)

end CostRegularity

/-! ### 2. Departure-Sum Formula, Wait-Sum Bound, and Appendix B.2 Waiting Swaps -/

section WaitingSwapsAndInequalities

private lemma fin_sum_ite_of_le' {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    (∑ m : Fin n, if k ≤ m.val then f m else 0) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

private lemma fin_sum_ite_step' {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    (∑ m : Fin n, if k ≤ m.val then f m else 0) =
      f ⟨k, hk⟩ + ∑ m : Fin n, if k + 1 ≤ m.val then f m else 0 := by
  have hsplit : (∑ m : Fin n, if k ≤ m.val then f m else 0) =
      (∑ m : Fin n, if m.val = k then f m else 0) +
        (∑ m : Fin n, if k + 1 ≤ m.val then f m else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> first | omega | simp
  rw [hsplit]; congr 1; rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · exact fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hm
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma fin_sum_split_le {i j : ℕ} (hij : i ≤ j) (f : Fin j → ℝ) :
    ∑ l : Fin j, f l =
      (∑ l : Fin i, f ⟨l.val, lt_of_lt_of_le l.isLt hij⟩) +
        ∑ l : Fin j, if i ≤ l.val then f l else 0 := by
  have hpart : ∑ l : Fin j, f l =
      (∑ l : Fin j, if l.val < i then f l else 0) +
        ∑ l : Fin j, if i ≤ l.val then f l else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> first | omega | simp
  rw [hpart]; congr 1; rw [← Finset.sum_filter]
  exact (Finset.sum_bij (fun l _ ↦ (⟨l.val, lt_of_lt_of_le l.isLt hij⟩ : Fin j))
    (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun l hl ↦ ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma simStep_departNeedy2_eq_sum {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hj : 0 < j) (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ < j) :
    let run := simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ (le_of_lt hk₂)
    run.departNeedy₂ ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ =
      r₂ +
        (∑ l : Fin j, if k₂ ≤ l.val then sched.serviceNeedy l + run.waitNeedy₂ l else 0) +
        (∑ l : Fin (j - 1), if k₂ ≤ l.val then sched.serviceContent l else 0) := by
  induction hfuel : (i - k₁) + (j - k₂) generalizing t r₁ r₂ k₁ k₂ with
  | zero => omega
  | succ n ih =>
    have hnot : ¬(k₁ = i ∧ k₂ = j) := by omega
    by_cases hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂
    · have hk₁lt : k₁ < i := simPickP1_true_lt hk₁ hnot hpick
      rw [simStep_pickP1 sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ (le_of_lt hk₂) hnot hpick hk₁lt]
      exact ih _ _ _ (k₁ + 1) k₂ hk₁lt hk₂ (by omega)
    · have hpickF : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = false := Bool.eq_false_iff.mpr hpick
      rw [simStep_pickP2 sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ (le_of_lt hk₂) hnot hpickF hk₂]
      dsimp only
      set dep := max t r₂ + sched.serviceNeedy ⟨k₂, hk₂⟩
      set wait := max t r₂ - r₂
      by_cases hlast : k₂ + 1 = j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j - 1 = k₂) h]
        have hsum1 : (∑ l : Fin j, if k₂ ≤ l.val then sched.serviceNeedy l +
            (if l.val = k₂ then wait else
              (simStep sched hij prioP1 dep r₁
                (if hnext : k₂ + 1 < j then
                  dep + sched.serviceContent ⟨k₂, by omega⟩ else dep)
                k₁ (k₂ + 1) hk₁ hk₂).waitNeedy₂ l) else 0) =
            sched.serviceNeedy ⟨k₂, hk₂⟩ + wait := by
          rw [fin_sum_ite_step' _ hk₂, fin_sum_ite_of_le' _ (by omega : j ≤ k₂ + 1), add_zero]; simp
        rw [hsum1, fin_sum_ite_of_le' _ (by omega : j - 1 ≤ k₂)]
        dsimp only [dep, wait]; ring
      · have hk₂' : k₂ + 1 < j := by omega
        have hnr : (if hnext : k₂ + 1 < j then
            dep + sched.serviceContent ⟨k₂, by omega⟩ else dep) =
            dep + sched.serviceContent ⟨k₂, by omega⟩ :=
          ite_eq_left_iff.mpr fun h ↦ absurd hk₂' h
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, hnr,
          ih dep r₁ (dep + sched.serviceContent ⟨k₂, by omega⟩) k₁ (k₂ + 1) hk₁ hk₂' (by omega)]
        set rest := simStep sched hij prioP1 dep r₁ (dep + sched.serviceContent ⟨k₂, by omega⟩)
          k₁ (k₂ + 1) hk₁ (le_of_lt hk₂')
        have hsum1 : (∑ l : Fin j, if k₂ ≤ l.val then sched.serviceNeedy l +
            (if l.val = k₂ then wait else rest.waitNeedy₂ l) else 0) =
            sched.serviceNeedy ⟨k₂, hk₂⟩ + wait +
              ∑ l : Fin j, if k₂ + 1 ≤ l.val then
                sched.serviceNeedy l + rest.waitNeedy₂ l else 0 := by
          rw [fin_sum_ite_step' _ hk₂]; simp only [↓reduceIte]; congr 1
          exact Finset.sum_congr rfl fun l _ ↦ by
            split_ifs with h1 h2 <;> [ (exfalso; omega); rfl; rfl ]
        have hsum2 := fin_sum_ite_step' sched.serviceContent (by omega : k₂ < j - 1)
        rw [hsum1, hsum2]; dsimp only [dep, wait]; ring

/-- Exact decomposition of patient 2's final needy departure time into total service times plus
total waiting times across all `j` visits. -/
lemma runSystem_departNeedy2_eq_sum {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hj : 0 < j) (prioP1 : Bool) :
    let run := simStep sched hij prioP1 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
    run.departNeedy₂ ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ =
      (∑ l : Fin j, (sched.serviceNeedy l + run.waitNeedy₂ l)) +
        ∑ l : Fin (j - 1), sched.serviceContent l := by
  simpa using simStep_departNeedy2_eq_sum sched hij hj prioP1 0 0 0 0 0 (Nat.zero_le _) hj

/-- Lemma 2 wait-sum inequality: patient 2's total waiting time in `s₂` does not exceed that in
`s₁`. -/
theorem sum_waitNeedy2_s2_le_s1 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hi : 0 < i) (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (hcs : ∀ l, 0 ≤ sched.serviceContent l) :
    ∑ l : Fin j, (runSystem2 sched hij).waitNeedy₂ l ≤
      ∑ l : Fin j, (runSystem1 sched hij).waitNeedy₂ l := by
  have hj : 0 < j := lt_of_lt_of_le hi hij
  have hlem := (lemma2_discharge_sequence sched hij hi hns hcs).2.2.2
  rw [runSystem2_def, runSystem1_def,
    runSystem_departNeedy2_eq_sum sched hij hj false,
    runSystem_departNeedy2_eq_sum sched hij hj true,
    ← runSystem2_def, ← runSystem1_def] at hlem
  simp only [Finset.sum_add_distrib] at hlem
  linarith

/-- Waiting-time swap relation (`\label{eq:w12ns_l}` and `W_{1,2,ns,k} = 0` for `i ≤ k < j`)
between two runs `r₁` and `r₂`. -/
def WaitingSwaps {i j : ℕ} (hij : i ≤ j) (r₁ r₂ : TwoPatientRun i j) : Prop :=
  (∀ l : Fin i, r₁.waitNeedy₁ l = r₂.waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩) ∧
  (∀ l : Fin i, r₂.waitNeedy₁ l = r₁.waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩) ∧
  (∀ l : Fin j, i ≤ l.val → r₁.waitNeedy₂ l = 0)

/-- Unfolding identity for `WaitingSwaps`. -/
lemma waitingSwaps_def {i j : ℕ} (hij : i ≤ j) (r₁ r₂ : TwoPatientRun i j) :
    WaitingSwaps hij r₁ r₂ =
      ((∀ l : Fin i, r₁.waitNeedy₁ l = r₂.waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩) ∧
       (∀ l : Fin i, r₂.waitNeedy₁ l = r₁.waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩) ∧
       (∀ l : Fin j, i ≤ l.val → r₁.waitNeedy₂ l = 0)) := rfl

/-- Appendix B.2 (`a = 0`): under `WaitingSwaps` and nonnegative waiting times, system `s₁` incurs
no higher total holding cost than `s₂` at `a = 0`. -/
theorem totalCost1_le_totalCost2_zero {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (hswap : WaitingSwaps hij (runSystem1 sched hij) (runSystem2 sched hij)) :
    totalCost1 sched hij 0 ≤ totalCost2 sched hij 0 := by
  have hdiff := totalCost2_sub_totalCost1 sched hij 0
  simp only [Real.rpow_zero, one_mul] at hdiff
  rw [fin_sum_split_le hij] at hdiff
  rcases hswap with ⟨h11, h21, h12⟩
  have hsum1 : (∑ l : Fin i,
      ((runSystem2 sched hij).waitNeedy₁ l - (runSystem1 sched hij).waitNeedy₁ l)) +
      (∑ l : Fin i,
        ((runSystem2 sched hij).waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ -
          (runSystem1 sched hij).waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [h11 l, h21 l]; ring
  have htail : 0 ≤ ∑ l : Fin j, if i ≤ l.val then
      (runSystem2 sched hij).waitNeedy₂ l - (runSystem1 sched hij).waitNeedy₂ l else 0 := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    split_ifs with hli
    · rw [h12 l hli, sub_zero, runSystem2_def]
      exact simStep_waitNeedy2_nonneg sched hij hns false 0 0 0 0 0
        (Nat.zero_le _) (Nat.zero_le _) l (Nat.zero_le _)
    · exact le_rfl
  linarith

/-- Appendix B.2 (`a = 1`): under `WaitingSwaps` and Lemma 2's hypotheses, system `s₂` incurs no
higher total holding cost than `s₁` at `a = 1`. -/
theorem totalCost2_le_totalCost1_one {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hi : 0 < i) (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (hcs : ∀ l, 0 ≤ sched.serviceContent l)
    (hswap : WaitingSwaps hij (runSystem1 sched hij) (runSystem2 sched hij)) :
    totalCost2 sched hij 1 ≤ totalCost1 sched hij 1 := by
  have hdiff := totalCost2_sub_totalCost1 sched hij 1
  simp only [Real.rpow_one] at hdiff
  rw [fin_sum_split_le hij] at hdiff
  rcases hswap with ⟨h11, h21, h12⟩
  have hhead : (∑ l : Fin i, ((i - l.val : ℕ) : ℝ) *
      ((runSystem2 sched hij).waitNeedy₁ l - (runSystem1 sched hij).waitNeedy₁ l)) +
      (∑ l : Fin i, ((j - l.val : ℕ) : ℝ) *
        ((runSystem2 sched hij).waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ -
          (runSystem1 sched hij).waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩)) =
      ∑ l : Fin i, ((j : ℝ) - (i : ℝ)) *
        ((runSystem2 sched hij).waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ -
          (runSystem1 sched hij).waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hli : l.val ≤ i := le_of_lt l.isLt
    rw [h11 l, h21 l, Nat.cast_sub hli, Nat.cast_sub (le_trans hli hij)]; ring
  have htail : (∑ l : Fin j, if i ≤ l.val then ((j - l.val : ℕ) : ℝ) *
      ((runSystem2 sched hij).waitNeedy₂ l - (runSystem1 sched hij).waitNeedy₂ l) else 0) ≤
      ∑ l : Fin j, if i ≤ l.val then ((j : ℝ) - (i : ℝ)) *
        ((runSystem2 sched hij).waitNeedy₂ l - (runSystem1 sched hij).waitNeedy₂ l) else 0 := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    split_ifs with hli
    · rw [h12 l hli, sub_zero]
      have hw2 : 0 ≤ (runSystem2 sched hij).waitNeedy₂ l := by
        rw [runSystem2_def]
        exact simStep_waitNeedy2_nonneg sched hij hns false 0 0 0 0 0
          (Nat.zero_le _) (Nat.zero_le _) l (Nat.zero_le _)
      have hle : ((j - l.val : ℕ) : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub (le_of_lt l.isLt)]
        linarith [show (i : ℝ) ≤ (l.val : ℝ) from Nat.cast_le.mpr hli]
      exact mul_le_mul_of_nonneg_right hle hw2
    · exact le_rfl
  have hcomb : (∑ l : Fin i, ((j : ℝ) - (i : ℝ)) *
      ((runSystem2 sched hij).waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ -
        (runSystem1 sched hij).waitNeedy₂ ⟨l.val, lt_of_lt_of_le l.isLt hij⟩)) +
      (∑ l : Fin j, if i ≤ l.val then ((j : ℝ) - (i : ℝ)) *
        ((runSystem2 sched hij).waitNeedy₂ l - (runSystem1 sched hij).waitNeedy₂ l) else 0) =
      ((j : ℝ) - (i : ℝ)) *
        ((∑ l : Fin j, (runSystem2 sched hij).waitNeedy₂ l) -
          (∑ l : Fin j, (runSystem1 sched hij).waitNeedy₂ l)) := by
    have hite : (∑ l : Fin j, if i ≤ l.val then ((j : ℝ) - (i : ℝ)) *
        ((runSystem2 sched hij).waitNeedy₂ l - (runSystem1 sched hij).waitNeedy₂ l) else 0) =
        ∑ l : Fin j, ((j : ℝ) - (i : ℝ)) * (if i ≤ l.val then
          (runSystem2 sched hij).waitNeedy₂ l - (runSystem1 sched hij).waitNeedy₂ l else 0) :=
      Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
    rw [hite, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add,
      ← fin_sum_split_le hij (fun l ↦
        (runSystem2 sched hij).waitNeedy₂ l - (runSystem1 sched hij).waitNeedy₂ l),
      Finset.sum_sub_distrib]
  have hsum_le := sum_waitNeedy2_s2_le_s1 sched hij hi hns hcs
  have hji : (0 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
    linarith [show (i : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hij]
  have hrhs := mul_nonpos_of_nonneg_of_nonpos hji (sub_nonpos.mpr hsum_le)
  linarith

end WaitingSwapsAndInequalities

/-! ### 3. Counterexample to Equation (3) and Theorem 3 Under General Schedules -/

section Counterexample

/-- Explicit counterexample schedule (`i = 2, j = 3`) with strictly positive stage durations
`serviceNeedy = ![2, 1, 10]` and `serviceContent = ![2, 1]` satisfying `\eqref{eqn:assumption}`. -/
def counterexampleSched : TwoPatientSchedule 2 3 where
  serviceNeedy := ![2, 1, 10]
  serviceContent := ![2, 1]

/-- All needy-stage durations in `counterexampleSched` are strictly positive. -/
lemma counterexampleSched_serviceNeedy_pos (l : Fin 3) :
    0 < counterexampleSched.serviceNeedy l := by
  fin_cases l <;> norm_num [counterexampleSched]

/-- All content-stage durations in `counterexampleSched` are strictly positive. -/
lemma counterexampleSched_serviceContent_pos (l : Fin 2) :
    0 < counterexampleSched.serviceContent l := by
  fin_cases l <;> norm_num [counterexampleSched]

private lemma ce_sn0 : counterexampleSched.serviceNeedy ⟨0, by decide⟩ = 2 := by
  norm_num [counterexampleSched]
private lemma ce_sn1 : counterexampleSched.serviceNeedy ⟨1, by decide⟩ = 1 := by
  norm_num [counterexampleSched]
private lemma ce_sn2 : counterexampleSched.serviceNeedy ⟨2, by decide⟩ = 10 := by
  norm_num [counterexampleSched]
private lemma ce_sc0 : counterexampleSched.serviceContent ⟨0, by decide⟩ = 2 := by
  norm_num [counterexampleSched]
private lemma ce_sc1 : counterexampleSched.serviceContent ⟨1, by decide⟩ = 1 := by
  norm_num [counterexampleSched]

private lemma runSystem1_ce_waits :
    (runSystem1 counterexampleSched (by decide)).waitNeedy₁ = ![0, 0] ∧
    (runSystem1 counterexampleSched (by decide)).waitNeedy₂ = ![2, 0, 0] := by
  rw [runSystem1_def,
    simStep_pickP1 counterexampleSched (by decide) true 0 0 0 0 0
      (by decide) (by decide) (by decide) (by norm_num [simPickP1_def]) (by decide)]
  dsimp only; simp only [ce_sn0, ce_sc0]; norm_num
  rw [simStep_pickP2 counterexampleSched (by decide) true 2 4 0 1 0
    (by decide) (by decide) (by decide) (by norm_num [simPickP1_def]) (by decide)]
  dsimp only; simp only [ce_sn0, ce_sc0]; norm_num
  rw [simStep_pickP1 counterexampleSched (by decide) true 4 4 6 1 1
    (by decide) (by decide) (by decide) (by norm_num [simPickP1_def]) (by decide)]
  dsimp only; simp only [ce_sn1]; norm_num
  rw [simStep_pickP2 counterexampleSched (by decide) true 5 5 6 2 1
    (by decide) (by decide) (by decide) (by norm_num [simPickP1_def]) (by decide)]
  dsimp only; simp only [ce_sn1, ce_sc1]; norm_num
  rw [simStep_pickP2 counterexampleSched (by decide) true 7 5 8 2 2
    (by decide) (by decide) (by decide) (by norm_num [simPickP1_def]) (by decide)]
  dsimp only; simp only [ce_sn2]; norm_num
  rw [simStep_done counterexampleSched (by decide) true 18 5 18 2 3
    (by decide) (by decide) ⟨rfl, rfl⟩]
  constructor <;> ext l <;> fin_cases l <;> norm_num

private lemma runSystem2_ce_waits :
    (runSystem2 counterexampleSched (by decide)).waitNeedy₁ = ![2, 10] ∧
    (runSystem2 counterexampleSched (by decide)).waitNeedy₂ = ![0, 0, 0] := by
  rw [runSystem2_def,
    simStep_pickP2 counterexampleSched (by decide) false 0 0 0 0 0
      (by decide) (by decide) (by decide) (by norm_num [simPickP1_def]) (by decide)]
  dsimp only; simp only [ce_sn0, ce_sc0]; norm_num
  rw [simStep_pickP1 counterexampleSched (by decide) false 2 0 4 0 1
    (by decide) (by decide) (by decide) (by norm_num [simPickP1_def]) (by decide)]
  dsimp only; simp only [ce_sn0, ce_sc0]; norm_num
  rw [simStep_pickP2 counterexampleSched (by decide) false 4 6 4 1 1
    (by decide) (by decide) (by decide) (by norm_num [simPickP1_def]) (by decide)]
  dsimp only; simp only [ce_sn1, ce_sc1]; norm_num
  rw [simStep_pickP2 counterexampleSched (by decide) false 5 6 6 1 2
    (by decide) (by decide) (by decide) (by norm_num [simPickP1_def]) (by decide)]
  dsimp only; simp only [ce_sn2]; norm_num
  rw [simStep_pickP1 counterexampleSched (by decide) false 16 6 16 1 3
    (by decide) (by decide) (by decide) (by norm_num [simPickP1_def]) (by decide)]
  dsimp only; simp only [ce_sn1]; norm_num
  rw [simStep_done counterexampleSched (by decide) false 17 17 16 2 3
    (by decide) (by decide) ⟨rfl, rfl⟩]
  constructor <;> ext l <;> fin_cases l <;> norm_num

/-- Exact patient-1 waiting vector in `runSystem1 counterexampleSched`: `![0, 0]`. -/
lemma runSystem1_counterexampleSched_waitNeedy1 :
    (runSystem1 counterexampleSched (by decide)).waitNeedy₁ = ![0, 0] :=
  runSystem1_ce_waits.1

/-- Exact patient-2 waiting vector in `runSystem1 counterexampleSched`: `![2, 0, 0]`. -/
lemma runSystem1_counterexampleSched_waitNeedy2 :
    (runSystem1 counterexampleSched (by decide)).waitNeedy₂ = ![2, 0, 0] :=
  runSystem1_ce_waits.2

/-- Exact patient-1 waiting vector in `runSystem2 counterexampleSched`: `![2, 10]`. -/
lemma runSystem2_counterexampleSched_waitNeedy1 :
    (runSystem2 counterexampleSched (by decide)).waitNeedy₁ = ![2, 10] :=
  runSystem2_ce_waits.1

/-- Exact patient-2 waiting vector in `runSystem2 counterexampleSched`: `![0, 0, 0]`. -/
lemma runSystem2_counterexampleSched_waitNeedy2 :
    (runSystem2 counterexampleSched (by decide)).waitNeedy₂ = ![0, 0, 0] :=
  runSystem2_ce_waits.2

/-- Refutation of Equation (3): at visit `l = 1` (0-indexed visit 2),
`W_{2,1,ns,2} = 10 ≠ 0 = W_{1,2,ns,2}`. -/
theorem counterexample_eq3_refuted :
    (runSystem2 counterexampleSched (by decide)).waitNeedy₁ 1 ≠
      (runSystem1 counterexampleSched (by decide)).waitNeedy₂ ⟨1, by decide⟩ := by
  rw [runSystem2_counterexampleSched_waitNeedy1, runSystem1_counterexampleSched_waitNeedy2]
  norm_num

/-- Exact cost difference `totalCost2 - totalCost1` on `counterexampleSched` as a function of
`a`. -/
lemma counterexample_cost_diff (a : ℝ) :
    totalCost2 counterexampleSched (by decide) a - totalCost1 counterexampleSched (by decide) a =
      2 * (2 : ℝ) ^ a + 10 - 2 * (3 : ℝ) ^ a := by
  rw [totalCost2_sub_totalCost1,
    runSystem2_counterexampleSched_waitNeedy1, runSystem1_counterexampleSched_waitNeedy1,
    runSystem2_counterexampleSched_waitNeedy2, runSystem1_counterexampleSched_waitNeedy2,
    Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num; ring

/-- Refutation of `c_2(1) ≤ c_1(1)` for general stage-dependent schedules:
`totalCost1 counterexampleSched 1 < totalCost2 counterexampleSched 1`. -/
theorem counterexample_one_refuted :
    totalCost1 counterexampleSched (by decide) 1 <
      totalCost2 counterexampleSched (by decide) 1 := by
  have hdiff := counterexample_cost_diff 1
  simp only [Real.rpow_one] at hdiff
  linarith

/-- Refutation of global threshold existence on `[0, ∞)` for general stage-dependent schedules:
no `aHat ∈ [0, 1]` makes `totalCost2 ≤ totalCost1` on `(aHat, ∞)` since `c_2(3/2) > c_1(3/2)`. -/
theorem counterexample_threshold_refuted :
    ¬ ∃ aHat ∈ Set.Icc (0 : ℝ) 1,
      (∀ a ≥ 0, a ≤ aHat →
        totalCost1 counterexampleSched (by decide) a ≤
          totalCost2 counterexampleSched (by decide) a) ∧
      (∀ a ≥ 0, aHat < a →
        totalCost2 counterexampleSched (by decide) a ≤
          totalCost1 counterexampleSched (by decide) a) := by
  rintro ⟨aHat, haHat, -, hgt⟩
  have hle := hgt (3 / 2 : ℝ) (by norm_num) (lt_of_le_of_lt haHat.2 (by norm_num))
  have hdiff := counterexample_cost_diff (3 / 2 : ℝ)
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3sqrt : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end Counterexample

/-! ### 4. Complete Sharp Theorem 3 for Constant Stage Durations -/

section ConstantDurationTheorem3

private lemma simPickP1_both_ready {i j : ℕ} (prioP1 : Bool) (t r₁ r₂ : ℝ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < i) (hk₂ : k₂ < j) (h1 : r₁ ≤ t) (h2 : r₂ ≤ t) :
    simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = prioP1 := by
  rw [simPickP1_def]; simp [Nat.ne_of_lt hk₂, Nat.ne_of_lt hk₁, h1, h2]

private lemma simPickP1_true_of_lt {i j : ℕ} (prioP1 : Bool) (t r₁ r₂ : ℝ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < i) (hk₂ : k₂ < j) (h12 : r₁ < r₂) (ht2 : t < r₂) :
    simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = true := by
  rw [simPickP1_def]; simp [Nat.ne_of_lt hk₂, Nat.ne_of_lt hk₁, not_le.mpr ht2, h12]

private lemma simPickP1_false_of_lt {i j : ℕ} (prioP1 : Bool) (t r₁ r₂ : ℝ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < i) (hk₂ : k₂ < j) (h21 : r₂ < r₁) (ht1 : t < r₁) :
    simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = false := by
  rw [simPickP1_def]
  simp [Nat.ne_of_lt hk₂, Nat.ne_of_lt hk₁, not_le.mpr ht1, not_lt.mpr (le_of_lt h21), h21]

private lemma sum_diff_at_zero {n : ℕ} (hn : 0 < n) (a : ℝ) (f g : Fin n → ℝ) (c : ℝ)
    (h0 : f ⟨0, hn⟩ - g ⟨0, hn⟩ = c) (hpos : ∀ l : Fin n, 1 ≤ l.val → f l = g l) :
    (∑ l : Fin n, ((n - l.val : ℕ) : ℝ) ^ a * (f l - g l)) = (n : ℝ) ^ a * c := by
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp [h0]
  · intro l _ hl
    have hp : 1 ≤ l.val := Nat.pos_of_ne_zero fun h ↦ hl (Fin.ext h)
    simp [hpos l hp]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

private lemma simStep_soloP1_waitNeedy1_eq_zero_of_le {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hcs : ∀ l, 0 ≤ sched.serviceContent l) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₁ : ℕ) (hk₁ : k₁ ≤ i) (htr : t ≤ r₁) (l : Fin i) (hl : k₁ ≤ l.val) :
    (simStep sched hij prioP1 t r₁ r₂ k₁ j hk₁ le_rfl).waitNeedy₁ l = 0 := by
  induction hfuel : i - k₁ generalizing t r₁ r₂ k₁ with
  | zero => omega
  | succ n ih =>
    have hk₁lt : k₁ < i := by omega
    have hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ j = true := by simp [simPickP1_def]
    rw [simStep_pickP1 sched hij prioP1 t r₁ r₂ k₁ j hk₁ le_rfl (by omega) hpick hk₁lt]
    dsimp only
    set dep := max t r₁ + sched.serviceNeedy ⟨k₁, lt_of_lt_of_le hk₁lt hij⟩
    set nextR₁ :=
      if hnext : k₁ + 1 < i then dep + sched.serviceContent ⟨k₁, by have := hij; omega⟩ else dep
    have hdep_le : dep ≤ nextR₁ := by
      dsimp only [nextR₁]; split_ifs <;> [exact le_add_of_nonneg_right (hcs _); exact le_rfl]
    by_cases hlk : l.val = k₁
    · simp only [hlk, ↓reduceIte, max_eq_right htr, sub_self]
    · simp only [hlk, ↓reduceIte]
      exact ih dep nextR₁ r₂ (k₁ + 1) hk₁lt hdep_le (by omega) (by omega)

private lemma simStep_swap_eq {i : ℕ} (sched : TwoPatientSchedule i i)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ i) :
    (simStep sched le_rfl true t r₁ r₂ k₁ k₂ hk₁ hk₂).waitNeedy₁ =
      (simStep sched le_rfl false t r₂ r₁ k₂ k₁ hk₂ hk₁).waitNeedy₂ ∧
    (simStep sched le_rfl true t r₁ r₂ k₁ k₂ hk₁ hk₂).waitNeedy₂ =
      (simStep sched le_rfl false t r₂ r₁ k₂ k₁ hk₂ hk₁).waitNeedy₁ := by
  induction hfuel : (i - k₁) + (i - k₂) generalizing t r₁ r₂ k₁ k₂ with
  | zero =>
    rw [simStep_done sched le_rfl true t r₁ r₂ k₁ k₂ hk₁ hk₂ ⟨by omega, by omega⟩,
      simStep_done sched le_rfl false t r₂ r₁ k₂ k₁ hk₂ hk₁ ⟨by omega, by omega⟩]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hnot1 : ¬(k₁ = i ∧ k₂ = i) := by omega
    have hnot2 : ¬(k₂ = i ∧ k₁ = i) := by omega
    have hswap : simPickP1 i i false t r₂ r₁ k₂ k₁ = !(simPickP1 i i true t r₁ r₂ k₁ k₂) := by
      by_cases hk₁eq : k₁ = i
      · simp [simPickP1_def, hk₁eq, Nat.ne_of_lt (by omega : k₂ < i)]
      · by_cases hk₂eq : k₂ = i
        · simp [simPickP1_def, hk₂eq, hk₁eq]
        · exact simPickP1_swap_of_lt le_rfl t r₁ r₂ (by omega) (by omega)
    by_cases hpick : simPickP1 i i true t r₁ r₂ k₁ k₂
    · have hk₁lt : k₁ < i := simPickP1_true_lt hk₁ hnot1 hpick
      have hpick2 : simPickP1 i i false t r₂ r₁ k₂ k₁ = false := by rw [hswap, hpick]; rfl
      rw [simStep_pickP1 sched le_rfl true t r₁ r₂ k₁ k₂ hk₁ hk₂ hnot1 hpick hk₁lt,
        simStep_pickP2 sched le_rfl false t r₂ r₁ k₂ k₁ hk₂ hk₁ hnot2 hpick2 hk₁lt]
      dsimp only
      set dep := max t r₁ + sched.serviceNeedy ⟨k₁, hk₁lt⟩
      set nextR :=
        if hnext : k₁ + 1 < i then dep + sched.serviceContent ⟨k₁, by omega⟩ else dep
      have hrec := ih dep nextR r₂ (k₁ + 1) k₂ hk₁lt hk₂ (by omega)
      refine ⟨?_, hrec.2⟩; ext l; simp only [hrec.1]
    · have hpickF : simPickP1 i i true t r₁ r₂ k₁ k₂ = false := Bool.eq_false_iff.mpr hpick
      have hk₂lt : k₂ < i := simPickP1_false_lt hk₂ hpickF
      have hpick2 : simPickP1 i i false t r₂ r₁ k₂ k₁ = true := by rw [hswap, hpickF]; rfl
      rw [simStep_pickP2 sched le_rfl true t r₁ r₂ k₁ k₂ hk₁ hk₂ hnot1 hpickF hk₂lt,
        simStep_pickP1 sched le_rfl false t r₂ r₁ k₂ k₁ hk₂ hk₁ hnot2 hpick2 hk₂lt]
      dsimp only
      set dep := max t r₂ + sched.serviceNeedy ⟨k₂, hk₂lt⟩
      set nextR :=
        if hnext : k₂ + 1 < i then dep + sched.serviceContent ⟨k₂, by omega⟩ else dep
      have hrec := ih dep r₁ nextR k₁ (k₂ + 1) hk₁ hk₂lt (by omega)
      refine ⟨hrec.1, ?_⟩; ext l; simp only [hrec.2]

/-- When `i = j`, systems `s₁` and `s₂` are symmetric and incur identical holding costs for every
exponent `a : ℝ`. -/
lemma totalCost1_eq_totalCost2_of_eq {i : ℕ} (sched : TwoPatientSchedule i i) (a : ℝ) :
    totalCost1 sched le_rfl a = totalCost2 sched le_rfl a := by
  have hswap := simStep_swap_eq sched 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
  rw [totalCost1_def, totalCost2_def, runTotalCost_def, runTotalCost_def,
    runSystem1_def, runSystem2_def, hswap.1, hswap.2]
  simp only [Fin.eta]; ring

private lemma simStep_wait_eq_zero_of_serviceNeedy_zero {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hns : ∀ l, sched.serviceNeedy l = 0)
    (hcs : ∀ l, 0 ≤ sched.serviceContent l) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    (h1 : k₁ < i → t ≤ r₁) (h2 : k₂ < j → t ≤ r₂) :
    (∀ l : Fin i, k₁ ≤ l.val → (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).waitNeedy₁ l = 0) ∧
    (∀ l : Fin j, k₂ ≤ l.val →
      (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).waitNeedy₂ l = 0) := by
  induction hfuel : (i - k₁) + (j - k₂) generalizing t r₁ r₂ k₁ k₂ with
  | zero =>
    rw [simStep_done sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂ ⟨by omega, by omega⟩]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ n ih =>
    have hnot : ¬(k₁ = i ∧ k₂ = j) := by omega
    by_cases hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂
    · have hk₁lt : k₁ < i := simPickP1_true_lt hk₁ hnot hpick
      have htr1 : t ≤ r₁ := h1 hk₁lt
      rw [simStep_pickP1 sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂ hnot hpick hk₁lt]; dsimp only
      set dep := max t r₁ + sched.serviceNeedy ⟨k₁, lt_of_lt_of_le hk₁lt hij⟩
      set nextR₁ := if hnext : k₁ + 1 < i then
        dep + sched.serviceContent ⟨k₁, by have := hij; omega⟩ else dep
      have hdep_eq : dep = r₁ := by dsimp only [dep]; rw [max_eq_right htr1, hns _, add_zero]
      have hdep_le : dep ≤ nextR₁ := by
        dsimp only [nextR₁]; split_ifs <;> [exact le_add_of_nonneg_right (hcs _); exact le_rfl]
      have h2' : k₂ < j → dep ≤ r₂ := fun hk₂lt ↦ by
        rw [hdep_eq]; have htr2 := h2 hk₂lt; rw [simPickP1_def] at hpick
        split_ifs at hpick <;> first | omega | linarith
      have hih := ih dep nextR₁ r₂ (k₁ + 1) k₂ hk₁lt hk₂ (fun _ ↦ hdep_le) h2' (by omega)
      refine ⟨fun l hl ↦ ?_, hih.2⟩
      by_cases hlk : l.val = k₁
      · simp only [hlk, ↓reduceIte, max_eq_right htr1, sub_self]
      · simp only [hlk, ↓reduceIte]; exact hih.1 l (by omega)
    · have hpickF : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = false := Bool.eq_false_iff.mpr hpick
      have hk₂lt : k₂ < j := simPickP1_false_lt hk₂ hpickF
      have htr2 : t ≤ r₂ := h2 hk₂lt
      rw [simStep_pickP2 sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂ hnot hpickF hk₂lt]; dsimp only
      set dep := max t r₂ + sched.serviceNeedy ⟨k₂, hk₂lt⟩
      set nextR₂ := if hnext : k₂ + 1 < j then dep + sched.serviceContent ⟨k₂, by omega⟩ else dep
      have hdep_eq : dep = r₂ := by dsimp only [dep]; rw [max_eq_right htr2, hns _, add_zero]
      have hdep_le : dep ≤ nextR₂ := by
        dsimp only [nextR₂]; split_ifs <;> [exact le_add_of_nonneg_right (hcs _); exact le_rfl]
      have h1' : k₁ < i → dep ≤ r₁ := fun hk₁lt ↦ by
        rw [hdep_eq]; have htr1 := h1 hk₁lt; rw [simPickP1_def] at hpickF
        split_ifs at hpickF <;> first | omega | linarith
      have hih := ih dep r₁ nextR₂ k₁ (k₂ + 1) hk₁ hk₂lt h1' (fun _ ↦ hdep_le) (by omega)
      refine ⟨hih.1, fun l hl ↦ ?_⟩
      by_cases hlk : l.val = k₂
      · simp only [hlk, ↓reduceIte, max_eq_right htr2, sub_self]
      · simp only [hlk, ↓reduceIte]; exact hih.2 l (by omega)

/-- When all needy-stage durations are zero and content durations are nonnegative, every waiting
time vanishes and `totalCost1` equals `totalCost2`. -/
lemma totalCost1_eq_totalCost2_of_serviceNeedy_zero {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hns : ∀ l, sched.serviceNeedy l = 0)
    (hcs : ∀ l, 0 ≤ sched.serviceContent l) (a : ℝ) :
    totalCost1 sched hij a = totalCost2 sched hij a := by
  have hw1 := simStep_wait_eq_zero_of_serviceNeedy_zero sched hij hns hcs true 0 0 0 0 0
    (Nat.zero_le _) (Nat.zero_le _) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hw2 := simStep_wait_eq_zero_of_serviceNeedy_zero sched hij hns hcs false 0 0 0 0 0
    (Nat.zero_le _) (Nat.zero_le _) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  symm; rw [← sub_eq_zero, totalCost2_sub_totalCost1, runSystem1_def, runSystem2_def]
  simp [hw1.1, hw1.2, hw2.1, hw2.2]

private lemma runSystem1_ofConst_content_zero_p1 {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    {sNs : ℝ} (hns : 0 < sNs) (k₁ : ℕ) (hk₁ : k₁ ≤ i) :
    let run := simStep (TwoPatientSchedule.ofConst i j sNs 0) hij true
      ((k₁ : ℝ) * sNs) ((k₁ : ℝ) * sNs) 0 k₁ 0 hk₁ (Nat.zero_le _)
    (∀ l : Fin i, k₁ ≤ l.val → run.waitNeedy₁ l = 0) ∧
    run.waitNeedy₂ ⟨0, lt_of_lt_of_le hi hij⟩ = (i : ℝ) * sNs ∧
    (∀ l : Fin j, 0 < l.val → run.waitNeedy₂ l = 0) := by
  induction hdiff : i - k₁ generalizing k₁ with
  | zero =>
    have heq : k₁ = i := by omega
    subst k₁
    have hj : 0 < j := lt_of_lt_of_le hi hij
    have hpick : simPickP1 i j true ((i : ℝ) * sNs) ((i : ℝ) * sNs) 0 i 0 = false := by
      simp [simPickP1_def, Nat.ne_of_lt hj]
    rw [simStep_pickP2 (TwoPatientSchedule.ofConst i j sNs 0) hij true
      ((i : ℝ) * sNs) ((i : ℝ) * sNs) 0 i 0 hk₁ (Nat.zero_le _) (by omega) hpick hj]; dsimp only
    simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent,
      add_zero]
    have hnn : 0 ≤ (i : ℝ) * sNs := mul_nonneg (Nat.cast_nonneg _) hns.le
    refine ⟨fun l hl ↦ by omega, by simp [max_eq_left hnn], fun l hl ↦ ?_⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hl)]
    have hle : max ((i : ℝ) * sNs) 0 + sNs ≤
        if _ : 0 + 1 < j then max ((i : ℝ) * sNs) 0 + sNs else max ((i : ℝ) * sNs) 0 + sNs := by
      split_ifs <;> exact le_rfl
    exact simStep_soloP2_waitNeedy2_eq_zero_of_le (TwoPatientSchedule.ofConst i j sNs 0) hij
      (fun _ ↦ le_rfl) true _ ((i : ℝ) * sNs) _ 1 hj hle l hl
  | succ n ih =>
    have hk₁lt : k₁ < i := by omega
    have hnn : 0 ≤ (k₁ : ℝ) * sNs := mul_nonneg (Nat.cast_nonneg _) hns.le
    have hpick := simPickP1_both_ready true ((k₁ : ℝ) * sNs) ((k₁ : ℝ) * sNs) 0
      hk₁lt (lt_of_lt_of_le hi hij) le_rfl hnn
    rw [simStep_pickP1 (TwoPatientSchedule.ofConst i j sNs 0) hij true
      ((k₁ : ℝ) * sNs) ((k₁ : ℝ) * sNs) 0 k₁ 0 hk₁ (Nat.zero_le _) (by omega) hpick hk₁lt]
    dsimp only
    simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent,
      max_self, sub_self, add_zero]
    have hif : (if hnext : k₁ + 1 < i then (k₁ : ℝ) * sNs + sNs else (k₁ : ℝ) * sNs + sNs) =
        (k₁ : ℝ) * sNs + sNs := by split_ifs <;> rfl
    rw [hif, show (k₁ : ℝ) * sNs + sNs = ((k₁ + 1 : ℕ) : ℝ) * sNs by push_cast; ring]
    have hrec := ih (k₁ + 1) hk₁lt (by omega)
    refine ⟨fun l hl ↦ ?_, hrec.2.1, hrec.2.2⟩
    by_cases hlk : l.val = k₁
    · simp only [hlk, ↓reduceIte]
    · simp only [hlk, ↓reduceIte]; exact hrec.1 l (by omega)

private lemma runSystem2_ofConst_content_zero_p2 {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    {sNs : ℝ} (hns : 0 < sNs) (k₂ : ℕ) (hk₂ : k₂ ≤ j) :
    let run := simStep (TwoPatientSchedule.ofConst i j sNs 0) hij false
      ((k₂ : ℝ) * sNs) 0 ((k₂ : ℝ) * sNs) 0 k₂ (Nat.zero_le _) hk₂
    (∀ l : Fin j, k₂ ≤ l.val → run.waitNeedy₂ l = 0) ∧
    run.waitNeedy₁ ⟨0, hi⟩ = (j : ℝ) * sNs ∧
    (∀ l : Fin i, 0 < l.val → run.waitNeedy₁ l = 0) := by
  induction hdiff : j - k₂ generalizing k₂ with
  | zero =>
    have heq : k₂ = j := by omega
    subst k₂
    have hpick : simPickP1 i j false ((j : ℝ) * sNs) 0 ((j : ℝ) * sNs) 0 j = true := by
      simp [simPickP1_def]
    rw [simStep_pickP1 (TwoPatientSchedule.ofConst i j sNs 0) hij false
      ((j : ℝ) * sNs) 0 ((j : ℝ) * sNs) 0 j (Nat.zero_le _) hk₂ (by omega) hpick hi]; dsimp only
    simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent,
      add_zero]
    have hnn : 0 ≤ (j : ℝ) * sNs := mul_nonneg (Nat.cast_nonneg _) hns.le
    refine ⟨fun l hl ↦ by omega, by simp [max_eq_left hnn], fun l hl ↦ ?_⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hl)]
    have hle : max ((j : ℝ) * sNs) 0 + sNs ≤
        if _ : 0 + 1 < i then max ((j : ℝ) * sNs) 0 + sNs else max ((j : ℝ) * sNs) 0 + sNs := by
      split_ifs <;> exact le_rfl
    exact simStep_soloP1_waitNeedy1_eq_zero_of_le (TwoPatientSchedule.ofConst i j sNs 0) hij
      (fun _ ↦ le_rfl) false _ _ ((j : ℝ) * sNs) 1 hi hle l hl
  | succ n ih =>
    have hk₂lt : k₂ < j := by omega
    have hnn : 0 ≤ (k₂ : ℝ) * sNs := mul_nonneg (Nat.cast_nonneg _) hns.le
    have hpick := simPickP1_both_ready false ((k₂ : ℝ) * sNs) 0 ((k₂ : ℝ) * sNs)
      hi hk₂lt hnn le_rfl
    rw [simStep_pickP2 (TwoPatientSchedule.ofConst i j sNs 0) hij false
      ((k₂ : ℝ) * sNs) 0 ((k₂ : ℝ) * sNs) 0 k₂ (Nat.zero_le _) hk₂ (by omega) hpick hk₂lt]
    dsimp only
    simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent,
      max_self, sub_self, add_zero]
    have hif : (if hnext : k₂ + 1 < j then (k₂ : ℝ) * sNs + sNs else (k₂ : ℝ) * sNs + sNs) =
        (k₂ : ℝ) * sNs + sNs := by split_ifs <;> rfl
    rw [hif, show (k₂ : ℝ) * sNs + sNs = ((k₂ + 1 : ℕ) : ℝ) * sNs by push_cast; ring]
    have hrec := ih (k₂ + 1) hk₂lt (by omega)
    refine ⟨fun l hl ↦ ?_, hrec.2.1, hrec.2.2⟩
    by_cases hlk : l.val = k₂
    · simp only [hlk, ↓reduceIte]
    · simp only [hlk, ↓reduceIte]; exact hrec.1 l (by omega)

private lemma totalCost2_sub_totalCost1_ofConst_content_zero {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    {sNs : ℝ} (hns : 0 < sNs) (a : ℝ) :
    totalCost2 (TwoPatientSchedule.ofConst i j sNs 0) hij a -
        totalCost1 (TwoPatientSchedule.ofConst i j sNs 0) hij a =
      ((i : ℝ) ^ a * (j : ℝ) - (j : ℝ) ^ a * (i : ℝ)) * sNs := by
  have hw1 := runSystem1_ofConst_content_zero_p1 hi hij hns 0 (Nat.zero_le _)
  have hw2 := runSystem2_ofConst_content_zero_p2 hi hij hns 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, zero_mul] at hw1 hw2
  rw [totalCost2_sub_totalCost1, runSystem1_def, runSystem2_def]
  rw [sum_diff_at_zero hi a _ _ ((j : ℝ) * sNs)
      (by simp [hw1.1 ⟨0, hi⟩ (Nat.zero_le _), hw2.2.1])
      (fun l hl ↦ by simp [hw1.1 l (Nat.zero_le _), hw2.2.2 l hl]),
    sum_diff_at_zero (lt_of_lt_of_le hi hij) a _ _ (-((i : ℝ) * sNs))
      (by simp [hw2.1 ⟨0, lt_of_lt_of_le hi hij⟩ (Nat.zero_le _), hw1.2.1])
      (fun l hl ↦ by simp [hw2.1 l (Nat.zero_le _), hw1.2.2 l hl])]
  ring

private lemma strictMonoOn_rpow_succ_sub {v : ℝ} (hv : 0 < v) :
    StrictMonoOn (fun a : ℝ ↦ (v + 1) ^ a - v ^ a) (Set.Ici 0) := by
  intro a₁ ha₁ a₂ _ ha
  dsimp only
  have hv1 : 1 < v + 1 := by linarith
  rcases le_or_gt v 1 with hvle | hvgt
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hv hvle (le_of_lt ha)
    have h2 := Real.rpow_lt_rpow_of_exponent_lt hv1 ha
    linarith
  · set d := a₂ - a₁
    have hd : 0 < d := sub_pos.mpr ha
    have ha2 : a₂ = a₁ + d := by ring
    have hfac1 : v ^ a₂ - v ^ a₁ = v ^ a₁ * (v ^ d - 1) := by rw [ha2, Real.rpow_add hv]; ring
    have hfac2 : (v + 1) ^ a₂ - (v + 1) ^ a₁ = (v + 1) ^ a₁ * ((v + 1) ^ d - 1) := by
      rw [ha2, Real.rpow_add (by linarith)]; ring
    have hpow1 : 0 < v ^ a₁ := Real.rpow_pos_of_pos hv a₁
    have hpow2 : v ^ a₁ ≤ (v + 1) ^ a₁ := Real.rpow_le_rpow (le_of_lt hv) (by linarith) ha₁
    have hd1 : 0 < v ^ d - 1 := sub_pos.mpr (Real.one_lt_rpow hvgt hd)
    have hd2 : v ^ d - 1 < (v + 1) ^ d - 1 :=
      sub_lt_sub_right (Real.rpow_lt_rpow (le_of_lt hv) (by linarith) hd) 1
    have hmul := mul_lt_mul' hpow2 hd2 (le_of_lt hd1) (lt_of_lt_of_le hpow1 hpow2)
    linarith

private lemma runSystem1_ofConst_two_steps {i j : ℕ} (hi : 0 < i) (hij : i < j)
    {sNs sCs : ℝ} (hns : 0 < sNs) (hcs : 0 < sCs) :
    let rest := simStep (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) true
      (sNs + sNs) (if _ : 1 < i then sNs + sCs else sNs) (sNs + sNs + sCs)
      1 1 hi (le_of_lt (lt_of_le_of_lt hi hij))
    (runSystem1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)).waitNeedy₁ =
      (fun l : Fin i ↦ if l.val = 0 then 0 else rest.waitNeedy₁ l) ∧
    (runSystem1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)).waitNeedy₂ =
      (fun l : Fin j ↦ if l.val = 0 then sNs else rest.waitNeedy₂ l) := by
  have hj : 0 < j := lt_trans hi hij
  have hj1 : 1 < j := lt_of_le_of_lt hi hij
  have hpick0 := simPickP1_both_ready true 0 0 0 hi hj le_rfl le_rfl
  rw [runSystem1_def, simStep_pickP1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) true
    0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (by omega) hpick0 hi]; dsimp only
  simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent,
    max_self, zero_add, sub_self]
  have hpick1 : simPickP1 i j true sNs (if _ : 1 < i then sNs + sCs else sNs) 0 1 0 = false := by
    by_cases h1 : 1 < i
    · simp only [h1, ↓reduceDIte]
      exact simPickP1_false_of_lt true sNs (sNs + sCs) 0 h1 hj (by linarith) (by linarith)
    · simp [simPickP1_def, Nat.ne_of_lt hj, show 1 = i by omega]
  rw [simStep_pickP2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) true sNs
    (if _ : 1 < i then sNs + sCs else sNs) 0 1 0 hi (Nat.zero_le _) (by omega) hpick1 hj]
  dsimp only
  simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent,
    hj1, ↓reduceDIte]
  rw [max_eq_left hns.le, sub_zero]
  exact ⟨rfl, rfl⟩

private lemma runSystem2_ofConst_two_steps {i j : ℕ} (hi : 0 < i) (hij : i < j)
    {sNs sCs : ℝ} (hns : 0 < sNs) (hcs : 0 < sCs) :
    let rest := simStep (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) false
      (sNs + sNs) (if _ : 1 < i then sNs + sNs + sCs else sNs + sNs) (sNs + sCs)
      1 1 hi (le_of_lt (lt_of_le_of_lt hi hij))
    (runSystem2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)).waitNeedy₁ =
      (fun l : Fin i ↦ if l.val = 0 then sNs else rest.waitNeedy₁ l) ∧
    (runSystem2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)).waitNeedy₂ =
      (fun l : Fin j ↦ if l.val = 0 then 0 else rest.waitNeedy₂ l) := by
  have hj : 0 < j := lt_trans hi hij
  have hj1 : 1 < j := lt_of_le_of_lt hi hij
  have hpick0 := simPickP1_both_ready false 0 0 0 hi hj le_rfl le_rfl
  rw [runSystem2_def, simStep_pickP2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) false
    0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (by omega) hpick0 hj]; dsimp only
  simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent,
    max_self, zero_add, sub_self, hj1, ↓reduceDIte]
  have hpick1 := simPickP1_true_of_lt false sNs 0 (sNs + sCs) hi hj1 (by linarith) (by linarith)
  rw [simStep_pickP1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) false sNs 0
    (sNs + sCs) 0 1 (Nat.zero_le _) (le_of_lt hj1) (by omega) hpick1 hi]; dsimp only
  simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent]
  rw [max_eq_left hns.le, sub_zero]
  exact ⟨rfl, rfl⟩

private def constLtInv (sNs sCs : ℝ) (i cutoff : ℕ) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) : Prop :=
  (k₁ < i ∧ k₂ + (i - k₁) = cutoff ∧ r₁ + (sNs - sCs) = t ∧ r₂ = t + sCs) ∨
  (k₂ < cutoff ∧ (k₂ + 1) + (i - k₁) = cutoff ∧ r₂ + (sNs - sCs) = t ∧
    (k₁ < i → r₁ = t + sCs)) ∨
  (k₁ = i ∧ k₂ = cutoff ∧ t ≤ r₂)

private lemma simStep_ofConst_lt_inv {i j cutoff : ℕ} (hij : i < j) (hcut : cutoff ≤ i + 1)
    {sNs sCs : ℝ} (hcs : 0 < sCs) (hdiff : sCs < sNs) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ cutoff) (hk₂j : k₂ ≤ j)
    (hinv : constLtInv sNs sCs i cutoff t r₁ r₂ k₁ k₂) :
    (∀ l : Fin i, k₁ ≤ l.val →
      (simStep (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) prioP1
        t r₁ r₂ k₁ k₂ hk₁ hk₂j).waitNeedy₁ l = sNs - sCs) ∧
    (∀ l : Fin j, k₂ ≤ l.val → l.val < cutoff →
      (simStep (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) prioP1
        t r₁ r₂ k₁ k₂ hk₁ hk₂j).waitNeedy₂ l = sNs - sCs) ∧
    (∀ l : Fin j, cutoff ≤ l.val →
      (simStep (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) prioP1
        t r₁ r₂ k₁ k₂ hk₁ hk₂j).waitNeedy₂ l = 0) := by
  induction hfuel : (i - k₁) + (cutoff - k₂) generalizing t r₁ r₂ k₁ k₂ with
  | zero =>
    have hk₁eq : k₁ = i := by omega
    have hk₂eq : k₂ = cutoff := by omega
    subst k₁; subst k₂
    rcases hinv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, htr⟩
    · omega
    · omega
    · exact ⟨fun l hl ↦ by omega, fun l hl hlt ↦ by omega, fun l hle ↦
        simStep_soloP2_waitNeedy2_eq_zero_of_le (TwoPatientSchedule.ofConst i j sNs sCs)
          (le_of_lt hij) (fun _ ↦ hcs.le) prioP1 t r₁ r₂ cutoff hk₂j htr l hle⟩
  | succ n ih =>
    rcases hinv with ⟨hk1lt, hsum, hr1, hr2⟩ | ⟨hk2lt, hsum, hr2, hr1⟩ | ⟨hk1eq, hk2eq, _⟩
    · have hkj : k₂ < j := by omega
      have hpick := simPickP1_true_of_lt prioP1 t r₁ r₂ hk1lt hkj (by linarith) (by linarith)
      rw [simStep_pickP1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) prioP1
        t r₁ r₂ k₁ k₂ hk₁ hk₂j (by omega) hpick hk1lt]; dsimp only
      simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent]
      rw [max_eq_left (by linarith)]
      have hinv' : constLtInv sNs sCs i cutoff (t + sNs)
          (if hnext : k₁ + 1 < i then t + sNs + sCs else t + sNs) r₂ (k₁ + 1) k₂ :=
        Or.inr (Or.inl ⟨by omega, by omega, by linarith, fun hk1' ↦ by simp [hk1']⟩)
      have hih := ih (t + sNs) _ r₂ (k₁ + 1) k₂ hk1lt hk₂ hk₂j hinv' (by omega)
      refine ⟨fun l hl ↦ ?_, hih.2.1, hih.2.2⟩
      by_cases hlk : l.val = k₁
      · simp only [hlk, ↓reduceIte]; linarith
      · simp only [hlk, ↓reduceIte]; exact hih.1 l (by omega)
    · have hkj : k₂ < j := by omega
      have hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = false := by
        by_cases hk1 : k₁ = i
        · simp [simPickP1_def, Nat.ne_of_lt hkj, hk1]
        · exact simPickP1_false_of_lt prioP1 t r₁ r₂ (by omega) hkj
            (by linarith [hr1 (by omega)]) (by linarith [hr1 (by omega)])
      rw [simStep_pickP2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) prioP1
        t r₁ r₂ k₁ k₂ hk₁ hk₂j (by omega) hpick hkj]; dsimp only
      simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent]
      rw [max_eq_left (by linarith)]
      have hinv' : constLtInv sNs sCs i cutoff (t + sNs) r₁
          (if hnext : k₂ + 1 < j then t + sNs + sCs else t + sNs) k₁ (k₂ + 1) := by
        by_cases hk1 : k₁ < i
        · exact Or.inl ⟨hk1, by omega, by linarith [hr1 hk1], by simp [show k₂ + 1 < j by omega]⟩
        · exact Or.inr (Or.inr ⟨by omega, by omega, by split_ifs <;> linarith⟩)
      have hih := ih (t + sNs) r₁ _ k₁ (k₂ + 1) hk₁ hk2lt hkj hinv' (by omega)
      refine ⟨hih.1, fun l hl hlt ↦ ?_, fun l hle ↦ ?_⟩
      · by_cases hlk : l.val = k₂
        · simp only [hlk, ↓reduceIte]; linarith
        · simp only [hlk, ↓reduceIte]; exact hih.2.1 l (by omega) hlt
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact hih.2.2 l hle
    · omega

private lemma runSystem_ofConst_lt_waits {i j : ℕ} (hi : 0 < i) (hij : i < j) {sNs sCs : ℝ}
    (hcs : 0 < sCs) (hdiff : sCs < sNs) :
    let r₁ := runSystem1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)
    let r₂ := runSystem2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)
    r₁.waitNeedy₁ ⟨0, hi⟩ = 0 ∧ (∀ l : Fin i, 1 ≤ l.val → r₁.waitNeedy₁ l = sNs - sCs) ∧
    r₁.waitNeedy₂ ⟨0, lt_trans hi hij⟩ = sNs ∧
    (∀ l : Fin j, 1 ≤ l.val → l.val < i → r₁.waitNeedy₂ l = sNs - sCs) ∧
    (∀ l : Fin j, i ≤ l.val → r₁.waitNeedy₂ l = 0) ∧
    r₂.waitNeedy₁ ⟨0, hi⟩ = sNs ∧ (∀ l : Fin i, 1 ≤ l.val → r₂.waitNeedy₁ l = sNs - sCs) ∧
    r₂.waitNeedy₂ ⟨0, lt_trans hi hij⟩ = 0 ∧
    (∀ l : Fin j, 1 ≤ l.val → l.val ≤ i → r₂.waitNeedy₂ l = sNs - sCs) ∧
    (∀ l : Fin j, i < l.val → r₂.waitNeedy₂ l = 0) := by
  have hj1 : 1 < j := lt_of_le_of_lt hi hij
  have hns : 0 < sNs := lt_trans hcs hdiff
  obtain ⟨h1a, h1b⟩ := runSystem1_ofConst_two_steps hi hij hns hcs
  obtain ⟨h2a, h2b⟩ := runSystem2_ofConst_two_steps hi hij hns hcs
  have hinv1 : constLtInv sNs sCs i i (sNs + sNs)
      (if _ : 1 < i then sNs + sCs else sNs) (sNs + sNs + sCs) 1 1 := by
    by_cases h1 : 1 < i
    · exact Or.inl ⟨h1, by omega, by simp [h1], rfl⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega, by linarith⟩)
  have hrest1 := simStep_ofConst_lt_inv hij (Nat.le_succ i) hcs hdiff true (sNs + sNs)
    (if _ : 1 < i then sNs + sCs else sNs) (sNs + sNs + sCs) 1 1 hi hi (le_of_lt hj1) hinv1
  have hinv2 : constLtInv sNs sCs i (i + 1) (sNs + sNs)
      (if _ : 1 < i then sNs + sNs + sCs else sNs + sNs) (sNs + sCs) 1 1 :=
    Or.inr (Or.inl ⟨by omega, by omega, by ring, fun h1 ↦ by simp [h1]⟩)
  have hrest2 := simStep_ofConst_lt_inv hij le_rfl hcs hdiff false (sNs + sNs)
    (if _ : 1 < i then sNs + sNs + sCs else sNs + sNs) (sNs + sCs)
    1 1 hi (Nat.le_succ_of_le hi) (le_of_lt hj1) hinv2
  refine ⟨by simp [h1a], fun l hl ↦ ?_, by simp [h1b], fun l hl hli ↦ ?_, fun l hli ↦ ?_,
    by simp [h2a], fun l hl ↦ ?_, by simp [h2b], fun l hl hli ↦ ?_, fun l hli ↦ ?_⟩
  · simpa [h1a, Nat.ne_of_gt hl] using hrest1.1 l hl
  · simpa [h1b, Nat.ne_of_gt hl] using hrest1.2.1 l hl hli
  · simpa [h1b, Nat.ne_of_gt (lt_of_lt_of_le hi hli)] using hrest1.2.2 l hli
  · simpa [h2a, Nat.ne_of_gt hl] using hrest2.1 l hl
  · simpa [h2b, Nat.ne_of_gt hl] using hrest2.2.1 l hl (Nat.lt_succ_of_le hli)
  · simpa [h2b, Nat.ne_of_gt (lt_trans hi hli)] using hrest2.2.2 l hli

private lemma totalCost2_sub_totalCost1_ofConst_lt {i j : ℕ} (hi : 0 < i) (hij : i < j)
    {sNs sCs : ℝ} (hcs : 0 < sCs) (hdiff : sCs < sNs) (a : ℝ) :
    totalCost2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) a -
        totalCost1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) a =
      ((i : ℝ) ^ a - (j : ℝ) ^ a) * sNs + ((j - i : ℕ) : ℝ) ^ a * (sNs - sCs) := by
  obtain ⟨h110, h11, h120, h12, h12ge, h210, h21, h220, h22, h22gt⟩ :=
    runSystem_ofConst_lt_waits hi hij hcs hdiff
  rw [totalCost2_sub_totalCost1]
  have hsum1 : (∑ l : Fin i, ((i - l.val : ℕ) : ℝ) ^ a *
      ((runSystem2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)).waitNeedy₁ l -
        (runSystem1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)).waitNeedy₁ l)) =
      (i : ℝ) ^ a * sNs :=
    sum_diff_at_zero hi a _ _ sNs (by simp [h110, h210]) fun l hl ↦ by simp [h11 l hl, h21 l hl]
  let f : Fin j → ℝ := fun l ↦ ((j - l.val : ℕ) : ℝ) ^ a *
    ((runSystem2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)).waitNeedy₂ l -
      (runSystem1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)).waitNeedy₂ l)
  have hsum2 : ∑ l : Fin j, f l = -((j : ℝ) ^ a * sNs) + ((j - i : ℕ) : ℝ) ^ a * (sNs - sCs) := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (⟨0, lt_trans hi hij⟩ : Fin j))]
    have herase : ∑ l ∈ Finset.univ.erase (⟨0, lt_trans hi hij⟩ : Fin j), f l = f ⟨i, hij⟩ := by
      refine Finset.sum_eq_single (⟨i, hij⟩ : Fin j) ?_ ?_
      · intro l hl hne
        have hl0 : 1 ≤ l.val := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h0)
        dsimp only [f]
        rcases lt_trichotomy l.val i with hlt | heq | hgt
        · simp [h12 l hl0 hlt, h22 l hl0 (le_of_lt hlt)]
        · exact absurd (Fin.ext heq) hne
        · simp [h12ge l (le_of_lt hgt), h22gt l hgt]
      · exact fun hnot ↦ absurd (Finset.mem_erase.mpr
          ⟨fun heq ↦ absurd (congrArg Fin.val heq) (Nat.ne_of_gt hi), Finset.mem_univ _⟩) hnot
    rw [herase]; dsimp only [f]
    simp only [Nat.sub_zero, h120, h220, h12ge ⟨i, hij⟩ le_rfl,
      h22 ⟨i, hij⟩ (Nat.succ_le_of_lt hi) le_rfl]
    ring
  change _ + ∑ l : Fin j, f l = _
  rw [hsum1, hsum2]; ring

private def constLeInv (sNs sCs : ℝ) (i j : ℕ) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) : Prop :=
  (k₁ < i → t ≤ r₁) ∧ (k₂ < j → t ≤ r₂) ∧
  (k₁ < i → k₂ < j → (r₁ + sNs ≤ r₂ ∧ r₂ ≤ r₁ + sCs) ∨ (r₂ + sNs ≤ r₁ ∧ r₁ ≤ r₂ + sCs))

private lemma simStep_ofConst_le_inv {i j : ℕ} (hij : i ≤ j) {sNs sCs : ℝ}
    (hns : 0 < sNs) (hle : sNs ≤ sCs) (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ)
    (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j) (hinv : constLeInv sNs sCs i j t r₁ r₂ k₁ k₂) :
    (∀ l : Fin i, k₁ ≤ l.val →
      (simStep (TwoPatientSchedule.ofConst i j sNs sCs) hij prioP1
        t r₁ r₂ k₁ k₂ hk₁ hk₂).waitNeedy₁ l = 0) ∧
    (∀ l : Fin j, k₂ ≤ l.val →
      (simStep (TwoPatientSchedule.ofConst i j sNs sCs) hij prioP1
        t r₁ r₂ k₁ k₂ hk₁ hk₂).waitNeedy₂ l = 0) := by
  induction hfuel : (i - k₁) + (j - k₂) generalizing t r₁ r₂ k₁ k₂ with
  | zero =>
    rw [simStep_done (TwoPatientSchedule.ofConst i j sNs sCs) hij prioP1 t r₁ r₂ k₁ k₂
      hk₁ hk₂ ⟨by omega, by omega⟩]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ n ih =>
    have hnot : ¬(k₁ = i ∧ k₂ = j) := by omega
    rcases hinv with ⟨h1, h2, hsep⟩
    by_cases hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂
    · have hk₁lt : k₁ < i := simPickP1_true_lt hk₁ hnot hpick
      have htr1 : t ≤ r₁ := h1 hk₁lt
      rw [simStep_pickP1 (TwoPatientSchedule.ofConst i j sNs sCs) hij prioP1 t r₁ r₂ k₁ k₂
        hk₁ hk₂ hnot hpick hk₁lt]; dsimp only
      simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent]
      rw [max_eq_right htr1, sub_self]
      have hband : k₂ < j → r₁ + sNs ≤ r₂ ∧ r₂ ≤ r₁ + sCs := fun hk₂lt ↦ by
        rcases hsep hk₁lt hk₂lt with h | h
        · exact h
        · exfalso
          have hF := simPickP1_false_of_lt prioP1 t r₁ r₂ hk₁lt hk₂lt
            (by linarith [h.1]) (by linarith [h.1, h2 hk₂lt])
          simp [hpick] at hF
      have hinv' : constLeInv sNs sCs i j (r₁ + sNs)
          (if _ : k₁ + 1 < i then r₁ + sNs + sCs else r₁ + sNs) r₂ (k₁ + 1) k₂ := by
        refine ⟨fun hk1 ↦ by simp [hk1]; linarith, fun hk2 ↦ (hband hk2).1, fun hk1 hk2 ↦ Or.inr ?_⟩
        simp only [hk1, ↓reduceDIte]
        have hb := hband hk2
        exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
      have hih := ih (r₁ + sNs) _ r₂ (k₁ + 1) k₂ hk₁lt hk₂ hinv' (by omega)
      refine ⟨fun l hl ↦ ?_, hih.2⟩
      by_cases hlk : l.val = k₁
      · simp only [hlk, ↓reduceIte]
      · simp only [hlk, ↓reduceIte]; exact hih.1 l (by omega)
    · have hpickF : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = false := Bool.eq_false_iff.mpr hpick
      have hk₂lt : k₂ < j := simPickP1_false_lt hk₂ hpickF
      have htr2 : t ≤ r₂ := h2 hk₂lt
      rw [simStep_pickP2 (TwoPatientSchedule.ofConst i j sNs sCs) hij prioP1 t r₁ r₂ k₁ k₂
        hk₁ hk₂ hnot hpickF hk₂lt]; dsimp only
      simp only [TwoPatientSchedule.ofConst_serviceNeedy, TwoPatientSchedule.ofConst_serviceContent]
      rw [max_eq_right htr2, sub_self]
      have hband : k₁ < i → r₂ + sNs ≤ r₁ ∧ r₁ ≤ r₂ + sCs := fun hk₁lt ↦ by
        rcases hsep hk₁lt hk₂lt with h | h
        · exfalso
          have hT := simPickP1_true_of_lt prioP1 t r₁ r₂ hk₁lt hk₂lt
            (by linarith [h.1]) (by linarith [h.1, h1 hk₁lt])
          simp [hpickF] at hT
        · exact h
      have hinv' : constLeInv sNs sCs i j (r₂ + sNs) r₁
          (if _ : k₂ + 1 < j then r₂ + sNs + sCs else r₂ + sNs) k₁ (k₂ + 1) := by
        refine ⟨fun hk1 ↦ (hband hk1).1, fun hk2 ↦ by simp [hk2]; linarith, fun hk1 hk2 ↦ Or.inl ?_⟩
        simp only [hk2, ↓reduceDIte]
        have hb := hband hk1
        exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
      have hih := ih (r₂ + sNs) r₁ _ k₁ (k₂ + 1) hk₁ hk₂lt hinv' (by omega)
      refine ⟨hih.1, fun l hl ↦ ?_⟩
      by_cases hlk : l.val = k₂
      · simp only [hlk, ↓reduceIte]
      · simp only [hlk, ↓reduceIte]; exact hih.2 l (by omega)

private lemma runSystem_ofConst_le_waits {i j : ℕ} (hi : 0 < i) (hij : i < j) {sNs sCs : ℝ}
    (hns : 0 < sNs) (hle : sNs ≤ sCs) :
    let r₁ := runSystem1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)
    let r₂ := runSystem2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij)
    (∀ l : Fin i, r₁.waitNeedy₁ l = 0) ∧ r₁.waitNeedy₂ ⟨0, lt_trans hi hij⟩ = sNs ∧
    (∀ l : Fin j, 1 ≤ l.val → r₁.waitNeedy₂ l = 0) ∧
    r₂.waitNeedy₁ ⟨0, hi⟩ = sNs ∧ (∀ l : Fin i, 1 ≤ l.val → r₂.waitNeedy₁ l = 0) ∧
    (∀ l : Fin j, r₂.waitNeedy₂ l = 0) := by
  have hj1 : 1 < j := lt_of_le_of_lt hi hij
  have hcs : 0 < sCs := lt_of_lt_of_le hns hle
  obtain ⟨h1a, h1b⟩ := runSystem1_ofConst_two_steps hi hij hns hcs
  obtain ⟨h2a, h2b⟩ := runSystem2_ofConst_two_steps hi hij hns hcs
  have hinv1 : constLeInv sNs sCs i j (sNs + sNs)
      (if _ : 1 < i then sNs + sCs else sNs) (sNs + sNs + sCs) 1 1 := by
    refine ⟨fun h1lt ↦ ?_, fun _ ↦ by linarith, fun h1lt _ ↦ Or.inl ?_⟩
    · simp only [h1lt, ↓reduceDIte]; linarith
    · simp only [h1lt, ↓reduceDIte]; exact ⟨by linarith, by linarith⟩
  have hrest1 := simStep_ofConst_le_inv (le_of_lt hij) hns hle true (sNs + sNs)
    (if _ : 1 < i then sNs + sCs else sNs) (sNs + sNs + sCs) 1 1 hi (le_of_lt hj1) hinv1
  have hinv2 : constLeInv sNs sCs i j (sNs + sNs)
      (if _ : 1 < i then sNs + sNs + sCs else sNs + sNs) (sNs + sCs) 1 1 := by
    refine ⟨fun h1lt ↦ ?_, fun _ ↦ by linarith, fun h1lt _ ↦ Or.inr ?_⟩
    · simp only [h1lt, ↓reduceDIte]; linarith
    · simp only [h1lt, ↓reduceDIte]; exact ⟨by linarith, by linarith⟩
  have hrest2 := simStep_ofConst_le_inv (le_of_lt hij) hns hle false (sNs + sNs)
    (if _ : 1 < i then sNs + sNs + sCs else sNs + sNs) (sNs + sCs) 1 1 hi (le_of_lt hj1) hinv2
  refine ⟨fun l ↦ ?_, by simp [h1b], fun l hl ↦ ?_, by simp [h2a], fun l hl ↦ ?_, fun l ↦ ?_⟩
  · by_cases hl0 : l.val = 0
    · simp [h1a, hl0]
    · simpa [h1a, hl0] using hrest1.1 l (Nat.pos_of_ne_zero hl0)
  · simpa [h1b, Nat.ne_of_gt hl] using hrest1.2 l hl
  · simpa [h2a, Nat.ne_of_gt hl] using hrest2.1 l hl
  · by_cases hl0 : l.val = 0
    · simp [h2b, hl0]
    · simpa [h2b, hl0] using hrest2.2 l (Nat.pos_of_ne_zero hl0)

/-- Waiting-time swaps `WaitingSwaps` hold for every constant-duration schedule
`TwoPatientSchedule.ofConst i j sNs sCs` with `0 < i ≤ j`, `0 ≤ sNs`, and `0 < sCs`. -/
lemma waitingSwaps_ofConst {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) {sNs sCs : ℝ}
    (hns : 0 ≤ sNs) (hcs : 0 < sCs) :
    WaitingSwaps hij
      (runSystem1 (TwoPatientSchedule.ofConst i j sNs sCs) hij)
      (runSystem2 (TwoPatientSchedule.ofConst i j sNs sCs) hij) := by
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · have hswap := simStep_swap_eq (TwoPatientSchedule.ofConst i i sNs sCs)
      0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
    rw [waitingSwaps_def, runSystem1_def, runSystem2_def, hswap.1, hswap.2]
    exact ⟨fun l ↦ by simp, fun l ↦ by simp, fun l hl ↦ by omega⟩
  · rcases eq_or_lt_of_le hns with rfl | hns_pos
    · have hw1 := simStep_wait_eq_zero_of_serviceNeedy_zero (TwoPatientSchedule.ofConst i j 0 sCs)
        hij (fun _ ↦ rfl) (fun _ ↦ hcs.le) true 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      have hw2 := simStep_wait_eq_zero_of_serviceNeedy_zero (TwoPatientSchedule.ofConst i j 0 sCs)
        hij (fun _ ↦ rfl) (fun _ ↦ hcs.le) false 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      rw [waitingSwaps_def, runSystem1_def, runSystem2_def]
      exact ⟨fun l ↦ by simp [hw1.1, hw2.2], fun l ↦ by simp [hw2.1, hw1.2],
        fun l _ ↦ hw1.2 l (Nat.zero_le _)⟩
    · rcases lt_or_ge sCs sNs with hlt | hle
      · obtain ⟨h110, h11, h120, h12, h12ge, h210, h21, h220, h22, -⟩ :=
          runSystem_ofConst_lt_waits hi hij_lt hcs hlt
        refine ⟨fun l ↦ ?_, fun l ↦ ?_, h12ge⟩
        · by_cases hl0 : l.val = 0
          · have hlj : (⟨l.val, lt_of_lt_of_le l.isLt hij⟩ : Fin j) = ⟨0, lt_trans hi hij_lt⟩ :=
              Fin.ext hl0
            have hlz : l = ⟨0, hi⟩ := Fin.ext hl0
            rw [hlj, hlz, h110, h220]
          · have hp : 1 ≤ l.val := Nat.pos_of_ne_zero hl0
            rw [h11 l hp, h22 ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ hp (le_of_lt l.isLt)]
        · by_cases hl0 : l.val = 0
          · have hlj : (⟨l.val, lt_of_lt_of_le l.isLt hij⟩ : Fin j) = ⟨0, lt_trans hi hij_lt⟩ :=
              Fin.ext hl0
            have hlz : l = ⟨0, hi⟩ := Fin.ext hl0
            rw [hlj, hlz, h210, h120]
          · have hp : 1 ≤ l.val := Nat.pos_of_ne_zero hl0
            rw [h21 l hp, h12 ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ hp l.isLt]
      · obtain ⟨h11, h120, h12, h210, h21, h22⟩ :=
          runSystem_ofConst_le_waits hi hij_lt hns_pos hle
        refine ⟨fun l ↦ by rw [h11 l, h22 _], fun l ↦ ?_, fun l hl ↦ ?_⟩
        · by_cases hl0 : l.val = 0
          · have hlj : (⟨l.val, lt_of_lt_of_le l.isLt hij⟩ : Fin j) = ⟨0, lt_trans hi hij_lt⟩ :=
              Fin.ext hl0
            have hlz : l = ⟨0, hi⟩ := Fin.ext hl0
            rw [hlj, hlz, h210, h120]
          · have hp : 1 ≤ l.val := Nat.pos_of_ne_zero hl0
            rw [h21 l hp, h12 _ hp]
        · exact h12 l (le_trans hi hl)

private lemma totalCost2_sub_totalCost1_ofConst_le {i j : ℕ} (hi : 0 < i) (hij : i < j)
    {sNs sCs : ℝ} (hns : 0 < sNs) (hle : sNs ≤ sCs) (a : ℝ) :
    totalCost2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) a -
        totalCost1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) a =
      ((i : ℝ) ^ a - (j : ℝ) ^ a) * sNs := by
  obtain ⟨h11, h120, h12, h210, h21, h22⟩ := runSystem_ofConst_le_waits hi hij hns hle
  rw [totalCost2_sub_totalCost1]
  rw [sum_diff_at_zero hi a _ _ sNs (by simp [h11 ⟨0, hi⟩, h210])
      (fun l hl ↦ by simp [h11 l, h21 l hl]),
    sum_diff_at_zero (lt_trans hi hij) a _ _ (-sNs)
      (by simp [h120, h22 ⟨0, lt_trans hi hij⟩])
      (fun l hl ↦ by simp [h12 l hl, h22 l])]
  ring

private lemma rpow_mul_lt_iff_of_pos {i j : ℕ} (hi : 0 < i) (hij : i < j) (a b : ℝ) :
    ((j : ℝ) / (i : ℝ)) ^ a < ((j : ℝ) / (i : ℝ)) ^ b →
      (j : ℝ) ^ a * (i : ℝ) ^ b < (j : ℝ) ^ b * (i : ℝ) ^ a := by
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  intro hpow
  rw [Real.div_rpow (le_of_lt (lt_trans hiR hijR)) hiR.le,
    Real.div_rpow (le_of_lt (lt_trans hiR hijR)) hiR.le] at hpow
  have hmul := mul_lt_mul_of_pos_right hpow
    (mul_pos (Real.rpow_pos_of_pos hiR a) (Real.rpow_pos_of_pos hiR b))
  have h1 :
      (j : ℝ) ^ a / (i : ℝ) ^ a * ((i : ℝ) ^ a * (i : ℝ) ^ b) = (j : ℝ) ^ a * (i : ℝ) ^ b := by
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hiR a)]
  have h2 :
      (j : ℝ) ^ b / (i : ℝ) ^ b * ((i : ℝ) ^ a * (i : ℝ) ^ b) = (j : ℝ) ^ b * (i : ℝ) ^ a := by
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hiR b)]
  rwa [h1, h2] at hmul

/-- Sharp threshold theorem for constant stage durations
`TwoPatientSchedule.ofConst i j sNs sCs` when `0 < i < j` and `0 < sNs`: there exists
`aHat ∈ [0, 1]` with `totalCost1 ... aHat = totalCost2 ... aHat`, strict inequality
`totalCost1 < totalCost2` for `0 ≤ a < aHat`, and strict inequality `totalCost2 < totalCost1` for
`aHat < a`. -/
theorem theorem3_const_threshold_strict {i j : ℕ} (hi : 0 < i) (hij : i < j)
    {sNs sCs : ℝ} (hns : 0 < sNs) (hcs : 0 ≤ sCs) :
    ∃ aHat ∈ Set.Icc (0 : ℝ) 1,
      totalCost1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) aHat =
        totalCost2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) aHat ∧
      (∀ a ≥ 0, a < aHat →
        totalCost1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) a <
          totalCost2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) a) ∧
      (∀ a ≥ 0, aHat < a →
        totalCost2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) a <
          totalCost1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) a) := by
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  rcases eq_or_lt_of_le hcs with rfl | hcs_pos
  · refine ⟨1, Set.right_mem_Icc.mpr zero_le_one, ?_, ?_, ?_⟩
    · have h := totalCost2_sub_totalCost1_ofConst_content_zero hi (le_of_lt hij) hns 1
      simp only [Real.rpow_one] at h; linarith
    · intro a _ ha
      have h := totalCost2_sub_totalCost1_ofConst_content_zero hi (le_of_lt hij) hns a
      have hmul := rpow_mul_lt_iff_of_pos hi hij a 1
        (Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div hiR).mpr hijR) ha)
      simp only [Real.rpow_one] at hmul; nlinarith
    · intro a _ ha
      have h := totalCost2_sub_totalCost1_ofConst_content_zero hi (le_of_lt hij) hns a
      have hmul := rpow_mul_lt_iff_of_pos hi hij 1 a
        (Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div hiR).mpr hijR) ha)
      simp only [Real.rpow_one] at hmul; nlinarith
  · rcases lt_or_ge sCs sNs with hlt_cs | hle_ns
    · set k : ℕ := j - i
      have hk_pos : 0 < k := Nat.sub_pos_of_lt hij
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      set v : ℝ := (i : ℝ) / (k : ℝ)
      have hv : 0 < v := div_pos hiR hkR
      have hv1 : v + 1 = (j : ℝ) / (k : ℝ) := by
        have hjk : (j : ℝ) = (i : ℝ) + (k : ℝ) := by
          exact_mod_cast (Nat.add_sub_cancel' (le_of_lt hij)).symm
        dsimp only [v]; rw [hjk]; field_simp [ne_of_gt hkR]
      let g : ℝ → ℝ := fun a ↦ (sNs - sCs) - sNs * ((v + 1) ^ a - v ^ a)
      have hfactor : ∀ a : ℝ,
          totalCost2 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) a -
            totalCost1 (TwoPatientSchedule.ofConst i j sNs sCs) (le_of_lt hij) a =
          (k : ℝ) ^ a * g a := by
        intro a
        rw [totalCost2_sub_totalCost1_ofConst_lt hi hij hcs_pos hlt_cs a]
        have hia : (i : ℝ) ^ a = (k : ℝ) ^ a * v ^ a := by
          dsimp only [v]; rw [Real.div_rpow hiR.le hkR.le]
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hkR a)]
        have hja : (j : ℝ) ^ a = (k : ℝ) ^ a * (v + 1) ^ a := by
          rw [hv1, Real.div_rpow (lt_trans hiR hijR).le hkR.le]
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hkR a)]
        dsimp only [g]; rw [hia, hja]; ring
      have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
        Continuous.continuousOn (continuous_const.sub (continuous_const.mul
          ((Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl (by linarith)).sub
            (Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl (ne_of_gt hv)))))
      have hg0 : 0 < g 0 := by dsimp only [g]; simp; linarith
      have hg1 : g 1 < 0 := by dsimp only [g]; simp; linarith
      obtain ⟨aHat, haHat_mem, haHat_eq⟩ :=
        intermediate_value_Icc' (zero_le_one' ℝ) hg_cont ⟨le_of_lt hg1, le_of_lt hg0⟩
      have hg_anti : StrictAntiOn g (Set.Ici 0) := fun a₁ ha₁ a₂ ha₂ ha ↦ by
        dsimp only [g]; have hsm := strictMonoOn_rpow_succ_sub hv ha₁ ha₂ ha; nlinarith
      refine ⟨aHat, haHat_mem, ?_, ?_, ?_⟩
      · have h := hfactor aHat; rw [haHat_eq, mul_zero] at h; linarith
      · intro a ha0 ha
        have h := hfactor a
        have hga : 0 < g a := by rw [← haHat_eq]; exact hg_anti ha0 haHat_mem.1 ha
        nlinarith [mul_pos (Real.rpow_pos_of_pos hkR a) hga]
      · intro a _ ha
        have h := hfactor a
        have hga : g a < 0 := by
          rw [← haHat_eq]; exact hg_anti haHat_mem.1 (le_trans haHat_mem.1 (le_of_lt ha)) ha
        nlinarith [mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hkR a) hga]
    · refine ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_, ?_, ?_⟩
      · have h := totalCost2_sub_totalCost1_ofConst_le hi hij hns hle_ns 0
        simp only [Real.rpow_zero, sub_self, zero_mul] at h; linarith
      · intro a ha0 ha; linarith
      · intro a _ ha
        have h := totalCost2_sub_totalCost1_ofConst_le hi hij hns hle_ns a
        have hpow := Real.rpow_lt_rpow hiR.le hijR ha
        nlinarith

/-- Theorem 3 for constant stage durations
`TwoPatientSchedule.ofConst i j sNs sCs`: for all `0 < i ≤ j` and `0 ≤ sNs`, `0 ≤ sCs`, there
exists a threshold `aHat ∈ [0, 1]` such that `totalCost1 ≤ totalCost2` for `0 ≤ a ≤ aHat` and
`totalCost2 ≤ totalCost1` for `a > aHat`. -/
theorem theorem3_const_threshold {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    {sNs sCs : ℝ} (hns : 0 ≤ sNs) (hcs : 0 ≤ sCs) :
    ∃ aHat ∈ Set.Icc (0 : ℝ) 1,
      (∀ a ≥ 0, a ≤ aHat →
        totalCost1 (TwoPatientSchedule.ofConst i j sNs sCs) hij a ≤
          totalCost2 (TwoPatientSchedule.ofConst i j sNs sCs) hij a) ∧
      (∀ a ≥ 0, aHat < a →
        totalCost2 (TwoPatientSchedule.ofConst i j sNs sCs) hij a ≤
          totalCost1 (TwoPatientSchedule.ofConst i j sNs sCs) hij a) := by
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · refine ⟨0, Set.left_mem_Icc.mpr zero_le_one, fun a _ _ ↦ ?_, fun a _ _ ↦ ?_⟩
    · exact le_of_eq (totalCost1_eq_totalCost2_of_eq _ a)
    · exact le_of_eq (totalCost1_eq_totalCost2_of_eq _ a).symm
  · rcases eq_or_lt_of_le hns with rfl | hns_pos
    · refine ⟨0, Set.left_mem_Icc.mpr zero_le_one, fun a _ _ ↦ ?_, fun a _ _ ↦ ?_⟩
      · exact le_of_eq (totalCost1_eq_totalCost2_of_serviceNeedy_zero _ hij
          (fun _ ↦ rfl) (fun _ ↦ hcs) a)
      · exact le_of_eq (totalCost1_eq_totalCost2_of_serviceNeedy_zero _ hij
          (fun _ ↦ rfl) (fun _ ↦ hcs) a).symm
    · obtain ⟨aHat, haHat_mem, haHat_eq, hlt, hgt⟩ :=
        theorem3_const_threshold_strict hi hij_lt hns_pos hcs
      refine ⟨aHat, haHat_mem, fun a ha0 ha ↦ ?_, fun a ha0 ha ↦ le_of_lt (hgt a ha0 ha)⟩
      rcases eq_or_lt_of_le ha with rfl | halt
      · exact le_of_eq haHat_eq
      · exact le_of_lt (hlt a ha0 halt)

end ConstantDurationTheorem3

end Papers.arxiv_2406_12135
