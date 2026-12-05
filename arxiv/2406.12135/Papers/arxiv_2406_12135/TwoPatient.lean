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

public import Papers.arxiv_2406_12135.Defs

/-!
# Deterministic Two-Patient Clearing System and Discharge Sequence (`arXiv:2406.12135v1`)

Deterministic two-patient non-preemptive clearing simulation (`s₁` prioritizing the shorter
patient 1 of type `i`, and `s₂` prioritizing the longer patient 2 of type `j` with `0 < i ≤ j`),
together with a complete proof of Lemma 2 establishing the
discharge ordering `D_{1,1,ns,i} ≤ D_{2,1,ns,i} ≤ D_{1,2,ns,j}` and
`D_{1,1,ns,i} ≤ D_{2,2,ns,j} ≤ D_{1,2,ns,j}`.

## Main declarations

- `Papers.arxiv_2406_12135.TwoPatientSchedule`, `TwoPatientRun`, `simPickP1`, `simStep`,
  `runSystem1`, `runSystem2`, `runTotalCost`, `totalCost1`, `totalCost2`: deterministic
  clearing-system simulation and needy-state holding costs.
- `Papers.arxiv_2406_12135.simStep_departNeedy1_le_upperBound`,
  `Papers.arxiv_2406_12135.simStep_departNeedy2_le_upperBound`: Lyapunov upper bound on all
  remaining needy-state departure times.
- `Papers.arxiv_2406_12135.simStep_phase1_lockstep`: phase-1 lockstep swap equivalence between
  `s₁` and `s₂` up to the discharge of patient 1 in `s₁`.
- `Papers.arxiv_2406_12135.lemma2_discharge_sequence`: Lemma 2 discharge ordering.
- `Papers.arxiv_2406_12135.runSystem1_waitNeedy2_eq_zero_of_ge`,
  `Papers.arxiv_2406_12135.runSystem1_departNeedy1_last_le_departNeedy2_of_lt`: phase-2
  zero-waiting and departure inequalities for patient 2 in `s₁`.

## Source correspondence

Corresponds to Section 3.1 and the Online Companion proof of
Lemma `\label{lemma:discharge_sequence}` in
`winter_simu2024_online.tex`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_12135

open Finset
open scoped BigOperators

/-! ### 1. Two-Patient Deterministic Clearing System -/

section CoreDefs

/-- Shared deterministic stage durations for the two-patient clearing schedule (`1 ≤ i ≤ j`). -/
@[ext]
structure TwoPatientSchedule (i j : ℕ) where
  /-- Deterministic needy-stage service time on visit `l + 1`. -/
  serviceNeedy : Fin j → ℝ
  /-- Deterministic content-stage duration after visit `l + 1`. -/
  serviceContent : Fin (j - 1) → ℝ

/-- Constant-duration specialization of `TwoPatientSchedule`. -/
def TwoPatientSchedule.ofConst (i j : ℕ) (sNs sCs : ℝ) : TwoPatientSchedule i j where
  serviceNeedy := fun _ ↦ sNs
  serviceContent := fun _ ↦ sCs

/-- Needy-stage duration of `TwoPatientSchedule.ofConst`. -/
@[simp, grind =]
lemma TwoPatientSchedule.ofConst_serviceNeedy (i j : ℕ) (sNs sCs : ℝ) (l : Fin j) :
    (TwoPatientSchedule.ofConst i j sNs sCs).serviceNeedy l = sNs := rfl

/-- Content-stage duration of `TwoPatientSchedule.ofConst`. -/
@[simp, grind =]
lemma TwoPatientSchedule.ofConst_serviceContent (i j : ℕ) (sNs sCs : ℝ) (l : Fin (j - 1)) :
    (TwoPatientSchedule.ofConst i j sNs sCs).serviceContent l = sCs := rfl

/-- Departure and waiting times across all needy stages of both patients. -/
@[ext]
structure TwoPatientRun (i j : ℕ) where
  /-- Departure times for patient 1 across needy visits `1..i`. -/
  departNeedy₁ : Fin i → ℝ
  /-- Waiting times for patient 1 across needy visits `1..i`. -/
  waitNeedy₁ : Fin i → ℝ
  /-- Departure times for patient 2 across needy visits `1..j`. -/
  departNeedy₂ : Fin j → ℝ
  /-- Waiting times for patient 2 across needy visits `1..j`. -/
  waitNeedy₂ : Fin j → ℝ

/-- One-step patient-selection rule for the two-patient clearing simulation (`true` picks P1). -/
def simPickP1 (i j : ℕ) (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) : Bool :=
  if k₂ = j then true
  else if k₁ = i then false
  else if r₁ ≤ t ∧ r₂ ≤ t then prioP1
  else if r₁ < r₂ then true
  else if r₂ < r₁ then false
  else prioP1

/-- Unfolding identity for `simPickP1`. -/
lemma simPickP1_def (i j : ℕ) (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) :
    simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ =
      if k₂ = j then true
      else if k₁ = i then false
      else if r₁ ≤ t ∧ r₂ ≤ t then prioP1
      else if r₁ < r₂ then true
      else if r₂ < r₁ then false
      else prioP1 := rfl

/-- Picking patient 1 while not done implies patient 1 still has remaining visits. -/
lemma simPickP1_true_lt {i j : ℕ} {prioP1 : Bool} {t r₁ r₂ : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ i) (hnot : ¬(k₁ = i ∧ k₂ = j))
    (hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = true) : k₁ < i := by
  by_contra hge
  have heq : k₁ = i := Nat.le_antisymm hk₁ (Nat.not_lt.mp hge)
  by_cases hk₂eq : k₂ = j
  · exact hnot ⟨heq, hk₂eq⟩
  · simp [simPickP1, heq, hk₂eq] at hpick

/-- Picking patient 2 implies patient 2 still has remaining visits. -/
lemma simPickP1_false_lt {i j : ℕ} {prioP1 : Bool} {t r₁ r₂ : ℝ} {k₁ k₂ : ℕ}
    (hk₂ : k₂ ≤ j) (hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = false) : k₂ < j := by
  by_contra hge
  have heq : k₂ = j := Nat.le_antisymm hk₂ (Nat.not_lt.mp hge)
  simp [simPickP1, heq] at hpick

/-- Exact non-preemptive single-server priority simulation from state `(t, r₁, r₂, k₁, k₂)`.
`prioP1 = true` prioritizes patient 1 and `prioP1 = false` prioritizes patient 2. -/
def simStep {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j) : TwoPatientRun i j :=
  if hdone : k₁ = i ∧ k₂ = j then
    { departNeedy₁ := fun _ ↦ 0
      waitNeedy₁ := fun _ ↦ 0
      departNeedy₂ := fun _ ↦ 0
      waitNeedy₂ := fun _ ↦ 0 }
  else if hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ then
    have hk₁lt : k₁ < i := simPickP1_true_lt hk₁ hdone hpick
    let start := max t r₁
    let wait := start - r₁
    let dep := start + sched.serviceNeedy ⟨k₁, lt_of_lt_of_le hk₁lt hij⟩
    let nextR₁ :=
      if hnext : k₁ + 1 < i then
        dep + sched.serviceContent ⟨k₁, by have := hij; omega⟩
      else dep
    let rest := simStep sched hij prioP1 dep nextR₁ r₂ (k₁ + 1) k₂ hk₁lt hk₂
    { departNeedy₁ := fun l ↦ if l.val = k₁ then dep else rest.departNeedy₁ l
      waitNeedy₁ := fun l ↦ if l.val = k₁ then wait else rest.waitNeedy₁ l
      departNeedy₂ := rest.departNeedy₂
      waitNeedy₂ := rest.waitNeedy₂ }
  else
    have hk₂lt : k₂ < j := simPickP1_false_lt hk₂ (Bool.eq_false_iff.mpr hpick)
    let start := max t r₂
    let wait := start - r₂
    let dep := start + sched.serviceNeedy ⟨k₂, hk₂lt⟩
    let nextR₂ :=
      if hnext : k₂ + 1 < j then
        dep + sched.serviceContent ⟨k₂, by omega⟩
      else dep
    let rest := simStep sched hij prioP1 dep r₁ nextR₂ k₁ (k₂ + 1) hk₁ hk₂lt
    { departNeedy₁ := rest.departNeedy₁
      waitNeedy₁ := rest.waitNeedy₁
      departNeedy₂ := fun l ↦ if l.val = k₂ then dep else rest.departNeedy₂ l
      waitNeedy₂ := fun l ↦ if l.val = k₂ then wait else rest.waitNeedy₂ l }
termination_by (i - k₁) + (j - k₂)
decreasing_by
  · have := hk₁lt; omega
  · have := hk₂lt; omega

/-- Terminal equation for `simStep` when both patients have finished all needy stages. -/
lemma simStep_done {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j) (hdone : k₁ = i ∧ k₂ = j) :
    simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂ =
      { departNeedy₁ := fun _ ↦ 0
        waitNeedy₁ := fun _ ↦ 0
        departNeedy₂ := fun _ ↦ 0
        waitNeedy₂ := fun _ ↦ 0 } := by
  rw [simStep]
  simp [hdone]

/-- Unfolding equation for `simStep` when patient 1 is selected. -/
lemma simStep_pickP1 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    (hnot : ¬(k₁ = i ∧ k₂ = j)) (hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = true)
    (hk₁lt : k₁ < i) :
    let start := max t r₁
    let wait := start - r₁
    let dep := start + sched.serviceNeedy ⟨k₁, lt_of_lt_of_le hk₁lt hij⟩
    let nextR₁ :=
      if hnext : k₁ + 1 < i then dep + sched.serviceContent ⟨k₁, by have := hij; omega⟩
      else dep
    let rest := simStep sched hij prioP1 dep nextR₁ r₂ (k₁ + 1) k₂ hk₁lt hk₂
    simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂ =
      { departNeedy₁ := fun l ↦ if l.val = k₁ then dep else rest.departNeedy₁ l
        waitNeedy₁ := fun l ↦ if l.val = k₁ then wait else rest.waitNeedy₁ l
        departNeedy₂ := rest.departNeedy₂
        waitNeedy₂ := rest.waitNeedy₂ } := by
  dsimp only
  conv_lhs => rw [simStep]
  simp [hnot, hpick]

/-- Unfolding equation for `simStep` when patient 2 is selected. -/
lemma simStep_pickP2 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    (hnot : ¬(k₁ = i ∧ k₂ = j)) (hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = false)
    (hk₂lt : k₂ < j) :
    let start := max t r₂
    let wait := start - r₂
    let dep := start + sched.serviceNeedy ⟨k₂, hk₂lt⟩
    let nextR₂ := if hnext : k₂ + 1 < j then dep + sched.serviceContent ⟨k₂, by omega⟩ else dep
    let rest := simStep sched hij prioP1 dep r₁ nextR₂ k₁ (k₂ + 1) hk₁ hk₂lt
    simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂ =
      { departNeedy₁ := rest.departNeedy₁
        waitNeedy₁ := rest.waitNeedy₁
        departNeedy₂ := fun l ↦ if l.val = k₂ then dep else rest.departNeedy₂ l
        waitNeedy₂ := fun l ↦ if l.val = k₂ then wait else rest.waitNeedy₂ l } := by
  dsimp only
  conv_lhs => rw [simStep]
  simp [hnot, hpick]

/-- Outcome of the two-patient clearing system prioritizing patient 1 (shortest-first). -/
def runSystem1 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) : TwoPatientRun i j :=
  simStep sched hij true 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)

/-- Unfolding identity for `runSystem1`. -/
lemma runSystem1_def {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) :
    runSystem1 sched hij = simStep sched hij true 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) := rfl

/-- Outcome of the two-patient clearing system prioritizing patient 2 (longest-first). -/
def runSystem2 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) : TwoPatientRun i j :=
  simStep sched hij false 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)

/-- Unfolding identity for `runSystem2`. -/
lemma runSystem2_def {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) :
    runSystem2 sched hij =
      simStep sched hij false 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) := rfl

/-- Total needy-state holding cost accumulated across a `TwoPatientRun` at exponent `a`. -/
def runTotalCost {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (run : TwoPatientRun i j) (a : ℝ) : ℝ :=
  (∑ l : Fin i, ((i - l.val : ℕ) : ℝ) ^ a *
      (sched.serviceNeedy ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ + run.waitNeedy₁ l)) +
    (∑ l : Fin j, ((j - l.val : ℕ) : ℝ) ^ a *
      (sched.serviceNeedy l + run.waitNeedy₂ l))

/-- Unfolding identity for `runTotalCost`. -/
lemma runTotalCost_def {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (run : TwoPatientRun i j) (a : ℝ) :
    runTotalCost sched hij run a =
      (∑ l : Fin i, ((i - l.val : ℕ) : ℝ) ^ a *
          (sched.serviceNeedy ⟨l.val, lt_of_lt_of_le l.isLt hij⟩ + run.waitNeedy₁ l)) +
        (∑ l : Fin j, ((j - l.val : ℕ) : ℝ) ^ a *
          (sched.serviceNeedy l + run.waitNeedy₂ l)) := rfl

/-- Total holding cost under system `s₁` (patient 1 prioritized). -/
def totalCost1 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (a : ℝ) : ℝ :=
  runTotalCost sched hij (runSystem1 sched hij) a

/-- Total holding cost under system `s₂` (patient 2 prioritized). -/
def totalCost2 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (a : ℝ) : ℝ :=
  runTotalCost sched hij (runSystem2 sched hij) a

/-- Unfolding identity for `totalCost1`. -/
lemma totalCost1_def {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (a : ℝ) :
    totalCost1 sched hij a = runTotalCost sched hij (runSystem1 sched hij) a := rfl

/-- Unfolding identity for `totalCost2`. -/
lemma totalCost2_def {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (a : ℝ) :
    totalCost2 sched hij a = runTotalCost sched hij (runSystem2 sched hij) a := rfl

/-- Waiting-time representation of the cost difference `totalCost2 - totalCost1`. -/
lemma totalCost2_sub_totalCost1 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (a : ℝ) :
    totalCost2 sched hij a - totalCost1 sched hij a =
      (∑ l : Fin i, ((i - l.val : ℕ) : ℝ) ^ a *
          ((runSystem2 sched hij).waitNeedy₁ l - (runSystem1 sched hij).waitNeedy₁ l)) +
        (∑ l : Fin j, ((j - l.val : ℕ) : ℝ) ^ a *
          ((runSystem2 sched hij).waitNeedy₂ l - (runSystem1 sched hij).waitNeedy₂ l)) := by
  rw [totalCost2_def, totalCost1_def, runTotalCost_def, runTotalCost_def, add_sub_add_comm]
  congr 1 <;> rw [← Finset.sum_sub_distrib] <;> exact Finset.sum_congr rfl fun l _ ↦ by ring

end CoreDefs

/-! ### 2. Lower Bounds, Wait Nonnegativity, and Departure Monotonicity -/

section StructuralBounds

private lemma simStep_rec {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (prioP1 : Bool) (P : ℝ → ℝ → ℝ → ℕ → ℕ → TwoPatientRun i j → Prop)
    (hdone : ∀ t r₁ r₂, P t r₁ r₂ i j
      { departNeedy₁ := fun _ ↦ 0, waitNeedy₁ := fun _ ↦ 0,
        departNeedy₂ := fun _ ↦ 0, waitNeedy₂ := fun _ ↦ 0 })
    (hp1 : ∀ t r₁ r₂ k₁ k₂ (hk₁ : k₁ < i) (hk₂ : k₂ ≤ j),
      ¬(k₁ = i ∧ k₂ = j) → simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = true →
      let dep := max t r₁ + sched.serviceNeedy ⟨k₁, lt_of_lt_of_le hk₁ hij⟩
      let nextR₁ :=
        if hnext : k₁ + 1 < i then dep + sched.serviceContent ⟨k₁, by have := hij; omega⟩
        else dep
      let rest := simStep sched hij prioP1 dep nextR₁ r₂ (k₁ + 1) k₂ hk₁ hk₂
      P dep nextR₁ r₂ (k₁ + 1) k₂ rest →
      P t r₁ r₂ k₁ k₂
        { departNeedy₁ := fun l ↦ if l.val = k₁ then dep else rest.departNeedy₁ l
          waitNeedy₁ := fun l ↦ if l.val = k₁ then max t r₁ - r₁ else rest.waitNeedy₁ l
          departNeedy₂ := rest.departNeedy₂, waitNeedy₂ := rest.waitNeedy₂ })
    (hp2 : ∀ t r₁ r₂ k₁ k₂ (hk₁ : k₁ ≤ i) (hk₂ : k₂ < j),
      ¬(k₁ = i ∧ k₂ = j) → simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = false →
      let dep := max t r₂ + sched.serviceNeedy ⟨k₂, hk₂⟩
      let nextR₂ :=
        if hnext : k₂ + 1 < j then dep + sched.serviceContent ⟨k₂, by omega⟩ else dep
      let rest := simStep sched hij prioP1 dep r₁ nextR₂ k₁ (k₂ + 1) hk₁ hk₂
      P dep r₁ nextR₂ k₁ (k₂ + 1) rest →
      P t r₁ r₂ k₁ k₂
        { departNeedy₁ := rest.departNeedy₁, waitNeedy₁ := rest.waitNeedy₁
          departNeedy₂ := fun l ↦ if l.val = k₂ then dep else rest.departNeedy₂ l
          waitNeedy₂ := fun l ↦ if l.val = k₂ then max t r₂ - r₂ else rest.waitNeedy₂ l })
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j) :
    P t r₁ r₂ k₁ k₂ (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂) := by
  induction hfuel : (i - k₁) + (j - k₂) generalizing t r₁ r₂ k₁ k₂ with
  | zero =>
    have hk₁eq : k₁ = i := by omega
    have hk₂eq : k₂ = j := by omega
    rw [simStep_done sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂ ⟨hk₁eq, hk₂eq⟩]
    simp only [hk₁eq, hk₂eq]
    exact hdone t r₁ r₂
  | succ n ih =>
    have hnot : ¬(k₁ = i ∧ k₂ = j) := by omega
    by_cases hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂
    · have hk₁lt : k₁ < i := simPickP1_true_lt hk₁ hnot hpick
      rw [simStep_pickP1 sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂ hnot hpick hk₁lt]
      exact hp1 t r₁ r₂ k₁ k₂ hk₁lt hk₂ hnot hpick (ih _ _ _ (k₁ + 1) k₂ hk₁lt hk₂ (by omega))
    · have hpickF : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = false := Bool.eq_false_iff.mpr hpick
      have hk₂lt : k₂ < j := simPickP1_false_lt hk₂ hpickF
      rw [simStep_pickP2 sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂ hnot hpickF hk₂lt]
      exact hp2 t r₁ r₂ k₁ k₂ hk₁ hk₂lt hnot hpickF (ih _ _ _ k₁ (k₂ + 1) hk₁ hk₂lt (by omega))

/-- Joint lower-bound and wait-nonnegativity invariant for `simStep`. -/
lemma simStep_bounds {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j) :
    (∀ l : Fin i, k₁ ≤ l.val →
      max t r₁ ≤ (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₁ l ∧
      0 ≤ (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).waitNeedy₁ l) ∧
    (∀ l : Fin j, k₂ ≤ l.val →
      max t r₂ ≤ (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₂ l ∧
      0 ≤ (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).waitNeedy₂ l) := by
  refine simStep_rec sched hij prioP1
    (fun t r₁ r₂ k₁ k₂ run ↦
      (∀ l : Fin i, k₁ ≤ l.val → max t r₁ ≤ run.departNeedy₁ l ∧ 0 ≤ run.waitNeedy₁ l) ∧
      (∀ l : Fin j, k₂ ≤ l.val → max t r₂ ≤ run.departNeedy₂ l ∧ 0 ≤ run.waitNeedy₂ l))
    (fun _ _ _ ↦ ⟨fun l hl ↦ by omega, fun l hl ↦ by omega⟩) ?_ ?_ t r₁ r₂ k₁ k₂ hk₁ hk₂
  · intro t r₁ r₂ k₁ k₂ hk₁lt _ _ _ dep nextR₁ _ hih
    have hdep_ge : max t r₁ ≤ dep := le_add_of_nonneg_right (hns _)
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · dsimp only; split_ifs
      · exact ⟨hdep_ge, sub_nonneg.mpr (le_max_right t r₁)⟩
      · exact ⟨le_trans hdep_ge (le_trans (le_max_left _ _) (hih.1 l (by omega)).1),
          (hih.1 l (by omega)).2⟩
    · exact ⟨le_trans (max_le_max (le_trans (le_max_left t r₁) hdep_ge) le_rfl) (hih.2 l hl).1,
        (hih.2 l hl).2⟩
  · intro t r₁ r₂ k₁ k₂ _ hk₂lt _ _ dep nextR₂ _ hih
    have hdep_ge : max t r₂ ≤ dep := le_add_of_nonneg_right (hns _)
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · exact ⟨le_trans (max_le_max (le_trans (le_max_left t r₂) hdep_ge) le_rfl) (hih.1 l hl).1,
        (hih.1 l hl).2⟩
    · dsimp only; split_ifs
      · exact ⟨hdep_ge, sub_nonneg.mpr (le_max_right t r₂)⟩
      · exact ⟨le_trans hdep_ge (le_trans (le_max_left _ _) (hih.2 l (by omega)).1),
          (hih.2 l (by omega)).2⟩

/-- Lower bound `max t r₁ ≤ departNeedy₁ l` for remaining patient-1 visits `k₁ ≤ l.val`. -/
lemma max_le_simStep_departNeedy1 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    (l : Fin i) (hl : k₁ ≤ l.val) :
    max t r₁ ≤ (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₁ l :=
  ((simStep_bounds sched hij hns prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).1 l hl).1

/-- Lower bound `max t r₂ ≤ departNeedy₂ l` for remaining patient-2 visits `k₂ ≤ l.val`. -/
lemma max_le_simStep_departNeedy2 {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    (l : Fin j) (hl : k₂ ≤ l.val) :
    max t r₂ ≤ (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₂ l :=
  ((simStep_bounds sched hij hns prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).2 l hl).1

/-- Wait time nonnegativity for patient 1 at remaining visits `k₁ ≤ l.val`. -/
lemma simStep_waitNeedy1_nonneg {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    (l : Fin i) (hl : k₁ ≤ l.val) :
    0 ≤ (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).waitNeedy₁ l :=
  ((simStep_bounds sched hij hns prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).1 l hl).2

/-- Wait time nonnegativity for patient 2 at remaining visits `k₂ ≤ l.val`. -/
lemma simStep_waitNeedy2_nonneg {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    (l : Fin j) (hl : k₂ ≤ l.val) :
    0 ≤ (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).waitNeedy₂ l :=
  ((simStep_bounds sched hij hns prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).2 l hl).2

/-- Patient-1 needy-stage departure times are monotone nondecreasing in the stage index. -/
lemma simStep_departNeedy1_mono {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    {l₁ l₂ : Fin i} (hl₁ : k₁ ≤ l₁.val) (hle : l₁.val ≤ l₂.val) :
    (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₁ l₁ ≤
      (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₁ l₂ := by
  refine simStep_rec sched hij prioP1
    (fun _ _ _ k₁ _ run ↦ ∀ {l₁ l₂ : Fin i}, k₁ ≤ l₁.val → l₁.val ≤ l₂.val →
      run.departNeedy₁ l₁ ≤ run.departNeedy₁ l₂)
    (fun _ _ _ hl₁ _ ↦ by omega) ?_ ?_ t r₁ r₂ k₁ k₂ hk₁ hk₂ hl₁ hle
  · intro t r₁ r₂ k₁ k₂ hk₁lt hk₂ _ _ dep nextR₁ _ hih l₁ l₂ hl₁ hle
    dsimp only; split_ifs
    · exact le_rfl
    · exact le_trans (le_max_left dep nextR₁)
        (max_le_simStep_departNeedy1 sched hij hns prioP1 dep nextR₁ r₂ (k₁ + 1) k₂
          hk₁lt hk₂ l₂ (by omega))
    · omega
    · exact hih (by omega) hle
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hih l₁ l₂ hl₁ hle; exact hih hl₁ hle

/-- Patient-2 needy-stage departure times are monotone nondecreasing in the stage index. -/
lemma simStep_departNeedy2_mono {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    {l₁ l₂ : Fin j} (hl₁ : k₂ ≤ l₁.val) (hle : l₁.val ≤ l₂.val) :
    (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₂ l₁ ≤
      (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₂ l₂ := by
  refine simStep_rec sched hij prioP1
    (fun _ _ _ _ k₂ run ↦ ∀ {l₁ l₂ : Fin j}, k₂ ≤ l₁.val → l₁.val ≤ l₂.val →
      run.departNeedy₂ l₁ ≤ run.departNeedy₂ l₂)
    (fun _ _ _ hl₁ _ ↦ by omega) ?_ ?_ t r₁ r₂ k₁ k₂ hk₁ hk₂ hl₁ hle
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hih l₁ l₂ hl₁ hle; exact hih hl₁ hle
  · intro t r₁ r₂ k₁ k₂ hk₁ hk₂lt _ _ dep nextR₂ _ hih l₁ l₂ hl₁ hle
    dsimp only; split_ifs
    · exact le_rfl
    · exact le_trans (le_max_left dep nextR₂)
        (max_le_simStep_departNeedy2 sched hij hns prioP1 dep r₁ nextR₂ k₁ (k₂ + 1)
          hk₁ hk₂lt l₂ (by omega))
    · omega
    · exact hih (by omega) hle

end StructuralBounds

/-! ### 3. Remaining Work Sums and Solo-Patient Trajectories -/

section SoloAndWork

private lemma fin_sum_ite_of_le {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    (∑ m : Fin n, if k ≤ m.val then f m else 0) = 0 :=
  Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

private lemma fin_sum_ite_nonneg {n : ℕ} (f : Fin n → ℝ) (hf : ∀ m, 0 ≤ f m) (k : ℕ) :
    0 ≤ ∑ m : Fin n, if k ≤ m.val then f m else 0 :=
  Finset.sum_nonneg fun m _ ↦ by split_ifs <;> [exact hf m; exact le_rfl]

private lemma fin_sum_ite_step {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    (∑ m : Fin n, if k ≤ m.val then f m else 0) =
      f ⟨k, hk⟩ + ∑ m : Fin n, if k + 1 ≤ m.val then f m else 0 := by
  have hsplit : (∑ m : Fin n, if k ≤ m.val then f m else 0) =
      (∑ m : Fin n, if m.val = k then f m else 0) +
        (∑ m : Fin n, if k + 1 ≤ m.val then f m else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> first | omega | simp
  rw [hsplit]
  congr 1
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro m _ hm; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hm
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma fin_sum_ite_split {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (f : Fin n₂ → ℝ) {k : ℕ}
    (hk : k ≤ n₁) :
    (∑ m : Fin n₁, if k ≤ m.val then f ⟨m.val, lt_of_lt_of_le m.isLt hn⟩ else 0) +
      (∑ m : Fin n₂, if n₁ ≤ m.val then f m else 0) =
    ∑ m : Fin n₂, if k ≤ m.val then f m else 0 := by
  induction hdiff : n₁ - k generalizing k with
  | zero =>
    have heq : k = n₁ := by omega
    subst heq; rw [fin_sum_ite_of_le _ le_rfl, zero_add]
  | succ m ih =>
    have hklt : k < n₁ := by omega
    rw [fin_sum_ite_step _ hklt, fin_sum_ite_step f (lt_of_lt_of_le hklt hn),
      add_assoc, ih hklt (by omega)]

/-- Remaining needy service time for patient 1 starting from visit `k₁`. -/
def remNs₁ {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (k₁ : ℕ) : ℝ :=
  ∑ m : Fin i, if k₁ ≤ m.val then sched.serviceNeedy ⟨m.val, lt_of_lt_of_le m.isLt hij⟩ else 0

/-- Remaining needy service time for patient 2 starting from visit `k₂`. -/
def remNs₂ {i j : ℕ} (sched : TwoPatientSchedule i j) (k₂ : ℕ) : ℝ :=
  ∑ m : Fin j, if k₂ ≤ m.val then sched.serviceNeedy m else 0

/-- Remaining total work (needy plus content) for patient 1 from visit `k₁`. -/
def remWork₁ {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (k₁ : ℕ) : ℝ :=
  remNs₁ sched hij k₁ +
    ∑ m : Fin (i - 1), if k₁ ≤ m.val then sched.serviceContent ⟨m.val, by omega⟩ else 0

/-- Remaining total work (needy plus content) for patient 2 from visit `k₂`. -/
def remWork₂ {i j : ℕ} (sched : TwoPatientSchedule i j) (k₂ : ℕ) : ℝ :=
  remNs₂ sched k₂ + ∑ m : Fin (j - 1), if k₂ ≤ m.val then sched.serviceContent m else 0

/-- Unfolding identity for `remNs₁`. -/
lemma remNs₁_def {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (k₁ : ℕ) :
    remNs₁ sched hij k₁ =
      ∑ m : Fin i, if k₁ ≤ m.val then sched.serviceNeedy ⟨m.val, lt_of_lt_of_le m.isLt hij⟩
        else 0 := rfl

/-- Unfolding identity for `remNs₂`. -/
lemma remNs₂_def {i j : ℕ} (sched : TwoPatientSchedule i j) (k₂ : ℕ) :
    remNs₂ sched k₂ = ∑ m : Fin j, if k₂ ≤ m.val then sched.serviceNeedy m else 0 := rfl

/-- Unfolding identity for `remWork₁`. -/
lemma remWork₁_def {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) (k₁ : ℕ) :
    remWork₁ sched hij k₁ = remNs₁ sched hij k₁ +
      ∑ m : Fin (i - 1), if k₁ ≤ m.val then sched.serviceContent ⟨m.val, by omega⟩ else 0 := rfl

/-- Unfolding identity for `remWork₂`. -/
lemma remWork₂_def {i j : ℕ} (sched : TwoPatientSchedule i j) (k₂ : ℕ) :
    remWork₂ sched k₂ =
      remNs₂ sched k₂ + ∑ m : Fin (j - 1), if k₂ ≤ m.val then sched.serviceContent m else 0 := rfl

/-- `remNs₁` vanishes once all `i` visits are completed. -/
lemma remNs₁_of_le {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) {k₁ : ℕ}
    (hk₁ : i ≤ k₁) : remNs₁ sched hij k₁ = 0 := fin_sum_ite_of_le _ hk₁

/-- `remNs₂` vanishes once all `j` visits are completed. -/
lemma remNs₂_of_le {i j : ℕ} (sched : TwoPatientSchedule i j) {k₂ : ℕ} (hk₂ : j ≤ k₂) :
    remNs₂ sched k₂ = 0 := fin_sum_ite_of_le _ hk₂

/-- `remWork₁` vanishes at `k₁ ≥ i`. -/
lemma remWork₁_of_le {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) {k₁ : ℕ}
    (hk₁ : i ≤ k₁) : remWork₁ sched hij k₁ = 0 := by
  rw [remWork₁_def, remNs₁_of_le sched hij hk₁, fin_sum_ite_of_le _ (by omega), add_zero]

/-- `remWork₂` vanishes at `k₂ ≥ j`. -/
lemma remWork₂_of_le {i j : ℕ} (sched : TwoPatientSchedule i j) {k₂ : ℕ} (hk₂ : j ≤ k₂) :
    remWork₂ sched k₂ = 0 := by
  rw [remWork₂_def, remNs₂_of_le sched hk₂, fin_sum_ite_of_le _ (by omega), add_zero]

/-- Nonnegativity of `remNs₁` for nonnegative service times. -/
lemma remNs₁_nonneg {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (k₁ : ℕ) : 0 ≤ remNs₁ sched hij k₁ :=
  fin_sum_ite_nonneg _ (fun _ ↦ hns _) k₁

/-- Nonnegativity of `remNs₂` for nonnegative service times. -/
lemma remNs₂_nonneg {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (k₂ : ℕ) : 0 ≤ remNs₂ sched k₂ :=
  fin_sum_ite_nonneg _ hns k₂

/-- Nonnegativity of `remWork₁`. -/
lemma remWork₁_nonneg {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (hcs : ∀ l, 0 ≤ sched.serviceContent l) (k₁ : ℕ) :
    0 ≤ remWork₁ sched hij k₁ :=
  add_nonneg (remNs₁_nonneg sched hij hns k₁) (fin_sum_ite_nonneg _ (fun _ ↦ hcs _) k₁)

/-- Nonnegativity of `remWork₂`. -/
lemma remWork₂_nonneg {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (hcs : ∀ l, 0 ≤ sched.serviceContent l) (k₂ : ℕ) :
    0 ≤ remWork₂ sched k₂ :=
  add_nonneg (remNs₂_nonneg sched hns k₂) (fin_sum_ite_nonneg _ hcs k₂)

/-- `remNs₁` stays bounded by `remWork₁` for nonnegative content durations. -/
lemma remNs₁_le_remWork₁ {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hcs : ∀ l, 0 ≤ sched.serviceContent l) (k₁ : ℕ) :
    remNs₁ sched hij k₁ ≤ remWork₁ sched hij k₁ :=
  le_add_of_nonneg_right (fin_sum_ite_nonneg _ (fun _ ↦ hcs _) k₁)

/-- `remNs₂` stays bounded by `remWork₂` for nonnegative content durations. -/
lemma remNs₂_le_remWork₂ {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hcs : ∀ l, 0 ≤ sched.serviceContent l) (k₂ : ℕ) :
    remNs₂ sched k₂ ≤ remWork₂ sched k₂ :=
  le_add_of_nonneg_right (fin_sum_ite_nonneg _ hcs k₂)

/-- One-step recurrence for `remNs₁` when `k₁ < i`. -/
lemma remNs₁_step {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) {k₁ : ℕ}
    (hk₁ : k₁ < i) :
    remNs₁ sched hij k₁ =
      sched.serviceNeedy ⟨k₁, lt_of_lt_of_le hk₁ hij⟩ + remNs₁ sched hij (k₁ + 1) :=
  fin_sum_ite_step (fun m : Fin i ↦ sched.serviceNeedy ⟨m.val, lt_of_lt_of_le m.isLt hij⟩) hk₁

/-- One-step recurrence for `remNs₂` when `k₂ < j`. -/
lemma remNs₂_step {i j : ℕ} (sched : TwoPatientSchedule i j) {k₂ : ℕ} (hk₂ : k₂ < j) :
    remNs₂ sched k₂ = sched.serviceNeedy ⟨k₂, hk₂⟩ + remNs₂ sched (k₂ + 1) :=
  fin_sum_ite_step sched.serviceNeedy hk₂

/-- One-step recurrence for `remWork₁` when `k₁ + 1 < i`. -/
lemma remWork₁_step_of_lt {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) {k₁ : ℕ}
    (hk₁ : k₁ + 1 < i) :
    remWork₁ sched hij k₁ = sched.serviceNeedy ⟨k₁, by have := hij; omega⟩ +
      sched.serviceContent ⟨k₁, by omega⟩ + remWork₁ sched hij (k₁ + 1) := by
  rw [remWork₁_def, remWork₁_def, remNs₁_step sched hij (by omega),
    fin_sum_ite_step (fun m : Fin (i - 1) ↦ sched.serviceContent ⟨m.val, by omega⟩) (by omega)]
  ring

/-- Final-stage identity `remWork₁ (i - 1) = serviceNeedy (i - 1)`. -/
lemma remWork₁_last {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) {k₁ : ℕ}
    (hk₁ : k₁ + 1 = i) :
    remWork₁ sched hij k₁ = sched.serviceNeedy ⟨k₁, by have := hij; omega⟩ := by
  rw [remWork₁_def, remNs₁_step sched hij (by omega), remNs₁_of_le sched hij (by omega), add_zero,
    fin_sum_ite_of_le _ (by omega), add_zero]

/-- One-step recurrence for `remWork₂` when `k₂ + 1 < j`. -/
lemma remWork₂_step_of_lt {i j : ℕ} (sched : TwoPatientSchedule i j) {k₂ : ℕ}
    (hk₂ : k₂ + 1 < j) :
    remWork₂ sched k₂ = sched.serviceNeedy ⟨k₂, by omega⟩ +
      sched.serviceContent ⟨k₂, by omega⟩ + remWork₂ sched (k₂ + 1) := by
  rw [remWork₂_def, remWork₂_def, remNs₂_step sched (by omega),
    fin_sum_ite_step sched.serviceContent (by omega)]
  ring

/-- Final-stage identity `remWork₂ (j - 1) = serviceNeedy (j - 1)`. -/
lemma remWork₂_last {i j : ℕ} (sched : TwoPatientSchedule i j) {k₂ : ℕ} (hk₂ : k₂ + 1 = j) :
    remWork₂ sched k₂ = sched.serviceNeedy ⟨k₂, by omega⟩ := by
  rw [remWork₂_def, remNs₂_step sched (by omega), remNs₂_of_le sched (by omega), add_zero,
    fin_sum_ite_of_le _ (by omega), add_zero]

/-- Splitting identity `remNs₁ k + remNs₂ i = remNs₂ k` for `k ≤ i ≤ j`. -/
lemma remNs₁_add_remNs₂ {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    {k : ℕ} (hk : k ≤ i) :
    remNs₁ sched hij k + remNs₂ sched i = remNs₂ sched k :=
  fin_sum_ite_split hij sched.serviceNeedy hk

/-- Splitting bound `remWork₁ k + remNs₂ i ≤ remWork₂ k` for `0 < i`, `k ≤ i - 1`. -/
lemma remWork₁_add_remNs₂_le {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hcs : ∀ l, 0 ≤ sched.serviceContent l) (hi : 0 < i) {k : ℕ} (hk : k ≤ i - 1) :
    remWork₁ sched hij k + remNs₂ sched i ≤ remWork₂ sched k := by
  simp only [remWork₁_def, remWork₂_def, remNs₁_def, remNs₂_def]
  have hns := fin_sum_ite_split hij sched.serviceNeedy (by omega : k ≤ i)
  have hcs1 := fin_sum_ite_split (by omega : i - 1 ≤ j - 1) sched.serviceContent hk
  have hnn := fin_sum_ite_nonneg sched.serviceContent hcs (i - 1)
  linarith

/-- Splitting bound `serviceContent (i - 1) + remWork₂ i + remNs₁ k ≤ remWork₂ k`. -/
lemma remWork₂_split_le {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hcs : ∀ l, 0 ≤ sched.serviceContent l) (hi : 0 < i) (hijlt : i < j) {k : ℕ}
    (hk : k ≤ i - 1) :
    sched.serviceContent ⟨i - 1, by omega⟩ + remWork₂ sched i + remNs₁ sched hij k ≤
      remWork₂ sched k := by
  simp only [remWork₂_def, remNs₁_def, remNs₂_def]
  have hns := fin_sum_ite_split hij sched.serviceNeedy (by omega : k ≤ i)
  have hcs1 := fin_sum_ite_split (by omega : i - 1 ≤ j - 1) sched.serviceContent hk
  have hstep := fin_sum_ite_step sched.serviceContent (by omega : i - 1 < j - 1)
  rw [Nat.sub_add_cancel hi] at hstep
  have hnn := fin_sum_ite_nonneg (fun m : Fin (i - 1) ↦ sched.serviceContent ⟨m.val, by omega⟩)
    (fun _ ↦ hcs _) k
  linarith

/-- In solo patient-2 execution (`k₁ = i`), if `t ≤ r₂`, all remaining waits are zero. -/
lemma simStep_soloP2_waitNeedy2_eq_zero_of_le {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hcs : ∀ l, 0 ≤ sched.serviceContent l) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₂ : ℕ) (hk₂ : k₂ ≤ j) (htr : t ≤ r₂) (l : Fin j) (hl : k₂ ≤ l.val) :
    (simStep sched hij prioP1 t r₁ r₂ i k₂ le_rfl hk₂).waitNeedy₂ l = 0 := by
  refine simStep_rec sched hij prioP1
    (fun t _ r₂ k₁ k₂ run ↦ k₁ = i → t ≤ r₂ → ∀ l : Fin j, k₂ ≤ l.val → run.waitNeedy₂ l = 0)
    (fun _ _ _ _ _ l hl ↦ by omega) ?_ ?_ t r₁ r₂ i k₂ le_rfl hk₂ rfl htr l hl
  · intro _ _ _ _ _ hk₁lt _ _ _ _ _ _ _ hki; omega
  · intro t _ r₂ _ k₂ _ hk₂lt _ _ dep nextR₂ _ hih hki htr l hl
    have hdep_le : dep ≤ nextR₂ := by
      dsimp only [nextR₂]; split_ifs <;> [exact le_add_of_nonneg_right (hcs _); exact le_rfl]
    dsimp only; split_ifs
    · rw [max_eq_right htr, sub_self]
    · exact hih hki hdep_le l (by omega)

/-- In solo patient-2 execution (`k₁ = i`), every wait strictly after `k₂` is zero. -/
lemma simStep_soloP2_waitNeedy2_eq_zero_of_lt {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hcs : ∀ l, 0 ≤ sched.serviceContent l) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₂ : ℕ) (hk₂ : k₂ ≤ j) (l : Fin j) (hl : k₂ < l.val) :
    (simStep sched hij prioP1 t r₁ r₂ i k₂ le_rfl hk₂).waitNeedy₂ l = 0 := by
  have hk₂lt : k₂ < j := lt_trans hl l.isLt
  have hpick : simPickP1 i j prioP1 t r₁ r₂ i k₂ = false := by
    simp [simPickP1, Nat.ne_of_lt hk₂lt]
  rw [simStep_pickP2 sched hij prioP1 t r₁ r₂ i k₂ le_rfl hk₂ (by omega) hpick hk₂lt]
  dsimp only
  set dep := max t r₂ + sched.serviceNeedy ⟨k₂, hk₂lt⟩
  set nextR₂ := if hnext : k₂ + 1 < j then dep + sched.serviceContent ⟨k₂, by omega⟩ else dep
  have hdep_le : dep ≤ nextR₂ := by
    dsimp only [nextR₂]; split_ifs <;> [exact le_add_of_nonneg_right (hcs _); exact le_rfl]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hl)]
  exact simStep_soloP2_waitNeedy2_eq_zero_of_le sched hij hcs prioP1 dep r₁ nextR₂
    (k₂ + 1) hk₂lt hdep_le l hl

/-- Exact departure time of patient 2's final stage in solo patient-2 execution (`k₁ = i`). -/
lemma simStep_soloP2_departNeedy2_last {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hcs : ∀ l, 0 ≤ sched.serviceContent l) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₂ : ℕ) (hk₂ : k₂ < j) :
    (simStep sched hij prioP1 t r₁ r₂ i k₂ le_rfl (le_of_lt hk₂)).departNeedy₂
        ⟨j - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k₂) hk₂) Nat.one_pos⟩ =
      max t r₂ + remWork₂ sched k₂ := by
  refine simStep_rec sched hij prioP1
    (fun t _ r₂ k₁ k₂ run ↦ k₁ = i → (hk : k₂ < j) →
      run.departNeedy₂ ⟨j - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k₂) hk) Nat.one_pos⟩ =
        max t r₂ + remWork₂ sched k₂)
    (fun _ _ _ _ hk ↦ by omega) ?_ ?_ t r₁ r₂ i k₂ le_rfl (le_of_lt hk₂) rfl hk₂
  · intro _ _ _ _ _ hk₁lt _ _ _ _ _ _ _ hki; omega
  · intro t _ r₂ _ k₂ _ hk₂lt _ _ dep nextR₂ _ hih hki _
    dsimp only
    by_cases hlast : k₂ + 1 = j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, remWork₂_last sched hlast]
    · have hk₂' : k₂ + 1 < j := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hih hki hk₂']
      have hnr : nextR₂ = dep + sched.serviceContent ⟨k₂, by omega⟩ := by
        dsimp only [nextR₂]; split_ifs; rfl
      rw [hnr, max_eq_right (le_add_of_nonneg_right (hcs _)), remWork₂_step_of_lt sched hk₂']
      dsimp only [dep]; ring

/-- Exact departure time of patient 1's final stage in solo patient-1 execution (`k₂ = j`). -/
lemma simStep_soloP1_departNeedy1_last {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hcs : ∀ l, 0 ≤ sched.serviceContent l) (prioP1 : Bool)
    (t r₁ r₂ : ℝ) (k₁ : ℕ) (hk₁ : k₁ < i) :
    (simStep sched hij prioP1 t r₁ r₂ k₁ j (le_of_lt hk₁) le_rfl).departNeedy₁
        ⟨i - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k₁) hk₁) Nat.one_pos⟩ =
      max t r₁ + remWork₁ sched hij k₁ := by
  refine simStep_rec sched hij prioP1
    (fun t r₁ _ k₁ k₂ run ↦ (hk : k₁ < i) → k₂ = j →
      run.departNeedy₁ ⟨i - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k₁) hk) Nat.one_pos⟩ =
        max t r₁ + remWork₁ sched hij k₁)
    (fun _ _ _ hk _ ↦ by omega) ?_ ?_ t r₁ r₂ k₁ j (le_of_lt hk₁) le_rfl hk₁ rfl
  · intro t r₁ _ k₁ _ hk₁lt _ _ _ dep nextR₁ _ hih _ hkj
    dsimp only
    by_cases hlast : k₁ + 1 = i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, remWork₁_last sched hij hlast]
    · have hk₁' : k₁ + 1 < i := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hih hk₁' hkj]
      have hnr : nextR₁ = dep + sched.serviceContent ⟨k₁, by have := hij; omega⟩ := by
        dsimp only [nextR₁]; split_ifs; rfl
      rw [hnr, max_eq_right (le_add_of_nonneg_right (hcs _)), remWork₁_step_of_lt sched hij hk₁']
      dsimp only [dep]; ring
  · intro _ _ _ _ _ _ hk₂lt _ _ _ _ _ _ _ hkj; omega

end SoloAndWork

/-! ### 4. Lyapunov Upper Bound on Remaining Departure Times -/

section LyapunovBound

/-- Lyapunov upper bound `B(t, r₁, r₂, k₁, k₂)` on all remaining needy departure times. -/
def upperBound {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  max (max t r₁ + remWork₁ sched hij k₁ + remNs₂ sched k₂)
    (max t r₂ + remWork₂ sched k₂ + remNs₁ sched hij k₁)

/-- Unfolding identity for `upperBound`. -/
lemma upperBound_def {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) :
    upperBound sched hij t r₁ r₂ k₁ k₂ =
      max (max t r₁ + remWork₁ sched hij k₁ + remNs₂ sched k₂)
        (max t r₂ + remWork₂ sched k₂ + remNs₁ sched hij k₁) := rfl

/-- When patient 1 is selected with `k₂ < j`, `max t r₁ ≤ max t r₂`. -/
lemma max_le_max_of_simPickP1_true {i j : ℕ} {prioP1 : Bool} {t r₁ r₂ : ℝ} {k₁ k₂ : ℕ}
    (hk₂ : k₂ < j) (hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = true) :
    max t r₁ ≤ max t r₂ := by
  rw [simPickP1_def] at hpick
  have h2 : k₂ ≠ j := Nat.ne_of_lt hk₂
  by_cases h1 : k₁ = i
  · simp [h2, h1] at hpick
  · simp only [h2, h1, ↓reduceIte] at hpick
    split_ifs at hpick with hboth h12 h21
    · rw [max_eq_left hboth.1]; exact le_max_left t r₂
    · exact max_le_max le_rfl (le_of_lt h12)
    · rw [le_antisymm (not_lt.mp h21) (not_lt.mp h12)]

/-- When patient 2 is selected with `k₁ < i`, `max t r₂ ≤ max t r₁`. -/
lemma max_le_max_of_simPickP1_false {i j : ℕ} {prioP1 : Bool} {t r₁ r₂ : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < i) (hk₂ : k₂ < j) (hpick : simPickP1 i j prioP1 t r₁ r₂ k₁ k₂ = false) :
    max t r₂ ≤ max t r₁ := by
  rw [simPickP1_def] at hpick
  have h2 : k₂ ≠ j := Nat.ne_of_lt hk₂
  have h1 : k₁ ≠ i := Nat.ne_of_lt hk₁
  simp only [h2, h1, ↓reduceIte] at hpick
  split_ifs at hpick with hboth h12 h21
  · rw [max_eq_left hboth.2]; exact le_max_left t r₁
  · exact max_le_max le_rfl (le_of_lt h21)
  · rw [le_antisymm (not_lt.mp h21) (not_lt.mp h12)]

/-- Joint Lyapunov upper bound invariant for all remaining needy departure times in `simStep`. -/
lemma simStep_le_upperBound {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (hcs : ∀ l, 0 ≤ sched.serviceContent l)
    (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j) :
    (∀ l : Fin i, k₁ ≤ l.val →
      (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₁ l ≤
        upperBound sched hij t r₁ r₂ k₁ k₂) ∧
    (∀ l : Fin j, k₂ ≤ l.val →
      (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₂ l ≤
        upperBound sched hij t r₁ r₂ k₁ k₂) := by
  refine simStep_rec sched hij prioP1
    (fun t r₁ r₂ k₁ k₂ run ↦
      (∀ l : Fin i, k₁ ≤ l.val → run.departNeedy₁ l ≤ upperBound sched hij t r₁ r₂ k₁ k₂) ∧
      (∀ l : Fin j, k₂ ≤ l.val → run.departNeedy₂ l ≤ upperBound sched hij t r₁ r₂ k₁ k₂))
    (fun _ _ _ ↦ ⟨fun l hl ↦ by omega, fun l hl ↦ by omega⟩) ?_ ?_ t r₁ r₂ k₁ k₂ hk₁ hk₂
  · intro t r₁ r₂ k₁ k₂ hk₁lt _ _ hpick dep nextR₁ _ hih
    have hdep_ub : dep ≤ upperBound sched hij t r₁ r₂ k₁ k₂ := by
      rw [upperBound_def]
      have h1 := remNs₁_step sched hij hk₁lt
      have h2 := remNs₁_nonneg sched hij hns (k₁ + 1)
      have h3 := remNs₁_le_remWork₁ sched hij hcs k₁
      have h4 := remNs₂_nonneg sched hns k₂
      exact le_trans (by dsimp only [dep]; linarith) (le_max_left _ _)
    have hub_step :
        upperBound sched hij dep nextR₁ r₂ (k₁ + 1) k₂ ≤ upperBound sched hij t r₁ r₂ k₁ k₂ := by
      rw [upperBound_def, upperBound_def]
      refine max_le (le_trans ?_ (le_max_left _ _)) ?_
      · have hmax1 : max dep nextR₁ = nextR₁ := by
          refine max_eq_right ?_; dsimp only [nextR₁]
          split_ifs <;> [exact le_add_of_nonneg_right (hcs _); exact le_rfl]
        rw [hmax1]; dsimp only [nextR₁]
        split_ifs with hnext
        · rw [remWork₁_step_of_lt sched hij hnext]; dsimp only [dep]; linarith
        · rw [remWork₁_of_le sched hij (by omega), remWork₁_last sched hij (by omega)]
          dsimp only [dep]; linarith
      · rcases le_total dep r₂ with hle | hle
        · rw [max_eq_right hle]
          have h1 := remNs₁_step sched hij hk₁lt
          have h2 := le_max_right t r₂
          have h3 := hns ⟨k₁, lt_of_lt_of_le hk₁lt hij⟩
          exact le_trans (by linarith) (le_max_right _ _)
        · rw [max_eq_left hle]
          by_cases hk₂eq : k₂ = j
          · subst hk₂eq
            rw [remWork₂_of_le sched le_rfl, add_zero, remNs₂_of_le sched le_rfl]
            have h1 := remNs₁_step sched hij hk₁lt
            have h2 := remNs₁_le_remWork₁ sched hij hcs k₁
            exact le_trans (by dsimp only [dep]; linarith) (le_max_left _ _)
          · have hmle := max_le_max_of_simPickP1_true (by omega) hpick
            have h1 := remNs₁_step sched hij hk₁lt
            exact le_trans (by dsimp only [dep]; linarith) (le_max_right _ _)
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ le_trans (hih.2 l hl) hub_step⟩
    dsimp only; split_ifs
    · exact hdep_ub
    · exact le_trans (hih.1 l (by omega)) hub_step
  · intro t r₁ r₂ k₁ k₂ _ hk₂lt _ hpickF dep nextR₂ _ hih
    have hdep_ub : dep ≤ upperBound sched hij t r₁ r₂ k₁ k₂ := by
      rw [upperBound_def]
      have h1 := remNs₂_step sched hk₂lt
      have h2 := remNs₂_nonneg sched hns (k₂ + 1)
      have h3 := remNs₂_le_remWork₂ sched hcs k₂
      have h4 := remNs₁_nonneg sched hij hns k₁
      exact le_trans (by dsimp only [dep]; linarith) (le_max_right _ _)
    have hub_step :
        upperBound sched hij dep r₁ nextR₂ k₁ (k₂ + 1) ≤ upperBound sched hij t r₁ r₂ k₁ k₂ := by
      rw [upperBound_def, upperBound_def]
      refine max_le ?_ (le_trans ?_ (le_max_right _ _))
      · rcases le_total dep r₁ with hle | hle
        · rw [max_eq_right hle]
          have h1 := remNs₂_step sched hk₂lt
          have h2 := le_max_right t r₁
          have h3 := hns ⟨k₂, hk₂lt⟩
          exact le_trans (by linarith) (le_max_left _ _)
        · rw [max_eq_left hle]
          by_cases hk₁eq : k₁ = i
          · subst hk₁eq
            rw [remWork₁_of_le sched hij le_rfl, add_zero, remNs₁_of_le sched hij le_rfl]
            have h1 := remNs₂_step sched hk₂lt
            have h2 := remNs₂_le_remWork₂ sched hcs k₂
            exact le_trans (by dsimp only [dep]; linarith) (le_max_right _ _)
          · have hmle := max_le_max_of_simPickP1_false (by omega) hk₂lt hpickF
            have h1 := remNs₂_step sched hk₂lt
            exact le_trans (by dsimp only [dep]; linarith) (le_max_left _ _)
      · have hmax2 : max dep nextR₂ = nextR₂ := by
          refine max_eq_right ?_; dsimp only [nextR₂]
          split_ifs <;> [exact le_add_of_nonneg_right (hcs _); exact le_rfl]
        rw [hmax2]; dsimp only [nextR₂]
        split_ifs with hnext
        · rw [remWork₂_step_of_lt sched hnext]; dsimp only [dep]; linarith
        · rw [remWork₂_of_le sched (by omega), remWork₂_last sched (by omega)]
          dsimp only [dep]; linarith
    refine ⟨fun l hl ↦ le_trans (hih.1 l hl) hub_step, fun l hl ↦ ?_⟩
    dsimp only; split_ifs
    · exact hdep_ub
    · exact le_trans (hih.2 l (by omega)) hub_step

/-- Upper bound `departNeedy₁ l ≤ upperBound sched hij t r₁ r₂ k₁ k₂` for `k₁ ≤ l.val`. -/
lemma simStep_departNeedy1_le_upperBound {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (hcs : ∀ l, 0 ≤ sched.serviceContent l)
    (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    (l : Fin i) (hl : k₁ ≤ l.val) :
    (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₁ l ≤
      upperBound sched hij t r₁ r₂ k₁ k₂ :=
  (simStep_le_upperBound sched hij hns hcs prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).1 l hl

/-- Upper bound `departNeedy₂ l ≤ upperBound sched hij t r₁ r₂ k₁ k₂` for `k₂ ≤ l.val`. -/
lemma simStep_departNeedy2_le_upperBound {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (hcs : ∀ l, 0 ≤ sched.serviceContent l)
    (prioP1 : Bool) (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ i) (hk₂ : k₂ ≤ j)
    (l : Fin j) (hl : k₂ ≤ l.val) :
    (simStep sched hij prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).departNeedy₂ l ≤
      upperBound sched hij t r₁ r₂ k₁ k₂ :=
  (simStep_le_upperBound sched hij hns hcs prioP1 t r₁ r₂ k₁ k₂ hk₁ hk₂).2 l hl

end LyapunovBound

/-! ### 5. Phase-1 Lockstep Swap Equivalence -/

section Phase1Lockstep

/-- Inductive invariant on `(t, r₁, r₂, k₁, k₂)` in system `s₁` during phase 1 (`k₁ < i`). -/
def Phase1Inv {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) : Prop :=
  0 ≤ t ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ k₂ ≤ k₁ ∧
    (∀ (_ : 0 < k₁) (_ : k₁ < i), r₁ ≤ t + sched.serviceContent ⟨k₁ - 1, by omega⟩) ∧
    (k₁ = k₂ → r₁ ≤ r₂)

/-- Unfolding identity for `Phase1Inv`. -/
lemma phase1Inv_def {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) :
    Phase1Inv sched hij t r₁ r₂ k₁ k₂ =
      (0 ≤ t ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ k₂ ≤ k₁ ∧
        (∀ (_ : 0 < k₁) (_ : k₁ < i), r₁ ≤ t + sched.serviceContent ⟨k₁ - 1, by omega⟩) ∧
        (k₁ = k₂ → r₁ ≤ r₂)) := rfl

/-- Initial state `(0, 0, 0, 0, 0)` satisfies `Phase1Inv`. -/
lemma phase1Inv_zero {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j) :
    Phase1Inv sched hij 0 0 0 0 0 :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun h _ ↦ absurd h (Nat.lt_irrefl 0), fun _ ↦ le_rfl⟩

/-- When `k₁ = k₂ < i ≤ j` and `r₁ ≤ r₂`, system `s₁` always selects patient 1. -/
lemma simPickP1_true_of_eq {i j : ℕ} (hij : i ≤ j) (t r₁ r₂ : ℝ) {k : ℕ}
    (hk : k < i) (hr : r₁ ≤ r₂) :
    simPickP1 i j true t r₁ r₂ k k = true := by
  rw [simPickP1_def]
  have h1 : k ≠ j := by omega
  have h2 : k ≠ i := by omega
  simp only [h1, h2, ↓reduceIte]
  split_ifs with hboth hlt1 hlt2
  · rfl
  · rfl
  · exact absurd hlt2 (not_lt.mpr hr)
  · rfl

/-- Swapping patient roles and priority bit flips `simPickP1` when `k₁ < i` and `k₂ < i`. -/
lemma simPickP1_swap_of_lt {i j : ℕ} (hij : i ≤ j) (t r₁ r₂ : ℝ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < i) (hk₂ : k₂ < i) :
    simPickP1 i j false t r₂ r₁ k₂ k₁ = !(simPickP1 i j true t r₁ r₂ k₁ k₂) := by
  rw [simPickP1_def, simPickP1_def]
  have h1 : k₁ ≠ j := by omega
  have h2 : k₂ ≠ i := by omega
  have h3 : k₂ ≠ j := by omega
  have h4 : k₁ ≠ i := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]
  by_cases hboth : r₁ ≤ t ∧ r₂ ≤ t
  · simp [hboth]
  · have hboth' : ¬(r₂ ≤ t ∧ r₁ ≤ t) := fun h ↦ hboth ⟨h.2, h.1⟩
    rcases lt_trichotomy r₁ r₂ with h12 | rfl | h21
    · simp [hboth, hboth', h12, not_lt.mpr (le_of_lt h12)]
    · simp
    · simp [hboth, hboth', h21, not_lt.mpr (le_of_lt h21)]

/-- Phase-1 lockstep mirror theorem comparing `s₁` (`prioP1 = true`) and `s₂` (`prioP1 = false`)
up to patient 1's discharge in `s₁`. -/
lemma simStep_phase1_lockstep {i j : ℕ} (sched : TwoPatientSchedule i j) (hij : i ≤ j)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (hcs : ∀ l, 0 ≤ sched.serviceContent l)
    (t r₁ r₂ : ℝ) (k₁ k₂ : ℕ) (hk₁ : k₁ < i) (hinv : Phase1Inv sched hij t r₁ r₂ k₁ k₂) :
    ∃ (T₁ r_rem : ℝ) (k_rem : ℕ) (hk_rem : k_rem < i),
      k₂ ≤ k_rem ∧ 0 ≤ T₁ ∧ 0 ≤ r_rem ∧
      (simStep sched hij true t r₁ r₂ k₁ k₂ (le_of_lt hk₁)
          (by have := hinv.2.2.2.1; omega)).departNeedy₁
        ⟨i - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k₁) hk₁) Nat.one_pos⟩ = T₁ ∧
      (simStep sched hij false t r₂ r₁ k₂ k₁ (by have := hinv.2.2.2.1; omega)
          (by have := hij; omega)).departNeedy₂
        ⟨i - 1, lt_of_lt_of_le (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k₁) hk₁) Nat.one_pos)
          hij⟩ = T₁ ∧
      (∀ l : Fin j, k_rem ≤ l.val →
        (simStep sched hij true t r₁ r₂ k₁ k₂ (le_of_lt hk₁)
            (by have := hinv.2.2.2.1; omega)).departNeedy₂ l =
          (simStep sched hij true T₁ T₁ r_rem i k_rem le_rfl (by omega)).departNeedy₂ l ∧
        (i ≤ l.val →
          (simStep sched hij true t r₁ r₂ k₁ k₂ (le_of_lt hk₁)
              (by have := hinv.2.2.2.1; omega)).waitNeedy₂ l =
            (simStep sched hij true T₁ T₁ r_rem i k_rem le_rfl (by omega)).waitNeedy₂ l)) ∧
      (let r₂' := if hlt : i < j then T₁ + sched.serviceContent ⟨i - 1, by omega⟩ else T₁
       let run₂Split := simStep sched hij false T₁ r_rem r₂' k_rem i (le_of_lt hk_rem) hij
       (simStep sched hij false t r₂ r₁ k₂ k₁ (by have := hinv.2.2.2.1; omega)
          (by have := hij; omega)).departNeedy₁
          ⟨i - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k₁) hk₁) Nat.one_pos⟩ =
          run₂Split.departNeedy₁
            ⟨i - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k₁) hk₁) Nat.one_pos⟩ ∧
       (i < j →
         (simStep sched hij false t r₂ r₁ k₂ k₁ (by have := hinv.2.2.2.1; omega)
            (by have := hij; omega)).departNeedy₂
            ⟨j - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k₁) (lt_of_lt_of_le hk₁ hij))
              Nat.one_pos⟩ =
           run₂Split.departNeedy₂
            ⟨j - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k₁) (lt_of_lt_of_le hk₁ hij))
              Nat.one_pos⟩)) := by
  induction hfuel : (i - k₁) + (i - k₂) generalizing t r₁ r₂ k₁ k₂ with
  | zero => omega
  | succ n ih =>
    have hk₂_lt_i : k₂ < i := lt_of_le_of_lt hinv.2.2.2.1 hk₁
    have hk₂_le_j : k₂ ≤ j := le_of_lt (lt_of_lt_of_le hk₂_lt_i hij)
    have hk₁_le_j : k₁ ≤ j := le_of_lt (lt_of_lt_of_le hk₁ hij)
    have hnot1 : ¬(k₁ = i ∧ k₂ = j) := by omega
    have hnot2 : ¬(k₂ = i ∧ k₁ = j) := by omega
    have hswap := simPickP1_swap_of_lt hij t r₁ r₂ hk₁ hk₂_lt_i
    by_cases hpick : simPickP1 i j true t r₁ r₂ k₁ k₂
    · have hpick2 : simPickP1 i j false t r₂ r₁ k₂ k₁ = false := by rw [hswap, hpick]; rfl
      have hstep1 := simStep_pickP1 sched hij true t r₁ r₂ k₁ k₂ (le_of_lt hk₁) hk₂_le_j
        hnot1 hpick hk₁
      have hstep2 := simStep_pickP2 sched hij false t r₂ r₁ k₂ k₁ (le_of_lt hk₂_lt_i) hk₁_le_j
        hnot2 hpick2 (lt_of_lt_of_le hk₁ hij)
      simp_rw [hstep1, hstep2]
      set dep := max t r₁ + sched.serviceNeedy ⟨k₁, lt_of_lt_of_le hk₁ hij⟩
      have hdep_nn : 0 ≤ dep := add_nonneg (le_trans hinv.1 (le_max_left t r₁)) (hns _)
      by_cases hlast : k₁ + 1 = i
      · have heq1 : i - 1 = k₁ := by omega
        have hnr1 : (if hnext : k₁ + 1 < i then
            dep + sched.serviceContent ⟨k₁, by have := hij; omega⟩ else dep) = dep := by
          split_ifs <;> first | omega | rfl
        rw [hnr1]
        refine ⟨dep, r₂, k₂, hk₂_lt_i, le_rfl, hdep_nn, hinv.2.2.1,
          by simp [heq1], by simp [heq1], fun l _ ↦ by simp [← hlast], ?_⟩
        have hnr2 : (if hnext : k₁ + 1 < j then
            dep + sched.serviceContent ⟨k₁, by omega⟩ else dep) =
            if hlt : i < j then dep + sched.serviceContent ⟨i - 1, by omega⟩ else dep := by
          split_ifs with h1 h2 h2
          · congr 2; exact Fin.ext heq1.symm
          · omega
          · omega
          · rfl
        rw [hnr2]; simp only [hlast]
        exact ⟨trivial, fun hijlt ↦ ite_eq_right_iff.mpr fun h ↦ by omega⟩
      · have hk₁' : k₁ + 1 < i := by omega
        have hk₁j' : k₁ + 1 < j := lt_of_lt_of_le hk₁' hij
        set nextR₁ := dep + sched.serviceContent ⟨k₁, by have := hij; omega⟩
        have hnr1 : (if hnext : k₁ + 1 < i then
            dep + sched.serviceContent ⟨k₁, by have := hij; omega⟩ else dep) = nextR₁ := by
          split_ifs; rfl
        have hnr2 : (if hnext : k₁ + 1 < j then
            dep + sched.serviceContent ⟨k₁, by omega⟩ else dep) = nextR₁ := by
          split_ifs; rfl
        rw [hnr1, hnr2]
        have hinv' : Phase1Inv sched hij dep nextR₁ r₂ (k₁ + 1) k₂ :=
          ⟨hdep_nn, add_nonneg hdep_nn (hcs _), hinv.2.2.1, by have := hinv.2.2.2.1; omega,
            fun _ _ ↦ by simp [nextR₁], fun h ↦ by have := hinv.2.2.2.1; omega⟩
        rcases ih dep nextR₁ r₂ (k₁ + 1) k₂ hk₁' hinv' (by omega) with
          ⟨T₁, r_rem, k_rem, hk_rem, hk₂_le, hT₁, hr_rem, hd1, hd2, hs1, hs2⟩
        refine ⟨T₁, r_rem, k_rem, hk_rem, hk₂_le, hT₁, hr_rem, ?_, ?_, hs1, hs2.1, ?_⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact hd1
        · rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact hd2
        · intro hijlt; rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact hs2.2 hijlt
    · have hpickF : simPickP1 i j true t r₁ r₂ k₁ k₂ = false := Bool.eq_false_iff.mpr hpick
      have hk₂_lt_k₁ : k₂ < k₁ := by
        rcases eq_or_lt_of_le hinv.2.2.2.1 with heq | hlt
        · subst heq
          exact absurd (simPickP1_true_of_eq hij t r₁ r₂ hk₁ (hinv.2.2.2.2.2 rfl))
            (by simp [hpickF])
        · exact hlt
      have hk₂' : k₂ + 1 < i := lt_of_le_of_lt hk₂_lt_k₁ hk₁
      have hk₂j' : k₂ + 1 < j := lt_of_lt_of_le hk₂' hij
      have hpick2 : simPickP1 i j false t r₂ r₁ k₂ k₁ = true := by rw [hswap, hpickF]; rfl
      have hstep1 := simStep_pickP2 sched hij true t r₁ r₂ k₁ k₂ (le_of_lt hk₁) hk₂_le_j
        hnot1 hpickF (lt_of_lt_of_le hk₂_lt_i hij)
      have hstep2 := simStep_pickP1 sched hij false t r₂ r₁ k₂ k₁ (le_of_lt hk₂_lt_i) hk₁_le_j
        hnot2 hpick2 hk₂_lt_i
      simp_rw [hstep1, hstep2]
      set dep := max t r₂ + sched.serviceNeedy ⟨k₂, lt_of_lt_of_le hk₂_lt_i hij⟩
      set nextR₂ := dep + sched.serviceContent ⟨k₂, by omega⟩
      have hnr1 : (if hnext : k₂ + 1 < j then
          dep + sched.serviceContent ⟨k₂, by omega⟩ else dep) = nextR₂ := by split_ifs; rfl
      have hnr2 : (if hnext : k₂ + 1 < i then
          dep + sched.serviceContent ⟨k₂, by have := hij; omega⟩ else dep) = nextR₂ := by
        split_ifs; rfl
      rw [hnr1, hnr2]
      have hdep_nn : 0 ≤ dep := add_nonneg (le_trans hinv.1 (le_max_left t r₂)) (hns _)
      have ht_le_dep : t ≤ dep := le_trans (le_max_left t r₂) (le_add_of_nonneg_right (hns _))
      have hinv' : Phase1Inv sched hij dep r₁ nextR₂ k₁ (k₂ + 1) := by
        refine ⟨hdep_nn, hinv.2.1, add_nonneg hdep_nn (hcs _), hk₂_lt_k₁,
          fun hkpos hlt ↦ le_trans (hinv.2.2.2.2.1 hkpos hlt) (by linarith), fun _ ↦ ?_⟩
        have hle := hinv.2.2.2.2.1 (by omega) hk₁
        have hind : (⟨k₁ - 1, by omega⟩ : Fin (j - 1)) = ⟨k₂, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hind] at hle; exact le_trans hle (by dsimp only [nextR₂]; linarith)
      rcases ih dep r₁ nextR₂ k₁ (k₂ + 1) hk₁ hinv' (by omega) with
        ⟨T₁, r_rem, k_rem, hk_rem, hk₂'_le, hT₁, hr_rem, hd1, hd2, hs1, hs2⟩
      refine ⟨T₁, r_rem, k_rem, hk_rem, le_trans (Nat.le_succ k₂) hk₂'_le, hT₁, hr_rem, hd1, hd2,
        fun l hl ↦ ?_, ?_, hs2.2⟩
      · have ⟨ha, hb⟩ := hs1 l hl
        exact ⟨by rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact ha,
          fun hli ↦ by rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact hb hli⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]; exact hs2.1

end Phase1Lockstep

/-! ### 6. Lemma 2 Discharge Sequence and Phase-2 Inequalities -/

section Lemma2

/-- Lemma 2: for `0 < i ≤ j` and nonnegative service and
content durations, system `s₁` completes patient 1 earliest and patient 2 latest, bracketing
both departure times of system `s₂`:
`D_{1,1,ns,i} ≤ D_{2,1,ns,i} ≤ D_{1,2,ns,j}` and
`D_{1,1,ns,i} ≤ D_{2,2,ns,j} ≤ D_{1,2,ns,j}`. -/
theorem lemma2_discharge_sequence {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hi : 0 < i)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l)
    (hcs : ∀ l, 0 ≤ sched.serviceContent l) :
    let r₁ := runSystem1 sched hij
    let r₂ := runSystem2 sched hij
    let hj : 0 < j := lt_of_lt_of_le hi hij
    r₁.departNeedy₁ ⟨i - 1, Nat.sub_lt hi Nat.one_pos⟩ ≤
      r₂.departNeedy₁ ⟨i - 1, Nat.sub_lt hi Nat.one_pos⟩ ∧
    r₂.departNeedy₁ ⟨i - 1, Nat.sub_lt hi Nat.one_pos⟩ ≤
      r₁.departNeedy₂ ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ ∧
    r₁.departNeedy₁ ⟨i - 1, Nat.sub_lt hi Nat.one_pos⟩ ≤
      r₂.departNeedy₂ ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ ∧
    r₂.departNeedy₂ ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ ≤
      r₁.departNeedy₂ ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ := by
  dsimp only
  rw [runSystem1_def, runSystem2_def]
  rcases simStep_phase1_lockstep sched hij hns hcs 0 0 0 0 0 hi (phase1Inv_zero sched hij) with
    ⟨T₁, r_rem, k_rem, hk_rem, _, hT₁, hr_rem, hd11, hd22i, hs1, hs2⟩
  set iLast : Fin i := ⟨i - 1, Nat.sub_lt hi Nat.one_pos⟩
  set jLast : Fin j := ⟨j - 1, Nat.sub_lt (lt_of_lt_of_le hi hij) Nat.one_pos⟩
  set iInJ : Fin j := ⟨i - 1, lt_of_lt_of_le (Nat.sub_lt hi Nat.one_pos) hij⟩
  have hk_rem_le_jlast : k_rem ≤ jLast.val := by
    dsimp only [jLast]
    omega
  have hk_rem_lt_j : k_rem < j := lt_of_lt_of_le hk_rem hij
  have hd12 :
      (simStep sched hij true 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _)).departNeedy₂ jLast =
        max T₁ r_rem + remWork₂ sched k_rem := by
    rw [(hs1 jLast hk_rem_le_jlast).1]
    exact simStep_soloP2_departNeedy2_last sched hij hcs true T₁ T₁ r_rem k_rem hk_rem_lt_j
  set r₂' := if hlt : i < j then T₁ + sched.serviceContent ⟨i - 1, by omega⟩ else T₁
  have hub_le :
      upperBound sched hij T₁ r_rem r₂' k_rem i ≤ max T₁ r_rem + remWork₂ sched k_rem := by
    rw [upperBound_def]
    refine max_le ?_ ?_
    · have h1 := remWork₁_add_remNs₂_le sched hij hcs hi (by omega : k_rem ≤ i - 1)
      linarith
    · by_cases hijlt : i < j
      · have hr2' : r₂' = T₁ + sched.serviceContent ⟨i - 1, by omega⟩ := by
          dsimp only [r₂']; split_ifs; rfl
        rw [hr2', max_eq_right (le_add_of_nonneg_right (hcs _))]
        have h1 := remWork₂_split_le sched hij hcs hi hijlt (by omega : k_rem ≤ i - 1)
        have hT1 := le_max_left T₁ r_rem
        linarith
      · have hr2' : r₂' = T₁ := by dsimp only [r₂']; split_ifs; rfl
        rw [hr2', max_self, remWork₂_of_le sched (by omega), add_zero]
        have hns_eq := remNs₁_add_remNs₂ sched hij (le_of_lt hk_rem)
        rw [remNs₂_of_le sched (by omega), add_zero] at hns_eq
        have hle2 := remNs₂_le_remWork₂ sched hcs k_rem
        have hT1 := le_max_left T₁ r_rem
        linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd11, hs2.1]
    exact le_trans (le_max_left T₁ r_rem) (max_le_simStep_departNeedy1 sched hij hns false
      T₁ r_rem r₂' k_rem i (le_of_lt hk_rem) hij iLast (by dsimp only [iLast]; omega))
  · rw [hs2.1, hd12]
    exact le_trans (simStep_departNeedy1_le_upperBound sched hij hns hcs false T₁ r_rem r₂'
      k_rem i (le_of_lt hk_rem) hij iLast (by dsimp only [iLast]; omega)) hub_le
  · rw [hd11, ← hd22i]
    exact simStep_departNeedy2_mono sched hij hns false 0 0 0 0 0 (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (by dsimp only [iInJ, jLast]; omega)
  · by_cases hijlt : i < j
    · rw [hs2.2 hijlt, hd12]
      exact le_trans (simStep_departNeedy2_le_upperBound sched hij hns hcs false T₁ r_rem r₂'
        k_rem i (le_of_lt hk_rem) hij jLast (by dsimp only [jLast]; omega)) hub_le
    · have hfin : jLast = iInJ := Fin.ext (by dsimp only [jLast, iInJ]; omega)
      rw [hfin, hd22i, ← hfin, hd12]
      exact le_trans (le_max_left T₁ r_rem)
        (le_add_of_nonneg_right (remWork₂_nonneg sched hns hcs k_rem))

/-- In system `s₁`, patient 2 has zero waiting time on every needy visit `l ≥ i`. -/
lemma runSystem1_waitNeedy2_eq_zero_of_ge {i j : ℕ} (sched : TwoPatientSchedule i j)
    (hij : i ≤ j) (hi : 0 < i)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (hcs : ∀ l, 0 ≤ sched.serviceContent l)
    (l : Fin j) (hl : i ≤ l.val) :
    (runSystem1 sched hij).waitNeedy₂ l = 0 := by
  rw [runSystem1_def]
  rcases simStep_phase1_lockstep sched hij hns hcs 0 0 0 0 0 hi (phase1Inv_zero sched hij) with
    ⟨T₁, r_rem, k_rem, hk_rem, _, _, _, _, _, hs1, _⟩
  rw [(hs1 l (le_trans (le_of_lt hk_rem) hl)).2 hl]
  exact simStep_soloP2_waitNeedy2_eq_zero_of_lt sched hij hcs true T₁ T₁ r_rem k_rem
    (le_trans (le_of_lt hk_rem) hij) l (lt_of_lt_of_le hk_rem hl)

/-- In system `s₁`, patient 1 completes visit `i` no later than patient 2 completes visit `i`. -/
lemma runSystem1_departNeedy1_last_le_departNeedy2_of_lt {i j : ℕ}
    (sched : TwoPatientSchedule i j) (hij : i ≤ j) (hi : 0 < i)
    (hns : ∀ l, 0 ≤ sched.serviceNeedy l) (hcs : ∀ l, 0 ≤ sched.serviceContent l) :
    (runSystem1 sched hij).departNeedy₁ ⟨i - 1, Nat.sub_lt hi Nat.one_pos⟩ ≤
      (runSystem1 sched hij).departNeedy₂
        ⟨i - 1, lt_of_lt_of_le (Nat.sub_lt hi Nat.one_pos) hij⟩ := by
  rw [runSystem1_def]
  rcases simStep_phase1_lockstep sched hij hns hcs 0 0 0 0 0 hi (phase1Inv_zero sched hij) with
    ⟨T₁, r_rem, k_rem, hk_rem, _, _, _, hd11, _, hs1, _⟩
  set iInJ : Fin j := ⟨i - 1, lt_of_lt_of_le (Nat.sub_lt hi Nat.one_pos) hij⟩
  have hk_rem_le : k_rem ≤ iInJ.val := by dsimp only [iInJ]; omega
  rw [hd11, (hs1 iInJ hk_rem_le).1]
  exact le_trans (le_max_left T₁ r_rem)
    (max_le_simStep_departNeedy2 sched hij hns true T₁ T₁ r_rem i k_rem le_rfl
      (le_trans (le_of_lt hk_rem) hij) iInJ hk_rem_le)

end Lemma2

end Papers.arxiv_2406_12135
