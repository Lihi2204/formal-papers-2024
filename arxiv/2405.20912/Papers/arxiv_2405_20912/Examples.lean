module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Hagn, Rainer Kolisch, Giacomo
   Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch Approach for Optimizing Team
   Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times",
   arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20912.Defs
import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.FeasibilityCheck
public import Papers.arxiv_2405_20912.PricingNetwork
public import Papers.arxiv_2405_20912.PricingLabels
public import Papers.arxiv_2405_20912.PricingDominance
public import Papers.arxiv_2405_20912.PricingReset
public import Papers.arxiv_2405_20912.PricingAMPCounterexample
public import Papers.arxiv_2405_20912.CuttingPlanes
public import Papers.arxiv_2405_20912.HeuristicAndSAA

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Paper Examples and Joint Non-Vacuity Witness

Formalization under standard Lean axioms of the worked examples from
Hagn, Kolisch, Dall'Olio, and Weltge (`arXiv:2405.20912v6`) together with a
non-degenerate intended-domain joint non-vacuity witness:

1. **Example 1** (Section 3, Table 1, `sections/problem_description.tex`):
   exact five-element enumeration of $\mathcal{S}_q$ for `req = ![3, 2, 1]`.
2. **Example 2** (Section 5.2, Figure 2, `ex_labelExtension.PNG`,
   `sections/solution_approach.tex`): two-bin label extension along `(o, 1, 3)` verifying
   finish-time distributions, medians, $\omega_\gamma$-finish times, raw and shifted reduced costs,
   and task-resource reset of task `1` to `1`.
3. **Example 3** (Section 5.2, Figure 3, `ex_dominance.PNG`,
   `sections/solution_approach.tex`): comparison between `(o, 1, 3)` and `(o, 2, 3)` showing that
   `DominatesAMP` holds (`24 ≤ 27.5` raw; `15 ≤ 18.5` shifted) while `DominatesDMP` fails
   (`14.5 < 15` raw; `5.5 < 6` shifted).
4. **Joint non-vacuity witness**: non-degenerate instance (`numTasks = 3`,
   `numSkills = 2`, `numProfiles = 2`, `numBins = 2`, nontrivial stochastic travel)
   simultaneously inhabiting `IsFeasibleAMP`, `IsFeasibleDMP`, `IsFeasibleAMPFeasCheck`,
   `IsFeasibleDMPFeasCheck`, `DominatesAMP`, `DominatesDMP`, `DominatesWithCGC`, and
   `SatisfiesSAACriterion95`.

## Main declarations

- `Papers.arxiv_2405_20912.example1_skillComps_eq`,
  `Papers.arxiv_2405_20912.example1_skillComps_card`
- `Papers.arxiv_2405_20912.example2_labelExtension`
- `Papers.arxiv_2405_20912.example3_dominanceComparison`
- `Papers.arxiv_2405_20912.joint_intended_domain_non_vacuity`

## Source correspondence

- `sections/problem_description.tex`, `sections/solution_approach.tex`
  (Examples 1–3, Figures 2–3, `ex_labelExtension.PNG`, `ex_dominance.PNG`, `arXiv:2405.20912v6`).

## Formalization notes

None (see `PricingReset` and `README.md` for the Example 2 numerical note).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Example 1: Five Skill Compositions for `req = ![3, 2, 1]` -/

section Example1

/-- Problem instance for Example 1 (`sections/problem_description.tex`) with `3` skill levels and
`req = ![3, 2, 1]`. -/
noncomputable def ex1Problem : TaskRoutingProblem where
  numTasks := 1; numSkills := 3; numProfiles := 1; numBins := 1
  supply _ := 3; supply_pos _ := by decide
  req _ := ![3, 2, 1]
  req_antitone _ k₁ k₂ h := by fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  compatProfiles _ := {0}; compatProfiles_nonempty _ := ⟨0, by simp⟩
  procTime _ _ := 1; procTime_pos _ _ := Nat.zero_lt_one
  earliestStart _ := 0; latestFinish _ := 5; extLatestFinish _ := 5
  es_le_lf _ := Nat.zero_le _; lf_le_ext _ := le_rfl
  weight _ := 1; weight_nonneg _ := zero_le_one
  horizon := Finset.range 6; binSet _ := Finset.range 6; binOf _ := 0
  binSet_subset _ _ ht := ht; mem_binSet_iff _ ht b := by simp_all [Fin.eq_zero b]
  minServiceLevel := 1; alpha_nonneg := zero_le_one; alpha_le_one := le_rfl
  workforceQuantile := 1; gamma_nonneg := zero_le_one; gamma_le_one := le_rfl

private def ex1Req : Fin ex1Problem.numSkills → ℕ := ![3, 2, 1]
/-- Skill composition `s₁ = (1, 1, 1)` for Example 1 (`sections/problem_description.tex`). -/
def ex1S1 : Fin ex1Problem.numSkills → ℕ := ![1, 1, 1]
/-- Skill composition `s₂ = (0, 2, 1)` for Example 1 (`sections/problem_description.tex`). -/
def ex1S2 : Fin ex1Problem.numSkills → ℕ := ![0, 2, 1]
/-- Skill composition `s₃ = (0, 1, 2)` for Example 1 (`sections/problem_description.tex`). -/
def ex1S3 : Fin ex1Problem.numSkills → ℕ := ![0, 1, 2]
/-- Skill composition `s₄ = (1, 0, 2)` for Example 1 (`sections/problem_description.tex`). -/
def ex1S4 : Fin ex1Problem.numSkills → ℕ := ![1, 0, 2]
/-- Skill composition `s₅ = (0, 0, 3)` for Example 1 (`sections/problem_description.tex`). -/
def ex1S5 : Fin ex1Problem.numSkills → ℕ := ![0, 0, 3]

private lemma ex1_univ_skills :
    (Finset.univ : Finset (Fin ex1Problem.numSkills)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
  ext k; fin_cases k <;> simp

private lemma mem_skillCompsOfReq_ex1_iff (s : Fin ex1Problem.numSkills → ℕ) :
    s ∈ skillCompsOfReq ex1Req ↔
      s = ex1S1 ∨ s = ex1S2 ∨ s = ex1S3 ∨ s = ex1S4 ∨ s = ex1S5 := by
  rw [mem_skillCompsOfReq_iff, isAssignableSkillComp_def]
  constructor
  · rintro ⟨hsum, hge⟩
    rw [ex1_univ_skills, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, show ex1Req 0 = 3 from rfl] at hsum
    have h1 : 2 ≤ s ⟨1, by decide⟩ + s ⟨2, by decide⟩ := by
      have := hge ⟨1, by decide⟩
      rw [ex1_univ_skills, Finset.filter_insert, ite_eq_right (by decide),
        Finset.filter_insert, ite_eq_left (by decide), Finset.filter_singleton,
        ite_eq_left (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        show ex1Req ⟨1, by decide⟩ = 2 from rfl] at this
      exact this
    have h2 : 1 ≤ s ⟨2, by decide⟩ := by
      have := hge ⟨2, by decide⟩
      rw [ex1_univ_skills, Finset.filter_insert, ite_eq_right (by decide),
        Finset.filter_insert, ite_eq_right (by decide), Finset.filter_singleton,
        ite_eq_left (by decide), Finset.sum_singleton,
        show ex1Req ⟨2, by decide⟩ = 1 from rfl] at this
      exact this
    have hcases :
        (s ⟨0, by decide⟩ = 1 ∧ s ⟨1, by decide⟩ = 1 ∧ s ⟨2, by decide⟩ = 1) ∨
        (s ⟨0, by decide⟩ = 0 ∧ s ⟨1, by decide⟩ = 2 ∧ s ⟨2, by decide⟩ = 1) ∨
        (s ⟨0, by decide⟩ = 0 ∧ s ⟨1, by decide⟩ = 1 ∧ s ⟨2, by decide⟩ = 2) ∨
        (s ⟨0, by decide⟩ = 1 ∧ s ⟨1, by decide⟩ = 0 ∧ s ⟨2, by decide⟩ = 2) ∨
        (s ⟨0, by decide⟩ = 0 ∧ s ⟨1, by decide⟩ = 0 ∧ s ⟨2, by decide⟩ = 3) := by omega
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · left; ext k; fin_cases k <;> [exact a; exact b; exact c]
    · right; left; ext k; fin_cases k <;> [exact a; exact b; exact c]
    · right; right; left; ext k; fin_cases k <;> [exact a; exact b; exact c]
    · right; right; right; left; ext k; fin_cases k <;> [exact a; exact b; exact c]
    · right; right; right; right; ext k; fin_cases k <;> [exact a; exact b; exact c]
  · intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp only [ex1_univ_skills, ex1Req, ex1S1, ex1S2, ex1S3, ex1S4, ex1S5]; decide,
        fun k' ↦ by
          fin_cases k' <;>
            simp only [ex1_univ_skills, ex1Req, ex1S1, ex1S2, ex1S3, ex1S4, ex1S5] <;> decide⟩

/-- Example 1 (Section 3, Table 1, `sections/problem_description.tex`): exact
enumeration of `ex1Problem.skillComps 0` as `{s₁, s₂, s₃, s₄, s₅}`. -/
theorem example1_skillComps_eq :
    ex1Problem.skillComps ⟨0, by decide⟩ = {ex1S1, ex1S2, ex1S3, ex1S4, ex1S5} := by
  ext s
  rw [TaskRoutingProblem.skillComps_def, show ex1Problem.req ⟨0, by decide⟩ = ex1Req from rfl,
    mem_skillCompsOfReq_ex1_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Example 1 (Section 3, Table 1, `sections/problem_description.tex`): profile
`(3, 2, 1)` admits exactly `5` assignable skill compositions. -/
theorem example1_skillComps_card :
    (ex1Problem.skillComps ⟨0, by decide⟩).card = 5 := by
  rw [example1_skillComps_eq]
  have h12 : ex1S1 ≠ ex1S2 := fun h ↦ by
    have := congrFun h 0; simp [ex1S1, ex1S2] at this
  have h13 : ex1S1 ≠ ex1S3 := fun h ↦ by
    have := congrFun h 0; simp [ex1S1, ex1S3] at this
  have h14 : ex1S1 ≠ ex1S4 := fun h ↦ by
    have := congrFun h 1; simp [ex1S1, ex1S4] at this
  have h15 : ex1S1 ≠ ex1S5 := fun h ↦ by
    have := congrFun h 0; simp [ex1S1, ex1S5] at this
  have h23 : ex1S2 ≠ ex1S3 := fun h ↦ by
    have := congrFun h 1; simp [ex1S2, ex1S3] at this
  have h24 : ex1S2 ≠ ex1S4 := fun h ↦ by
    have := congrFun h 0; simp [ex1S2, ex1S4] at this
  have h25 : ex1S2 ≠ ex1S5 := fun h ↦ by
    have := congrFun h 1; simp [ex1S2, ex1S5] at this
  have h34 : ex1S3 ≠ ex1S4 := fun h ↦ by
    have := congrFun h 0; simp [ex1S3, ex1S4] at this
  have h35 : ex1S3 ≠ ex1S5 := fun h ↦ by
    have := congrFun h 1; simp [ex1S3, ex1S5] at this
  have h45 : ex1S4 ≠ ex1S5 := fun h ↦ by
    have := congrFun h 0; simp [ex1S4, ex1S5] at this
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
    Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
    Finset.card_insert_of_notMem (by simp [h34, h35]),
    Finset.card_insert_of_notMem (by simp [h45]),
    Finset.card_singleton]

end Example1

/-! ### Examples 2 & 3: Label Extension, Reset, and AMP vs DMP Dominance -/

section Examples2And3

/-- Problem instance for Examples 2 and 3 (`sections/solution_approach.tex`). -/
noncomputable def ex23Problem : TaskRoutingProblem where
  numTasks := 3; numSkills := 1; numProfiles := 1; numBins := 2
  supply _ := 1; supply_pos _ := Nat.zero_lt_one
  req _ _ := 1; req_antitone _ _ _ _ := le_rfl
  compatProfiles _ := {0}; compatProfiles_nonempty _ := ⟨0, by simp⟩
  procTime _ _ := 3; procTime_pos _ _ := by decide
  earliestStart i := if i.1 = 2 then 3 else 0
  latestFinish i := if i.1 = 2 then 15 else 10
  extLatestFinish i := if i.1 = 2 then 15 else 10
  es_le_lf i := by fin_cases i <;> simp
  lf_le_ext i := by fin_cases i <;> simp
  weight _ := 1; weight_nonneg _ := zero_le_one
  horizon := Finset.range 12
  binSet b := if b.1 = 0 then Finset.Icc 0 5 else Finset.Icc 6 11
  binOf t := ⟨if t ≤ 5 then 0 else 1, by split_ifs <;> omega⟩
  binSet_subset b t ht := by
    rw [Finset.mem_range]; split_ifs at ht <;> rw [Finset.mem_Icc] at ht <;> omega
  mem_binSet_iff t ht b := by
    rw [Finset.mem_range] at ht; rw [Fin.ext_iff]; dsimp only
    split_ifs <;> simp only [Finset.mem_Icc] <;> omega
  minServiceLevel := 1 / 2; alpha_nonneg := (by norm_num); alpha_le_one := (by norm_num)
  workforceQuantile := 19 / 20; gamma_nonneg := (by norm_num); gamma_le_one := (by norm_num)

/-- Task `1` (`0`-indexed) in Examples 2 and 3. -/
abbrev exT1 : Fin ex23Problem.numTasks := ⟨0, by decide⟩
/-- Task `2` (`0`-indexed) in Examples 2 and 3. -/
abbrev exT2 : Fin ex23Problem.numTasks := ⟨1, by decide⟩
/-- Task `3` (`0`-indexed) in Examples 2 and 3. -/
abbrev exT3 : Fin ex23Problem.numTasks := ⟨2, by decide⟩
/-- Unique working profile in Examples 2 and 3. -/
abbrev exProf : Fin ex23Problem.numProfiles := ⟨0, by decide⟩
/-- Unique skill composition in Examples 2 and 3. -/
abbrev exSkillComp : Fin ex23Problem.numSkills → ℕ := fun _ ↦ 1

/-- Stochastic travel-time model for Examples 2 and 3 (`ex_labelExtension.PNG`,
`ex_dominance.PNG`). -/
noncomputable def ex23Travel : StochasticTravelModel ex23Problem where
  detTravelTime u v :=
    if u = none ∧ v = some exT1 then 1
    else if u = some exT1 ∧ v = some exT3 then 1
    else if u = none ∧ v = some exT2 then 1
    else if u = some exT2 ∧ v = some exT3 then 3
    else 0
  delayDist b u v :=
    if b.1 = 0 ∧ u = none ∧ v = some exT1 then halfDist 0 1 (by decide)
    else if b.1 = 0 ∧ u = some exT2 ∧ v = some exT3 then halfDist 0 1 (by decide)
    else FinDist.dirac 0

/-- Dual solution for Examples 2 and 3 (`sections/solution_approach.tex`). -/
noncomputable def ex23Dual : DualSolution ex23Problem where
  mu i := if i = exT1 then 2 else 0
  delta _ τ := if τ ≤ 1 then -2 else if τ ≤ 10 then -1 else 0
  mu_nonneg i := by split_ifs <;> norm_num
  delta_nonpos _ τ := by split_ifs <;> norm_num

private lemma ex23_hor {a b : ℕ} (hb : b ≤ 11) :
    Finset.Icc a b ⊆ ex23Problem.horizon := fun _ hτ ↦ by
  rw [Finset.mem_Icc] at hτ; change _ ∈ Finset.range 12; rw [Finset.mem_range]; omega

private lemma ex23_tr_o1 :
    ex23Travel.travelTimeDist ⟨0, by decide⟩ none (some exT1) = halfDist 1 2 (by decide) := by
  rw [StochasticTravelModel.travelTimeDist_def]
  simp only [ex23Travel, ↓reduceIte, and_self]
  exact halfDist_map_of_lt (by decide) (by decide)

private lemma ex23_tr_13 :
    ex23Travel.travelTimeDist ⟨1, by decide⟩ (some exT1) (some exT3) = FinDist.dirac 1 := by
  have h1 : (some exT1 : ex23Problem.Location) ≠ none := by decide
  rw [StochasticTravelModel.travelTimeDist_def,
    show ex23Travel.delayDist ⟨1, by decide⟩ (some exT1) (some exT3) = FinDist.dirac 0 by
      simp [ex23Travel],
    show ex23Travel.detTravelTime (some exT1) (some exT3) = 1 by
      simp [ex23Travel, h1],
    map_dirac]

private lemma ex23_tr_o2 :
    ex23Travel.travelTimeDist ⟨0, by decide⟩ none (some exT2) = FinDist.dirac 1 := by
  have h21 : (some exT2 : ex23Problem.Location) ≠ some exT1 := by decide
  rw [StochasticTravelModel.travelTimeDist_def,
    show ex23Travel.delayDist ⟨0, by decide⟩ none (some exT2) = FinDist.dirac 0 by
      simp [ex23Travel, h21],
    show ex23Travel.detTravelTime none (some exT2) = 1 by
      simp [ex23Travel, h21],
    map_dirac]

private lemma ex23_tr_23 :
    ex23Travel.travelTimeDist ⟨0, by decide⟩ (some exT2) (some exT3) =
      halfDist 3 4 (by decide) := by
  have h2n : (some exT2 : ex23Problem.Location) ≠ none := by decide
  have h31 : (some exT3 : ex23Problem.Location) ≠ some exT1 := by decide
  rw [StochasticTravelModel.travelTimeDist_def,
    show ex23Travel.delayDist ⟨0, by decide⟩ (some exT2) (some exT3) =
      halfDist 0 1 (by decide) by simp [ex23Travel, h2n],
    show ex23Travel.detTravelTime (some exT2) (some exT3) = 3 by
      simp [ex23Travel, h2n, h31]]
  exact halfDist_map_of_lt (by decide) (by decide)

private lemma halfDist_quantile_95 {a b : ℕ} (hab : a < b) :
    (halfDist a b hab).quantile (19 / 20) = b :=
  le_antisymm ((halfDist a b hab).quantile_le_maxSupport (19 / 20) |>.trans_eq
    (halfDist_maxSupport hab))
    (by by_contra hlt; have hle : (halfDist a b hab).quantile (19 / 20) ≤ b - 1 := by omega
        have h1 := (halfDist a b hab).le_cdf_quantile (q := 19 / 20) (by norm_num)
        have h2 := (halfDist a b hab).cdf_monotone hle
        rw [halfDist_cdf hab (b - 1)] at h2; split_ifs at h2 <;> [omega; linarith; omega])

private lemma ex23_epf (i : Fin ex23Problem.numTasks) :
    ex23Problem.earliestPossibleFinish i = ex23Problem.earliestStart i + 3 := by
  rw [TaskRoutingProblem.earliestPossibleFinish_def]; congr 1

private lemma ex23_univ_skills :
    (Finset.univ : Finset (Fin ex23Problem.numSkills)) = {0} := by
  ext k; fin_cases k; simp

private lemma ex23_pen_2_7 :
    labelWorkforcePenalty ex23Problem ex23Dual exSkillComp 2 7 = -6 := by
  rw [labelWorkforcePenalty_def, ex23_univ_skills, Finset.sum_singleton,
    show Finset.Icc 2 7 = {2, 3, 4, 5, 6, 7} by decide]
  simp [ex23Dual, exSkillComp]; norm_num

private lemma ex23_pen_8_11 :
    labelWorkforcePenalty ex23Problem ex23Dual exSkillComp 8 11 = -3 := by
  rw [labelWorkforcePenalty_def, ex23_univ_skills, Finset.sum_singleton,
    show Finset.Icc 8 11 = {8, 9, 10, 11} by decide]
  simp [ex23Dual, exSkillComp]; norm_num

private lemma ex23_pen_2_11 :
    labelWorkforcePenalty ex23Problem ex23Dual exSkillComp 2 11 = -9 := by
  rw [← labelWorkforcePenalty_split ex23Problem ex23Dual exSkillComp (a := 2) (b := 7) (c := 11)
    (by decide) (by decide), ex23_pen_2_7, ex23_pen_8_11]; norm_num

private lemma ex23_pen_0_4 :
    labelWorkforcePenalty ex23Problem ex23Dual exSkillComp 0 4 = -7 := by
  rw [labelWorkforcePenalty_def, ex23_univ_skills, Finset.sum_singleton,
    show Finset.Icc 0 4 = {0, 1, 2, 3, 4} by decide]
  simp [ex23Dual, exSkillComp]; norm_num

private lemma ex23_pen_5_11 :
    labelWorkforcePenalty ex23Problem ex23Dual exSkillComp 5 11 = -6 := by
  rw [labelWorkforcePenalty_def, ex23_univ_skills, Finset.sum_singleton,
    show Finset.Icc 5 11 = {5, 6, 7, 8, 9, 10, 11} by decide]
  simp [ex23Dual, exSkillComp]; norm_num

private lemma ex23_pen_0_11 :
    labelWorkforcePenalty ex23Problem ex23Dual exSkillComp 0 11 = -13 := by
  rw [← labelWorkforcePenalty_split ex23Problem ex23Dual exSkillComp (a := 0) (b := 4) (c := 11)
    (by decide) (by decide), ex23_pen_0_4, ex23_pen_5_11]; norm_num

private lemma ex23_L1_step :
    (ex23Travel.stepTimingState exProf
      (StochasticTravelModel.initTimingState ex23Problem 2) exT1).dist =
      halfDist 6 7 (by decide) ∧
    (ex23Travel.stepTimingState exProf
      (StochasticTravelModel.initTimingState ex23Problem 2) exT1).qTime = 7 := by
  rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def,
    median_dirac, show ex23Problem.binOf 2 = ⟨0, by decide⟩ from rfl, ex23_tr_o1,
    StochasticTravelModel.quantileTravelTime_def, ex23_tr_o1,
    show ex23Problem.workforceQuantile = 19 / 20 from rfl, halfDist_quantile_95]
  refine ⟨stepDist_dirac_half (by decide) (by simp [ex23Problem]), by simp [ex23Problem]⟩

private lemma ex23_L1'_step :
    let L₁ := initLabelAMP ex23Problem ex23Travel ex23Dual exProf 2 exT1
    (ex23Travel.stepTimingState exProf L₁.toTimingState exT3).dist =
      halfDist 10 11 (by decide) ∧
    (ex23Travel.stepTimingState exProf L₁.toTimingState exT3).qTime = 11 := by
  dsimp only
  have hL1_d : (initLabelAMP ex23Problem ex23Travel ex23Dual exProf 2 exT1).dist =
      halfDist 6 7 (by decide) := by rw [initLabelAMP_dist]; exact ex23_L1_step.1
  have hL1_q : (initLabelAMP ex23Problem ex23Travel ex23Dual exProf 2 exT1).qTime = 7 := by
    rw [initLabelAMP_qTime]; exact ex23_L1_step.2
  rw [StochasticTravelModel.stepTimingState_def, PricingLabel.toTimingState_loc,
    PricingLabel.toTimingState_dist, PricingLabel.toTimingState_qTime, initLabelAMP_lastTask,
    hL1_d, hL1_q, halfDist_median, show ex23Problem.binOf 6 = ⟨1, by decide⟩ from rfl,
    ex23_tr_13, StochasticTravelModel.quantileTravelTime_def, ex23_tr_13, quantile_dirac,
    FinDist.stepDist_eq_map_add, FinDist.add_comm, dirac_add_eq]
  refine ⟨by
    rw [finDist_map_map]
    convert halfDist_map_of_lt (by decide : 6 < 7)
      (f := fun t ↦ max (1 + t) 3 + 3) (by decide) using 2
    · ext t; simp [ex23Problem]
    · decide
    · decide,
    by simp [ex23Problem]⟩

private lemma ex23_L2_step :
    (ex23Travel.stepTimingState exProf
      (StochasticTravelModel.initTimingState ex23Problem 0) exT2).dist = FinDist.dirac 4 ∧
    (ex23Travel.stepTimingState exProf
      (StochasticTravelModel.initTimingState ex23Problem 0) exT2).qTime = 4 := by
  rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def,
    median_dirac, show ex23Problem.binOf 0 = ⟨0, by decide⟩ from rfl, ex23_tr_o2,
    StochasticTravelModel.quantileTravelTime_def, ex23_tr_o2, quantile_dirac,
    stepDist_dirac_dirac]
  exact ⟨by simp [ex23Problem], by simp [ex23Problem]⟩

private lemma ex23_L2'_step :
    let L₂ := initLabelAMP ex23Problem ex23Travel ex23Dual exProf 0 exT2
    (ex23Travel.stepTimingState exProf L₂.toTimingState exT3).dist =
      halfDist 10 11 (by decide) ∧
    (ex23Travel.stepTimingState exProf L₂.toTimingState exT3).qTime = 11 := by
  dsimp only
  have hL2_d : (initLabelAMP ex23Problem ex23Travel ex23Dual exProf 0 exT2).dist =
      FinDist.dirac 4 := by rw [initLabelAMP_dist]; exact ex23_L2_step.1
  have hL2_q : (initLabelAMP ex23Problem ex23Travel ex23Dual exProf 0 exT2).qTime = 4 := by
    rw [initLabelAMP_qTime]; exact ex23_L2_step.2
  rw [StochasticTravelModel.stepTimingState_def, PricingLabel.toTimingState_loc,
    PricingLabel.toTimingState_dist, PricingLabel.toTimingState_qTime, initLabelAMP_lastTask,
    hL2_d, hL2_q, median_dirac, show ex23Problem.binOf 4 = ⟨0, by decide⟩ from rfl,
    ex23_tr_23, StochasticTravelModel.quantileTravelTime_def, ex23_tr_23,
    show ex23Problem.workforceQuantile = 19 / 20 from rfl, halfDist_quantile_95]
  exact ⟨stepDist_dirac_half (by decide) (by simp [ex23Problem]), by simp [ex23Problem]⟩

/-- Example 2 (Section 5.2, Figure 2, `ex_labelExtension.PNG`,
`sections/solution_approach.tex`): for `L¹` starting at `tl¹ = 2`, task `1` yields
`F₁¹ = halfDist 6 7`, median `6 ∈ B₂`, `qTime = 7`, raw cost `10.5` (shifted `7.5`); extending to
task `3` yields `F₃¹ = halfDist 10 11`, median `10`, `qTime = 11`, raw cost `24` (shifted `15`),
and `perf 1` resets to `1` under both `extendLabelAMPRepaired` and `extendLabelAMPResetAllPred`. -/
theorem example2_labelExtension :
    let L₁ := initLabelAMP ex23Problem ex23Travel ex23Dual exProf 2 exT1
    let L₁' := extendLabelAMPRepaired ex23Problem ex23Travel ex23Dual exProf L₁ exT3
    let L₁'' := extendLabelAMPResetAllPred ex23Problem ex23Travel ex23Dual exProf L₁ exT3
    IsFeasibleAMPLabel ex23Problem ex23Travel ex23Dual exProf L₁ ∧
    L₁.dist = halfDist 6 7 (by decide) ∧ L₁.dist.median = 6 ∧
    (ex23Problem.binOf L₁.dist.median).1 = 1 ∧ L₁.qTime = 7 ∧
    L₁.cost = 15 / 2 ∧
    L₁.cost + ex23Problem.weight exT1 * (ex23Problem.earliestPossibleFinish exT1 : ℝ) = 21 / 2 ∧
    IsFeasibleAMPLabel ex23Problem ex23Travel ex23Dual exProf L₁' ∧
    L₁'.dist = halfDist 10 11 (by decide) ∧ L₁'.dist.median = 10 ∧ L₁'.qTime = 11 ∧
    L₁'.cost = 15 ∧
    L₁'.cost + ex23Problem.weight exT1 * (ex23Problem.earliestPossibleFinish exT1 : ℝ) +
      ex23Problem.weight exT3 * (ex23Problem.earliestPossibleFinish exT3 : ℝ) = 24 ∧
    L₁'.perf exT3 = 0 ∧ L₁'.perf exT1 = 1 ∧ L₁''.perf exT1 = 1 ∧
    HasSafePerf ex23Problem ex23Travel exProf L₁' := by
  intro L₁ L₁' L₁''
  have hcompat : ∀ i, exProf ∈ ex23Problem.compatProfiles i := fun _ ↦
    Finset.mem_singleton.mpr rfl
  have hL1_d : L₁.dist = halfDist 6 7 (by decide) := by
    rw [initLabelAMP_dist]; exact ex23_L1_step.1
  have hL1_q : L₁.qTime = 7 := by rw [initLabelAMP_qTime]; exact ex23_L1_step.2
  have hL1_f : IsFeasibleAMPLabel ex23Problem ex23Travel ex23Dual exProf L₁ :=
    isFeasibleAMPLabel_initLabelAMP _ _ _ _ 2 exT1 (hcompat _)
      (by rw [ex23_L1_step.2]; exact ex23_hor (by decide))
      (by
        dsimp only; rw [ex23_L1_step.1]
        exact ce_step_of_maxSupport
          (by rw [halfDist_maxSupport]; decide) (by rw [halfDist_maxSupport]; decide))
  have hL1_c : L₁.cost = 15 / 2 := by
    have hmu1 : ex23Dual.mu exT1 = 2 := by
      change (if exT1 = exT1 then (2 : ℝ) else 0) = 2
      exact ite_eq_left rfl
    rw [initLabelAMP_cost, ampArcWeightStart_def, ex23_L1_step.1, ex23_L1_step.2,
      taskExpectedCost_eq_rawTaskCostWeight_sub, rawTaskCostWeight_def, halfDist_expect,
      ex23_epf, show ex23Problem.req exProf = exSkillComp from rfl, ex23_pen_2_7,
      ex23Problem.delayPenalty_of_le (t := 6) exT1 (by decide),
      ex23Problem.delayPenalty_of_le (t := 7) exT1 (by decide), hmu1]
    simp [ex23Problem]; norm_num
  have hL1'_d : L₁'.dist = halfDist 10 11 (by decide) := by
    rw [extendLabelAMPRepaired_dist]; exact ex23_L1'_step.1
  have hL1'_q : L₁'.qTime = 11 := by rw [extendLabelAMPRepaired_qTime]; exact ex23_L1'_step.2
  have hL1'_f : IsFeasibleAMPLabel ex23Problem ex23Travel ex23Dual exProf L₁' := by
    rw [isFeasibleAMPLabel_def]
    refine ⟨isFeasibleLabel_extend _ _ _ _ _ exT3 hL1_f.feasible (by simp [L₁])
      (hcompat _) (extendLabelAMPRepaired_leaveTime ..) (extendLabelAMPRepaired_lastTask ..)
      (extendLabelAMPRepaired_path ..) (extendLabelAMPRepaired_dist ..)
      (extendLabelAMPRepaired_qTime ..)
      (fun i ↦ by
        simp only [L₁', extendLabelAMPRepaired_perf]
        split_ifs <;> have := hL1_f.feasible.perf_le_one i <;> omega)
      (fun i hi ↦ by
        rw [extendLabelAMPRepaired_path, List.mem_append, List.mem_singleton]
        simp only [L₁', extendLabelAMPRepaired_perf] at hi
        split_ifs at hi with h1
        · exact Or.inr h1
        · exact Or.inl (hL1_f.feasible.perf_eq_zero_mem i hi))
      (by rw [ex23_L1'_step.2]; exact ex23_hor (by decide))
      (by
        dsimp only; rw [ex23_L1'_step.1]
        exact ce_step_of_maxSupport
          (by rw [halfDist_maxSupport]; decide) (by rw [halfDist_maxSupport]; decide)),
      by rw [extendLabelAMPRepaired_cost, extendLabelAMPRepaired_leaveTime,
        extendLabelAMPRepaired_path, hL1_f.cost_eq, ← hL1_f.feasible.eval_eq,
        ampPrefixWeight_append_singleton _ _ _ _ _ hL1_f.feasible.path_ne_nil]⟩
  have hL1'_c : L₁'.cost = 15 := by
    have hmu3 : ex23Dual.mu exT3 = 0 := by
      change (if exT3 = exT1 then (2 : ℝ) else 0) = 0
      exact ite_eq_right (by decide)
    rw [extendLabelAMPRepaired_cost, ampArcWeightStep_def, hL1_c, ex23_L1'_step.1,
      ex23_L1'_step.2, PricingLabel.toTimingState_qTime, initLabelAMP_qTime, ex23_L1_step.2,
      taskExpectedCost_eq_rawTaskCostWeight_sub, rawTaskCostWeight_def, halfDist_expect,
      ex23_epf, show ex23Problem.req exProf = exSkillComp from rfl, ex23_pen_8_11,
      ex23Problem.delayPenalty_of_le (t := 10) exT3 (by decide),
      ex23Problem.delayPenalty_of_le (t := 11) exT3 (by decide), hmu3]
    simp [ex23Problem]; norm_num
  have hL1'_p1 : L₁'.perf exT1 = 1 := by
    have hmin : L₁'.dist.minSupport = 10 := by
      rw [hL1'_d, halfDist_minSupport]
    simp only [L₁', extendLabelAMPRepaired_perf, show exT1 ≠ exT3 by decide, ↓reduceIte]
    split_ifs with h
    · rfl
    · exfalso; apply h; left; intro b
      rw [← extendLabelAMPRepaired_dist (P := ex23Problem) (M := ex23Travel) (dual := ex23Dual)
        (q := exProf) (L := L₁) (j := exT3), hmin]
      simp [ex23Problem]; omega
  have hL1''_p1 : L₁''.perf exT1 = 1 := by
    have hmin : L₁''.dist.minSupport = 10 := by
      rw [extendLabelAMPResetAllPred_dist, ex23_L1'_step.1, halfDist_minSupport]
    simp only [L₁'', extendLabelAMPResetAllPred_perf, show exT1 ≠ exT3 by decide, ↓reduceIte]
    split_ifs with h
    · rfl
    · exfalso; apply h; left; intro u b
      rw [← extendLabelAMPResetAllPred_dist (P := ex23Problem) (M := ex23Travel)
        (dual := ex23Dual) (q := exProf) (L := L₁) (j := exT3), hmin]
      simp [ex23Problem]; omega
  have hsafe : HasSafePerf ex23Problem ex23Travel exProf L₁' := by
    rw [hasSafePerf_def]; intro i _
    by_cases hi : i ∈ L₁'.path
    · have hi1 : i = exT1 := by
        simp only [L₁', L₁, extendLabelAMPRepaired_path, initLabelAMP_path, List.mem_append,
          List.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rfl
        · exfalso; have : L₁'.perf exT3 = 0 := by simp [L₁', L₁]
          omega
      subst hi1; refine Or.inr fun sfx hsfx ↦ ?_
      have hstep_min : ∀ (st : StochasticTravelModel.PathTimingState ex23Problem)
          (v : Fin ex23Problem.numTasks),
          st.dist.minSupport + 3 ≤ (ex23Travel.stepTimingState exProf st v).dist.minSupport := by
        intro st v
        have hstep_d : (ex23Travel.stepTimingState exProf st v).dist =
            FinDist.map (fun arr ↦ max arr (ex23Problem.earliestStart v) +
              ex23Problem.procTime v exProf)
              (st.dist.add (ex23Travel.travelTimeDist (ex23Problem.binOf st.dist.median)
                st.loc (some v))) := by
          rw [StochasticTravelModel.stepTimingState_def, FinDist.stepDist_eq_map_add]
        have hm' := (ex23Travel.stepTimingState exProf st v).dist.minSupport_mem_support
        rw [hstep_d, FinDist.support_map, FinDist.support_add, Finset.mem_image] at hm'
        obtain ⟨arr, harr, heq⟩ := hm'
        rw [Finset.mem_image₂] at harr
        obtain ⟨x, hx, y, _, rfl⟩ := harr
        have hx_le := st.dist.minSupport_le hx
        have hp : ex23Problem.procTime v exProf = 3 := rfl
        rw [← hstep_d, hp] at heq
        rcases le_total (x + y) (ex23Problem.earliestStart v) with hle | hle
        · rw [max_eq_right hle] at heq; omega
        · rw [max_eq_left hle] at heq; omega
      have hmem : ∀ sfx' (st : StochasticTravelModel.PathTimingState ex23Problem),
          exT1 ∈ sfx' → 10 ≤ st.dist.minSupport →
          ∃ rec ∈ (ex23Travel.evalTaskSteps exProf st sfx').1,
            ¬ (SatisfiesChanceConstraint ex23Problem rec.task rec.dist ∧
              SatisfiesExtTimeWindow ex23Problem rec.task rec.dist) := by
        intro sfx'; induction sfx' with
        | nil => intro _ hm; simp at hm
        | cons a rest ih =>
          intro st hm hmin
          simp only [List.mem_cons] at hm; rcases hm with rfl | hrest
          · refine ⟨⟨exT1, (ex23Travel.stepTimingState exProf st exT1).dist,
              (ex23Travel.stepTimingState exProf st exT1).qTime⟩,
              by simp [StochasticTravelModel.evalTaskSteps_cons], fun ⟨_, hext⟩ ↦ ?_⟩
            have hle := hstep_min st exT1
            have hmem' := (ex23Travel.stepTimingState exProf st exT1).dist.minSupport_mem_support
            have hbd := (satisfiesExtTimeWindow_iff_forall_support _ _ _).mp hext _ hmem'
            have hbd' : ex23Problem.extLatestFinish exT1 = 10 := rfl
            rw [hbd'] at hbd
            omega
          · have hlt_min := hstep_min st a
            obtain ⟨rec, hr, hbad⟩ :=
              ih (ex23Travel.stepTimingState exProf st a) hrest (by omega)
            exact ⟨rec, by
              rw [StochasticTravelModel.evalTaskSteps_cons]
              exact List.mem_cons_of_mem _ hr, hbad⟩
      exact hmem sfx L₁'.toTimingState hsfx (by
        rw [PricingLabel.toTimingState_dist, hL1'_d, halfDist_minSupport])
    · exact Or.inl hi
  exact ⟨hL1_f, hL1_d, by rw [hL1_d, halfDist_median],
    by rw [hL1_d, halfDist_median]; rfl, hL1_q, hL1_c,
    by rw [hL1_c, ex23_epf]; simp [ex23Problem]; norm_num, hL1'_f, hL1'_d,
    by rw [hL1'_d, halfDist_median], hL1'_q, hL1'_c,
    by rw [hL1'_c, ex23_epf, ex23_epf]; simp [ex23Problem]; norm_num,
    by simp [L₁', L₁], hL1'_p1, hL1''_p1, hsafe⟩

/-- Example 3 (Section 5.2, Figure 3, `ex_dominance.PNG`,
`sections/solution_approach.tex`): label `L¹` along `(o, 1, 3)` (`cost = 15`, raw `24`,
offset `6`, raw offset `15`) dominates `L²` along `(o, 2, 3)` (`cost = 18.5`, raw `27.5`,
offset `5.5`, raw offset `14.5`) under `DominatesAMP`, yet fails `DominatesDMP` because
`14.5 < 15` (`5.5 < 6`). -/
theorem example3_dominanceComparison :
    let L₁ := initLabelAMP ex23Problem ex23Travel ex23Dual exProf 2 exT1
    let L₁' := extendLabelAMPRepaired ex23Problem ex23Travel ex23Dual exProf L₁ exT3
    let L₂ := initLabelAMP ex23Problem ex23Travel ex23Dual exProf 0 exT2
    let L₂' := extendLabelAMPRepaired ex23Problem ex23Travel ex23Dual exProf L₂ exT3
    IsFeasibleAMPLabel ex23Problem ex23Travel ex23Dual exProf L₂ ∧
    L₂.dist = FinDist.dirac 4 ∧ L₂.dist.median = 4 ∧ L₂.qTime = 4 ∧
    IsFeasibleAMPLabel ex23Problem ex23Travel ex23Dual exProf L₂' ∧
    L₂'.dist = halfDist 10 11 (by decide) ∧ L₂'.dist.median = 10 ∧ L₂'.qTime = 11 ∧
    L₂'.cost = 37 / 2 ∧
    L₂'.cost + ex23Problem.weight exT2 * (ex23Problem.earliestPossibleFinish exT2 : ℝ) +
      ex23Problem.weight exT3 * (ex23Problem.earliestPossibleFinish exT3 : ℝ) = 55 / 2 ∧
    DominatesAMP ex23Problem exProf L₁' L₂' ∧
    ¬ DominatesDMP ex23Problem ex23Dual exProf exSkillComp L₁' L₂' ∧
    L₂'.cost + labelWorkforcePenalty ex23Problem ex23Dual exSkillComp L₂'.leaveTime L₂'.qTime <
      L₁'.cost +
        labelWorkforcePenalty ex23Problem ex23Dual exSkillComp L₁'.leaveTime L₁'.qTime := by
  intro L₁ L₁' L₂ L₂'
  have hcompat : ∀ i, exProf ∈ ex23Problem.compatProfiles i := fun _ ↦
    Finset.mem_singleton.mpr rfl
  have hL2_d : L₂.dist = FinDist.dirac 4 := by
    rw [initLabelAMP_dist]; exact ex23_L2_step.1
  have hL2_q : L₂.qTime = 4 := by rw [initLabelAMP_qTime]; exact ex23_L2_step.2
  have hL2_f : IsFeasibleAMPLabel ex23Problem ex23Travel ex23Dual exProf L₂ :=
    isFeasibleAMPLabel_initLabelAMP _ _ _ _ 0 exT2 (hcompat _)
      (by rw [ex23_L2_step.2]; exact ex23_hor (by decide))
      (by
        dsimp only; rw [ex23_L2_step.1]
        exact ce_step_of_maxSupport
          (by rw [FinDist.maxSupport_dirac]; decide)
          (by rw [FinDist.maxSupport_dirac]; decide))
  have hL2_c : L₂.cost = 8 := by
    have hmu2 : ex23Dual.mu exT2 = 0 := by
      change (if exT2 = exT1 then (2 : ℝ) else 0) = 0
      exact ite_eq_right (by decide)
    rw [initLabelAMP_cost, ampArcWeightStart_def, ex23_L2_step.1, ex23_L2_step.2,
      taskExpectedCost_eq_rawTaskCostWeight_sub, rawTaskCostWeight_def, FinDist.expect_dirac,
      ex23_epf, show ex23Problem.req exProf = exSkillComp from rfl, ex23_pen_0_4,
      ex23Problem.delayPenalty_of_le (t := 4) exT2 (by decide), hmu2]
    simp [ex23Problem]; norm_num
  have hL2'_d : L₂'.dist = halfDist 10 11 (by decide) := by
    rw [extendLabelAMPRepaired_dist]; exact ex23_L2'_step.1
  have hL2'_q : L₂'.qTime = 11 := by rw [extendLabelAMPRepaired_qTime]; exact ex23_L2'_step.2
  have hL2'_f : IsFeasibleAMPLabel ex23Problem ex23Travel ex23Dual exProf L₂' := by
    rw [isFeasibleAMPLabel_def]
    refine ⟨isFeasibleLabel_extend _ _ _ _ _ exT3 hL2_f.feasible (by simp [L₂])
      (hcompat _) (extendLabelAMPRepaired_leaveTime ..) (extendLabelAMPRepaired_lastTask ..)
      (extendLabelAMPRepaired_path ..) (extendLabelAMPRepaired_dist ..)
      (extendLabelAMPRepaired_qTime ..)
      (fun i ↦ by
        simp only [L₂', extendLabelAMPRepaired_perf]
        split_ifs <;> have := hL2_f.feasible.perf_le_one i <;> omega)
      (fun i hi ↦ by
        rw [extendLabelAMPRepaired_path, List.mem_append, List.mem_singleton]
        simp only [L₂', extendLabelAMPRepaired_perf] at hi
        split_ifs at hi with h1
        · exact Or.inr h1
        · exact Or.inl (hL2_f.feasible.perf_eq_zero_mem i hi))
      (by rw [ex23_L2'_step.2]; exact ex23_hor (by decide))
      (by
        dsimp only; rw [ex23_L2'_step.1]
        exact ce_step_of_maxSupport
          (by rw [halfDist_maxSupport]; decide) (by rw [halfDist_maxSupport]; decide)),
      by rw [extendLabelAMPRepaired_cost, extendLabelAMPRepaired_leaveTime,
        extendLabelAMPRepaired_path, hL2_f.cost_eq, ← hL2_f.feasible.eval_eq,
        ampPrefixWeight_append_singleton _ _ _ _ _ hL2_f.feasible.path_ne_nil]⟩
  have hL2'_c : L₂'.cost = 37 / 2 := by
    have hmu3 : ex23Dual.mu exT3 = 0 := by
      change (if exT3 = exT1 then (2 : ℝ) else 0) = 0
      exact ite_eq_right (by decide)
    rw [extendLabelAMPRepaired_cost, ampArcWeightStep_def, hL2_c, ex23_L2'_step.1,
      ex23_L2'_step.2, PricingLabel.toTimingState_qTime, initLabelAMP_qTime, ex23_L2_step.2,
      taskExpectedCost_eq_rawTaskCostWeight_sub, rawTaskCostWeight_def, halfDist_expect,
      ex23_epf, show ex23Problem.req exProf = exSkillComp from rfl, ex23_pen_5_11,
      ex23Problem.delayPenalty_of_le (t := 10) exT3 (by decide),
      ex23Problem.delayPenalty_of_le (t := 11) exT3 (by decide), hmu3]
    simp [ex23Problem]; norm_num
  rcases example2_labelExtension with
    ⟨_, _, _, _, _, _, _, _, hL1'_d, _, hL1'_q, hL1'_c, _, _, hL1'_p1, _⟩
  change L₁'.dist = halfDist 10 11 (by decide) at hL1'_d
  change L₁'.qTime = 11 at hL1'_q
  change L₁'.cost = 15 at hL1'_c
  change L₁'.perf exT1 = 1 at hL1'_p1
  have hdomAMP : DominatesAMP ex23Problem exProf L₁' L₂' := by
    rw [dominatesAMP_def]
    refine ⟨by simp only [L₁', L₂', extendLabelAMPRepaired_lastTask],
      by rw [hL1'_c, hL2'_c]; norm_num, fun i _ ↦ ?_,
      (FinDist.fsdLeOn_def _ _ _ _).mpr fun τ _ ↦ by rw [hL1'_d, hL2'_d],
      by rw [hL1'_d, hL2'_d], by rw [hL1'_q, hL2'_q]⟩
    fin_cases i
    · rw [hL1'_p1]; exact hL2'_f.feasible.perf_le_one exT1
    · have : L₁'.perf exT2 = 1 := by simp [L₁', L₁, show exT2 ≠ exT3 by decide]
      rw [this]; exact hL2'_f.feasible.perf_le_one exT2
    · change L₂'.perf exT3 ≤ L₁'.perf exT3; simp [L₂', L₂]
  have hlt_off : L₂'.cost + labelWorkforcePenalty ex23Problem ex23Dual exSkillComp L₂'.leaveTime
      L₂'.qTime < L₁'.cost +
        labelWorkforcePenalty ex23Problem ex23Dual exSkillComp L₁'.leaveTime L₁'.qTime := by
    rw [hL2'_c, hL1'_c, extendLabelAMPRepaired_leaveTime, initLabelAMP_leaveTime, hL1'_q,
      extendLabelAMPRepaired_leaveTime, initLabelAMP_leaveTime, hL2'_q,
      ex23_pen_0_11, ex23_pen_2_11]
    norm_num
  have hnotDMP : ¬ DominatesDMP ex23Problem ex23Dual exProf exSkillComp L₁' L₂' := fun h ↦ by
    have := (dominatesDMP_def ..).mp h; linarith
  exact ⟨hL2_f, hL2_d, by rw [hL2_d, median_dirac], hL2_q,
    hL2'_f, hL2'_d, by rw [hL2'_d, halfDist_median], hL2'_q,
    hL2'_c, by rw [hL2'_c, ex23_epf, ex23_epf]; simp [ex23Problem]; norm_num,
    hdomAMP, hnotDMP, hlt_off⟩

end Examples2And3

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity

private noncomputable def jnvProblem : TaskRoutingProblem where
  numTasks := 3; numSkills := 2; numProfiles := 2; numBins := 2
  supply _ := 2; supply_pos _ := by decide
  req q := if q.1 = 0 then ![2, 1] else ![1, 1]
  req_antitone q k₁ k₂ h := by fin_cases q <;> fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  compatProfiles i := if i.1 = 0 then {0, 1} else if i.1 = 1 then {0} else {1}
  compatProfiles_nonempty i := by fin_cases i <;> simp
  procTime _ _ := 1; procTime_pos _ _ := Nat.zero_lt_one
  earliestStart i := if i.1 = 1 ∨ i.1 = 2 then 2 else 0
  latestFinish _ := 10; extLatestFinish _ := 10
  es_le_lf i := by fin_cases i <;> decide
  lf_le_ext _ := le_rfl
  weight _ := 1; weight_nonneg _ := zero_le_one
  horizon := Finset.range 12
  binSet b := if b.1 = 0 then Finset.Icc 0 5 else Finset.Icc 6 11
  binOf t := ⟨if t ≤ 5 then 0 else 1, by split_ifs <;> omega⟩
  binSet_subset b _ ht := by
    rw [Finset.mem_range]; split_ifs at ht <;> rw [Finset.mem_Icc] at ht <;> omega
  mem_binSet_iff _ ht b := twoBin_mem_iff (N := 6) ht b
  minServiceLevel := 1 / 2; alpha_nonneg := (by norm_num); alpha_le_one := (by norm_num)
  workforceQuantile := 1 / 2; gamma_nonneg := (by norm_num); gamma_le_one := (by norm_num)

private abbrev jnvT0 : Fin jnvProblem.numTasks := ⟨0, by decide⟩
private abbrev jnvT1 : Fin jnvProblem.numTasks := ⟨1, by decide⟩
private abbrev jnvT2 : Fin jnvProblem.numTasks := ⟨2, by decide⟩
private abbrev jnvQ0 : Fin jnvProblem.numProfiles := ⟨0, by decide⟩
private abbrev jnvQ1 : Fin jnvProblem.numProfiles := ⟨1, by decide⟩

private noncomputable def jnvTravel : StochasticTravelModel jnvProblem where
  detTravelTime u v := if u = v then 0 else 1
  delayDist b u v :=
    if b.1 = 0 ∧ u = none ∧ v = some jnvT0 then halfDist 0 2 (by decide)
    else FinDist.dirac 0

private noncomputable def jnvDual : DualSolution jnvProblem where
  mu _ := 0; delta _ _ := -1
  mu_nonneg _ := le_rfl; delta_nonpos _ _ := by norm_num

private lemma jnv_tr_distinct {b : Fin jnvProblem.numBins} {u v : jnvProblem.Location}
    (huv : u ≠ v) (h0 : ¬ (b.1 = 0 ∧ u = none ∧ v = some jnvT0)) :
    jnvTravel.travelTimeDist b u v = FinDist.dirac 1 := by
  rw [StochasticTravelModel.travelTimeDist_def]
  simp only [jnvTravel, huv, ↓reduceIte, h0, map_dirac]

private lemma jnv_tr_n0 :
    jnvTravel.travelTimeDist ⟨0, by decide⟩ none (some jnvT0) = halfDist 1 3 (by decide) := by
  rw [StochasticTravelModel.travelTimeDist_def]
  simp only [jnvTravel, ↓reduceIte, and_self]
  exact halfDist_map_of_lt (by decide) (by decide)

private noncomputable def jnvRoute1 : TeamRoute jnvProblem jnvTravel where
  route := ⟨[jnvT0, jnvT1], by decide⟩; profile := jnvQ0; leaveTime := 0
  feasible := by
    have h0 : jnvTravel.stepTimingState jnvQ0
        (StochasticTravelModel.initTimingState jnvProblem 0) jnvT0 =
        ⟨some jnvT0, halfDist 2 4 (by decide), 2⟩ := by
      rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def,
        median_dirac, show jnvProblem.binOf 0 = ⟨0, by decide⟩ from rfl, jnv_tr_n0,
        StochasticTravelModel.quantileTravelTime_def, jnv_tr_n0,
        show jnvProblem.workforceQuantile = 1 / 2 from rfl, halfDist_quantile_half]
      exact congrArg₂
        (fun (d : FinDist) (qT : ℕ) ↦
          (⟨some jnvT0, d, qT⟩ : StochasticTravelModel.PathTimingState jnvProblem))
        (stepDist_dirac_half (by decide) (by simp [jnvProblem])) (by simp [jnvProblem])
    let st0 : StochasticTravelModel.PathTimingState jnvProblem :=
      ⟨some jnvT0, halfDist 2 4 (by decide), 2⟩
    have h1_d : (jnvTravel.stepTimingState jnvQ0 st0 jnvT1).dist =
        halfDist 4 6 (by decide) := by
      rw [StochasticTravelModel.stepTimingState_def, halfDist_median,
        jnv_tr_distinct (by decide) (by simp), FinDist.stepDist_eq_map_add,
        FinDist.add_comm, dirac_add_eq, finDist_map_map]
      convert halfDist_map_of_lt (by decide : 2 < 4)
        (f := fun t ↦ max (1 + t) 2 + 1) (by decide) using 2
      · ext t; simp [jnvProblem, jnvT1]
      · decide
      · decide
    have h1_q : (jnvTravel.stepTimingState jnvQ0 st0 jnvT1).qTime = 4 := by
      rw [StochasticTravelModel.stepTimingState_def, halfDist_median,
        StochasticTravelModel.quantileTravelTime_def, jnv_tr_distinct (by decide) (by simp),
        quantile_dirac]
      simp [st0, jnvProblem]
    rw [isFeasibleTeamRoute_def]
    refine ⟨by simp [Route.isElementary_def], ?_, ?_, ?_⟩
    · rw [TaskRoutingProblem.mem_routeProfiles_iff]; intro i hi
      simp only [Route.mem_taskSet_iff, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_singleton_self _
    · have hfin : jnvTravel.routeFinalTaskState ⟨[jnvT0, jnvT1], by decide⟩ jnvQ0 0 =
          jnvTravel.stepTimingState jnvQ0 st0 jnvT1 := by
        simp [StochasticTravelModel.routeFinalTaskState_def, h0, st0]
      rw [StochasticTravelModel.routeReturnTime_def, hfin]
      dsimp only
      rw [h1_q, h1_d, halfDist_median, StochasticTravelModel.quantileTravelTime_def,
        jnv_tr_distinct (by simp [StochasticTravelModel.stepTimingState_def]) (by simp),
        quantile_dirac]
      intro τ hτ; rw [Finset.mem_Icc] at hτ
      change τ ∈ Finset.range 12; rw [Finset.mem_range]; omega
    · intro rec hrec
      simp only [StochasticTravelModel.routeStepRecords_def,
        StochasticTravelModel.evalTaskSteps_cons, h0, StochasticTravelModel.evalTaskSteps_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hrec
      rcases hrec with rfl | rfl
      · exact ce_step_of_maxSupport (by rw [halfDist_maxSupport]; decide)
          (by rw [halfDist_maxSupport]; decide)
      · rw [h1_d]; exact ce_step_of_maxSupport (by rw [halfDist_maxSupport]; decide)
          (by rw [halfDist_maxSupport]; decide)

private noncomputable def jnvRoute2 : TeamRoute jnvProblem jnvTravel where
  route := ⟨[jnvT2], by decide⟩; profile := jnvQ1; leaveTime := 0
  feasible := by
    have h2 : jnvTravel.stepTimingState jnvQ1
        (StochasticTravelModel.initTimingState jnvProblem 0) jnvT2 =
        ⟨some jnvT2, FinDist.dirac 3, 3⟩ := by
      rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def,
        median_dirac, jnv_tr_distinct (by decide) (by simp),
        StochasticTravelModel.quantileTravelTime_def, jnv_tr_distinct (by decide) (by simp),
        quantile_dirac, stepDist_dirac_dirac]
      simp [jnvProblem]
    rw [isFeasibleTeamRoute_def]
    refine ⟨by simp [Route.isElementary_def], ?_, ?_, ?_⟩
    · rw [TaskRoutingProblem.mem_routeProfiles_iff]; intro i hi
      simp only [Route.mem_taskSet_iff, List.mem_singleton] at hi
      subst hi; exact Finset.mem_singleton_self _
    · have hfin : jnvTravel.routeFinalTaskState ⟨[jnvT2], by decide⟩ jnvQ1 0 =
          ⟨some jnvT2, FinDist.dirac 3, 3⟩ := by
        simp [StochasticTravelModel.routeFinalTaskState_def, h2]
      rw [StochasticTravelModel.routeReturnTime_def, hfin]
      dsimp only
      rw [median_dirac, StochasticTravelModel.quantileTravelTime_def,
        jnv_tr_distinct (by simp) (by simp), quantile_dirac]
      intro τ hτ; rw [Finset.mem_Icc] at hτ
      change τ ∈ Finset.range 12; rw [Finset.mem_range]; omega
    · intro rec hrec
      simp only [StochasticTravelModel.routeStepRecords_def,
        StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hrec
      rw [hrec, h2]; exact ce_step_of_maxSupport (by rw [FinDist.maxSupport_dirac]; decide)
        (by rw [FinDist.maxSupport_dirac]; decide)

private lemma jnv_univ_skills :
    (Finset.univ : Finset (Fin jnvProblem.numSkills)) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  ext k; fin_cases k <;> simp

private def jnvS1 : Fin jnvProblem.numSkills → ℕ := ![1, 1]
private def jnvS2 : Fin jnvProblem.numSkills → ℕ := ![0, 1]

private noncomputable def jnvDisagg1 : DisaggTeamRoute jnvProblem jnvTravel where
  teamRoute := jnvRoute1; skillComp := jnvS1
  isAssignable := by
    rw [isAssignableSkillComp_def]
    simp only [jnvRoute1, jnvQ0, jnvProblem, jnvS1]
    decide

private noncomputable def jnvDisagg2 : DisaggTeamRoute jnvProblem jnvTravel where
  teamRoute := jnvRoute2; skillComp := jnvS2
  isAssignable := by
    rw [isAssignableSkillComp_def]
    simp only [jnvRoute2, jnvQ1, jnvProblem, jnvS2]
    decide

private noncomputable def jnvEvals (K : ℕ) (_i : Fin 2) (m : Fin (2 * K + 1)) (n : Fin 2) : ℝ :=
  10 + (if n.1 = 0 then (-1 : ℝ) else 1) +
    (if m.1 = 0 then -(1 / 4 : ℝ) * Real.sqrt (K : ℝ)
     else if m.1 = 1 then (1 / 4 : ℝ) * Real.sqrt (K : ℝ) else 0)

private lemma jnvEvals_batchAvg (K : ℕ) (i : Fin 2) (m : Fin (2 * K + 1)) :
    saaBatchAvg (jnvEvals K i m) =
      10 + (if m.1 = 0 then -(1 / 4 : ℝ) * Real.sqrt (K : ℝ)
            else if m.1 = 1 then (1 / 4 : ℝ) * Real.sqrt (K : ℝ) else 0) := by
  rw [saaBatchAvg_def, Fin.sum_univ_two]; simp [jnvEvals]; ring

private lemma jnvEvals_stats {K : ℕ} (hK : 0 < K) (i : Fin 2) :
    saaGrandAvg (fun m ↦ saaBatchAvg (jnvEvals K i m)) = 10 ∧
      saaSampleStdDev (fun m ↦ saaBatchAvg (jnvEvals K i m)) = 1 / 4 := by
  let m₀ : Fin (2 * K + 1) := ⟨0, by omega⟩
  let m₁ : Fin (2 * K + 1) := ⟨1, by omega⟩
  have hne : m₁ ≠ m₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [m₁, m₀] at hv; omega
  let pert : Fin (2 * K + 1) → ℝ := fun m ↦
    if m.1 = 0 then -(1 / 4 : ℝ) * Real.sqrt (K : ℝ)
    else if m.1 = 1 then (1 / 4 : ℝ) * Real.sqrt (K : ℝ) else 0
  have hb : ∀ m, saaBatchAvg (jnvEvals K i m) = 10 + pert m :=
    fun m ↦ jnvEvals_batchAvg K i m
  have hsum_pert : (∑ m : Fin (2 * K + 1), pert m) = 0 := by
    have h0 := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * K + 1))) pert
      (Finset.mem_univ m₀)
    have h1 := Finset.add_sum_erase ((Finset.univ : Finset (Fin (2 * K + 1))).erase m₀) pert
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₁⟩)
    have hrest : (∑ m ∈ ((Finset.univ : Finset (Fin (2 * K + 1))).erase m₀).erase m₁,
        pert m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hm
        have hv0 : m.1 ≠ 0 := fun h ↦ hm.2.1 (Fin.ext h)
        have hv1 : m.1 ≠ 1 := fun h ↦ hm.1 (Fin.ext h)
        dsimp only [pert]; simp [hv0, hv1]
    rw [hrest, add_zero] at h1; rw [← h0, ← h1]; simp [pert, m₀, m₁]
  have hgrand : saaGrandAvg (fun m ↦ saaBatchAvg (jnvEvals K i m)) = 10 := by
    rw [saaGrandAvg_def]; simp_rw [hb]
    have hsplit : (∑ m : Fin (2 * K + 1), (10 + pert m)) =
        (∑ _ : Fin (2 * K + 1), (10 : ℝ)) + ∑ m : Fin (2 * K + 1), pert m := by
      rw [← Finset.sum_add_distrib]
    rw [hsplit, hsum_pert, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ (10 : ℝ) (Nat.cast_ne_zero.mpr (by omega))]
  refine ⟨hgrand, ?_⟩
  rw [saaSampleStdDev_def, hgrand]; simp_rw [hb]
  have hdiff : ∀ m : Fin (2 * K + 1), ((10 + pert m) - 10) ^ 2 = (pert m) ^ 2 := fun m ↦ by ring
  simp_rw [hdiff]
  have hsq0 := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * K + 1)))
    (fun m ↦ (pert m) ^ 2) (Finset.mem_univ m₀)
  have hsq1 := Finset.add_sum_erase ((Finset.univ : Finset (Fin (2 * K + 1))).erase m₀)
    (fun m ↦ (pert m) ^ 2) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₁⟩)
  have hsq_rest : (∑ m ∈ ((Finset.univ : Finset (Fin (2 * K + 1))).erase m₀).erase m₁,
      (pert m) ^ 2) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hm
      have hv0 : m.1 ≠ 0 := fun h ↦ hm.2.1 (Fin.ext h)
      have hv1 : m.1 ≠ 1 := fun h ↦ hm.1 (Fin.ext h)
      dsimp only [pert]; simp [hv0, hv1]
  rw [hsq_rest, add_zero] at hsq1
  have hnum : (∑ m : Fin (2 * K + 1), (pert m) ^ 2) = 2 * (K : ℝ) * (1 / 4 : ℝ) ^ 2 := by
    rw [← hsq0, ← hsq1]; simp only [pert, m₀, m₁, ↓reduceIte, Nat.one_ne_zero]
    calc
      (-(1 / 4 : ℝ) * Real.sqrt (K : ℝ)) ^ 2 + ((1 / 4 : ℝ) * Real.sqrt (K : ℝ)) ^ 2
          = 2 * (1 / 4 : ℝ) ^ 2 * (Real.sqrt (K : ℝ)) ^ 2 := by ring
      _ = 2 * (K : ℝ) * (1 / 4 : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg K)]; ring
  have hden : ((2 * K + 1 - 1 : ℕ) : ℝ) = 2 * (K : ℝ) := by
    have hsub : 2 * K + 1 - 1 = 2 * K := by omega
    rw [hsub, Nat.cast_mul, Nat.cast_ofNat]
  rw [hnum, hden, mul_div_cancel_left₀ _ (by positivity : (2 * (K : ℝ)) ≠ 0),
    Real.sqrt_sq (by norm_num)]

/-- Joint non-vacuity witness on a non-degenerate multi-task (`3`), multi-skill (`2`),
multi-profile (`2`), multi-bin (`2`) instance with nontrivial stochastic travel times,
simultaneously inhabiting `IsFeasibleAMP`, `IsFeasibleDMP`, `IsFeasibleAMPFeasCheck`,
`IsFeasibleDMPFeasCheck`, `DominatesAMP`, `DominatesDMP`, `DominatesWithCGC`, and
`SatisfiesSAACriterion95`. -/
theorem joint_intended_domain_non_vacuity :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
      (lamAMP : TeamRoute P M →₀ ℕ) (lamDMP : DisaggTeamRoute P M →₀ ℕ)
      (solAMP : AMPFeasCheckSol P M) (solDMP : DMPFeasCheckSol P M)
      (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ) (L₁ L₂ : PricingLabel P)
      (G : Finset (Fin 1)) (psi : Fin 1 → ℝ) (C₁ C₂ : CGCLabel P (Fin 1))
      (numBatches : ℕ) (evals : Fin 2 → Fin numBatches → Fin 2 → ℝ),
      3 ≤ P.numTasks ∧ 2 ≤ P.numSkills ∧ 2 ≤ P.numProfiles ∧ 2 ≤ P.numBins ∧
      (∀ u v, u ≠ v → 0 < M.detTravelTime u v) ∧
      IsFeasibleAMP P M lamAMP ∧ (∀ tr : TeamRoute P M, lamAMP tr ≤ 1) ∧
      IsFeasibleDMP P M lamDMP ∧
      IsFeasibleAMPFeasCheck P M lamAMP.support solAMP ∧
      ampFeasCheckObj P M lamAMP.support solAMP = 0 ∧
      (∀ k : Fin P.numSkills, ∀ ρ ∈ lamAMP.support, ∀ r ∈ lamAMP.support,
        ρ.returnTime = r.leaveTime → solAMP.tourFlow k ρ r = 0) ∧
      IsFeasibleDMPFeasCheck P M lamDMP.support solDMP ∧
      dmpFeasCheckObj P M lamDMP.support solDMP = 0 ∧
      s ∈ P.skillComps q ∧ L₁ ≠ L₂ ∧
      IsFeasibleDMPLabel P M dual q s L₁ ∧ IsFeasibleDMPLabel P M dual q s L₂ ∧
      DominatesAMP P q L₁ L₂ ∧ DominatesDMP P dual q s L₁ L₂ ∧
      C₁ ≠ C₂ ∧ DominatesWithCGC G psi C₁ C₂ ∧
      1 < numBatches ∧ SatisfiesSAACriterion95 evals := by
  classical
  let _ : DecidableEq (TeamRoute jnvProblem jnvTravel) := Classical.typeDecidableEq _
  let _ : DecidableEq (DisaggTeamRoute jnvProblem jnvTravel) := Classical.typeDecidableEq _
  have hr_ne : jnvRoute1 ≠ jnvRoute2 := fun h ↦ by
    have := congrArg (fun tr : TeamRoute jnvProblem jnvTravel ↦ tr.profile) h
    exact absurd this (by decide)
  have hd_ne : jnvDisagg1 ≠ jnvDisagg2 := fun h ↦
    hr_ne (congrArg DisaggTeamRoute.teamRoute h)
  let lamAMP : TeamRoute jnvProblem jnvTravel →₀ ℕ :=
    Finsupp.single jnvRoute1 1 + Finsupp.single jnvRoute2 1
  let lamDMP : DisaggTeamRoute jnvProblem jnvTravel →₀ ℕ :=
    Finsupp.single jnvDisagg1 1 + Finsupp.single jnvDisagg2 1
  have ha1 : lamAMP jnvRoute1 = 1 := by simp [lamAMP, hr_ne]
  have ha2 : lamAMP jnvRoute2 = 1 := by simp [lamAMP, Ne.symm hr_ne]
  have ha_supp : lamAMP.support = {jnvRoute1, jnvRoute2} := by
    ext tr; rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : tr = jnvRoute1 <;> by_cases h2 : tr = jnvRoute2 <;>
      simp [lamAMP, h1, h2, hr_ne]
  have hd1 : lamDMP jnvDisagg1 = 1 := by simp [lamDMP, hd_ne]
  have hd2 : lamDMP jnvDisagg2 = 1 := by simp [lamDMP, Ne.symm hd_ne]
  have hd_supp : lamDMP.support = {jnvDisagg1, jnvDisagg2} := by
    ext dtr; rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : dtr = jnvDisagg1 <;> by_cases h2 : dtr = jnvDisagg2 <;>
      simp [lamDMP, h1, h2, hd_ne]
  have hfeasAMP : IsFeasibleAMP jnvProblem jnvTravel lamAMP := by
    rw [isFeasibleAMP_def]; refine ⟨fun i ↦ ?_, fun k τ _ ↦ ?_⟩
    · rw [Finsupp.sum, ha_supp, Finset.sum_pair hr_ne, ha1, ha2]
      fin_cases i <;> simp [jnvRoute1, jnvRoute2, jnvT0, jnvT1, jnvT2]
    · rw [Finsupp.sum, ha_supp, Finset.sum_pair hr_ne, ha1, ha2]
      have h1 : aggWorkforceUsage jnvProblem jnvTravel jnvRoute1 k τ ≤
          jnvProblem.req jnvQ0 k := by
        rw [aggWorkforceUsage_def]; split_ifs <;> simp [jnvRoute1]
      have h2 : aggWorkforceUsage jnvProblem jnvTravel jnvRoute2 k τ ≤
          jnvProblem.req jnvQ1 k := by
        rw [aggWorkforceUsage_def]; split_ifs <;> simp [jnvRoute2]
      have h3 : jnvProblem.req jnvQ0 k + jnvProblem.req jnvQ1 k ≤ jnvProblem.cumSupply k := by
        rw [TaskRoutingProblem.cumSupply_def]
        simp only [jnvProblem, jnvQ0, jnvQ1]
        fin_cases k <;> decide
      omega
  have hfeasDMP : IsFeasibleDMP jnvProblem jnvTravel lamDMP := by
    rw [isFeasibleDMP_def]; refine ⟨fun i ↦ ?_, fun k τ _ ↦ ?_⟩
    · rw [Finsupp.sum, hd_supp, Finset.sum_pair hd_ne, hd1, hd2]
      fin_cases i <;> simp [jnvDisagg1, jnvDisagg2, jnvRoute1, jnvRoute2, jnvT0, jnvT1, jnvT2]
    · rw [Finsupp.sum, hd_supp, Finset.sum_pair hd_ne, hd1, hd2]
      have h1 : disaggWorkforceUsage jnvProblem jnvTravel jnvDisagg1 k τ ≤ jnvS1 k := by
        rw [disaggWorkforceUsage_def]; split_ifs <;> simp [jnvDisagg1]
      have h2 : disaggWorkforceUsage jnvProblem jnvTravel jnvDisagg2 k τ ≤ jnvS2 k := by
        rw [disaggWorkforceUsage_def]; split_ifs <;> simp [jnvDisagg2]
      have h3 : jnvS1 k + jnvS2 k ≤ jnvProblem.supply k := by
        simp only [jnvProblem, jnvS1, jnvS2]
        fin_cases k <;> decide
      omega
  let solAMP : AMPFeasCheckSol jnvProblem jnvTravel :=
    { tourFlow := fun _ _ _ ↦ 0
      depotOut := fun k r ↦
        if k.1 = 0 then (if r = jnvRoute1 then 1 else 0)
        else if r = jnvRoute1 ∨ r = jnvRoute2 then 1 else 0
      depotIn := fun k r ↦
        if k.1 = 0 then (if r = jnvRoute1 then 1 else 0)
        else if r = jnvRoute1 ∨ r = jnvRoute2 then 1 else 0
      depotStay := fun k ↦ if k.1 = 0 then 1 else 0
      slack := fun _ _ ↦ 0 }
  have hsolAMP_f : IsFeasibleAMPFeasCheck jnvProblem jnvTravel lamAMP.support solAMP := by
    rw [isFeasibleAMPFeasCheck_def, ha_supp]
    refine ⟨fun r hr k ↦ ?_, fun r _ k ↦ by simp [solAMP, AMPFeasCheckSol.inflow_def,
        AMPFeasCheckSol.outflow_def], fun k ↦ ?_, fun k ↦ ?_⟩
    · simp only [AMPFeasCheckSol.inflow_def, solAMP, Finset.sum_const_zero, add_zero]
      rw [jnv_univ_skills]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> fin_cases k
      · rw [Finset.filter_insert, ite_eq_left (by decide), Finset.filter_singleton,
          ite_eq_left (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [↓reduceIte, one_ne_zero]
        change (2 : ℕ) ≤ 1 + 1; norm_num
      · rw [Finset.filter_insert, ite_eq_right (by decide), Finset.filter_singleton,
          ite_eq_left (by decide), Finset.sum_singleton]
        simp only [one_ne_zero, ↓reduceIte]
        change (1 : ℕ) ≤ 1; exact le_rfl
      · rw [Finset.filter_insert, ite_eq_left (by decide), Finset.filter_singleton,
          ite_eq_left (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [↓reduceIte, one_ne_zero, ite_eq_right hr_ne.symm, or_true]
        change (1 : ℕ) ≤ 0 + 1; norm_num
      · rw [Finset.filter_insert, ite_eq_right (by decide), Finset.filter_singleton,
          ite_eq_left (by decide), Finset.sum_singleton]
        simp only [one_ne_zero, ↓reduceIte, or_true]
        change (1 : ℕ) ≤ 1; exact le_rfl
    · rw [Finset.sum_pair hr_ne]
      fin_cases k
      · simp only [solAMP, ↓reduceIte, ite_eq_right hr_ne.symm]
        simp [jnvProblem]
      · simp only [solAMP, one_ne_zero, ↓reduceIte, or_true, true_or]
        simp [jnvProblem]
    · rw [Finset.sum_pair hr_ne]
      fin_cases k
      · simp only [solAMP, ↓reduceIte, ite_eq_right hr_ne.symm]
        simp [jnvProblem]
      · simp only [solAMP, one_ne_zero, ↓reduceIte, or_true, true_or]
        simp [jnvProblem]
  let solDMP : DMPFeasCheckSol jnvProblem jnvTravel :=
    { tourFlow := fun _ _ _ ↦ 0
      depotOut := fun k dtr ↦
        if k.1 = 0 then (if dtr = jnvDisagg1 then 1 else 0)
        else if dtr = jnvDisagg1 ∨ dtr = jnvDisagg2 then 1 else 0
      depotIn := fun k dtr ↦
        if k.1 = 0 then (if dtr = jnvDisagg1 then 1 else 0)
        else if dtr = jnvDisagg1 ∨ dtr = jnvDisagg2 then 1 else 0
      depotStay := fun k ↦ if k.1 = 0 then 1 else 0
      slack := fun _ _ ↦ 0 }
  have hsolDMP_f : IsFeasibleDMPFeasCheck jnvProblem jnvTravel lamDMP.support solDMP := by
    rw [isFeasibleDMPFeasCheck_def, hd_supp]
    refine ⟨fun dtr hdtr k ↦ ?_, fun dtr _ k ↦ by simp [solDMP, DMPFeasCheckSol.inflow_def,
        DMPFeasCheckSol.outflow_def], fun k ↦ ?_, fun k ↦ ?_⟩
    · simp only [DMPFeasCheckSol.inflow_def, solDMP, Finset.sum_const_zero, add_zero]
      rw [jnv_univ_skills]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdtr
      rcases hdtr with rfl | rfl <;> fin_cases k
      · rw [Finset.filter_insert, ite_eq_left (by decide), Finset.filter_singleton,
          ite_eq_left (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [↓reduceIte, one_ne_zero]
        change (2 : ℕ) ≤ 1 + 1; norm_num
      · rw [Finset.filter_insert, ite_eq_right (by decide), Finset.filter_singleton,
          ite_eq_left (by decide), Finset.sum_singleton]
        simp only [one_ne_zero, ↓reduceIte]
        change (1 : ℕ) ≤ 1; exact le_rfl
      · rw [Finset.filter_insert, ite_eq_left (by decide), Finset.filter_singleton,
          ite_eq_left (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [↓reduceIte, one_ne_zero, ite_eq_right hd_ne.symm, or_true]
        change (1 : ℕ) ≤ 0 + 1; norm_num
      · rw [Finset.filter_insert, ite_eq_right (by decide), Finset.filter_singleton,
          ite_eq_left (by decide), Finset.sum_singleton]
        simp only [one_ne_zero, ↓reduceIte, or_true]
        change (1 : ℕ) ≤ 1; exact le_rfl
    · rw [Finset.sum_pair hd_ne]
      fin_cases k
      · simp only [solDMP, ↓reduceIte, ite_eq_right hd_ne.symm]
        simp [jnvProblem]
      · simp only [solDMP, one_ne_zero, ↓reduceIte, or_true, true_or]
        simp [jnvProblem]
    · rw [Finset.sum_pair hd_ne]
      fin_cases k
      · simp only [solDMP, ↓reduceIte, ite_eq_right hd_ne.symm]
        simp [jnvProblem]
      · simp only [solDMP, one_ne_zero, ↓reduceIte, or_true, true_or]
        simp [jnvProblem]
  let L₁ := initLabelDMP jnvProblem jnvTravel jnvDual jnvQ1 jnvS2 1 jnvT2
  let L₂ := initLabelDMP jnvProblem jnvTravel jnvDual jnvQ1 jnvS2 0 jnvT2
  have hL_ne : L₁ ≠ L₂ := fun h ↦ by
    have := congrArg PricingLabel.leaveTime h; simp [L₁, L₂] at this
  have hstep1 : jnvTravel.stepTimingState jnvQ1
      (StochasticTravelModel.initTimingState jnvProblem 1) jnvT2 =
      ⟨some jnvT2, FinDist.dirac 3, 3⟩ := by
    rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def,
      median_dirac, jnv_tr_distinct (by decide) (by simp),
      StochasticTravelModel.quantileTravelTime_def, jnv_tr_distinct (by decide) (by simp),
      quantile_dirac, stepDist_dirac_dirac]
    simp [jnvProblem]
  have hstep2 : jnvTravel.stepTimingState jnvQ1
      (StochasticTravelModel.initTimingState jnvProblem 0) jnvT2 =
      ⟨some jnvT2, FinDist.dirac 3, 3⟩ := by
    rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def,
      median_dirac, jnv_tr_distinct (by decide) (by simp),
      StochasticTravelModel.quantileTravelTime_def, jnv_tr_distinct (by decide) (by simp),
      quantile_dirac, stepDist_dirac_dirac]
    simp [jnvProblem]
  have hL1_f : IsFeasibleDMPLabel jnvProblem jnvTravel jnvDual jnvQ1 jnvS2 L₁ :=
    ce_initDMP_feas _ _ _ _ _ 1 jnvT2 (Finset.mem_singleton.mpr rfl)
      (by rw [initLabelDMP_dist, hstep1])
      (by rw [initLabelDMP_qTime, hstep1]; dsimp only; intro τ hτ
          rw [Finset.mem_Icc] at hτ; change τ ∈ Finset.range 12; rw [Finset.mem_range]; omega)
      (by rw [FinDist.maxSupport_dirac]; decide) (by rw [FinDist.maxSupport_dirac]; decide)
  have hL2_f : IsFeasibleDMPLabel jnvProblem jnvTravel jnvDual jnvQ1 jnvS2 L₂ :=
    ce_initDMP_feas _ _ _ _ _ 0 jnvT2 (Finset.mem_singleton.mpr rfl)
      (by rw [initLabelDMP_dist, hstep2])
      (by rw [initLabelDMP_qTime, hstep2]; dsimp only; intro τ hτ
          rw [Finset.mem_Icc] at hτ; change τ ∈ Finset.range 12; rw [Finset.mem_range]; omega)
      (by rw [FinDist.maxSupport_dirac]; decide) (by rw [FinDist.maxSupport_dirac]; decide)
  have hpen1 : labelWorkforcePenalty jnvProblem jnvDual jnvS2 1 3 = -3 := by
    have hs0 : jnvS2 ⟨0, by decide⟩ = 0 := rfl
    have hs1 : jnvS2 ⟨1, by decide⟩ = 1 := rfl
    rw [labelWorkforcePenalty_def, jnv_univ_skills, Finset.sum_pair (by decide),
      show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hs0, hs1]
    simp only [jnvDual]; norm_num
  have hpen2 : labelWorkforcePenalty jnvProblem jnvDual jnvS2 0 3 = -4 := by
    have hs0 : jnvS2 ⟨0, by decide⟩ = 0 := rfl
    have hs1 : jnvS2 ⟨1, by decide⟩ = 1 := rfl
    rw [labelWorkforcePenalty_def, jnv_univ_skills, Finset.sum_pair (by decide),
      show Finset.Icc 0 3 = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hs0, hs1]
    simp only [jnvDual]; norm_num
  have hdomDMP : DominatesDMP jnvProblem jnvDual jnvQ1 jnvS2 L₁ L₂ := by
    have hc1 : L₁.cost + labelWorkforcePenalty jnvProblem jnvDual jnvS2 1 3 = 0 := by
      rw [initLabelDMP_cost, dmpArcWeightStart_def, hstep1]
      dsimp only
      rw [taskExpectedCost_def, FinDist.expect_dirac,
        jnvProblem.delayPenalty_of_le (t := 3) jnvT2 (by decide), hpen1,
        TaskRoutingProblem.earliestPossibleFinish_def]
      simp [jnvProblem, jnvDual]
    have hc2 : L₂.cost + labelWorkforcePenalty jnvProblem jnvDual jnvS2 0 3 = 0 := by
      rw [initLabelDMP_cost, dmpArcWeightStart_def, hstep2]
      dsimp only
      rw [taskExpectedCost_def, FinDist.expect_dirac,
        jnvProblem.delayPenalty_of_le (t := 3) jnvT2 (by decide), hpen2,
        TaskRoutingProblem.earliestPossibleFinish_def]
      simp [jnvProblem, jnvDual]
    refine (dominatesDMP_def ..).mpr ⟨by simp only [L₁, L₂, initLabelDMP_lastTask], by
        rw [initLabelDMP_leaveTime, initLabelDMP_qTime, hstep1, initLabelDMP_leaveTime,
          initLabelDMP_qTime, hstep2]; dsimp only; linarith,
      fun i _ ↦ by simp [L₁, L₂],
      (FinDist.fsdLeOn_def _ _ _ _).mpr fun τ _ ↦ by simp [L₁, L₂, hstep1, hstep2],
      by simp [L₁, L₂, hstep1, hstep2], by simp [L₁, L₂, hstep1, hstep2], by simp [L₁, L₂]⟩
  have hdomAMP : DominatesAMP jnvProblem jnvQ1 L₁ L₂ := hdomDMP.to_dominatesAMP
  let G : Finset (Fin 1) := {0}
  let psi : Fin 1 → ℝ := fun _ ↦ 1
  let C₁ : CGCLabel jnvProblem (Fin 1) :=
    { leaveTime := 0, profile := jnvQ1, path := [jnvT2],
      timing := ⟨some jnvT2, FinDist.dirac 3, 3⟩,
      perf := fun i ↦ if i = jnvT2 then 0 else 1, cost := 0,
      cgcRes := fun _ ↦ 2 / 3, cgcRes_nonneg := fun _ ↦ by norm_num,
      cgcRes_lt_one := fun _ ↦ by norm_num }
  let C₂ : CGCLabel jnvProblem (Fin 1) :=
    { leaveTime := 0, profile := jnvQ1, path := [jnvT2],
      timing := ⟨some jnvT2, FinDist.dirac 3, 3⟩,
      perf := fun i ↦ if i = jnvT2 then 0 else 1, cost := 1,
      cgcRes := fun _ ↦ 1 / 3, cgcRes_nonneg := fun _ ↦ by norm_num,
      cgcRes_lt_one := fun _ ↦ by norm_num }
  have hC_ne : C₁ ≠ C₂ := fun h ↦ by
    have := congrArg CGCLabel.cost h; dsimp [C₁, C₂] at this; norm_num at this
  have hdomCGC : DominatesWithCGC G psi C₁ C₂ := by
    rw [dominatesWithCGC_def]
    refine ⟨rfl, rfl, fun _ ↦ le_rfl, (FinDist.fsdLe_def _ _).mpr fun _ ↦ le_rfl,
      rfl, rfl, ?_, fun g hg hn ↦ ?_⟩
    · have hgt : cgcGtSet G C₁ C₂ ⊆ G := fun g hg ↦ ((mem_cgcGtSet_iff G C₁ C₂ g).mp hg).1
      calc C₁.cost + ∑ g ∈ cgcGtSet G C₁ C₂, psi g
          ≤ C₁.cost + ∑ g ∈ G, psi g := by gcongr
        _ = 1 := by simp [C₁, G, psi]
        _ = C₂.cost := rfl
    · exfalso; apply hn; rw [mem_cgcGtSet_iff]; refine ⟨hg, by norm_num [C₁, C₂]⟩
  let K : ℕ := ⌈saaNormalQuantile95 ^ 2⌉₊ + 1
  let numBatches : ℕ := 2 * K + 1
  have hK : 0 < K := Nat.succ_pos _
  have hM : 1 < numBatches := by dsimp only [numBatches]; omega
  have hzM : saaNormalQuantile95 ≤ Real.sqrt (numBatches : ℝ) := by
    have hceil : saaNormalQuantile95 ^ 2 ≤ (⌈saaNormalQuantile95 ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hK_le : (⌈saaNormalQuantile95 ^ 2⌉₊ : ℝ) ≤ (numBatches : ℝ) := by
      dsimp only [numBatches, K]; push_cast; linarith
    exact (Real.sqrt_sq saaNormalQuantile95_pos.le).symm.trans_le
      (Real.sqrt_le_sqrt (hceil.trans hK_le))
  have hsaa : SatisfiesSAACriterion95 (jnvEvals K) := by
    rw [satisfiesSAACriterion95_iff]
    refine satisfiesSAACriterion_of_stdDev_le (by decide) hM hzM (jnvEvals K) fun i ↦ ?_
    obtain ⟨hg, hsd⟩ := jnvEvals_stats hK i
    dsimp only; rw [hg, hsd]; exact le_max_of_le_left (by norm_num)
  have hlamAMP_bin : ∀ tr : TeamRoute jnvProblem jnvTravel, lamAMP tr ≤ 1 := fun tr ↦ by
    by_cases h1 : tr = jnvRoute1
    · subst h1; simp [ha1]
    · by_cases h2 : tr = jnvRoute2
      · subst h2; simp [ha2]
      · simp [lamAMP, h1, h2]
  exact ⟨jnvProblem, jnvTravel, jnvDual, lamAMP, lamDMP, solAMP, solDMP, jnvQ1, jnvS2, L₁, L₂,
    G, psi, C₁, C₂, numBatches, jnvEvals K, le_rfl, le_rfl, le_rfl, le_rfl,
    fun u v huv ↦ by simp [jnvTravel, huv], hfeasAMP, hlamAMP_bin, hfeasDMP, hsolAMP_f,
    (ampFeasCheckObj_eq_zero_iff ..).mpr fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, hsolDMP_f,
    (dmpFeasCheckObj_eq_zero_iff ..).mpr fun _ _ _ ↦ rfl,
    (jnvProblem.mem_skillComps_iff _ _).mpr jnvDisagg2.isAssignable, hL_ne, hL1_f, hL2_f,
    hdomAMP, hdomDMP, hC_ne, hdomCGC, hM, hsaa⟩

end JointNonVacuity

end Papers.arxiv_2405_20912
