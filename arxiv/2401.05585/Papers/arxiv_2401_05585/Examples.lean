module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tajana Ban Kirigin, Jesse Comer, Max
   Kanovich, Andre Scedrov, Carolyn Talcott, "Technical Report: Time-Bounded Resilience",
   arXiv:2401.05585, https://arxiv.org/abs/2401.05585. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05585.LowerBound

/-!
# Worked Travel-Planning Example and Non-Degenerate Complexity Witnesses

Formalizes the expository conference-travel planning example from Sections 2.1 and 2.3 of
*Technical Report: Time-Bounded Resilience* (`arXiv:2401.05585`, `main.tex:340-389, 469-505,
524-526`), together with unconditional non-degenerate witnesses inhabiting the languages of
Proposition `prop:BPTS-poly`, Theorem `thm:upper-bound`, Theorem `thm:lower-bound`, and Corollary
`thm:sigma2n+1-complete`.

## Main definitions

* `Papers.arxiv_2401_05585.travelAlphabet`, `Papers.arxiv_2401_05585.travelConfig1`,
  `Papers.arxiv_2401_05585.travelConfig1After43Ticks`, `Papers.arxiv_2401_05585.travelConfig2`,
  `Papers.arxiv_2401_05585.travelBoardRule`, `Papers.arxiv_2401_05585.travelShuttleRule`,
  `Papers.arxiv_2401_05585.travelEventUpdateRule`,
  `Papers.arxiv_2401_05585.travelFlightDelayRule`, `Papers.arxiv_2401_05585.travelGoalSpec`,
  `Papers.arxiv_2401_05585.travelCritSpec`, `Papers.arxiv_2401_05585.travelScenario`.
* `Papers.arxiv_2401_05585.witnessTrueQBF`, `Papers.arxiv_2401_05585.witnessFalseQBF`.

## Main results

* `Papers.arxiv_2401_05585.travelBoardRule_not_applicable_config1`: rule `eq:ex-rule` is not
  applicable to `eq:ex-config1`.
* `Papers.arxiv_2401_05585.travelConfig1_43_ticks`: 43 `Tick` steps advance `eq:ex-config1`
  from `3d 14:42` (`5202`) to `3d 15:25` (`5245`).
* `Papers.arxiv_2401_05585.travelBoardRule_step_config2`: rule `eq:ex-rule` transitions the
  post-tick configuration to `eq:ex-config2` (`At(DBV, airport)@(3d 17:25)`).
* `Papers.arxiv_2401_05585.travelScenario_isPPS`,
  `Papers.arxiv_2401_05585.travelCritPair_varCount`,
  `Papers.arxiv_2401_05585.travelScenario_not_isEtaSimple_three`,
  `Papers.arxiv_2401_05585.travelScenario_isEtaSimple_sharp`: exact simplicity sharpness for
  Remark `remark: example-pts` (`main.tex:524-526`), showing that the displayed critical
  specification pair at `main.tex:472-475` has 4 distinct variables (`x`, `T`, `T₁`, `T₂`) and
  is therefore `5`-simple rather than `3`-simple under Definition `def:bounded-PTS`.
* `Papers.arxiv_2401_05585.witnessTrueScenario_mem_resilienceProblem` and
  `Papers.arxiv_2401_05585.witnessFalseScenario_not_mem_resilienceProblem`: unconditional
  non-degenerate positive and negative witnesses for `ResilienceProblem η K 1 a b`.

## References

* T. Ban Kirigin, J. Comer, M. Kanovich, A. Scedrov, C. Talcott, *Technical Report: Time-Bounded
  Resilience*, arXiv:2401.05585 (2024), Sections 2.1, 2.3, and 4.
-/

public section

namespace Papers.arxiv_2401_05585

open Cslib.Logic.PL

/-! ### Expository travel-planning alphabet, configurations, and rules (Sections 2.1 & 2.3) -/

/-- Convert `(day, hour, minute)` to minutes since midnight of day 0 (`3d 14:42 ↦ 5202`,
`main.tex:342`). -/
@[expose] def travelTime (day hour min : ℕ) : ℕ :=
  day * 1440 + hour * 60 + min

/-- Planning alphabet for the expository conference-travel example (`main.tex:340, 469`).
Base types: `0` (attendance status), `1` (event name), `2` (city location), `3` (city),
`4` (identifier). Constants: `0 = no`, `1 = done`, `2 = main`, `3 = airport`, `4 = center`,
`5 = FRA`, `6 = DBV`, `7 = id_14`, `8 = id_215`. Predicates: `0 = Time`, `1 = At` (system),
`2 = Event` (goal), `3 = Attended` (critical), `3 + D = Flight_D` (system, $1 \le D \le 12$). -/
@[expose] def travelAlphabet : PlanningAlphabet where
  baseTypes := [0, 1, 2, 3, 4]
  consts :=
    [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨3, 2⟩, ⟨4, 2⟩, ⟨5, 3⟩, ⟨6, 3⟩, ⟨7, 4⟩, ⟨8, 4⟩]
  funs := []
  preds :=
    [⟨0, .time, []⟩,
     ⟨1, .system, [3, 2]⟩,
     ⟨2, .goal, [1, 4]⟩,
     ⟨3, .critical, [1, 0]⟩] ++
    (List.range 12).map fun i => ⟨4 + i, .system, [4, 3, 3]⟩
  timePred := 0

/-- `travelAlphabet` is a well-formed planning alphabet. -/
theorem travelAlphabet_wellFormed : travelAlphabet.WellFormed := by
  decide

/-- Configuration `eq:ex-config1` (`main.tex:343-353`) at global time `3d 14:42 = 5202`. -/
@[expose] def travelConfig1 : List TimestampedFact :=
  [⟨⟨0, []⟩, travelTime 3 14 42⟩,
   ⟨⟨3, [.const 2, .const 0]⟩, 0⟩,
   ⟨⟨1, [.const 5, .const 3]⟩, travelTime 3 14 5⟩,
   ⟨⟨2, [.const 2, .const 8]⟩, travelTime 5 12 0⟩,
   ⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩]

/-- Configuration obtained from `travelConfig1` after 43 `Tick` steps (`3d 15:25 = 5245`,
`main.tex:372`). -/
@[expose] def travelConfig1After43Ticks : List TimestampedFact :=
  [⟨⟨0, []⟩, travelTime 3 15 25⟩,
   ⟨⟨3, [.const 2, .const 0]⟩, 0⟩,
   ⟨⟨1, [.const 5, .const 3]⟩, travelTime 3 14 5⟩,
   ⟨⟨2, [.const 2, .const 8]⟩, travelTime 5 12 0⟩,
   ⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩]

/-- Configuration `eq:ex-config2` (`main.tex:379-389`) obtained by boarding flight `id_14` from
`FRA` to `DBV` (`At(DBV, airport)@(3d 17:25 = 5365)`). -/
@[expose] def travelConfig2 : List TimestampedFact :=
  [⟨⟨0, []⟩, travelTime 3 15 25⟩,
   ⟨⟨3, [.const 2, .const 0]⟩, 0⟩,
   ⟨⟨1, [.const 6, .const 3]⟩, travelTime 3 17 25⟩,
   ⟨⟨2, [.const 2, .const 8]⟩, travelTime 5 12 0⟩,
   ⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩]

/-- Configuration obtained from `travelConfig1` after missing the main event (`5d 12:01 = 7921`). -/
@[expose] def travelConfigMissed : List TimestampedFact :=
  [⟨⟨0, []⟩, travelTime 5 12 1⟩,
   ⟨⟨3, [.const 2, .const 0]⟩, 0⟩,
   ⟨⟨1, [.const 5, .const 3]⟩, travelTime 3 14 5⟩,
   ⟨⟨2, [.const 2, .const 8]⟩, travelTime 5 12 0⟩,
   ⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩]

/-- Flight-boarding system rule `eq:ex-rule` (`main.tex:359-370`, with the explicit progressing
guard $T \ge T_2$ per Remark `remark: pts`, `main.tex:438-441`). -/
@[expose] def travelBoardRule : InstantaneousRule where
  globalTimeVar := 0
  sideCond := [⟨⟨5, [Term.var ⟨4, 0⟩, Term.var ⟨3, 0⟩, Term.var ⟨3, 1⟩]⟩, 1, 0⟩]
  consumed := [⟨⟨1, [Term.var ⟨3, 0⟩, Term.const 3]⟩, 2, 0⟩]
  created := [⟨⟨1, [Term.var ⟨3, 1⟩, Term.const 3]⟩, 0, 120⟩]
  guards :=
    [⟨0, 1, 0, .eqAdd⟩,
     ⟨0, 2, 29, .gtAdd⟩,
     TimeConstraint.geConstraint 0 2]

/-- Airport shuttle system rule (`main.tex:484-486`). -/
@[expose] def travelShuttleRule : InstantaneousRule where
  globalTimeVar := 0
  sideCond := []
  consumed := [⟨⟨1, [Term.var ⟨3, 0⟩, Term.const 4]⟩, 1, 0⟩]
  created := [⟨⟨1, [Term.var ⟨3, 0⟩, Term.const 3]⟩, 0, 40⟩]
  guards := [TimeConstraint.geConstraint 0 1]

/-- Event-rescheduling goal update rule (`GUR`, `main.tex:491-492`, with the progressing guard
$T \ge T_1$ per Remark `remark: pts`). -/
@[expose] def travelEventUpdateRule : InstantaneousRule where
  globalTimeVar := 0
  sideCond := []
  consumed := [⟨⟨2, [Term.const 2, Term.var ⟨4, 0⟩]⟩, 1, 0⟩]
  created := [⟨⟨2, [Term.const 2, Term.var ⟨4, 0⟩]⟩, 0, 60⟩]
  guards := [TimeConstraint.geConstraint 0 1]

/-- 30-minute flight-delay system update rule (`SUR`, `main.tex:503`, instantiated for `Flight_2`
with the progressing guard $T \ge T_1$ per Remark `remark: pts`). -/
@[expose] def travelFlightDelayRule : InstantaneousRule where
  globalTimeVar := 0
  sideCond := []
  consumed := [⟨⟨5, [Term.var ⟨4, 0⟩, Term.var ⟨3, 0⟩, Term.var ⟨3, 1⟩]⟩, 1, 0⟩]
  created := [⟨⟨5, [Term.var ⟨4, 0⟩, Term.var ⟨3, 0⟩, Term.var ⟨3, 1⟩]⟩, 0, 30⟩]
  guards := [TimeConstraint.geConstraint 0 1]

/-- Goal configuration specification pair (`main.tex:470`):
$\langle \{\mathsf{Attended}(\mathrm{main}, \mathrm{done})@T_1,
\mathsf{Event}(\mathrm{main}, x)@T_2\}, \emptyset \rangle$. -/
@[expose] def travelGoalPair : ConfigSpec where
  facts :=
    [⟨⟨3, [Term.const 2, Term.const 1]⟩, 1, 0⟩,
     ⟨⟨2, [Term.const 2, Term.var ⟨4, 0⟩]⟩, 2, 0⟩]
  guards := []

/-- Critical configuration specification pair (`main.tex:472-475`):
$\langle \{\mathsf{Time}@T, \mathsf{Attended}(\mathrm{main}, \mathrm{no})@T_1,
\mathsf{Event}(\mathrm{main}, x)@T_2\}, \{T > T_2\} \rangle$. -/
@[expose] def travelCritPair : ConfigSpec where
  facts :=
    [⟨⟨0, []⟩, 0, 0⟩,
     ⟨⟨3, [Term.const 2, Term.const 0]⟩, 1, 0⟩,
     ⟨⟨2, [Term.const 2, Term.var ⟨4, 0⟩]⟩, 2, 0⟩]
  guards := [⟨0, 2, 0, .gtAdd⟩]

/-- Goal configuration specification for the travel-planning example (`main.tex:470`). -/
@[expose] def travelGoalSpec : List ConfigSpec := [travelGoalPair]

/-- Critical configuration specification for the travel-planning example (`main.tex:472-475`). -/
@[expose] def travelCritSpec : List ConfigSpec := [travelCritPair]

/-- Planning scenario assembling the explicitly shown rules, specifications, and initial
configuration of the expository travel-planning example (`main.tex:340-505`). -/
@[expose] def travelScenario : PlanningScenario where
  alphabet := travelAlphabet
  systemRules := [.tick, .inst travelBoardRule, .inst travelShuttleRule]
  goalSpec := travelGoalSpec
  critSpec := travelCritSpec
  updateRules := [travelEventUpdateRule, travelFlightDelayRule]
  initConfig := travelConfig1

/-! ### Verification of the worked transition in Section 2.1 (`main.tex:372-389`) -/

/-- `travelBoardRule` (`eq:ex-rule`) is well-formed, progressing, and a system rule. -/
theorem travelBoardRule_valid :
    travelBoardRule.WellFormed travelAlphabet ∧
    travelBoardRule.IsProgressing ∧
    travelBoardRule.IsSystemInstRule travelAlphabet := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [InstantaneousRule.wellFormed_iff_isWellFormedBool,
    InstantaneousRule.isWellFormedBool_eq_and, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by simp [travelBoardRule]⟩, by decide⟩
  · refine ⟨rfl, ?_, ⟨_, List.mem_cons_self, by simp⟩⟩
    intro f hf
    simp only [travelBoardRule, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; simp [travelBoardRule]
  · rw [← InstantaneousRule.isSystemInstRuleBool_eq_true_iff]
    decide

/-- `travelShuttleRule` (`main.tex:484-486`) is well-formed, progressing, and a system rule. -/
theorem travelShuttleRule_valid :
    travelShuttleRule.WellFormed travelAlphabet ∧
    travelShuttleRule.IsProgressing ∧
    travelShuttleRule.IsSystemInstRule travelAlphabet := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [InstantaneousRule.wellFormed_iff_isWellFormedBool,
    InstantaneousRule.isWellFormedBool_eq_and, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by simp [travelShuttleRule]⟩, by decide⟩
  · refine ⟨rfl, ?_, ⟨_, List.mem_cons_self, by simp⟩⟩
    intro f hf
    simp only [travelShuttleRule, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; simp [travelShuttleRule]
  · rw [← InstantaneousRule.isSystemInstRuleBool_eq_true_iff]
    decide

/-- `travelEventUpdateRule` (`main.tex:491-492`) is well-formed, progressing, and a `GUR`. -/
theorem travelEventUpdateRule_valid :
    travelEventUpdateRule.WellFormed travelAlphabet ∧
    travelEventUpdateRule.IsProgressing ∧
    travelEventUpdateRule.IsGUR travelAlphabet := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [InstantaneousRule.wellFormed_iff_isWellFormedBool,
    InstantaneousRule.isWellFormedBool_eq_and, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by simp [travelEventUpdateRule]⟩, by decide⟩
  · refine ⟨rfl, ?_, ⟨_, List.mem_cons_self, by simp⟩⟩
    intro f hf
    simp only [travelEventUpdateRule, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; simp [travelEventUpdateRule]
  · refine ⟨Or.inl ⟨_, List.mem_cons_self, by decide⟩, ?_, ?_⟩
    · intro f hf
      simp only [travelEventUpdateRule, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; decide
    · intro q hq
      simp only [travelEventUpdateRule, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; decide

/-- `travelFlightDelayRule` (`main.tex:503`) is well-formed, progressing, and a `SUR`. -/
theorem travelFlightDelayRule_valid :
    travelFlightDelayRule.WellFormed travelAlphabet ∧
    travelFlightDelayRule.IsProgressing ∧
    travelFlightDelayRule.IsSUR travelAlphabet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [InstantaneousRule.wellFormed_iff_isWellFormedBool,
    InstantaneousRule.isWellFormedBool_eq_and, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by simp [travelFlightDelayRule]⟩, by decide⟩
  · refine ⟨rfl, ?_, ⟨_, List.mem_cons_self, by simp⟩⟩
    intro f hf
    simp only [travelFlightDelayRule, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; simp [travelFlightDelayRule]
  · intro f hf
    simp only [travelFlightDelayRule, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; decide
  · intro q hq
    simp only [travelFlightDelayRule, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; decide

/-- Rule `eq:ex-rule` is not applicable to `eq:ex-config1` (`main.tex:372`): the constraint
$T = T_1$ cannot be satisfied because `Time@5202` and `Flight_2(...)@5245` differ. -/
theorem travelBoardRule_not_applicable_config1 :
    ¬ ∃ S', StepInst travelAlphabet travelBoardRule (travelConfig1 : Config) S' := by
  rintro ⟨S', σ, hm, _⟩
  have hpre := hm.2.2.2.2.1
  have hgds := hm.2.2.2.2.2
  have htime_mem : (travelBoardRule.timeFormula travelAlphabet).subst σ ∈
      (travelConfig1 : Config) :=
    Multiset.mem_of_le hpre (Multiset.mem_coe.mpr (List.mem_map_of_mem (by
      simp [InstantaneousRule.precondition_eq_cons_append])))
  have hflt_mem :
      (TimestampedFormula.mk ⟨5, [Term.var ⟨4, 0⟩, Term.var ⟨3, 0⟩, Term.var ⟨3, 1⟩]⟩ 1 0).subst σ ∈
        (travelConfig1 : Config) :=
    Multiset.mem_of_le hpre (Multiset.mem_coe.mpr (List.mem_map_of_mem (by
      simp [InstantaneousRule.precondition_eq_cons_append, travelBoardRule])))
  have ht0 : σ.time 0 = 5202 := by
    simp only [InstantaneousRule.timeFormula_eq_mk, travelBoardRule, travelAlphabet,
      TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, travelConfig1, travelTime,
      Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, TimestampedFact.mk.injEq,
      AtomicFact.mk.injEq, List.map_nil, reduceCtorEq, false_and] at htime_mem
    omega
  have ht1 : σ.time 1 = 5245 := by
    simp only [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, travelConfig1, travelTime,
      Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, TimestampedFact.mk.injEq,
      AtomicFact.mk.injEq, reduceCtorEq, false_and, false_or] at hflt_mem
    omega
  have heq := hgds ⟨0, 1, 0, .eqAdd⟩ (by simp [travelBoardRule])
  simp [TimeConstraint.eval_eq_match, ht0, ht1] at heq

/-- Helper: configuration `travelConfig1` with its global clock set to `t`. -/
private def travelConfig1At (t : ℕ) : List TimestampedFact :=
  [⟨⟨0, []⟩, t⟩,
   ⟨⟨3, [.const 2, .const 0]⟩, 0⟩,
   ⟨⟨1, [.const 5, .const 3]⟩, travelTime 3 14 5⟩,
   ⟨⟨2, [.const 2, .const 8]⟩, travelTime 5 12 0⟩,
   ⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩]

private theorem stepTick_travelConfig1At (t : ℕ) :
    StepTick travelAlphabet (travelConfig1At t : Config) (travelConfig1At (t + 1) : Config) := by
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · rw [Multiset.coe_countP]
    simp [travelConfig1At, travelAlphabet]
  · simp [travelConfig1At, Config.timeFact_eq_mk, travelAlphabet]
  · refine Multiset.ext.mpr fun f => ?_
    rw [Multiset.count_add, Multiset.count_sub]
    simp only [travelConfig1At, Config.timeFact_eq_mk, travelAlphabet, Multiset.coe_count,
      List.count_cons, List.count_nil, Multiset.count_singleton]
    have h1 : (if f = ⟨⟨0, []⟩, t⟩ then 1 else 0) =
        (if (⟨⟨0, []⟩, t⟩ == f) = true then 1 else 0) := by
      simp only [beq_iff_eq]; by_cases h : f = ⟨⟨0, []⟩, t⟩ <;> simp [h, eq_comm]
    have h2 : (if f = ⟨⟨0, []⟩, t + 1⟩ then 1 else 0) =
        (if (⟨⟨0, []⟩, t + 1⟩ == f) = true then 1 else 0) := by
      simp only [beq_iff_eq]; by_cases h : f = ⟨⟨0, []⟩, t + 1⟩ <;> simp [h, eq_comm]
    omega

/-- 43 successive applications of `Tick` advance `travelConfig1` (`3d 14:42 = 5202`) to
`travelConfig1After43Ticks` (`3d 15:25 = 5245`) (`main.tex:372`). -/
theorem travelConfig1_43_ticks :
    ∃ τ : Trace,
      τ.start = (travelConfig1 : Config) ∧
      τ.last = (travelConfig1After43Ticks : Config) ∧
      τ.steps.length = 43 ∧
      τ.tickCount = 43 ∧
      τ.IsValid travelAlphabet [.tick] := by
  let steps : List TraceStep :=
    (List.range 43).map fun i => ⟨.tick, (travelConfig1At (5202 + i + 1) : Config)⟩
  refine ⟨⟨(travelConfig1 : Config), steps⟩, rfl, ?_, by simp [steps], ?_, ?_⟩
  · have hlast := Trace.last_eq_configAt ⟨(travelConfig1 : Config), steps⟩
    rw [hlast]
    have hlen : steps.length = 43 := by simp [steps]
    rw [hlen]
    have hsucc := Trace.configAt_succ ⟨(travelConfig1 : Config), steps⟩
      (show 42 < steps.length by simp [steps])
    simpa [steps, travelConfig1After43Ticks, travelConfig1At, travelTime] using hsucc
  · simp [Trace.tickCount_eq_countP, steps, List.countP_map, Function.comp_def]
  · intro i hi
    have hi43 : i < 43 := by simpa [steps] using hi
    refine ⟨by simp [steps], ?_⟩
    have hcfg : (Trace.mk (travelConfig1 : Config) steps).configAt i =
        (travelConfig1At (5202 + i) : Config) := by
      cases i with
      | zero => rfl
      | succ j =>
        have hj : j < steps.length := by simp [steps]; omega
        rw [Trace.configAt_succ ⟨(travelConfig1 : Config), steps⟩ hj]
        simp [steps, Nat.add_assoc]
    rw [hcfg]
    simpa [steps, step_tick_iff] using stepTick_travelConfig1At (5202 + i)

/-- Applying `travelBoardRule` (`eq:ex-rule`) to `travelConfig1After43Ticks` with the exact
substitution $\sigma$ of `main.tex:373-377` yields `travelConfig2` (`eq:ex-config2`,
`main.tex:379-389`). -/
theorem travelBoardRule_step_config2 :
    StepInst travelAlphabet travelBoardRule
      (travelConfig1After43Ticks : Config) (travelConfig2 : Config) := by
  let σ : GroundSubst :=
    { fo := fun
        | ⟨4, 0⟩ => .const 7
        | ⟨3, 0⟩ => .const 5
        | _ => .const 6
      time := fun
        | 2 => travelTime 3 14 5
        | _ => travelTime 3 15 25 }
  have hpre_eq :
      (travelBoardRule.precondition travelAlphabet).map (TimestampedFormula.subst σ) =
        [⟨⟨0, []⟩, travelTime 3 15 25⟩,
         ⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩,
         ⟨⟨1, [.const 5, .const 3]⟩, travelTime 3 14 5⟩] := by
    simp [InstantaneousRule.precondition_eq_cons_append, InstantaneousRule.timeFormula_eq_mk,
      travelBoardRule,
      travelAlphabet, TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, Term.subst_var,
        Term.subst_const, travelTime, σ]
  have hpost_eq :
      (travelBoardRule.postcondition travelAlphabet).map (TimestampedFormula.subst σ) =
        [⟨⟨0, []⟩, travelTime 3 15 25⟩,
         ⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩,
         ⟨⟨1, [.const 6, .const 3]⟩, travelTime 3 17 25⟩] := by
    simp [InstantaneousRule.postcondition_eq_cons_append, InstantaneousRule.timeFormula_eq_mk,
      travelBoardRule,
      travelAlphabet, TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, Term.subst_var,
        Term.subst_const, travelTime, σ]
  have hpre_le :
      (((travelBoardRule.precondition travelAlphabet).map (TimestampedFormula.subst σ)) : Config) ≤
        (travelConfig1After43Ticks : Config) := by
    rw [hpre_eq, Multiset.le_iff_count]
    intro f
    simp only [travelConfig1After43Ticks, Multiset.coe_count, List.count_cons, List.count_nil]
    omega
  refine ⟨σ, ⟨?_, ?_, ?_, ?_, hpre_le, ?_⟩, ?_⟩
  · intro v hv
    have hv' : v = ⟨4, 0⟩ ∨ v = ⟨3, 0⟩ ∨ v = ⟨3, 1⟩ := by
      simp only [InstantaneousRule.preFoVars_eq_dedup, travelBoardRule,
        AtomicFormula.foVars_eq_flatMap, Term.foVars_eq_filterMap,
        Term.tokens_var, Term.tokens_const, List.cons_append, List.nil_append, List.flatMap_cons,
          List.flatMap_nil,
        List.append_nil, List.filterMap_cons, List.filterMap_nil, List.mem_dedup, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      tauto
    rcases hv' with rfl | rfl | rfl
    · refine ⟨⟨⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩,
        by simp [travelConfig1After43Ticks],
        by simp [TimestampedFact.subterms_eq_atom_subterms, AtomicFact.subterms_eq_flatMap,
          GroundTerm.subterms_const, σ]⟩, rfl⟩
    · refine ⟨⟨⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩,
        by simp [travelConfig1After43Ticks],
        by simp [TimestampedFact.subterms_eq_atom_subterms, AtomicFact.subterms_eq_flatMap,
          GroundTerm.subterms_const, σ]⟩, rfl⟩
    · refine ⟨⟨⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩,
        by simp [travelConfig1After43Ticks],
        by simp [TimestampedFact.subterms_eq_atom_subterms, AtomicFact.subterms_eq_flatMap,
          GroundTerm.subterms_const, σ]⟩, rfl⟩
  · intro tv htv
    have htv' : tv = 0 ∨ tv = 1 ∨ tv = 2 := by
      simp only [InstantaneousRule.preTimeVars_eq_dedup, travelBoardRule, List.cons_append,
        List.nil_append,
        List.map_cons, List.map_nil, List.mem_dedup, List.mem_cons, List.not_mem_nil,
        or_false] at htv
      exact htv
    rcases htv' with rfl | rfl | rfl
    · exact ⟨⟨⟨0, []⟩, travelTime 3 15 25⟩, by simp [travelConfig1After43Ticks], rfl⟩
    · exact ⟨⟨⟨5, [.const 7, .const 5, .const 6]⟩, travelTime 3 15 25⟩,
        by simp [travelConfig1After43Ticks], rfl⟩
    · exact ⟨⟨⟨1, [.const 5, .const 3]⟩, travelTime 3 14 5⟩,
        by simp [travelConfig1After43Ticks], rfl⟩
  · intro v hv
    have hnil : travelBoardRule.freshFoVars = [] := by
      simp [InstantaneousRule.freshFoVars_eq_filter, InstantaneousRule.postFoVars_eq_dedup,
        InstantaneousRule.preFoVars_eq_dedup, travelBoardRule, AtomicFormula.foVars_eq_flatMap,
          Term.foVars_eq_filterMap,
        Term.tokens_var, Term.tokens_const]
    rw [hnil] at hv; cases hv
  · intro v₁ hv₁
    have hnil : travelBoardRule.freshFoVars = [] := by
      simp [InstantaneousRule.freshFoVars_eq_filter, InstantaneousRule.postFoVars_eq_dedup,
        InstantaneousRule.preFoVars_eq_dedup, travelBoardRule, AtomicFormula.foVars_eq_flatMap,
          Term.foVars_eq_filterMap,
        Term.tokens_var, Term.tokens_const]
    rw [hnil] at hv₁; cases hv₁
  · intro c hc
    simp only [travelBoardRule, TimeConstraint.geConstraint_eq_mk, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [TimeConstraint.eval_eq_match, travelTime, σ]
  · rw [hpre_eq, hpost_eq]
    refine Multiset.ext.mpr fun f => ?_
    rw [Multiset.count_add, Multiset.count_sub]
    simp only [travelConfig1After43Ticks, travelConfig2, Multiset.coe_count, List.count_cons,
      List.count_nil]
    omega

/-! ### Progressingness and exact $\eta$-simplicity sharpness (Remark `remark: example-pts`) -/

/-- The assembled expository travel scenario is a valid progressing planning scenario (PPS) with
all initial facts of size at most `4`. -/
theorem travelScenario_isPPS :
    travelScenario.IsPPS ∧ travelScenario.IsInitBounded 4 := by
  refine ⟨⟨⟨travelAlphabet_wellFormed, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
    (PlanningScenario.isInitBoundedBool_eq_true_iff _ _).mp (by decide)⟩
  · intro r hr
    simp only [travelScenario, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨travelBoardRule_valid.1, travelBoardRule_valid.2.2⟩
    · exact ⟨travelShuttleRule_valid.1, travelShuttleRule_valid.2.2⟩
  · intro p hp
    simp only [travelScenario, travelGoalSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; decide
  · intro p hp
    simp only [travelScenario, travelCritSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; decide
  · intro r hr
    simp only [travelScenario, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨travelEventUpdateRule_valid.1, Or.inr travelEventUpdateRule_valid.2.2⟩
    · exact ⟨travelFlightDelayRule_valid.1, Or.inl travelFlightDelayRule_valid.2.2⟩
  · intro f hf
    simp only [travelScenario, travelConfig1, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · intro r hr
    simp only [travelScenario, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · trivial
    · exact travelBoardRule_valid.2.1
    · exact travelShuttleRule_valid.2.1
  · intro r hr
    simp only [travelScenario, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact travelEventUpdateRule_valid.2.1
    · exact travelFlightDelayRule_valid.2.1

/-- The displayed critical configuration specification pair (`main.tex:472-475`) has exactly `4`
variables: 1 first-order variable (`x`) and 3 time variables (`T`, `T₁`, `T₂`). -/
theorem travelCritPair_varCount : travelCritPair.varCount = 4 := by
  decide

/-- Disproof of the literal `"3-simple"` claim in Remark `remark: example-pts` (`main.tex:524-526`)
under Definition `def:bounded-PTS` (`main.tex:517-520`): the displayed critical specification at
`main.tex:472-475` contains 4 variables (`x`, `T`, `T₁`, `T₂`), and `4 < 3` is false. -/
theorem travelScenario_not_isEtaSimple_three : ¬ travelScenario.IsEtaSimple 3 := by
  intro h
  have hlt := h travelCritPair (by simp [travelScenario, travelCritSpec])
  rw [travelCritPair_varCount] at hlt
  omega

/-- Sharpness: `travelScenario` is not `4`-simple either (since `4 < 4` is false), and is
`5`-simple (the least $\eta$ satisfying Definition `def:bounded-PTS` is $\eta = 5$). -/
theorem travelScenario_isEtaSimple_sharp :
    ¬ travelScenario.IsEtaSimple 4 ∧ travelScenario.IsEtaSimple 5 := by
  refine ⟨fun h => ?_, (PlanningScenario.isEtaSimpleBool_eq_true_iff _ _).mp (by decide)⟩
  have hlt := h travelCritPair (by simp [travelScenario, travelCritSpec])
  rw [travelCritPair_varCount] at hlt
  omega

/-- Non-vacuity of `travelCritSpec`: `travelConfig1` (`3d 14:42`) is non-critical, whereas
`travelConfigMissed` (`5d 12:01`, after the main event at `5d 12:00`) is critical. -/
theorem travelCritSpec_nonvacuous :
    ¬ IsCritical travelAlphabet travelCritSpec (travelConfig1 : Config) ∧
    IsCritical travelAlphabet travelCritSpec (travelConfigMissed : Config) := by
  constructor
  · rintro ⟨p, hp, σ, _, hsub, hgds⟩
    simp only [travelCritSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    have htime_mem : (TimestampedFormula.mk ⟨0, []⟩ 0 0).subst σ ∈ (travelConfig1 : Config) :=
      Multiset.mem_of_le hsub (Multiset.mem_coe.mpr (List.mem_map_of_mem (by
        simp [travelCritPair])))
    have hev_mem :
        (TimestampedFormula.mk ⟨2, [Term.const 2, Term.var ⟨4, 0⟩]⟩ 2 0).subst σ ∈
          (travelConfig1 : Config) :=
      Multiset.mem_of_le hsub (Multiset.mem_coe.mpr (List.mem_map_of_mem (by
        simp [travelCritPair])))
    have ht0 : σ.time 0 = 5202 := by
      simp only [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, travelConfig1,
        travelTime,
        Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, TimestampedFact.mk.injEq,
        AtomicFact.mk.injEq, List.map_nil, reduceCtorEq, false_and] at htime_mem
      omega
    have ht2 : σ.time 2 = 7920 := by
      simp only [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, travelConfig1,
        travelTime,
        Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, TimestampedFact.mk.injEq,
        AtomicFact.mk.injEq, reduceCtorEq, false_and, false_or] at hev_mem
      omega
    have hgt := hgds ⟨0, 2, 0, .gtAdd⟩ (by simp [travelCritPair])
    simp [TimeConstraint.eval_eq_match, ht0, ht2] at hgt
  · let σ : GroundSubst :=
      { fo := fun _ => .const 8
        time := fun tv =>
          if tv = 0 then travelTime 5 12 1
          else if tv = 1 then 0
          else travelTime 5 12 0 }
    refine ⟨travelCritPair, List.mem_cons_self, σ, ?_, ?_, ?_⟩
    · intro v hv
      have hv' : v = ⟨4, 0⟩ := by
        simp only [ConfigSpec.foVars_eq_dedup, travelCritPair, AtomicFormula.foVars_eq_flatMap,
          Term.foVars_eq_filterMap,
          Term.tokens_var, Term.tokens_const, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.nil_append,
          List.filterMap_cons, List.filterMap_nil, List.mem_dedup, List.mem_cons,
          List.not_mem_nil, or_false] at hv
        exact hv
      subst hv'
      rfl
    · have hmap : travelCritPair.facts.map (TimestampedFormula.subst σ) =
          [⟨⟨0, []⟩, travelTime 5 12 1⟩,
           ⟨⟨3, [.const 2, .const 0]⟩, 0⟩,
           ⟨⟨2, [.const 2, .const 8]⟩, travelTime 5 12 0⟩] := by
        simp [travelCritPair, TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk,
          Term.subst_var, Term.subst_const, σ]
      rw [hmap, Multiset.le_iff_count]
      intro f
      simp only [travelConfigMissed, Multiset.coe_count, List.count_cons, List.count_nil]
      omega
    · intro c hc
      simp only [travelCritPair, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp [TimeConstraint.eval_eq_match, travelTime, σ]

/-- Non-degenerate inhabitant of the `P` decision language of Proposition `prop:BPTS-poly`
(`isCritical_mem_P_of_etaSimple 5`) using the travel example's alphabet, critical specification,
and missed-event configuration. -/
theorem travelCrit_mem_prop_BPTS_poly :
    ((travelAlphabet, travelCritSpec), travelConfigMissed) ∈
      {x : (PlanningAlphabet × List ConfigSpec) × List TimestampedFact |
        (∀ p ∈ x.1.2, p.WellFormed x.1.1 .critical ∧ p.varCount < 5) ∧
        IsCritical x.1.1 x.1.2 (x.2 : Config)} := by
  refine ⟨?_, travelCritSpec_nonvacuous.2⟩
  intro p hp
  simp only [travelCritSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact ⟨by decide, by rw [travelCritPair_varCount]; omega⟩

/-! ### Unconditional non-degenerate witnesses for `ResilienceProblem` (Section 4) -/

/-- Non-degenerate true $\Sigma_3$-3SAT formula
$\exists x_0\, \forall x_1\, \exists x_2,\; (\neg x_1 \lor x_2) \land (x_1 \lor \neg x_2)$. -/
@[expose] def witnessTrueQBF : Prenex3CNF where
  blocks := [[0], [1], [2]]
  clauses := [[(1, false), (2, true)], [(1, true), (2, false)]]

/-- Non-degenerate false $\Sigma_3$-3SAT formula
$\exists x_0\, \forall x_1\, \exists x_2,\; x_1 \land \neg x_1$. -/
@[expose] def witnessFalseQBF : Prenex3CNF where
  blocks := [[0], [1], [2]]
  clauses := [[(1, true)], [(1, false)]]

/-- `witnessTrueQBF` is a valid true $\Sigma_3$-3SAT instance. -/
theorem witnessTrueQBF_mem_sigmaThreeSAT : witnessTrueQBF ∈ SigmaThreeSAT 1 := by
  refine ⟨(Prenex3CNF.wellFormedBool_eq_true_iff _ _).mp (by decide), ?_⟩
  unfold witnessTrueQBF; simp only [Prenex3CNF.eval_eq_blocks]
  simp only [QBF.blocks, QBF.eval_exs_iff_word, QBF.eval_alls_iff_word, QBF.eval_ofCNF]
  refine ⟨[false], rfl, fun w₁ hw₁ => ?_⟩
  match w₁, hw₁ with
  | [b], _ =>
    refine ⟨[b], rfl, ?_⟩
    cases b <;> decide

/-- `witnessFalseQBF` is a well-formed false $\Sigma_3$-3SAT instance. -/
theorem witnessFalseQBF_not_mem_sigmaThreeSAT :
    witnessFalseQBF.WellFormed 3 ∧ witnessFalseQBF ∉ SigmaThreeSAT 1 := by
  refine ⟨(Prenex3CNF.wellFormedBool_eq_true_iff _ _).mp (by decide), fun h => ?_⟩
  have heval := h.2
  unfold witnessFalseQBF at heval; simp only [Prenex3CNF.eval_eq_blocks] at heval
  simp only [QBF.blocks, QBF.eval_exs_iff_word, QBF.eval_alls_iff_word, QBF.eval_ofCNF] at heval
  obtain ⟨w₀, hw₀, hall⟩ := heval
  obtain ⟨w₂, hw₂, hsat⟩ := hall [true] rfl
  match w₀, hw₀, w₂, hw₂ with
  | [b₀], _, [b₂], _ =>
    cases b₀ <;> cases b₂ <;> simp_all [QBF.updates, CNF.eval, Clause.eval]

/-- Unconditional non-degenerate positive witness for `ResilienceProblem η K 1 a b`
(with `n = 1` update rounds, nontrivial system and update rules, and all `η, a, b : ℕ`, `K ≥ 2`). -/
theorem witnessTrueScenario_mem_resilienceProblem (η K a b : ℕ) (hK : 2 ≤ K) :
    qbfToScenario 1 witnessTrueQBF ∈ ResilienceProblem η K 1 a b :=
  (qbfToScenario_mem_resilienceProblem_iff η K 1 a b hK witnessTrueQBF).mp
    witnessTrueQBF_mem_sigmaThreeSAT

/-- Unconditional non-degenerate negative witness showing `ResilienceProblem η K 1 a b` is a
proper subset of valid `η`-simple `K`-bounded PPSs for all `η, a, b : ℕ` and `K ≥ 2`. -/
theorem witnessFalseScenario_not_mem_resilienceProblem (η K a b : ℕ) (hK : 2 ≤ K) :
    (qbfToScenario 1 witnessFalseQBF).IsPPS ∧
    (qbfToScenario 1 witnessFalseQBF).IsEtaSimple η ∧
    (qbfToScenario 1 witnessFalseQBF).IsInitBounded K ∧
    qbfToScenario 1 witnessFalseQBF ∉ ResilienceProblem η K 1 a b :=
  ⟨qbfToScenario_isPPS 1 witnessFalseQBF,
   qbfToScenario_isEtaSimple 1 η witnessFalseQBF,
   qbfToScenario_isInitBounded 1 K hK witnessFalseQBF,
   fun h => witnessFalseQBF_not_mem_sigmaThreeSAT.2
     ((qbfToScenario_mem_resilienceProblem_iff η K 1 a b hK witnessFalseQBF).mpr h)⟩

end Papers.arxiv_2401_05585
