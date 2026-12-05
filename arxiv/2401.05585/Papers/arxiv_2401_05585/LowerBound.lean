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

public import Papers.arxiv_2401_05585.LowerBoundSteps
public import Papers.arxiv_2401_05585.UpperBound

/-!
# $\Sigma_{2n+1}^P$-Hardness and Completeness of Time-Bounded Resilience

This module completes the semantic equivalence between $\Sigma_{2n+1}$-3SAT and the $(n, a, b)$-
resilience problem for the $1$-simple progressing planning scenario `qbfToScenario n ψ` constructed
in `LowerBoundConstr` and analyzed step-by-step in `LowerBoundSteps`, establishing Theorem
`thm:lower-bound` and Corollary `thm:sigma2n+1-complete` (Section 4.2 of `arXiv:2401.05585`).

## Main results

* `Papers.arxiv_2401_05585.mem_sigmaThreeSAT_iff_isResilientOpt`:
  for every `n, a, b : ℕ` and fact-size bound `bound` (either `none` or `some K` with `2 ≤ K`),
  `ψ ∈ SigmaThreeSAT n ↔ IsResilientOpt bound n a b (qbfToScenario n ψ)`.
* `Papers.arxiv_2401_05585.polyTimeReducible_sigmaThreeSAT_resilienceProblem`
  (**Theorem `thm:lower-bound`**): `SigmaThreeSAT n` reduces in polynomial time to
  `ResilienceProblem η K n a b` for all `η ≥ 1`, `K ≥ 2`, `n, a, b : ℕ`, with every reduced
  instance a `1`-simple PPS of fact size at most `2`.
* `Papers.arxiv_2401_05585.resilienceProblem_sigmaPHard`:
  `ResilienceProblem η K n a b` is `Σ_{2n+1}^P`-hard for all `η ≥ 1`, `K ≥ 2`, `n, a, b : ℕ`.
* `Papers.arxiv_2401_05585.unboundedSimpleResilienceProblem_sigmaPHard`:
  `UnboundedSimpleResilienceProblem K n a b` is `Σ_{2n+1}^P`-hard for all `K ≥ 2`, `n, a, b : ℕ`.
* `Papers.arxiv_2401_05585.resilienceProblem_sigmaPComplete`
  (**Corollary `thm:sigma2n+1-complete`**):
  `ResilienceProblem η K n a b` is `Σ_{2n+1}^P`-complete for all `η ≥ 1`, `K ≥ 2`, `n, a, b : ℕ`.

## References

* T. Ban Kirigin, J. Comer, M. Kanovich, A. Scedrov, C. Talcott, *Technical Report: Time-Bounded
  Resilience*, arXiv:2401.05585 (2024), Section 4.2, Theorem `thm:lower-bound` and Corollary
  `thm:sigma2n+1-complete`.
-/

public section

namespace Papers.arxiv_2401_05585

open Cslib.Complexity Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Dead-end after ticking, clause-checking phase, and QBF game induction -/

private theorem trace_last_nil (S : Config) : (Trace.mk S []).last = S := by
  simp [Trace.last_eq_getLast?]

private theorem trace_last_cons (S : Config) (st : TraceStep) (rest : List TraceStep) :
    (Trace.mk S (st :: rest)).last = (Trace.mk st.target rest).last := by
  cases rest with
  | nil => simp [Trace.last_eq_getLast?]
  | cons st' rest' =>
    simp only [Trace.last_eq_getLast?, List.getLast?_cons_cons,
      List.getLast?_eq_some_getLast (List.cons_ne_nil st' rest'),
      Option.map_some, Option.getD_some]

private theorem trace_isValid_head {sig : PlanningAlphabet} {R : List Rule}
    {S : Config} {st : TraceStep} {rest : List TraceStep}
    (hval : (Trace.mk S (st :: rest)).IsValid sig R) :
    st.rule ∈ R ∧ Step sig st.rule S st.target :=
  hval 0 (by simp)

private theorem trace_isValid_tail {sig : PlanningAlphabet} {R : List Rule}
    {S : Config} {st : TraceStep} {rest : List TraceStep}
    (hval : (Trace.mk S (st :: rest)).IsValid sig R) :
    (Trace.mk st.target rest).IsValid sig R := by
  intro i hi
  have h := hval (i + 1) (Nat.succ_lt_succ hi)
  have hcfg : (Trace.mk S (st :: rest)).configAt (i + 1) =
      (Trace.mk st.target rest).configAt i := by
    cases i with
    | zero => exact Trace.configAt_succ ⟨S, st :: rest⟩ (by simp)
    | succ j =>
      dsimp only at hi
      rw [Trace.configAt_succ ⟨S, st :: rest⟩ (show j + 1 < (st :: rest).length by
        simp only [List.length_cons]; omega),
        Trace.configAt_succ ⟨st.target, rest⟩ (show j < rest.length by omega)]
      rfl
  rw [hcfg] at h
  exact h

private theorem trace_isValid_cons {sig : PlanningAlphabet} {R : List Rule}
    {S : Config} {r : Rule} {τ' : Trace}
    (hr : r ∈ R) (hstep : Step sig r S τ'.start) (hval' : τ'.IsValid sig R) :
    (Trace.mk S (⟨r, τ'.start⟩ :: τ'.steps)).IsValid sig R := by
  intro i hi
  cases i with
  | zero => exact ⟨hr, hstep⟩
  | succ j =>
    have hj : j < τ'.steps.length := Nat.lt_of_succ_lt_succ hi
    have hcfg : (Trace.mk S (⟨r, τ'.start⟩ :: τ'.steps)).configAt (j + 1) = τ'.configAt j := by
      cases j with
      | zero => exact Trace.configAt_succ ⟨S, ⟨r, τ'.start⟩ :: τ'.steps⟩ (by simp)
      | succ k =>
        rw [Trace.configAt_succ ⟨S, ⟨r, τ'.start⟩ :: τ'.steps⟩ (show k + 1 < _ by
          simp only [List.length_cons]; omega),
          Trace.configAt_succ τ' (show k < τ'.steps.length by omega)]
        rfl
    rw [hcfg]
    exact hval' j hj

private theorem no_inst_step_of_t_pos {n : ℕ} {ψ : Prenex3CNF}
    {t : ℕ} (ht : 0 < t) {ctrl : QbfCtrl} (hc : ctrl.Valid n ψ.clauses.length)
    {fuel spent : ℕ} {assign : ℕ → Option Bool} {r : InstantaneousRule}
    (hr : Rule.inst r ∈ (qbfScenarioCore n ψ).systemRules) {S' : Config}
    (hstep : StepInst (qbfAlphabet n ψ.clauses.length ψ.blocks.flatten.length) r
      (qbfConfigList n ψ.clauses.length ψ.blocks.flatten.length t ctrl fuel spent assign : Config)
      S') : False := by
  rcases hstep with ⟨τ, hm, _⟩
  simp only [qbfScenarioCore_systemRules, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_range,
    List.mem_map, reduceCtorEq, false_or] at hr
  have h0 : t = 0 := by
    rcases hr with ⟨k, _, hrk⟩ | (heq | ⟨⟨cl, c⟩, _, ⟨lit, _, heq⟩⟩)
    · rcases hrk with heq | heq | hrk'
      · injection heq with heq; subst heq
        exact (clock0_forces_t0 hc rfl (by simp [qbfBlockAssignRule_eq_mk])
          (by simp [qbfBlockAssignRule_eq_mk, qbfGuards_eq]) hm).1
      · injection heq with heq; subst heq
        exact (clock0_forces_t0 hc rfl (by simp [qbfEarlyGoalRule_eq_mk])
          (by simp [qbfEarlyGoalRule_eq_mk, qbfGuards_eq]) hm).1
      · cases hrk'
    · injection heq with heq; subst heq
      exact (clock0_forces_t0 hc rfl (by simp [qbfBlockAssignRule_eq_mk])
        (by simp [qbfBlockAssignRule_eq_mk, qbfGuards_eq]) hm).1
    · injection heq with heq; subst heq
      exact (clock0_forces_t0 hc rfl (by simp [qbfCheckLitRule_eq_mk])
        (by simp [qbfCheckLitRule_eq_mk, qbfGuards_eq]) hm).1
  omega

private theorem trace_from_t_pos_not_goal {n : ℕ} {ψ : Prenex3CNF}
    {t : ℕ} (ht : 0 < t) {ctrl : QbfCtrl} (hc : ctrl.Valid n ψ.clauses.length)
    (hng : ctrl ≠ .earlyGoal ∧ ctrl ≠ .check ψ.clauses.length)
    {fuel spent : ℕ} {assign : ℕ → Option Bool} {τ : Trace}
    (hstart : τ.start = (qbfConfigList n ψ.clauses.length ψ.blocks.flatten.length t ctrl fuel spent
      assign : Config))
    (hval : τ.IsValid (qbfScenarioCore n ψ).alphabet (qbfScenarioCore n ψ).systemRules) :
    ¬ IsGoal (qbfScenarioCore n ψ).alphabet (qbfScenarioCore n ψ).goalSpec τ.last := by
  rcases τ with ⟨start, steps⟩
  dsimp only at hstart; subst hstart
  induction steps generalizing t with
  | nil =>
    rw [trace_last_nil]
    simp only [qbfScenarioCore_alphabet, qbfScenarioCore_goalSpec]
    rw [qbfConfigList_isGoal_iff hc]
    rintro (rfl | rfl)
    · exact hng.1 rfl
    · exact hng.2 rfl
  | cons st rest ih =>
    have hstep0 := trace_isValid_head hval
    have hrest_val := trace_isValid_tail hval
    cases hr : st.rule with
    | tick =>
      rw [hr] at hstep0
      have hnext := stepTick_qbfConfigList hc fuel spent assign hstep0.2
      rw [trace_last_cons, hnext]
      rw [hnext] at hrest_val
      exact ih (t := t + 1) (by omega) hrest_val
    | inst ir =>
      rw [hr] at hstep0
      exact False.elim (no_inst_step_of_t_pos ht hc hstep0.1 hstep0.2)

private theorem check_phase_iff {n : ℕ} {ψ : Prenex3CNF} (hwf : ψ.WellFormed (2 * n + 1))
    {bound : Option ℕ} (hbd : ∀ K, bound = some K → 2 ≤ K) (a b : ℕ) (σ : ℕ → Bool) :
    ∀ (rem c fuel spent : ℕ), c + rem = ψ.clauses.length → rem + 1 ≤ fuel →
      ((∃ τ, IsResilientTraceOpt bound 0 a b
        ((qbfScenarioCore n ψ).withInitConfig
          (qbfConfigList n ψ.clauses.length ψ.blocks.flatten.length 0 (.check c) fuel spent
            (prefixAssign ψ.blocks.flatten.length ψ.blocks.flatten σ))) τ) ↔
      CNF.eval σ (ψ.clauses.drop c) = true) := by
  intro rem
  induction rem with
  | zero =>
    intro c fuel spent hsum hfuel
    have hc_eq : c = ψ.clauses.length := by omega
    subst hc_eq
    simp only [List.drop_length, CNF.eval_nil, iff_true]
    refine ⟨⟨qbfConfigList n ψ.clauses.length ψ.blocks.flatten.length 0
      (.check ψ.clauses.length) fuel spent
      (prefixAssign ψ.blocks.flatten.length ψ.blocks.flatten σ), []⟩, ?_⟩
    rw [isResilientTraceOpt_zero_iff]
    refine ⟨rfl, fun i hi => by simp at hi,
      (fun S hS => by
        simp only [Trace.configs_eq_cons_map, List.map_nil, List.mem_singleton] at hS; subst hS
        exact qbfConfigList_satisfiesBound hbd ..),
      (fun S _ hc => by rcases hc with ⟨p, hp, _⟩; cases hp),
      (by
        rw [trace_last_nil]
        exact (qbfConfigList_isGoal_iff (show (QbfCtrl.check ψ.clauses.length).Valid n
          ψ.clauses.length from le_rfl) fuel spent _).mpr (Or.inr rfl)),
      (by simp [Trace.tickCount_eq_countP])⟩
  | succ rem ih =>
    intro c fuel spent hsum hfuel
    have hc_lt : c < ψ.clauses.length := by omega
    have hc_val : (QbfCtrl.check c).Valid n ψ.clauses.length := by simp [QbfCtrl.valid_check]; omega
    set allVars := ψ.blocks.flatten
    set N := allVars.length
    set M := ψ.clauses.length
    constructor
    · rintro ⟨τ, hτ⟩
      rw [isResilientTraceOpt_zero_iff] at hτ
      obtain ⟨hstart, hval, hsat, hcomp, hgoal, hticks⟩ := hτ
      rcases τ with ⟨start, steps⟩
      dsimp only at hstart; subst hstart
      cases steps with
      | nil =>
        rw [trace_last_nil] at hgoal
        simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_alphabet,
          qbfScenarioCore_goalSpec] at hgoal
        rw [qbfConfigList_isGoal_iff hc_val] at hgoal
        rcases hgoal with h | h
        · cases h
        · injection h with h; omega
      | cons st rest =>
        have hstep0 := trace_isValid_head hval
        have hrest_val := trace_isValid_tail hval
        cases hr : st.rule with
        | tick =>
          rw [hr] at hstep0
          have hnext := stepTick_qbfConfigList hc_val fuel spent _ hstep0.2
          have hng := trace_from_t_pos_not_goal (by omega) hc_val
            ⟨(fun h => by cases h), (fun h => by injection h with h; omega)⟩ hnext hrest_val
          rw [trace_last_cons] at hgoal
          exact absurd hgoal hng
        | inst ir =>
          rw [hr] at hstep0
          have hmem := hstep0.1
          simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_systemRules,
            List.mem_cons,
            List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, reduceCtorEq,
            false_or] at hmem
          rcases hmem with ⟨k, hk, hrk⟩ | (heq | ⟨⟨cl, c'⟩, hzip, ⟨lit, hlit, heq⟩⟩)
          · rcases hrk with heq | heq | hrk'
            · injection heq with heq; subst heq
              have he := qbfBlockAssignRule_ctrl_eq (by simp only [qbfStagePred_eq]; omega) hstep0.2
              simp only [qbfCtrlPred_check, qbfStagePred_eq, qbfCheckPred_eq] at he; omega
            · injection heq with heq; subst heq
              cases ((qbfEarlyGoalRule_step_iff hk hc_val _).mp hstep0.2).2.2.1
            · cases hrk'
          · injection heq with heq; subst heq
            have he := qbfBlockAssignRule_ctrl_eq (by simp only [qbfStagePred_eq]; omega) hstep0.2
            simp only [qbfCtrlPred_check, qbfStagePred_eq, qbfCheckPred_eq] at he; omega
          · injection heq with heq; subst heq
            rw [List.mem_zipIdx_iff_getElem?] at hzip
            have hc'_lt : c' < M := by
              by_contra h
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hzip; cases hzip
            rw [List.getElem?_eq_getElem hc'_lt] at hzip
            have hcl_eq : ψ.clauses[c']'hc'_lt = cl := by simpa using hzip
            have hcl_mem : cl ∈ ψ.clauses := by rw [← hcl_eq]; exact List.getElem_mem hc'_lt
            have hu_spec := qbfVarIdx_spec (hwf.2.2.2 cl hcl_mem lit hlit)
            obtain ⟨_, _, hcc', hass, hnext⟩ :=
              (qbfCheckLitRule_step_iff hc'_lt hu_spec.1 lit.2 hc_val _).mp hstep0.2
            injection hcc' with hcc''; subst c'
            have hlit_eval : σ lit.1 = lit.2 := by
              dsimp only [N, allVars] at hass
              simp only [prefixAssign_eq_ite, hu_spec.1, ↓reduceIte, Option.some.injEq] at hass
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_spec.1,
                Option.getD_some, hu_spec.2] at hass
              exact hass
            have hcl_eval : Clause.eval σ cl = true :=
              (Clause.eval_eq_true_iff σ cl).mpr ⟨lit, hlit, hlit_eval⟩
            have htail_res : ∃ τ', IsResilientTraceOpt bound 0 a b
                ((qbfScenarioCore n ψ).withInitConfig
                  (qbfConfigList n M N 0 (.check (c + 1)) (fuel - 1) (spent + 1)
                    (prefixAssign N allVars σ))) τ' := by
              refine ⟨⟨st.target, rest⟩, ?_⟩
              rw [isResilientTraceOpt_zero_iff]
              refine ⟨hnext, hrest_val,
                (fun S hS => hsat S (by
                  simp only [Trace.configs_eq_cons_map] at hS ⊢; exact List.mem_cons_of_mem _ hS)),
                (fun S _ hc => by rcases hc with ⟨p, hp, _⟩; cases hp),
                (by rw [trace_last_cons] at hgoal; exact hgoal),
                (by simp only [Trace.tickCount_eq_countP, List.countP_cons,
                  hr] at hticks ⊢; exact hticks)⟩
            have hdrop_tail := (ih (c + 1) (fuel - 1) (spent + 1) (by omega) (by omega)).mp
              htail_res
            rw [List.drop_eq_getElem_cons hc_lt, CNF.eval_cons, hcl_eq, hcl_eval, hdrop_tail]
            rfl
    · intro heval
      rw [List.drop_eq_getElem_cons hc_lt, CNF.eval_cons, Bool.and_eq_true] at heval
      obtain ⟨hcl_eval, htail_eval⟩ := heval
      obtain ⟨lit, hlit, hlit_eval⟩ := (Clause.eval_eq_true_iff σ _).mp hcl_eval
      have hcl_mem : ψ.clauses[c]'hc_lt ∈ ψ.clauses := List.getElem_mem hc_lt
      have hu_spec := qbfVarIdx_spec (hwf.2.2.2 _ hcl_mem lit hlit)
      have hass : prefixAssign N allVars σ (qbfVarIdx allVars lit.1) = some lit.2 := by
        dsimp only [N, allVars]
        simp only [prefixAssign_eq_ite, hu_spec.1, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hu_spec.1, Option.getD_some, hu_spec.2, hlit_eval]
      obtain ⟨τ', hτ'⟩ :=
        (ih (c + 1) (fuel - 1) (spent + 1) (by omega) (by omega)).mpr htail_eval
      rw [isResilientTraceOpt_zero_iff] at hτ'
      obtain ⟨hstart', hval', hsat', hcomp', hgoal', hticks'⟩ := hτ'
      have hstep_lit : StepInst (qbfAlphabet n M N)
          (qbfCheckLitRule n M c (qbfVarIdx allVars lit.1) lit.2)
          (qbfConfigList n M N 0 (.check c) fuel spent (prefixAssign N allVars σ) : Config)
          (qbfConfigList n M N 0 (.check (c + 1)) (fuel - 1) (spent + 1)
            (prefixAssign N allVars σ) : Config) :=
        (qbfCheckLitRule_step_iff hc_lt hu_spec.1 lit.2 hc_val _).mpr
          ⟨rfl, by omega, rfl, hass, rfl⟩
      have hr_mem : Rule.inst (qbfCheckLitRule n M c (qbfVarIdx allVars lit.1) lit.2) ∈
          (qbfScenarioCore n ψ).systemRules := by
        simp only [qbfScenarioCore_systemRules, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_map]
        refine Or.inr (Or.inr (Or.inr ⟨(ψ.clauses[c]'hc_lt, c), ?_, lit, hlit, rfl⟩))
        rw [List.mem_zipIdx_iff_getElem?]; simp
      refine ⟨⟨qbfConfigList n M N 0 (.check c) fuel spent (prefixAssign N allVars σ),
        ⟨Rule.inst (qbfCheckLitRule n M c (qbfVarIdx allVars lit.1) lit.2), τ'.start⟩ :: τ'.steps⟩,
        ?_⟩
      rw [isResilientTraceOpt_zero_iff]
      refine ⟨rfl, trace_isValid_cons hr_mem (hstart'.symm ▸ hstep_lit) hval', ?_,
        (fun S _ hc => by rcases hc with ⟨p, hp, _⟩; cases hp), ?_, ?_⟩
      · intro S hS
        simp only [Trace.configs_eq_cons_map, List.mem_cons] at hS
        rcases hS with rfl | hS'
        · exact qbfConfigList_satisfiesBound hbd ..
        · exact hsat' S (by simpa [Trace.configs_eq_cons_map] using hS')
      · rw [trace_last_cons]; exact hgoal'
      · simpa [Trace.tickCount_eq_countP] using hticks'

private theorem game_induction {n : ℕ} {ψ : Prenex3CNF} (hwf : ψ.WellFormed (2 * n + 1))
    {bound : Option ℕ} (hbd : ∀ K, bound = some K → 2 ≤ K) (b : ℕ) :
    ∀ (rem k a fuel spent : ℕ) (σ : ℕ → Bool),
      k + rem = n → 2 * rem + ψ.clauses.length + 2 ≤ fuel →
      (IsResilientOpt bound rem a b
        ((qbfScenarioCore n ψ).withInitConfig
          (qbfConfigList n ψ.clauses.length ψ.blocks.flatten.length 0 (.stage (2 * k)) fuel spent
            (prefixAssign (blockOffset ψ (2 * k)) ψ.blocks.flatten σ))) ↔
      (QBF.blocks true (ψ.blocks.drop (2 * k)) (QBF.ofCNF ψ.clauses)).eval σ = true) := by
  set allVars := ψ.blocks.flatten
  set N := allVars.length
  set M := ψ.clauses.length
  intro rem
  induction rem with
  | zero =>
    intro k a fuel spent σ hsum hfuel
    have hk_eq : k = n := by omega
    subst k
    have h2n_lt : 2 * n < ψ.blocks.length := by rw [hwf.1]; omega
    have hdrop : ψ.blocks.drop (2 * n) = [ψ.blocks[2 * n]'h2n_lt] := by
      rw [List.drop_eq_getElem_cons h2n_lt, List.drop_of_length_le (by rw [hwf.1])]
    rw [hdrop]
    simp only [QBF.blocks, QBF.eval_exs_iff_word]
    have hc_val : (QbfCtrl.stage (2 * n)).Valid n M := by simp [QbfCtrl.valid_stage]
    constructor
    · rintro ⟨τ, hτ⟩
      rw [isResilientTraceOpt_zero_iff] at hτ
      obtain ⟨hstart, hval, hsat, hcomp, hgoal, hticks⟩ := hτ
      rcases τ with ⟨start, steps⟩
      dsimp only at hstart; subst hstart
      cases steps with
      | nil =>
        rw [trace_last_nil] at hgoal
        simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_alphabet,
          qbfScenarioCore_goalSpec] at hgoal
        rw [qbfConfigList_isGoal_iff hc_val] at hgoal
        rcases hgoal with h | h <;> cases h
      | cons st rest =>
        have hstep0 := trace_isValid_head hval
        have hrest_val := trace_isValid_tail hval
        cases hr : st.rule with
        | tick =>
          rw [hr] at hstep0
          have hnext := stepTick_qbfConfigList hc_val fuel spent _ hstep0.2
          have hng := trace_from_t_pos_not_goal (by omega) hc_val
            ⟨(fun h => by cases h), (fun h => by cases h)⟩ hnext hrest_val
          rw [trace_last_cons] at hgoal
          exact absurd hgoal hng
        | inst ir =>
          rw [hr] at hstep0
          have hmem := hstep0.1
          simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_systemRules,
            List.mem_cons,
            List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, reduceCtorEq,
            false_or] at hmem
          rcases hmem with ⟨j, hj, hrj⟩ | (heq | ⟨⟨cl, c⟩, hzip, ⟨lit, hlit, heq⟩⟩)
          · rcases hrj with heq | heq | hrj'
            · injection heq with heq; subst heq
              have he := qbfBlockAssignRule_ctrl_eq (by simp only [qbfStagePred_eq]; omega) hstep0.2
              simp only [qbfCtrlPred_stage, qbfStagePred_eq] at he; omega
            · injection heq with heq; subst heq
              have hbad := ((qbfEarlyGoalRule_step_iff hj hc_val _).mp hstep0.2).2.2.1
              injection hbad with h; omega
            · cases hrj'
          · injection heq with heq; subst heq
            obtain ⟨_, _, _, w, hw_len, hnext⟩ :=
              (qbfBlockAssignRule_step_iff hwf (s := 2 * n) (by omega)
                (ctrlFrom := .stage (2 * n)) (ctrlTo := .check 0)
                hc_val hc_val σ).mp hstep0.2
            have hend := blockOffset_end (2 * n + 1) hwf.1
            rw [hend] at hnext
            have hchk_res : ∃ τ', IsResilientTraceOpt bound 0 a b
                ((qbfScenarioCore n ψ).withInitConfig
                  (qbfConfigList n M N 0 (.check 0) (fuel - 1) (spent + 1)
                    (prefixAssign N allVars (QBF.updates σ (ψ.blocks[2 * n]'h2n_lt) w)))) τ' := by
              refine ⟨⟨st.target, rest⟩, ?_⟩
              rw [isResilientTraceOpt_zero_iff]
              refine ⟨hnext, hrest_val,
                (fun S hS => hsat S (by
                  simp only [Trace.configs_eq_cons_map] at hS ⊢; exact List.mem_cons_of_mem _ hS)),
                (fun S _ hc => by rcases hc with ⟨p, hp, _⟩; cases hp),
                (by rw [trace_last_cons] at hgoal; exact hgoal),
                (by simp only [Trace.tickCount_eq_countP, List.countP_cons,
                  hr] at hticks ⊢; exact hticks)⟩
            have heval := (check_phase_iff hwf hbd a b _ M 0 (fuel - 1) (spent + 1)
              (by omega) (by omega)).mp hchk_res
            simp only [List.drop_zero] at heval
            exact ⟨w, hw_len, by rw [QBF.eval_ofCNF]; exact heval⟩
          · injection heq with heq; subst heq
            exfalso
            rw [List.mem_zipIdx_iff_getElem?] at hzip
            have hc_lt : c < M := by
              by_contra h
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hzip; cases hzip
            have hcl_mem : cl ∈ ψ.clauses := List.mem_of_getElem? hzip
            have hu_lt := qbfVarIdx_lt (hwf.2.2.2 cl hcl_mem lit hlit)
            cases ((qbfCheckLitRule_step_iff hc_lt hu_lt lit.2 hc_val _).mp hstep0.2).2.2.1
    · rintro ⟨w, hw_len, heval⟩
      rw [QBF.eval_ofCNF] at heval
      obtain ⟨τ', hτ'⟩ :=
        (check_phase_iff hwf hbd a b (QBF.updates σ (ψ.blocks[2 * n]'h2n_lt) w)
          M 0 (fuel - 1) (spent + 1) (by omega) (by omega)).mpr (by simpa using heval)
      rw [isResilientTraceOpt_zero_iff] at hτ'
      obtain ⟨hstart', hval', hsat', hcomp', hgoal', hticks'⟩ := hτ'
      have hend := blockOffset_end (2 * n + 1) hwf.1
      have hstep_final : StepInst (qbfAlphabet n M N)
          (qbfBlockAssignRule n M allVars (qbfStagePred (2 * n)) (qbfCheckPred n 0)
            (ψ.blocks.getD (2 * n) []))
          (qbfConfigList n M N 0 (.stage (2 * n)) fuel spent
            (prefixAssign (blockOffset ψ (2 * n)) allVars σ) : Config)
          (qbfConfigList n M N 0 (.check 0) (fuel - 1) (spent + 1)
            (prefixAssign N allVars (QBF.updates σ (ψ.blocks[2 * n]'h2n_lt) w)) : Config) := by
        have hstep := (qbfBlockAssignRule_step_iff hwf (s := 2 * n) (by omega)
          (ctrlFrom := .stage (2 * n)) (ctrlTo := .check 0)
          hc_val (t := 0) (fuel := fuel) (spent := spent) hc_val σ).mpr
          ⟨rfl, (by omega), rfl, w, hw_len, rfl⟩
        rwa [hend] at hstep
      have hr_mem : Rule.inst (qbfBlockAssignRule n M allVars (qbfStagePred (2 * n))
          (qbfCheckPred n 0) (ψ.blocks.getD (2 * n) [])) ∈ (qbfScenarioCore n ψ).systemRules := by
        dsimp only [M, allVars]; simp [qbfScenarioCore_systemRules]
      refine ⟨⟨qbfConfigList n M N 0 (.stage (2 * n)) fuel spent
          (prefixAssign (blockOffset ψ (2 * n)) allVars σ),
        ⟨Rule.inst (qbfBlockAssignRule n M allVars (qbfStagePred (2 * n))
          (qbfCheckPred n 0) (ψ.blocks.getD (2 * n) [])), τ'.start⟩ :: τ'.steps⟩, ?_⟩
      rw [isResilientTraceOpt_zero_iff]
      refine ⟨rfl, trace_isValid_cons hr_mem (hstart'.symm ▸ hstep_final) hval', ?_,
        (fun S _ hc => by rcases hc with ⟨p, hp, _⟩; cases hp), ?_, ?_⟩
      · intro S hS
        simp only [Trace.configs_eq_cons_map, List.mem_cons] at hS
        rcases hS with rfl | hS'
        · exact qbfConfigList_satisfiesBound hbd ..
        · exact hsat' S (by simpa [Trace.configs_eq_cons_map] using hS')
      · rw [trace_last_cons]; exact hgoal'
      · simpa [Trace.tickCount_eq_countP] using hticks'
  | succ rem ih =>
    intro k a fuel spent σ hsum hfuel
    have hk_lt : k < n := by omega
    have h2k_lt : 2 * k < ψ.blocks.length := by rw [hwf.1]; omega
    have h2k1_lt : 2 * k + 1 < ψ.blocks.length := by rw [hwf.1]; omega
    have hdrop : ψ.blocks.drop (2 * k) =
        ψ.blocks[2 * k]'h2k_lt :: ψ.blocks[2 * k + 1]'h2k1_lt ::
          ψ.blocks.drop (2 * (k + 1)) := by
      rw [List.drop_eq_getElem_cons h2k_lt, List.drop_eq_getElem_cons h2k1_lt]; rfl
    rw [hdrop]
    simp only [QBF.blocks, QBF.eval_exs_iff_word, QBF.eval_alls_iff_word]
    have hc2k : (QbfCtrl.stage (2 * k)).Valid n M := by simp [QbfCtrl.valid_stage]; omega
    have hc2k1 : (QbfCtrl.stage (2 * k + 1)).Valid n M := by simp [QbfCtrl.valid_stage]; omega
    constructor
    · rintro ⟨τ, hτ⟩
      rw [isResilientTraceOpt_succ_iff] at hτ
      obtain ⟨h0, hupd⟩ := hτ
      rw [isResilientTraceOpt_zero_iff] at h0
      obtain ⟨hstart, hval, hsat, hcomp, hgoal, hticks⟩ := h0
      rcases τ with ⟨start, steps⟩
      dsimp only at hstart; subst hstart
      cases steps with
      | nil =>
        rw [trace_last_nil] at hgoal
        simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_alphabet,
          qbfScenarioCore_goalSpec] at hgoal
        rw [qbfConfigList_isGoal_iff hc2k] at hgoal
        rcases hgoal with h | h <;> cases h
      | cons st rest =>
        have hstep0 := trace_isValid_head hval
        have hrest_val := trace_isValid_tail hval
        cases hr : st.rule with
        | tick =>
          rw [hr] at hstep0
          have hnext := stepTick_qbfConfigList hc2k fuel spent _ hstep0.2
          have hng := trace_from_t_pos_not_goal (by omega) hc2k
            ⟨(fun h => by cases h), (fun h => by cases h)⟩ hnext hrest_val
          rw [trace_last_cons] at hgoal
          exact absurd hgoal hng
        | inst ir =>
          rw [hr] at hstep0
          have hmem := hstep0.1
          simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_systemRules,
            List.mem_cons,
            List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, reduceCtorEq,
            false_or] at hmem
          rcases hmem with ⟨j, hj, hrj⟩ | (heq | ⟨⟨cl, c⟩, hzip, ⟨lit, hlit, heq⟩⟩)
          · rcases hrj with heq | heq | hrj'
            · injection heq with heq; subst heq
              have hjk : j = k := by
                have he :=
                  qbfBlockAssignRule_ctrl_eq (by simp only [qbfStagePred_eq]; omega) hstep0.2
                simp only [qbfCtrlPred_stage, qbfStagePred_eq] at he; omega
              subst hjk
              obtain ⟨_, _, _, w₁, hw₁_len, hnext⟩ :=
                (qbfBlockAssignRule_step_iff hwf (s := 2 * j) (by omega)
                  (ctrlFrom := .stage (2 * j)) (ctrlTo := .stage (2 * j + 1))
                  hc2k hc2k σ).mp hstep0.2
              refine ⟨w₁, hw₁_len, fun w₂ hw₂_len => ?_⟩
              let σ₁ := QBF.updates σ (ψ.blocks[2 * j]'h2k_lt) w₁
              let σ₂ := QBF.updates σ₁ (ψ.blocks[2 * j + 1]'h2k1_lt) w₂
              let S₂list := qbfConfigList n M N 0 (.stage (2 * (j + 1))) (fuel - 2) (spent + 2)
                (prefixAssign (blockOffset ψ (2 * (j + 1))) allVars σ₂)
              have hspoil_mem : qbfBlockAssignRule n M allVars (qbfStagePred (2 * j + 1))
                  (qbfStagePred (2 * j + 2)) (ψ.blocks.getD (2 * j + 1) []) ∈
                  (qbfScenarioCore n ψ).updateRules := by
                simp only [qbfScenarioCore_updateRules, List.mem_map, List.mem_range]; exact ⟨j, hj,
                  rfl⟩
              have hstep_spoil : StepInst (qbfAlphabet n M N)
                  (qbfBlockAssignRule n M allVars (qbfStagePred (2 * j + 1))
                    (qbfStagePred (2 * j + 2)) (ψ.blocks.getD (2 * j + 1) []))
                  st.target (S₂list : Config) := by
                rw [hnext]
                have hst := (qbfBlockAssignRule_step_iff hwf (s := 2 * j + 1) (by omega)
                  (ctrlFrom := .stage (2 * j + 1)) (ctrlTo := .stage (2 * (j + 1)))
                  hc2k1 (t := 0) (fuel := fuel - 1) (spent := spent + 1) hc2k1 σ₁
                  (S' := (S₂list : Config))).mpr
                  ⟨rfl, (by omega), rfl, w₂, hw₂_len, by
                    dsimp only [S₂list, σ₂, M, N, allVars]
                    rw [show fuel - 1 - 1 = fuel - 2 by omega,
                      show spent + 1 + 1 = spent + 2 by omega,
                      show 2 * j + 1 + 1 = 2 * (j + 1) by omega]⟩
                simp only [qbfCtrlPred_stage, M, N, allVars] at hst ⊢
                rwa [show 2 * (j + 1) = 2 * j + 2 by omega] at hst
              have hgt0 : Config.globalTime (qbfAlphabet n M N)
                  (qbfConfigList n M N 0 (.stage (2 * j)) fuel spent
                    (prefixAssign (blockOffset ψ (2 * j)) allVars σ) : Config) = 0 :=
                Config.globalTime_eq (qbfConfigList_hasGlobalTime N 0 hc2k fuel spent _)
              have hgt1 : Config.globalTime (qbfAlphabet n M N) st.target = 0 := by
                rw [hnext]
                exact Config.globalTime_eq
                  (qbfConfigList_hasGlobalTime N 0 hc2k1 (fuel - 1) (spent + 1) _)
              have hcfg1 : (Trace.mk
                  (qbfConfigList n M N 0 (.stage (2 * j)) fuel spent
                    (prefixAssign (blockOffset ψ (2 * j)) allVars σ) : Config)
                  (st :: rest)).configAt 1 = st.target :=
                Trace.configAt_succ _ (by simp)
              obtain ⟨S₂', hS₂'_eq, τ', hτ'⟩ := hupd 1 (by simp) _ hspoil_mem (S₂list : Config)
                (by
                  simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_alphabet]
                  rw [hcfg1]; exact hstep_spoil)
                (qbfConfigList_satisfiesBound hbd ..)
                (by
                  simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_alphabet]
                  rw [hcfg1, hgt0, hgt1]; omega)
              have hres_S₂ : IsResilientOpt bound rem a b
                  ((qbfScenarioCore n ψ).withInitConfig S₂list) := by
                simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_alphabet] at hτ'
                rw [hcfg1, hgt0, hgt1, Nat.sub_self, Nat.sub_zero] at hτ'
                exact ⟨τ', (isResilientTraceOpt_congr_init hS₂'_eq).mp hτ'⟩
              exact (ih (j + 1) a (fuel - 2) (spent + 2) σ₂ (by omega) (by omega)).mp hres_S₂
            · injection heq with heq; subst heq
              have hbad := ((qbfEarlyGoalRule_step_iff hj hc2k _).mp hstep0.2).2.2.1
              injection hbad with h; omega
            · cases hrj'
          · injection heq with heq; subst heq
            have he := qbfBlockAssignRule_ctrl_eq (by simp only [qbfStagePred_eq]; omega) hstep0.2
            simp only [qbfCtrlPred_stage, qbfStagePred_eq] at he; omega
          · injection heq with heq; subst heq
            exfalso
            rw [List.mem_zipIdx_iff_getElem?] at hzip
            have hc_lt : c < M := by
              by_contra h
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hzip; cases hzip
            have hcl_mem : cl ∈ ψ.clauses := List.mem_of_getElem? hzip
            have hu_lt := qbfVarIdx_lt (hwf.2.2.2 cl hcl_mem lit hlit)
            cases ((qbfCheckLitRule_step_iff hc_lt hu_lt lit.2 hc2k _).mp hstep0.2).2.2.1
    · rintro ⟨w₁, hw₁_len, hall⟩
      let σ₁ := QBF.updates σ (ψ.blocks[2 * k]'h2k_lt) w₁
      let S₀list := qbfConfigList n M N 0 (.stage (2 * k)) fuel spent
        (prefixAssign (blockOffset ψ (2 * k)) allVars σ)
      let S₁list := qbfConfigList n M N 0 (.stage (2 * k + 1)) (fuel - 1) (spent + 1)
        (prefixAssign (blockOffset ψ (2 * k + 1)) allVars σ₁)
      let S₂list := qbfConfigList n M N 0 .earlyGoal (fuel - 2) (spent + 2)
        (prefixAssign (blockOffset ψ (2 * k + 1)) allVars σ₁)
      let rDup := qbfBlockAssignRule n M allVars (qbfStagePred (2 * k))
        (qbfStagePred (2 * k + 1)) (ψ.blocks.getD (2 * k) [])
      let rEG := qbfEarlyGoalRule k
      have hrDup_mem : Rule.inst rDup ∈ (qbfScenarioCore n ψ).systemRules := by
        simp only [qbfScenarioCore_systemRules, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_range]
        exact Or.inr (Or.inl ⟨k, hk_lt, Or.inl rfl⟩)
      have hrEG_mem : Rule.inst rEG ∈ (qbfScenarioCore n ψ).systemRules := by
        simp only [qbfScenarioCore_systemRules, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_range]
        exact Or.inr (Or.inl ⟨k, hk_lt, Or.inr (Or.inl rfl)⟩)
      have hstep1 : StepInst (qbfAlphabet n M N) rDup (S₀list : Config) (S₁list : Config) :=
        (qbfBlockAssignRule_step_iff hwf (s := 2 * k) (by omega)
          (ctrlFrom := .stage (2 * k)) (ctrlTo := .stage (2 * k + 1))
          hc2k hc2k σ).mpr ⟨rfl, by omega, rfl, w₁, hw₁_len, rfl⟩
      have hstep2 : StepInst (qbfAlphabet n M N) rEG (S₁list : Config) (S₂list : Config) :=
        (qbfEarlyGoalRule_step_iff (N := N) hk_lt hc2k1
          (prefixAssign (blockOffset ψ (2 * k + 1)) allVars σ₁)
          (t := 0) (fuel := fuel - 1) (spent := spent + 1) (S' := (S₂list : Config))).mpr
          ⟨rfl, (by omega), rfl, by
            dsimp only [S₂list]
            rw [show fuel - 1 - 1 = fuel - 2 by omega, show spent + 1 + 1 = spent + 2 by omega]⟩
      let τ : Trace := ⟨S₀list, [⟨Rule.inst rDup, S₁list⟩, ⟨Rule.inst rEG, S₂list⟩]⟩
      refine ⟨τ, ?_⟩
      rw [isResilientTraceOpt_succ_iff]
      refine ⟨?_, ?_⟩
      · rw [isResilientTraceOpt_zero_iff]
        refine ⟨rfl, ?_, ?_, (fun S _ hc => by rcases hc with ⟨p, hp, _⟩; cases hp), ?_,
          (by simp [τ, Trace.tickCount_eq_countP])⟩
        · intro i hi
          simp only [τ, List.length_cons, List.length_nil] at hi
          match i with
          | 0 => exact ⟨hrDup_mem, hstep1⟩
          | 1 => exact ⟨hrEG_mem, hstep2⟩
          | i + 2 => omega
        · intro S hS
          simp only [τ, Trace.configs_eq_cons_map, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hS
          rcases hS with rfl | rfl | rfl <;> exact qbfConfigList_satisfiesBound hbd ..
        · change IsGoal (qbfAlphabet n M N) (qbfGoalSpec n M) (S₂list : Config)
          exact (qbfConfigList_isGoal_iff (ctrl := .earlyGoal) trivial
            (fuel - 2) (spent + 2) _).mpr (Or.inl rfl)
      · intro i hi r hr S' hstep_u hS'bd
        dsimp only
        intro _hd
        simp only [τ, List.length_cons, List.length_nil] at hi
        simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_updateRules, List.mem_map,
          List.mem_range] at hr
        obtain ⟨j, hj, rfl⟩ := hr
        match i with
        | 0 =>
          simp only [τ, Trace.configAt_eq_getD, Trace.configs_eq_cons_map, List.map_cons,
            List.map_nil,
            PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_alphabet] at hstep_u
          have he := qbfBlockAssignRule_ctrl_eq (by simp only [qbfStagePred_eq]; omega) hstep_u
          simp only [qbfCtrlPred_stage, qbfStagePred_eq] at he; omega
        | 2 =>
          simp only [τ, Trace.configAt_eq_getD, Trace.configs_eq_cons_map, List.map_cons,
            List.map_nil,
            PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_alphabet] at hstep_u
          have he := qbfBlockAssignRule_ctrl_eq (by simp only [qbfStagePred_eq]; omega) hstep_u
          simp only [qbfCtrlPred_earlyGoal, qbfStagePred_eq, qbfEarlyGoalPred_eq] at he; omega
        | 1 =>
          simp only [τ, Trace.configAt_eq_getD, Trace.configs_eq_cons_map, List.map_cons,
            List.map_nil,
            PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_alphabet] at hstep_u
          have hjk : j = k := by
            have he := qbfBlockAssignRule_ctrl_eq (by simp only [qbfStagePred_eq]; omega) hstep_u
            simp only [qbfCtrlPred_stage, qbfStagePred_eq] at he; omega
          subst hjk
          have hstep_u' : StepInst (qbfAlphabet n M N)
              (qbfBlockAssignRule n M allVars (qbfCtrlPred n (.stage (2 * j + 1)))
                (qbfCtrlPred n (.stage (2 * (j + 1)))) (ψ.blocks.getD (2 * j + 1) []))
              (S₁list : Config) S' := by
            simp only [qbfCtrlPred_stage]
            rw [show 2 * (j + 1) = 2 * j + 2 by omega]
            exact hstep_u
          obtain ⟨_, _, _, w₂, hw₂_len, hS'eq⟩ :=
            (qbfBlockAssignRule_step_iff hwf (s := 2 * j + 1) (by omega)
              (ctrlFrom := .stage (2 * j + 1)) (ctrlTo := .stage (2 * (j + 1)))
              hc2k1 hc2k1 σ₁).mp hstep_u'
          let S'list := qbfConfigList n M N 0 (.stage (2 * (j + 1))) (fuel - 2) (spent + 2)
            (prefixAssign (blockOffset ψ (2 * (j + 1))) allVars
              (QBF.updates σ₁ (ψ.blocks[2 * j + 1]'h2k1_lt) w₂))
          have hS'list_eq : (S'list : Config) = S' := by
            rw [hS'eq]
            dsimp only [S'list, M, N, allVars]
            rw [show fuel - 1 - 1 = fuel - 2 by omega, show spent + 1 + 1 = spent + 2 by omega,
              show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
          have hgt0 : Config.globalTime (qbfAlphabet n M N) (S₀list : Config) = 0 :=
            Config.globalTime_eq (qbfConfigList_hasGlobalTime N 0 hc2k fuel spent _)
          have hgt1 : Config.globalTime (qbfAlphabet n M N) (S₁list : Config) = 0 :=
            Config.globalTime_eq (qbfConfigList_hasGlobalTime N 0 hc2k1 (fuel - 1) (spent + 1) _)
          obtain ⟨τ', hτ'⟩ := (ih (j + 1) a (fuel - 2) (spent + 2)
            (QBF.updates σ₁ (ψ.blocks[2 * j + 1]'h2k1_lt) w₂) (by omega) (by omega)).mpr
            (hall w₂ hw₂_len)
          refine ⟨S'list, hS'list_eq, τ', ?_⟩
          have hcfg1 : τ.configAt 1 = (S₁list : Config) := Trace.configAt_succ τ (by simp [τ])
          simp only [PlanningScenario.withInitConfig_eq_mk, qbfScenarioCore_alphabet]
          rw [hcfg1, hgt0, hgt1, Nat.sub_self, Nat.sub_zero]
          exact hτ'
        | i + 3 => omega

/-! ### Theorem `thm:lower-bound` and Corollary `thm:sigma2n+1-complete` -/

/-- Exact semantic correctness of `qbfToScenario`: for every `n, a, b : ℕ` and any fact-size bound
`bound` (either unbounded `none` or `some K` with `2 ≤ K`), `ψ ∈ SigmaThreeSAT n` iff
`qbfToScenario n ψ` is `(n, a, b)`-resilient under `bound`. -/
theorem mem_sigmaThreeSAT_iff_isResilientOpt {bound : Option ℕ}
    (hbd : ∀ K, bound = some K → 2 ≤ K) (n a b : ℕ) (ψ : Prenex3CNF) :
    ψ ∈ SigmaThreeSAT n ↔ IsResilientOpt bound n a b (qbfToScenario n ψ) := by
  simp only [qbfToScenario_eq_ite]
  split_ifs with hwf_b
  · have hwf : ψ.WellFormed (2 * n + 1) :=
      (Prenex3CNF.wellFormedBool_eq_true_iff _ _).mp hwf_b
    simp only [mem_sigmaThreeSAT_iff, and_iff_right hwf, Prenex3CNF.eval_eq_blocks]
    have hinit := qbfConfigList_init n ψ.clauses.length ψ.blocks.flatten.length
    have hwith : (qbfScenarioCore n ψ).withInitConfig
        (qbfConfigList n ψ.clauses.length ψ.blocks.flatten.length 0 (.stage 0)
          (2 * n + ψ.clauses.length + 2) 0
          (prefixAssign (blockOffset ψ 0) ψ.blocks.flatten (fun _ => false))) =
        qbfScenarioCore n ψ := by
      have hpa : prefixAssign (blockOffset ψ 0) ψ.blocks.flatten (fun _ => false) =
          fun _ => none := by
        funext u; simp [prefixAssign_eq_ite, blockOffset_zero]
      rw [hpa, hinit]
      rfl
    have hgame := game_induction hwf hbd b n 0 a (2 * n + ψ.clauses.length + 2) 0
      (fun _ => false) (by omega) (by omega)
    rw [hwith] at hgame
    simpa only [Nat.mul_zero, List.drop_zero] using hgame.symm
  · have hnotwf : ¬ ψ.WellFormed (2 * n + 1) := fun h => by
      have := (Prenex3CNF.wellFormedBool_eq_true_iff _ _).mpr h
      simp [this] at hwf_b
    constructor
    · intro h; exact absurd h.1 hnotwf
    · intro hres
      exfalso
      obtain ⟨τ, hτ⟩ := hres
      have hbase : IsResilientTraceOpt bound 0 a b dummyFalseScenario τ := by
        cases n with
        | zero => exact hτ
        | succ _ => rw [isResilientTraceOpt_succ_iff] at hτ; exact hτ.1
      rw [isResilientTraceOpt_zero_iff] at hbase
      rcases hbase.2.2.2.2.1 with ⟨p, hp, _⟩
      cases hp

/-- Exact membership equivalence between `SigmaThreeSAT n` and `ResilienceProblem η K n a b`. -/
theorem qbfToScenario_mem_resilienceProblem_iff (η K n a b : ℕ) (hK : 2 ≤ K) (ψ : Prenex3CNF) :
    ψ ∈ SigmaThreeSAT n ↔ qbfToScenario n ψ ∈ ResilienceProblem η K n a b := by
  have hmem := mem_sigmaThreeSAT_iff_isResilientOpt (bound := some K)
    (fun K' h => by injection h with h; omega) n a b ψ
  constructor
  · intro hψ
    exact ⟨qbfToScenario_isPPS n ψ, qbfToScenario_isEtaSimple n η ψ,
      qbfToScenario_isInitBounded n K hK ψ, hmem.mp hψ⟩
  · intro hA
    exact hmem.mpr hA.2.2.2

/-- **Theorem `thm:lower-bound`** (`main.tex:613-616`):
for all `η ≥ 1`, `K ≥ 2`, and `n, a, b : ℕ` (in particular all $a \in \mathbb{Z}^+$ and
$n, b \in \mathbb{N}$), there is a polynomial-time many-one reduction from `SigmaThreeSAT n`
to `ResilienceProblem η K n a b` whose output is always a `1`-simple progressing planning scenario
with facts of size at most `2` (and hence bounded by `K`). -/
theorem polyTimeReducible_sigmaThreeSAT_resilienceProblem (η K n a b : ℕ) (hK : 2 ≤ K) :
    PolyTimeReducible encPrenex3CNF encPlanningScenario
      (SigmaThreeSAT n) (ResilienceProblem η K n a b) :=
  ⟨qbfToScenario n, computableInPolyTime_qbfToScenario n,
    qbfToScenario_mem_resilienceProblem_iff η K n a b hK⟩

/-- **Theorem `thm:lower-bound` (hardness form)**:
for all `η, K, n, a, b : ℕ` with `2 ≤ K`, `ResilienceProblem η K n a b` is
$\Sigma^\mathrm{P}_{2n+1}$-hard. -/
theorem resilienceProblem_sigmaPHard (η K n a b : ℕ) (hK : 2 ≤ K) :
    SigmaPHard (2 * n + 1) encPlanningScenario (ResilienceProblem η K n a b) :=
  (sigmaThreeSAT_sigmaPHard n).trans
    (polyTimeReducible_sigmaThreeSAT_resilienceProblem η K n a b hK)

/-- **Theorem `thm:lower-bound` (unbounded-simplicity corollary)**:
for all `K, n, a, b : ℕ` with `2 ≤ K`, `UnboundedSimpleResilienceProblem K n a b` is also
$\Sigma^\mathrm{P}_{2n+1}$-hard (since every `1`-simple PPS is a PPS). -/
theorem unboundedSimpleResilienceProblem_sigmaPHard (K n a b : ℕ) (hK : 2 ≤ K) :
    SigmaPHard (2 * n + 1) encPlanningScenario (UnboundedSimpleResilienceProblem K n a b) := by
  refine (sigmaThreeSAT_sigmaPHard n).trans ⟨qbfToScenario n, computableInPolyTime_qbfToScenario n,
    fun ψ => ?_⟩
  have hmem := mem_sigmaThreeSAT_iff_isResilientOpt (bound := some K)
    (fun K' h => by injection h with h; omega) n a b ψ
  exact ⟨fun hψ => ⟨qbfToScenario_isPPS n ψ, qbfToScenario_isInitBounded n K hK ψ, hmem.mp hψ⟩,
    fun hA => hmem.mpr hA.2.2⟩

/-- **Corollary `thm:sigma2n+1-complete`** (`main.tex:623-626`):
for all `η, K, n, a, b : ℕ` with `2 ≤ K` (in particular all $\eta \ge 1$, $a \in \mathbb{Z}^+$,
$n, b \in \mathbb{N}$), the $(n, a, b)$-resilience problem for $\eta$-simple progressing planning
scenarios with facts of size at most $K$ is $\Sigma^\mathrm{P}_{2n+1}$-complete. -/
theorem resilienceProblem_sigmaPComplete (η K n a b : ℕ) (hK : 2 ≤ K) :
    SigmaPComplete (2 * n + 1) encPlanningScenario (ResilienceProblem η K n a b) :=
  ⟨resilienceProblem_mem_SigmaP η K n a b, resilienceProblem_sigmaPHard η K n a b hK⟩

end Papers.arxiv_2401_05585
