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

public import Papers.arxiv_2401_05585.ConfigBounds

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Executable Canonical Trace Replay and Polynomial-Time Certificate

Provides multiset-invariance and well-typedness preservation lemmas for canonical timed MSR
transitions, together with the polynomial-time executable trace replayer `runTracePrefix` and its
exact soundness and completeness theorems relative to `CanonTrace`.

## Main definitions

* `Papers.arxiv_2401_05585.noScenario`: fixed invalid scenario used as a safe fallback.
* `Papers.arxiv_2401_05585.initTraceState`, `Papers.arxiv_2401_05585.runTraceStep`,
  `Papers.arxiv_2401_05585.runTracePrefix`: polynomial-time executable replay of canonical
  step-witness sequences, tracking the configuration list, tick count, and step count.

## Main results

* `Papers.arxiv_2401_05585.step_preserves_wellTyped`,
  `Papers.arxiv_2401_05585.withInitConfig_isPPS`: well-typedness and PPS preservation.
* `Papers.arxiv_2401_05585.computableInPolyTime_runTracePrefix`: polynomial-time computability
  of `runTracePrefix` via `ComputableInPolyTime.foldlWith_spec` and `ConfigBitBound`.
* `Papers.arxiv_2401_05585.runTracePrefix_sound`,
  `Papers.arxiv_2401_05585.runTracePrefix_complete`: exact soundness and completeness of
  executable canonical trace replay.
-/

public section

namespace Papers.arxiv_2401_05585

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Multiset Congruence, Well-Typedness Preservation, and Default Invalid Scenario -/

private theorem foldl_max_gconst_eq_of_mem_iff {l₁ l₂ : List GConst}
    (h : ∀ g, g ∈ l₁ ↔ g ∈ l₂) :
    l₁.foldl (fun acc g => max acc (g.idx + 1)) 0 =
      l₂.foldl (fun acc g => max acc (g.idx + 1)) 0 := by
  have hle : ∀ (u v : List GConst), (∀ g ∈ u, g ∈ v) →
      u.foldl (fun acc g => max acc (g.idx + 1)) 0 ≤
        v.foldl (fun acc g => max acc (g.idx + 1)) 0 := by
    intro u v huv
    have hmem_le : ∀ (w : List GConst) (init : ℕ) (g : GConst),
        g ∈ w → g.idx + 1 ≤ w.foldl (fun acc x => max acc (x.idx + 1)) init := by
      intro w
      induction w with
      | nil => intro _ _ hg; cases hg
      | cons a as ih =>
        intro init g hg
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hg with rfl | h'
        · have hmono : ∀ (z : List GConst) (m : ℕ),
              m ≤ z.foldl (fun acc x => max acc (x.idx + 1)) m := by
            intro z; induction z with
            | nil => intro _; exact le_rfl
            | cons b bs ihz => intro m; exact (le_max_left m _).trans (ihz _)
          exact (le_max_right init _).trans (hmono as _)
        · exact ih _ g h'
    have hfold : ∀ (w : List GConst) (init B : ℕ), init ≤ B →
        (∀ g ∈ w, g.idx + 1 ≤ B) → w.foldl (fun acc x => max acc (x.idx + 1)) init ≤ B := by
      intro w
      induction w with
      | nil => intro init _ hi _; exact hi
      | cons a as ih =>
        intro init B hi hws
        simp only [List.foldl_cons]
        exact ih _ B (max_le hi (hws a List.mem_cons_self))
          (fun x hx => hws x (List.mem_cons_of_mem _ hx))
    exact hfold u 0 _ (Nat.zero_le _) fun g hg => hmem_le v 0 g (huv g hg)
  exact le_antisymm (hle l₁ l₂ fun g hg => (h g).mp hg) (hle l₂ l₁ fun g hg => (h g).mpr hg)

/-- `nextFreshIdx` depends only on the underlying multiset of facts. -/
theorem nextFreshIdx_eq_of_coe_eq {S₁ S₂ : List TimestampedFact}
    (h : (S₁ : Config) = (S₂ : Config)) : nextFreshIdx S₁ = nextFreshIdx S₂ := by
  simp only [nextFreshIdx_eq_foldl]
  apply foldl_max_gconst_eq_of_mem_iff
  intro g
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, hg⟩
    exact ⟨f, Multiset.mem_coe.mp (h ▸ Multiset.mem_coe.mpr hf), hg⟩
  · rintro ⟨f, hf, hg⟩
    exact ⟨f, Multiset.mem_coe.mp (h.symm ▸ Multiset.mem_coe.mpr hf), hg⟩

/-- `StepInstCanon` depends on the source configuration list only through its multiset. -/
theorem stepInstCanon_congr_list {sig : PlanningAlphabet} {r : InstantaneousRule}
    {S₁ S₂ : List TimestampedFact} {T : Config} (h : (S₁ : Config) = (S₂ : Config)) :
    StepInstCanon sig r S₁ T ↔ StepInstCanon sig r S₂ T := by
  have hnf : nextFreshIdx S₁ = nextFreshIdx S₂ := nextFreshIdx_eq_of_coe_eq h
  have hsub : ∀ σ, canonFreshSubst S₁ r σ = canonFreshSubst S₂ r σ := fun σ => by
    rw [canonFreshSubst_eq_mk, canonFreshSubst_eq_mk, hnf]
  simp only [stepInstCanon_iff]
  simp only [h, hsub]

private theorem foldl_term_typeStep_none (sig : PlanningAlphabet) (l : List TermToken) :
    l.foldl (Term.typeStep sig) none = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem groundTerm_foldl_typeStep_append (sig : PlanningAlphabet) (st : List ℕ)
    (l : List GroundTermToken) :
    ∀ {s₁ s₂ : List ℕ},
      l.foldl (GroundTerm.typeStep sig) (some s₁) = some s₂ →
      l.foldl (GroundTerm.typeStep sig) (some (s₁ ++ st)) = some (s₂ ++ st) := by
  induction l with
  | nil =>
    intro s₁ s₂ h
    injection h with heq; subst heq; rfl
  | cons tok rest ih =>
    intro s₁ s₂ h
    simp only [List.foldl_cons] at h ⊢
    cases tok with
    | gconst g =>
      simp only [GroundTerm.typeStep_some_gconst] at h ⊢
      split_ifs at h with hg
      · simp only [hg, ↓reduceIte]
        exact ih h
      · rw [show rest.foldl (GroundTerm.typeStep sig) none = none by
          clear h ih; induction rest <;> simp_all [GroundTerm.typeStep_none]] at h
        cases h
    | const c =>
      simp only [GroundTerm.typeStep_some_const] at h ⊢
      cases hc : sig.findConst c with
      | none =>
        rw [hc] at h
        rw [show rest.foldl (GroundTerm.typeStep sig) none = none by
          clear h ih; induction rest <;> simp_all [GroundTerm.typeStep_none]] at h
        cases h
      | some d =>
        rw [hc] at h
        exact ih h
    | app fn k =>
      simp only [GroundTerm.typeStep_some_app] at h ⊢
      cases hf : sig.findFun fn with
      | none =>
        rw [hf] at h
        rw [show rest.foldl (GroundTerm.typeStep sig) none = none by
          clear h ih; induction rest <;> simp_all [GroundTerm.typeStep_none]] at h
        cases h
      | some d =>
        rw [hf] at h
        dsimp only at h ⊢
        split_ifs at h with hchk
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
          have hchk' : (d.argTypes.length == k && decide ((s₁ ++ st).length ≥ k) &&
              ((s₁ ++ st).take k == d.argTypes)) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.length_append,
              List.take_append_of_le_length hchk.1.2]
            exact ⟨⟨hchk.1.1, by omega⟩, hchk.2⟩
          simp only [hchk', ↓reduceIte, List.drop_append_of_le_length hchk.1.2]
          exact ih h
        · rw [show rest.foldl (GroundTerm.typeStep sig) none = none by
            clear h ih; induction rest <;> simp_all [GroundTerm.typeStep_none]] at h
          cases h

private theorem foldl_typeStep_subst (sig : PlanningAlphabet) {ρ : FoVar → GroundTerm}
    (l : List TermToken)
    (hρ : ∀ v, .var v ∈ l → sig.baseTypes.contains v.baseType = true →
      (ρ v).WellTyped sig v.baseType) :
    ∀ {s res : List ℕ},
      l.foldl (Term.typeStep sig) (some s) = some res →
      (l.flatMap fun
          | .var v => (ρ v).tokens.reverse
          | .const c => [.const c]
          | .app fn k => [.app fn k]).foldl (GroundTerm.typeStep sig) (some s) = some res := by
  induction l with
  | nil => intro _ _ h; exact h
  | cons tok rest ih =>
    intro s res h
    simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append] at h ⊢
    have hρ_rest : ∀ v, .var v ∈ rest → sig.baseTypes.contains v.baseType = true →
        (ρ v).WellTyped sig v.baseType := fun v hv => hρ v (List.mem_cons_of_mem _ hv)
    cases tok with
    | var v =>
      simp only [Term.typeStep_some_var] at h
      split_ifs at h with hv
      · have hwt := hρ v List.mem_cons_self hv
        simp only [GroundTerm.wellTyped_iff_inferType, GroundTerm.inferType_eq_foldl] at hwt
        cases hfold : (ρ v).tokens.reverse.foldl (GroundTerm.typeStep sig) (some []) with
        | none => rw [hfold] at hwt; cases hwt
        | some out =>
          rw [hfold] at hwt
          cases out with
          | nil => cases hwt
          | cons b bs =>
            cases bs with
            | cons _ _ => cases hwt
            | nil =>
              injection hwt with hbv
              subst hbv
              have happ := groundTerm_foldl_typeStep_append sig s (ρ v).tokens.reverse hfold
              simp only [List.nil_append, List.singleton_append] at happ
              rw [happ]
              exact ih hρ_rest h
      · rw [foldl_term_typeStep_none] at h; cases h
    | const c =>
      simp only [Term.typeStep_some_const] at h
      cases hc : sig.findConst c with
      | none => rw [hc, foldl_term_typeStep_none] at h; cases h
      | some d =>
        rw [hc] at h
        simp only [List.foldl_cons, List.foldl_nil, GroundTerm.typeStep_some_const, hc]
        exact ih hρ_rest h
    | app fn k =>
      simp only [Term.typeStep_some_app] at h
      cases hf : sig.findFun fn with
      | none => rw [hf, foldl_term_typeStep_none] at h; cases h
      | some d =>
        rw [hf] at h
        dsimp only at h ⊢
        split_ifs at h with hchk
        · simp only [List.foldl_cons, List.foldl_nil, GroundTerm.typeStep_some_app, hf, hchk,
          ↓reduceIte]
          exact ih hρ_rest h
        · rw [foldl_term_typeStep_none] at h; cases h

private theorem flatMap_eq_flatten_map {α β : Type} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, ih]

private theorem term_subst_wellTyped {sig : PlanningAlphabet} {t : Term} {b : ℕ}
    {ρ : FoVar → GroundTerm}
    (ht : t.inferType sig = some b)
    (hρ : ∀ v ∈ t.foVars, sig.baseTypes.contains v.baseType = true →
      (ρ v).WellTyped sig v.baseType) :
    (t.subst ρ).inferType sig = some b := by
  simp only [Term.inferType_eq_foldl] at ht
  cases hfold : t.tokens.reverse.foldl (Term.typeStep sig) (some []) with
  | none => rw [hfold] at ht; cases ht
  | some out =>
    rw [hfold] at ht
    cases out with
    | nil => cases ht
    | cons b' bs =>
      cases bs with
      | cons _ _ => cases ht
      | nil =>
        injection ht with hbb
        subst hbb
        simp only [GroundTerm.inferType_eq_foldl]
        have htok_rev : (t.subst ρ).tokens.reverse =
            t.tokens.reverse.flatMap (fun
                | .var v => (ρ v).tokens.reverse
                | .const c => [.const c]
                | .app f k => [.app f k]) := by
          rw [GroundTerm.tokens_subst, List.reverse_flatMap]
          exact List.flatMap_congr fun tok _ => by cases tok <;> rfl
        rw [htok_rev]
        have hsub := foldl_typeStep_subst sig t.tokens.reverse (fun v hv =>
          hρ v (List.mem_filterMap.mpr ⟨.var v, List.mem_reverse.mp hv, rfl⟩)) hfold
        rw [hsub]

private theorem atomicFormula_subst_wellTyped {sig : PlanningAlphabet} {a : AtomicFormula}
    {ρ : FoVar → GroundTerm}
    (ha : a.isWellTypedBool sig = true)
    (hρ : ∀ v ∈ a.foVars, sig.baseTypes.contains v.baseType = true →
      (ρ v).WellTyped sig v.baseType) :
    (a.subst ρ).WellTyped sig := by
  simp only [AtomicFact.wellTyped_iff_isWellTypedBool, AtomicFact.isWellTypedBool_eq_match,
    AtomicFormula.subst_eq_mk]
  simp only [AtomicFormula.isWellTypedBool_eq_match] at ha
  cases hf : sig.findPred a.pred with
  | none => rw [hf] at ha; cases ha
  | some pd =>
    rw [hf] at ha
    simp only [Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true] at ha ⊢
    refine ⟨ha.1, fun q hq => ?_⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, List.length_map] at hi
    rw [List.getElem_zip, List.getElem_map] at heq
    subst heq
    have hi_orig : i < (a.args.zip pd.argTypes).length := by simp [hi]
    have hmem_orig :
        (a.args[i]'(by omega), pd.argTypes[i]'(by omega)) ∈ a.args.zip pd.argTypes := by
      rw [List.mem_iff_getElem]
      exact ⟨i, hi_orig, by simp⟩
    have hti : (a.args[i]'(by omega)).inferType sig = some (pd.argTypes[i]'(by omega)) :=
      ha.2 _ hmem_orig
    have ht_mem : a.args[i]'(by omega) ∈ a.args := List.getElem_mem (by omega)
    exact term_subst_wellTyped hti fun v hv => hρ v (List.mem_flatMap.mpr ⟨_, ht_mem, hv⟩)

/-- A valid step of a well-formed rule preserves fact well-typedness on all facts in `S'`. -/
theorem step_preserves_wellTyped {sig : PlanningAlphabet} {r : Rule} {S S' : Config}
    (hsig : sig.WellFormed) (hr : r.WellFormed sig)
    (hS : ∀ f ∈ S, f.WellTyped sig) (hstep : Step sig r S S') :
    ∀ f ∈ S', f.WellTyped sig := by
  have htime_wt : ∀ t : ℕ, (Config.timeFact sig t).WellTyped sig := fun t => by
    simp only [TimestampedFact.wellTyped_iff_atom_wellTyped,
      AtomicFact.wellTyped_iff_isWellTypedBool, AtomicFact.isWellTypedBool_eq_match,
      Config.timeFact_eq_mk]
    rw [PlanningAlphabet.findPred_timePred hsig]
    simp
  cases r with
  | tick =>
    rcases hstep with ⟨t, _, rfl⟩
    intro f hf
    rw [Multiset.mem_add] at hf
    rcases hf with hl | hr_t
    · exact hS f (Multiset.mem_of_le (Multiset.sub_le_self _ _) hl)
    · rw [Multiset.mem_singleton] at hr_t; subst hr_t; exact htime_wt (t + 1)
  | inst ir =>
    rcases hstep with ⟨σ, ⟨hfo, _, hfr, _, _, _⟩, rfl⟩
    intro f hf
    rw [Multiset.mem_add] at hf
    rcases hf with hl | hr_p
    · exact hS f (Multiset.mem_of_le (Multiset.sub_le_self _ _) hl)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hr_p)
      simp only [InstantaneousRule.postcondition_eq_cons_append, List.cons_append, List.mem_cons,
        List.mem_append] at hq
      rcases hq with rfl | hsc | hcr
      · exact htime_wt (σ.time ir.globalTimeVar)
      · have hwf := hr
        simp only [Rule.wellFormed_inst, InstantaneousRule.wellFormed_iff_isWellFormedBool,
          InstantaneousRule.isWellFormedBool_eq_and, Bool.and_eq_true, List.all_eq_true] at hwf
        refine atomicFormula_subst_wellTyped (hwf.1.1.1.1 q hsc).1 fun v hv _ => ?_
        have hv_pre : v ∈ ir.preFoVars :=
          List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨q, List.mem_append_left _ hsc, hv⟩)
        exact (hfo v hv_pre).2
      · have hwf := hr
        simp only [Rule.wellFormed_inst, InstantaneousRule.wellFormed_iff_isWellFormedBool,
          InstantaneousRule.isWellFormedBool_eq_and, Bool.and_eq_true, List.all_eq_true] at hwf
        refine atomicFormula_subst_wellTyped (hwf.1.1.2 q hcr).1.1 fun v hv hbt => ?_
        by_cases hv_pre : v ∈ ir.preFoVars
        · exact (hfo v hv_pre).2
        · have hv_post : v ∈ ir.postFoVars :=
            List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨q, List.mem_append_right _ hcr, hv⟩)
          have hv_fr : v ∈ ir.freshFoVars := List.mem_filter.mpr ⟨hv_post, by simp [hv_pre]⟩
          obtain ⟨g, hg_eq, hg_bt, _⟩ := hfr v hv_fr
          have hbt' : v.baseType ∈ sig.baseTypes := List.contains_iff_mem.mp hbt
          rw [hg_eq]
          simp [GroundTerm.wellTyped_iff_inferType, GroundTerm.inferType_eq_foldl,
            GroundTerm.tokens_gconst,
            GroundTerm.typeStep_some_gconst, hg_bt, hbt']

/-- Replacing `A.initConfig` with a well-typed configuration list `S'` having a unique global time
preserves `IsPPS`. -/
theorem withInitConfig_isPPS {A : PlanningScenario} {S' : List TimestampedFact} {t : ℕ}
    (hPPS : A.IsPPS)
    (hwt : ∀ f ∈ S', f.WellTyped A.alphabet)
    (hgt : Config.HasGlobalTime A.alphabet (S' : Config) t) :
    (A.withInitConfig S').IsPPS := by
  refine ⟨⟨hPPS.1.1, hPPS.1.2.1, hPPS.1.2.2.1, hPPS.1.2.2.2.1, hPPS.1.2.2.2.2.1, hwt, ?_⟩,
    hPPS.2.1, hPPS.2.2⟩
  have hcnt := hgt.1
  rw [Multiset.coe_countP] at hcnt
  have heq : (fun f : TimestampedFact => decide (f.atom.pred = A.alphabet.timePred)) =
      (fun f : TimestampedFact => f.atom.pred == A.alphabet.timePred) := by
    funext f
    exact (Bool.eq_iff_iff.mpr (by simp)).symm
  simpa [PlanningScenario.withInitConfig_eq_mk, heq] using hcnt

/-- A fixed invalid scenario (empty initial configuration, hence lacking a `Time` fact) used as
a safe dummy output when an update witness does not apply. -/
@[expose] def noScenario : PlanningScenario :=
  ⟨⟨[], [], [], [], 0⟩, [], [], [], [], []⟩

/-- `noScenario` is never a progressing planning scenario. -/
theorem not_isPPS_noScenario : ¬ noScenario.IsPPS := by
  intro h
  have hcnt := h.1.2.2.2.2.2.2
  simp [noScenario] at hcnt

/-! ### Executable Canonical Trace Replay and Polynomial-Time Certificate -/

/-- Binary encoding of the trace-replay accumulator state
`Option ((List TimestampedFact × ℕ) × ℕ)`. -/
abbrev encTraceState : Option ((List TimestampedFact × ℕ) × ℕ) ↪ List Bool :=
  encOption (encPair (encPair (encList encTimestampedFact) encUnary) encUnary)

/-- Initial accumulator state for executable trace replay:
`some ((A.initConfig, 0), 0)` when `A` is a valid bounded PPS (and $\eta$-simple with non-critical
initial state when `critOpt = some η`), otherwise `none`. -/
@[expose] def initTraceState (K : ℕ) (critOpt : Option ℕ) (A : PlanningScenario) :
    Option ((List TimestampedFact × ℕ) × ℕ) :=
  let critOk := match critOpt with
    | none => true
    | some η => A.isEtaSimpleBool η && !isCriticalBool η A.alphabet A.critSpec A.initConfig
  if A.isPPSBool && A.isInitBoundedBool K && critOk then
    some ((A.initConfig, 0), 0)
  else none

/-- One step of executable canonical trace replay, capping the total step count at
`(maxTicks + 1) * A.initConfig.length` and the tick count at `maxTicks`. -/
@[expose] def runTraceStep (K maxTicks : ℕ) (critOpt : Option ℕ) (A : PlanningScenario)
    (st : Option ((List TimestampedFact × ℕ) × ℕ)) (sw : StepWitness) :
    Option ((List TimestampedFact × ℕ) × ℕ) :=
  st.elim none fun p =>
    let S := p.1.1
    let ticks := p.1.2
    let steps := p.2
    if decide (steps < (maxTicks + 1) * A.initConfig.length) then
      (execStepCanon K A S sw).elim none fun q =>
        let S' := q.1
        let ticks' := if q.2 then ticks + 1 else ticks
        let critOk := match critOpt with
          | none => true
          | some η => !isCriticalBool η A.alphabet A.critSpec S'
        if decide (ticks' ≤ maxTicks) && critOk then
          some ((S', ticks'), steps + 1)
        else none
    else none

/-- Execute a sequence of `StepWitness`es from `A.initConfig` using `foldl`. -/
@[expose] def runTracePrefix (K maxTicks : ℕ) (critOpt : Option ℕ) (A : PlanningScenario)
    (sws : List StepWitness) : Option ((List TimestampedFact × ℕ) × ℕ) :=
  sws.foldl (runTraceStep K maxTicks critOpt A) (initTraceState K critOpt A)

private theorem computableInPolyTime_initTraceState (K : ℕ) (critOpt : Option ℕ)
    {γ : Type} {encIn : γ ↪ List Bool} {A : γ → PlanningScenario}
    (hA : ComputableInPolyTime A encIn encPlanningScenario) :
    ComputableInPolyTime (fun x => initTraceState K critOpt (A x)) encIn encTraceState := by
  cases critOpt with
  | none =>
    unfold initTraceState encTraceState
    dsimp only
    fun_prop
  | some η =>
    unfold initTraceState encTraceState
    dsimp only
    fun_prop

private theorem computableInPolyTime_runTraceStep (K maxTicks : ℕ) (critOpt : Option ℕ) :
    ComputableInPolyTime
      (fun p : (PlanningScenario × Option ((List TimestampedFact × ℕ) × ℕ)) × StepWitness =>
        runTraceStep K maxTicks critOpt p.1.1 p.1.2 p.2)
      (encPair (encPair encPlanningScenario encTraceState) encStepWitness)
      encTraceState := by
  cases critOpt with
  | none =>
    unfold runTraceStep encTraceState
    dsimp only
    fun_prop
  | some η =>
    unfold runTraceStep encTraceState
    dsimp only
    fun_prop

private def traceStateInv (K maxTicks : ℕ) (A : PlanningScenario) (consumed : List StepWitness)
    (st : Option ((List TimestampedFact × ℕ) × ℕ)) : Prop :=
  match st with
  | none => True
  | some ((S, ticks), steps) =>
      A.IsPPS ∧
      A.IsInitBounded K ∧
      steps = consumed.length ∧
      steps ≤ (maxTicks + 1) * A.initConfig.length ∧
      ticks ≤ maxTicks ∧
      (∃ t0, Config.HasGlobalTime A.alphabet (A.initConfig : Config) t0 ∧
        Config.HasGlobalTime A.alphabet (S : Config) (t0 + ticks)) ∧
      ConfigBitBound A K steps ticks S

private theorem traceStateInv_init (K maxTicks : ℕ) (critOpt : Option ℕ) (A : PlanningScenario) :
    traceStateInv K maxTicks A [] (initTraceState K critOpt A) := by
  unfold initTraceState
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    have hPPS : A.IsPPS := (PlanningScenario.isPPSBool_eq_true_iff A).mp h.1.1
    have hK : A.IsInitBounded K := (PlanningScenario.isInitBoundedBool_eq_true_iff K A).mp h.1.2
    obtain ⟨t0, ht0⟩ := (Config.isValid_ofList_of_validScenario hPPS.1).2
    exact ⟨hPPS, hK, rfl, Nat.zero_le _, Nat.zero_le _, ⟨t0, ht0, by simpa using ht0⟩,
      configBitBound_init hK⟩
  · trivial

private theorem traceStateInv_step (K maxTicks : ℕ) (critOpt : Option ℕ) (A : PlanningScenario)
    (consumed : List StepWitness) (st : Option ((List TimestampedFact × ℕ) × ℕ)) (sw : StepWitness)
    (hinv : traceStateInv K maxTicks A consumed st) :
    traceStateInv K maxTicks A (consumed ++ [sw]) (runTraceStep K maxTicks critOpt A st sw) := by
  cases st with
  | none => simp [runTraceStep, traceStateInv]
  | some p =>
    rcases p with ⟨⟨S, ticks⟩, steps⟩
    rcases hinv with ⟨hPPS, hK, hst_len, hst_le, htk_le, ⟨t0, ht0, hgt⟩, hbd⟩
    unfold runTraceStep
    dsimp only [Option.elim_some]
    by_cases hlt : decide (steps < (maxTicks + 1) * A.initConfig.length) = true
    · simp only [hlt, ↓reduceIte]
      have hlt' : steps < (maxTicks + 1) * A.initConfig.length := decide_eq_true_eq.mp hlt
      cases hex : execStepCanon K A S sw with
      | none => simp [traceStateInv]
      | some q =>
        rcases q with ⟨S', isTick⟩
        dsimp only [Option.elim_some]
        set ticks' := if isTick then ticks + 1 else ticks
        set critOk := match critOpt with
          | none => true
          | some η => !isCriticalBool η A.alphabet A.critSpec S'
        by_cases hok : (decide (ticks' ≤ maxTicks) && critOk) = true
        · simp only [hok, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨r, hr_mem, hstep, hisTick, _⟩ :=
            execStepCanon_sound (fun f hf => hbd.2.1 f (Multiset.mem_coe.mp hf)) hex
          refine ⟨hPPS, hK, by simp [hst_len], by omega, hok.1, ?_, ?_⟩
          · cases r with
            | tick =>
              have htrue : isTick = true := by
                have h1 : (Rule.tick == Rule.tick) = true := beq_self_eq_true _
                exact hisTick.trans h1
              have htks : ticks' = ticks + 1 := by simp [ticks', htrue]
              rw [htks]
              exact ⟨t0, ht0, by
                have := stepTick_hasGlobalTime hgt hstep
                simpa [Nat.add_assoc] using this⟩
            | inst ir =>
              have hfalse : isTick = false := by
                have h1 : (Rule.inst ir == Rule.tick) = false := beq_false_of_ne (by simp)
                exact hisTick.trans h1
              have htks : ticks' = ticks := by simp [ticks', hfalse]
              rw [htks]
              have hir_wf : ir.WellFormed A.alphabet := (hPPS.1.2.1 (.inst ir) hr_mem).1
              exact ⟨t0, ht0, stepInst_hasGlobalTime hir_wf hgt (stepInst_of_canon hstep)⟩
          · simp only [execStepCanon_eq_elim] at hex
            cases hget : A.systemRules[sw.ruleIdx]? with
            | none => rw [hget] at hex; cases hex
            | some r' =>
              rw [hget] at hex
              have hr'_mem : r' ∈ A.systemRules := List.mem_of_getElem? hget
              cases r' with
              | tick =>
                simp only [Option.elim_some, ruleToOption_tick, Option.elim_none,
                  Option.map_eq_some_iff,
                  Prod.mk.injEq] at hex
                obtain ⟨T', htick, hT', htr⟩ := hex
                subst hT'; subst htr
                have htks : ticks' = ticks + 1 := rfl
                rw [htks]
                exact configBitBound_execTickList hbd htick
              | inst ir =>
                simp only [Option.elim_some, ruleToOption_inst, Option.map_eq_some_iff,
                  Prod.mk.injEq] at hex
                obtain ⟨T', hinst, hT', hfl⟩ := hex
                subst hT'; subst hfl
                have htks : ticks' = ticks := rfl
                rw [htks]
                have hir_wf : ir.WellFormed A.alphabet := (hPPS.1.2.1 (.inst ir) hr'_mem).1
                have hir_bal : ir.IsBalanced := (hPPS.2.1 (.inst ir) hr'_mem).1
                exact configBitBound_execInstCanon (Or.inl hr'_mem) hir_bal hir_wf
                  ht0 hgt le_rfl hbd hinst
        · simp [hok, traceStateInv]
    · simp [hlt, traceStateInv]

/-- `runTracePrefix` is computable in polynomial time for any fixed `K`, `maxTicks`, `critOpt`. -/
@[scoped fun_prop]
theorem computableInPolyTime_runTracePrefix (K maxTicks : ℕ) (critOpt : Option ℕ)
    {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → PlanningScenario} {sws : γ → List StepWitness}
    (hA : ComputableInPolyTime A encIn encPlanningScenario)
    (hsws : ComputableInPolyTime sws encIn (encList encStepWitness)) :
    ComputableInPolyTime (fun x => runTracePrefix K maxTicks critOpt (A x) (sws x))
      encIn encTraceState := by
  let Mfn : γ → ℕ := fun x => (encPlanningScenario (A x)).length
  have hM : PolyBounded (fun x => (encIn x).length) Mfn := hA.polyBounded_length
  let Bfn : γ → ℕ := fun x => Mfn x + ((maxTicks + 1) * Mfn x) * Mfn x + maxTicks + 3
  let sizeFn : γ → ℕ := fun x =>
    1 + (2 * (2 * (Mfn x * (2 * ((K + 1) * (128 * Bfn x + 280)) + 1)) + 1 + maxTicks) + 1 +
      (maxTicks + 1) * Mfn x)
  have hB : PolyBounded (fun x => (encIn x).length) Bfn :=
    (((hM.add (((PolyBounded.const (maxTicks + 1)).mul hM).mul hM)).add
      (PolyBounded.const maxTicks)).add (PolyBounded.const 3))
  have hpoly : PolyBounded (fun x => (encIn x).length) sizeFn :=
    (PolyBounded.const 1).add
      ((((PolyBounded.const 2).mul
        ((((PolyBounded.const 2).mul
          (hM.mul (((PolyBounded.const 2).mul
            ((PolyBounded.const (K + 1)).mul
              (((PolyBounded.const 128).mul hB).add (PolyBounded.const 280)))).add
            (PolyBounded.const 1)))).add (PolyBounded.const 1)).add
          (PolyBounded.const maxTicks))).add (PolyBounded.const 1)).add
        ((PolyBounded.const (maxTicks + 1)).mul hM))
  exact (foldlWith_spec
    (encA := encStepWitness) (encL := encList encStepWitness) (encB := encTraceState)
    (encP := encPlanningScenario)
    (par := A) (list := sws) (init := fun x => initTraceState K critOpt (A x))
    (step := runTraceStep K maxTicks critOpt)
    hA hsws (computableInPolyTime_initTraceState K critOpt hA)
    (computableInPolyTime_runTraceStep K maxTicks critOpt)
    (fun x consumed st => traceStateInv K maxTicks (A x) consumed st)
    (fun x => traceStateInv_init K maxTicks critOpt (A x))
    (fun x consumed st sw _ hinv => traceStateInv_step K maxTicks critOpt (A x) consumed st sw hinv)
    hpoly
    (fun x _ st _ hinv => by
      cases st with
      | none => simp [encTraceState, encOption]
      | some p =>
        rcases p with ⟨⟨S, ticks⟩, steps⟩
        rcases hinv with ⟨_, _, _, hst_le, htk_le, _, hbd⟩
        have hS_len := length_encConfig_of_configBitBound hbd
        dsimp only at hS_len
        have hinit_le : (A x).initConfig.length ≤ Mfn x :=
          (length_le_length_encList encTimestampedFact (A x).initConfig).trans
            (encPlanningScenario_initConfig_length_le (A x))
        have hsteps_le : steps ≤ (maxTicks + 1) * Mfn x :=
          hst_le.trans (Nat.mul_le_mul_left _ hinit_le)
        have hB_le : Mfn x + steps * Mfn x + ticks + 3 ≤ Bfn x := by
          have hmul : steps * Mfn x ≤ ((maxTicks + 1) * Mfn x) * Mfn x :=
            Nat.mul_le_mul_right (Mfn x) hsteps_le
          dsimp only [Bfn]
          omega
        have hS_le' : (encList encTimestampedFact S).length ≤
            Mfn x * (2 * ((K + 1) * (128 * Bfn x + 280)) + 1) := by
          refine hS_len.trans (Nat.mul_le_mul_left (Mfn x) ?_)
          have : 128 * (Mfn x + steps * Mfn x + ticks + 3) + 280 ≤ 128 * Bfn x + 280 := by omega
          exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (K + 1) this)) 1
        have henc_st : (encTraceState (some ((S, ticks), steps))).length =
            1 + (2 * (2 * (encList encTimestampedFact S).length + 1 + ticks) + 1 + steps) := by
          change (true :: encPair (encPair (encList encTimestampedFact) encUnary) encUnary
            ((S, ticks), steps)).length = _
          simp only [List.length_cons, length_encPair, encUnary_apply, List.length_replicate]
          omega
        rw [henc_st]
        dsimp only [sizeFn]
        omega)).1

/-! ### Exact Soundness and Completeness of `runTracePrefix` -/

/-- Soundness of `runTracePrefix`: a `some ((S_last, ticks), steps)` result yields a valid
size-bounded `CanonTrace` `τc` agreeing at every prefix `i ≤ sws.length` with
`runTracePrefix K maxTicks critOpt A (sws.take i)`. -/
theorem runTracePrefix_sound {K maxTicks : ℕ} {critOpt : Option ℕ} {A : PlanningScenario}
    {sws : List StepWitness} {S_last : List TimestampedFact} {ticks steps : ℕ}
    (h : runTracePrefix K maxTicks critOpt A sws = some ((S_last, ticks), steps)) :
    A.IsPPS ∧
    A.IsInitBounded K ∧
    (∀ η, critOpt = some η → A.IsEtaSimple η) ∧
    steps = sws.length ∧
    ticks ≤ maxTicks ∧
    ∃ τc : CanonTrace,
      τc.start = A.initConfig ∧
      τc.steps.length = sws.length ∧
      τc.configListAt sws.length = S_last ∧
      τc.IsValid A.alphabet A.systemRules ∧
      τc.toTrace.SatisfiesBound (some K) ∧
      τc.toTrace.tickCount = ticks ∧
      (∀ η, critOpt = some η → τc.toTrace.IsCompliant A.alphabet A.critSpec) ∧
      (∀ i ≤ sws.length, ∃ ticks_i,
        runTracePrefix K maxTicks critOpt A (sws.take i) = some ((τc.configListAt i, ticks_i), i) ∧
        ticks_i ≤ ticks ∧
        Config.globalTime A.alphabet (τc.configListAt i : Config) -
          Config.globalTime A.alphabet (A.initConfig : Config) = ticks_i ∧
        ConfigBitBound A K i ticks_i (τc.configListAt i) ∧
        (∀ f ∈ τc.configListAt i, f.WellTyped A.alphabet) ∧
        (∃ t0, Config.HasGlobalTime A.alphabet (A.initConfig : Config) t0 ∧
          Config.HasGlobalTime A.alphabet (τc.configListAt i : Config) (t0 + ticks_i))) := by
  induction sws using List.reverseRecOn generalizing S_last ticks steps with
  | nil =>
    unfold runTracePrefix initTraceState at h
    simp only [List.foldl_nil] at h
    split_ifs at h with hok
    injection h with hp
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (A.initConfig = S_last ∧ 0 = ticks) ∧ 0 = steps := by
      simpa using hp
    simp only [Bool.and_eq_true] at hok
    have hPPS : A.IsPPS := (PlanningScenario.isPPSBool_eq_true_iff A).mp hok.1.1
    have hK : A.IsInitBounded K := (PlanningScenario.isInitBoundedBool_eq_true_iff K A).mp hok.1.2
    have heta : ∀ η, critOpt = some η → A.IsEtaSimple η ∧
        ¬ IsCritical A.alphabet A.critSpec (A.initConfig : Config) := by
      intro η hη
      subst hη
      have hcrit := hok.2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcrit
      have hηs : A.IsEtaSimple η := (PlanningScenario.isEtaSimpleBool_eq_true_iff η A).mp hcrit.1
      refine ⟨hηs, fun hc => ?_⟩
      have htr := (isCriticalBool_eq_true_iff hPPS.1.2.2.2.1 (fun p hp => (hηs p hp).le)).mpr hc
      rw [htr] at hcrit
      exact Bool.false_ne_true hcrit.2.symm
    obtain ⟨t0, ht0⟩ := (Config.isValid_ofList_of_validScenario hPPS.1).2
    refine ⟨hPPS, hK, fun η hη => (heta η hη).1, rfl, Nat.zero_le _,
      ⟨A.initConfig, []⟩, rfl, rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩
    · intro i hi; cases hi
    · intro S hS
      simp only [CanonTrace.toTrace_eq_mk, Trace.configs_eq_cons_map, List.map_nil,
        List.mem_singleton] at hS
      subst hS
      exact fun f hf => hK f (Multiset.mem_coe.mp hf)
    · intro η hη S hS
      simp only [CanonTrace.toTrace_eq_mk, Trace.configs_eq_cons_map, List.map_nil,
        List.mem_singleton] at hS
      subst hS
      exact (heta η hη).2
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      refine ⟨0, ?_, le_rfl, by simp [CanonTrace.configListAt_eq_getD], configBitBound_init hK,
        hPPS.1.2.2.2.2.2.1, ⟨t0, ht0, by simpa [CanonTrace.configListAt_eq_getD] using ht0⟩⟩
      unfold runTracePrefix initTraceState
      simp [hok, CanonTrace.configListAt_eq_getD]
  | append_singleton sws sw ih =>
    unfold runTracePrefix at h
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases hpre : sws.foldl (runTraceStep K maxTicks critOpt A) (initTraceState K critOpt A) with
    | none => rw [hpre] at h; simp [runTraceStep] at h
    | some p =>
      rcases p with ⟨⟨S_p, ticks_p⟩, steps_p⟩
      rw [hpre] at h
      obtain ⟨hPPS, hK, heta, hlen_p, htk_p, τp, hstart_p, hτlen_p, hlast_p, hval_p, hbd_p,
        htick_p, hcomp_p, hpref_p⟩ := ih hpre
      obtain ⟨ticks_p', hpref_last, _, _, hbd_last, hwt_last, ⟨t0, ht0, hgt_last⟩⟩ :=
        hpref_p sws.length le_rfl
      have htp_eq : S_p = τp.configListAt sws.length ∧ ticks_p = ticks_p' := by
        have h1 : runTracePrefix K maxTicks critOpt A (sws.take sws.length) =
            some ((S_p, ticks_p), steps_p) := by
          simpa [runTracePrefix, List.take_length] using hpre
        rw [hpref_last] at h1
        injection h1 with h2
        exact ⟨congrArg (fun z => z.1.1) h2.symm, congrArg (fun z => z.1.2) h2.symm⟩
      rcases htp_eq with ⟨hSp_eq, htp_eq⟩
      subst htp_eq
      unfold runTraceStep at h
      dsimp only [Option.elim_some] at h
      by_cases hlt : decide (steps_p < (maxTicks + 1) * A.initConfig.length) = true
      · simp only [hlt, ↓reduceIte] at h
        have hlt' : steps_p < (maxTicks + 1) * A.initConfig.length := decide_eq_true_eq.mp hlt
        cases hex : execStepCanon K A S_p sw with
        | none => rw [hex] at h; cases h
        | some q =>
          rcases q with ⟨S', isTick⟩
          rw [hex] at h
          dsimp only [Option.elim_some] at h
          set ticks' := if isTick then ticks_p + 1 else ticks_p
          set critOk := match critOpt with
            | none => true
            | some η => !isCriticalBool η A.alphabet A.critSpec S'
          by_cases hok : (decide (ticks' ≤ maxTicks) && critOk) = true
          · simp only [hok, ↓reduceIte] at h
            injection h with hres
            obtain ⟨⟨hS'_eq, htk_eq⟩, hst_eq⟩ :
                (S' = S_last ∧ ticks' = ticks) ∧ steps_p + 1 = steps := by simpa using hres
            subst hS'_eq; subst htk_eq; subst hst_eq
            have hok_and := Bool.and_eq_true _ _ |>.mp hok
            have htk'_le : ticks' ≤ maxTicks := decide_eq_true_eq.mp hok_and.1
            have hcrit_ok : critOk = true := hok_and.2
            obtain ⟨r, hr_mem, hstep, hisTick, hK'⟩ :=
              execStepCanon_sound (fun f hf => hbd_last.2.1 f (hSp_eq ▸ Multiset.mem_coe.mp hf)) hex
            have hstep_S : StepCanon A.alphabet r (τp.configListAt sws.length) (S' : Config) := by
              rwa [← hSp_eq]
            have hgt_S' : Config.HasGlobalTime A.alphabet (S' : Config) (t0 + ticks') := by
              cases r with
              | tick =>
                have ht : isTick = true := hisTick.trans (beq_self_eq_true _)
                have htks : ticks' = ticks_p + 1 := by simp [ticks', ht]
                rw [htks]
                simpa [Nat.add_assoc] using stepTick_hasGlobalTime hgt_last hstep_S
              | inst ir =>
                have hf : isTick = false := hisTick.trans (beq_false_of_ne (by simp))
                have htks : ticks' = ticks_p := by simp [ticks', hf]
                rw [htks]
                have hir_wf : ir.WellFormed A.alphabet := (hPPS.1.2.1 (.inst ir) hr_mem).1
                exact stepInst_hasGlobalTime hir_wf hgt_last (stepInst_of_canon hstep_S)
            have hwt_S' : ∀ f ∈ S', f.WellTyped A.alphabet := by
              have hwf_r : r.WellFormed A.alphabet := (hPPS.1.2.1 r hr_mem).1
              intro f hf
              exact step_preserves_wellTyped hPPS.1.1 hwf_r
                (fun g hg => hwt_last g (Multiset.mem_coe.mp hg)) (step_of_canon hstep_S) f
                (Multiset.mem_coe.mpr hf)
            have hbd_S' : ConfigBitBound A K (sws.length + 1) ticks' S' := by
              have hbd_Sp : ConfigBitBound A K sws.length ticks_p S_p := by rwa [hSp_eq]
              have hgt_Sp : Config.HasGlobalTime A.alphabet (S_p : Config) (t0 + ticks_p) := by
                rwa [hSp_eq]
              simp only [execStepCanon_eq_elim] at hex
              cases hget : A.systemRules[sw.ruleIdx]? with
              | none => rw [hget] at hex; cases hex
              | some r' =>
                rw [hget] at hex
                have hr'_mem : r' ∈ A.systemRules := List.mem_of_getElem? hget
                cases r' with
                | tick =>
                  simp only [Option.elim_some, ruleToOption_tick, Option.elim_none,
                    Option.map_eq_some_iff, Prod.mk.injEq] at hex
                  obtain ⟨T', htick, hT', htr⟩ := hex
                  subst hT'; subst htr
                  have htks : ticks' = ticks_p + 1 := rfl
                  rw [htks]
                  exact configBitBound_execTickList hbd_Sp htick
                | inst ir =>
                  simp only [Option.elim_some, ruleToOption_inst, Option.map_eq_some_iff,
                    Prod.mk.injEq] at hex
                  obtain ⟨T', hinst, hT', hfl⟩ := hex
                  subst hT'; subst hfl
                  have htks : ticks' = ticks_p := rfl
                  rw [htks]
                  have hir_wf : ir.WellFormed A.alphabet := (hPPS.1.2.1 (.inst ir) hr'_mem).1
                  have hir_bal : ir.IsBalanced := (hPPS.2.1 (.inst ir) hr'_mem).1
                  exact configBitBound_execInstCanon (Or.inl hr'_mem) hir_bal hir_wf
                    ht0 hgt_Sp le_rfl hbd_Sp hinst
            let τc : CanonTrace := ⟨τp.start, τp.steps ++ [⟨r, S'⟩]⟩
            have hcfg_le : ∀ i ≤ sws.length, τc.configListAt i = τp.configListAt i := by
              intro i hi
              simp only [CanonTrace.configListAt_eq_getD]
              cases i with
              | zero => rfl
              | succ j =>
                have hj : j < (τp.steps.map CanonTraceStep.target).length := by
                  simp [hτlen_p]; omega
                simp [τc, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
            have hcfg_last : τc.configListAt (sws.length + 1) = S' := by
              simp only [CanonTrace.configListAt_eq_getD]
              have hlen_m : (τp.steps.map CanonTraceStep.target).length = sws.length := by
                simp [hτlen_p]
              simp [τc, List.getD_eq_getElem?_getD, hlen_m]
            refine ⟨hPPS, hK, heta, by simp [hlen_p], htk'_le, τc, hstart_p, by simp [τc, hτlen_p],
              by simpa using hcfg_last, ?_, ?_, ?_, ?_, ?_⟩
            · intro i hi
              simp only [τc, List.length_append, List.length_singleton] at hi
              by_cases hil : i < τp.steps.length
              · simp only [τc, List.getElem_append_left hil]
                rw [hcfg_le i (by omega)]
                exact hval_p i hil
              · have hieq : i = τp.steps.length := by omega
                subst hieq
                simp only [τc, List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_singleton]
                rw [hcfg_le τp.steps.length (by omega), hτlen_p]
                exact ⟨hr_mem, hstep_S⟩
            · intro S hS
              obtain ⟨i, hi, rfl⟩ := (Trace.mem_configs_iff τc.toTrace S).mp hS
              simp only [CanonTrace.toTrace_eq_mk, τc, List.length_map, List.length_append,
                List.length_singleton] at hi
              rw [CanonTrace.toTrace_configAt]
              by_cases hil : i ≤ sws.length
              · rw [hcfg_le i hil]
                have := hbd_p (τp.toTrace.configAt i) (Trace.configAt_mem_configs _ (by
                  simp [CanonTrace.toTrace_eq_mk, hτlen_p, hil]))
                rwa [CanonTrace.toTrace_configAt] at this
              · have hieq : i = sws.length + 1 := by omega
                subst hieq
                rw [hcfg_last]
                exact hK'
            · simp only [Trace.tickCount_eq_countP] at htick_p ⊢
              simp only [CanonTrace.toTrace_eq_mk] at htick_p
              simp only [CanonTrace.toTrace_eq_mk, τc, List.map_append, List.map_singleton,
                List.countP_append, List.countP_cons, List.countP_nil, htick_p]
              cases r with
              | tick =>
                have ht : isTick = true := hisTick.trans (beq_self_eq_true _)
                simp [ticks', ht]
              | inst ir =>
                have hf : isTick = false := hisTick.trans (beq_false_of_ne (by simp))
                simp [ticks', hf]
            · intro η hη S hS hc
              obtain ⟨i, hi, rfl⟩ := (Trace.mem_configs_iff τc.toTrace S).mp hS
              simp only [CanonTrace.toTrace_eq_mk, τc, List.length_map, List.length_append,
                List.length_singleton] at hi
              rw [CanonTrace.toTrace_configAt] at hc
              by_cases hil : i ≤ sws.length
              · rw [hcfg_le i hil] at hc
                have := hcomp_p η hη (τp.toTrace.configAt i) (Trace.configAt_mem_configs _ (by
                  simp [CanonTrace.toTrace_eq_mk, hτlen_p, hil]))
                rw [CanonTrace.toTrace_configAt] at this
                exact this hc
              · have hieq : i = sws.length + 1 := by omega
                subst hieq
                rw [hcfg_last] at hc
                subst hη
                have hcrit_f : isCriticalBool η A.alphabet A.critSpec S' = false := by
                  simpa [critOk] using hcrit_ok
                have hcrit_t := (isCriticalBool_eq_true_iff hPPS.1.2.2.2.1
                  (fun p hp => (heta η rfl p hp).le)).mpr hc
                rw [hcrit_t] at hcrit_f
                exact Bool.noConfusion hcrit_f
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hil : i ≤ sws.length
              · obtain ⟨tk_i, htk_eq', htk_le', hgt_diff, hbd_i, hwt_i, hgt_i⟩ := hpref_p i hil
                rw [hcfg_le i hil]
                refine ⟨tk_i, ?_, by dsimp only [ticks']; split_ifs <;> omega, hgt_diff,
                  hbd_i, hwt_i, hgt_i⟩
                rw [List.take_append_of_le_length hil]
                exact htk_eq'
              · have hieq : i = sws.length + 1 := by omega
                subst hieq
                rw [hcfg_last]
                refine ⟨ticks', ?_, le_rfl, ?_, hbd_S', hwt_S', ⟨t0, ht0, hgt_S'⟩⟩
                · have htake : (sws ++ [sw]).take (sws.length + 1) = sws ++ [sw] :=
                    List.take_of_length_le (by simp)
                  rw [htake]
                  unfold runTracePrefix
                  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hpre]
                  unfold runTraceStep
                  dsimp only [Option.elim_some]
                  simp only [hlt, ↓reduceIte, hex, Option.elim_some]
                  change (if (decide (ticks' ≤ maxTicks) && critOk) = true then
                    some ((S', ticks'), steps_p + 1) else none) = _
                  simp only [hok, ↓reduceIte, hlen_p]
                · rw [Config.globalTime_eq hgt_S', Config.globalTime_eq ht0]
                  omega
          · simp [hok] at h
      · simp [hlt] at h

/-- Completeness of `runTracePrefix`: every valid size-bounded canonical trace of a PPS (and
compliant when `critOpt = some η`) with `tickCount ≤ maxTicks` is replayed by a bounded
`StepWitness` list `sws` whose intermediate configurations match `τc` as multisets. -/
theorem runTracePrefix_complete {K maxTicks : ℕ} {critOpt : Option ℕ} {A : PlanningScenario}
    (hPPS : A.IsPPS) (hK : A.IsInitBounded K)
    (heta : ∀ η, critOpt = some η → A.IsEtaSimple η)
    {τc : CanonTrace}
    (hstart : τc.start = A.initConfig)
    (hval : τc.IsValid A.alphabet A.systemRules)
    (hbd : τc.toTrace.SatisfiesBound (some K))
    (hticks : τc.toTrace.tickCount ≤ maxTicks)
    (hcomp : ∀ η, critOpt = some η → τc.toTrace.IsCompliant A.alphabet A.critSpec) :
    ∃ sws : List StepWitness,
      sws.length = τc.steps.length ∧
      (∀ (i : ℕ) (hi : i < τc.steps.length) (hi' : i < sws.length),
        let S_i := τc.configListAt i
        let sw := sws[i]
        sw.ruleIdx < A.systemRules.length ∧
        (match (τc.steps[i]).rule with
          | .tick => sw.foIdxs = [] ∧ sw.timeVals = []
          | .inst ir =>
            sw.foIdxs.length = ir.preFoVars.length ∧ sw.timeVals.length = ir.preTimeVars.length) ∧
        (∀ idx ∈ sw.foIdxs, idx < (configSubterms S_i).length) ∧
        (∀ t ∈ sw.timeVals, ∃ f ∈ S_i, t ≤ f.timestamp)) ∧
      (∀ i ≤ τc.steps.length, ∃ S_i ticks_i,
        runTracePrefix K maxTicks critOpt A (sws.take i) = some ((S_i, ticks_i), i) ∧
        (S_i : Config) = (τc.configListAt i : Config) ∧
        ticks_i = (τc.toTrace.steps.take i).countP
          (fun s => match s.rule with | .tick => true | .inst _ => false)) := by
  have hlen_le : τc.steps.length ≤ (maxTicks + 1) * A.initConfig.length := by
    have hinit := Config.isValid_ofList_of_validScenario hPPS.1
    obtain ⟨t0, ht0⟩ := hinit.2
    have hvalid_t := τc.toTrace_isValid hval
    have hstart_t : τc.toTrace.start = (A.initConfig : Config) := by
      simp [CanonTrace.toTrace_eq_mk, hstart]
    rw [← hstart_t] at ht0
    have hm : τc.toTrace.start.card = A.initConfig.length := by rw [hstart_t]; simp
    have hprog := progressing_trace_length_le
      (fun r hr => (hPPS.1.2.1 r hr).1) hPPS.2.1 hvalid_t ht0 hm
    have hmul : (τc.toTrace.tickCount + 1) * A.initConfig.length ≤
        (maxTicks + 1) * A.initConfig.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hcfg : τc.toTrace.steps.length + 1 ≤ (maxTicks + 1) * A.initConfig.length :=
      hprog.trans hmul
    simp only [CanonTrace.toTrace_eq_mk, List.length_map] at hcfg
    omega
  have hpref : ∀ n ≤ τc.steps.length,
      ∃ sws : List StepWitness,
        sws.length = n ∧
        (∀ (i : ℕ) (hi : i < n) (hi' : i < sws.length) (hi_c : i < τc.steps.length),
          let S_i := τc.configListAt i
          let sw := sws[i]
          sw.ruleIdx < A.systemRules.length ∧
          (match (τc.steps[i]).rule with
            | .tick => sw.foIdxs = [] ∧ sw.timeVals = []
            | .inst ir =>
              sw.foIdxs.length = ir.preFoVars.length ∧
              sw.timeVals.length = ir.preTimeVars.length) ∧
          (∀ idx ∈ sw.foIdxs, idx < (configSubterms S_i).length) ∧
          (∀ t ∈ sw.timeVals, ∃ f ∈ S_i, t ≤ f.timestamp)) ∧
        (∀ i ≤ n, ∃ S_i ticks_i,
          runTracePrefix K maxTicks critOpt A (sws.take i) = some ((S_i, ticks_i), i) ∧
          (S_i : Config) = (τc.configListAt i : Config) ∧
          ticks_i = (τc.toTrace.steps.take i).countP
            (fun s => match s.rule with | .tick => true | .inst _ => false)) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨[], rfl, ?_, fun i hi => ?_⟩
      · intro _ hi; cases hi
      · have hi0 : i = 0 := by omega
        subst hi0
        refine ⟨A.initConfig, 0, ?_, by simp [CanonTrace.configListAt_eq_getD, hstart], by simp⟩
        unfold runTracePrefix initTraceState
        simp only [List.take_zero, List.foldl_nil]
        have h1 : A.isPPSBool = true := (PlanningScenario.isPPSBool_eq_true_iff A).mpr hPPS
        have h2 : A.isInitBoundedBool K = true :=
          (PlanningScenario.isInitBoundedBool_eq_true_iff K A).mpr hK
        cases hco : critOpt with
        | none => simp [h1, h2]
        | some η =>
          have hη := heta η hco
          have hnc : ¬ IsCritical A.alphabet A.critSpec (A.initConfig : Config) := by
            have := hcomp η hco τc.toTrace.start (by simp [Trace.configs_eq_cons_map])
            simpa [CanonTrace.toTrace_eq_mk, hstart] using this
          have hcf : isCriticalBool η A.alphabet A.critSpec A.initConfig = false := by
            rw [Bool.eq_false_iff]
            intro ht
            exact hnc ((isCriticalBool_eq_true_iff hPPS.1.2.2.2.1
              (fun p hp => (hη p hp).le)).mp ht)
          simp [h1, h2, (PlanningScenario.isEtaSimpleBool_eq_true_iff η A).mpr hη, hcf]
    | succ k ih =>
      obtain ⟨sws, hsws_len, hsws_bd, hsws_run⟩ := ih (by omega)
      obtain ⟨S_k, ticks_k, hrun_k, hSk_eq, htk_k⟩ := hsws_run k le_rfl
      have hk_lt : k < τc.steps.length := by omega
      obtain ⟨hr_mem, hstep_k⟩ := hval k hk_lt
      have hstep_Sk :
          StepCanon A.alphabet (τc.steps[k]).rule S_k ((τc.steps[k]).target : Config) := by
        cases hrl : (τc.steps[k]).rule with
        | tick =>
          rw [hrl] at hstep_k
          change StepTick A.alphabet (S_k : Config) _
          rwa [hSk_eq]
        | inst ir =>
          rw [hrl] at hstep_k
          exact (stepInstCanon_congr_list hSk_eq).mpr hstep_k
      have hT_bd : Config.BoundedSize K ((τc.steps[k]).target : Config) := by
        have hcfg_k1 : τc.toTrace.configAt (k + 1) = ((τc.steps[k]).target : Config) := by
          rw [Trace.configAt_succ _ (by simp [CanonTrace.toTrace_eq_mk, hk_lt])]
          simp [CanonTrace.toTrace_eq_mk]
        have := hbd _ (Trace.configAt_mem_configs _ (by simp [CanonTrace.toTrace_eq_mk]; omega))
        rwa [hcfg_k1] at this
      obtain ⟨sw, S_next, hrule_lt, hsw_lens, hfo_lt, htm_le, hexec, hSnext_eq⟩ :=
        execStepCanon_complete hr_mem (fun ir hir => (hPPS.1.2.1 (.inst ir) hir).1) hstep_Sk hT_bd
      have hsw_lens' :
          match (τc.steps[k]).rule with
          | .tick => sw.foIdxs = [] ∧ sw.timeVals = []
          | .inst ir =>
            sw.foIdxs.length = ir.preFoVars.length ∧
              sw.timeVals.length = ir.preTimeVars.length := by
        revert hr_mem hstep_Sk hsw_lens
        cases (τc.steps[k]).rule <;> exact fun _ _ h => h
      have hsub_len_eq :
          (configSubterms S_k).length = (configSubterms (τc.configListAt k)).length := by
        have hperm : S_k.Perm (τc.configListAt k) := Multiset.coe_eq_coe.mp hSk_eq
        simp only [configSubterms_eq_flatMap]
        rw [flatMap_eq_flatten_map, flatMap_eq_flatten_map]
        exact (hperm.map TimestampedFact.subterms).flatten.length_eq
      have hfo_lt' : ∀ idx ∈ sw.foIdxs, idx < (configSubterms (τc.configListAt k)).length :=
        fun idx hidx => hsub_len_eq ▸ hfo_lt idx hidx
      have htm_le' : ∀ t ∈ sw.timeVals, ∃ f ∈ τc.configListAt k, t ≤ f.timestamp := by
        intro t ht
        obtain ⟨f, hf, hle⟩ := htm_le t ht
        exact ⟨f, Multiset.mem_coe.mp (hSk_eq ▸ Multiset.mem_coe.mpr hf), hle⟩
      have hcfg_succ : τc.configListAt (k + 1) = (τc.steps[k]).target := by
        simp only [CanonTrace.configListAt_eq_getD]
        simp [List.getD_eq_getElem?_getD, hk_lt]
      have htk_succ : (τc.toTrace.steps.take (k + 1)).countP
          (fun s => match s.rule with | .tick => true | .inst _ => false) =
          if (τc.steps[k]).rule == .tick then ticks_k + 1 else ticks_k := by
        have hk_to : k < τc.toTrace.steps.length := by simp [CanonTrace.toTrace_eq_mk, hk_lt]
        rw [List.take_succ_eq_append_getElem hk_to, List.countP_append, List.countP_cons,
          List.countP_nil, ← htk_k]
        simp only [CanonTrace.toTrace_eq_mk, List.getElem_map]
        cases (τc.steps[k]).rule <;> simp
      have htk_le_max :
          (if (τc.steps[k]).rule == .tick then ticks_k + 1 else ticks_k) ≤ maxTicks := by
        rw [← htk_succ]
        have h1 : (τc.toTrace.steps.take (k + 1)).countP
            (fun s => match s.rule with | .tick => true | .inst _ => false) ≤
            τc.toTrace.tickCount := by
          simp only [Trace.tickCount_eq_countP]
          have hsp := (List.take_append_drop (k + 1) τc.toTrace.steps).symm
          conv_rhs => rw [hsp, List.countP_append]
          exact Nat.le_add_right _ _
        exact h1.trans hticks
      have hcrit_ok : (match critOpt with
          | none => true
          | some η => !isCriticalBool η A.alphabet A.critSpec S_next) = true := by
        cases critOpt with
        | none => rfl
        | some η =>
          have hη := heta η rfl
          have hnc : ¬ IsCritical A.alphabet A.critSpec (S_next : Config) := by
            rw [hSnext_eq, ← hcfg_succ, ← CanonTrace.toTrace_configAt]
            exact hcomp η rfl _
              (Trace.configAt_mem_configs _ (by simp [CanonTrace.toTrace_eq_mk]; omega))
          have hcf : isCriticalBool η A.alphabet A.critSpec S_next = false := by
            rw [Bool.eq_false_iff]
            intro ht
            exact hnc ((isCriticalBool_eq_true_iff hPPS.1.2.2.2.1
              (fun p hp => (hη p hp).le)).mp ht)
          simp [hcf]
      refine ⟨sws ++ [sw], by simp [hsws_len], ?_, ?_⟩
      · intro i hi hi' hi_c
        by_cases hik : i < k
        · have hget : (sws ++ [sw])[i] = sws[i]'(by omega) :=
            List.getElem_append_left (by omega)
          simpa [hget] using hsws_bd i hik (by omega) hi_c
        · have hik_eq : i = k := by omega
          subst i
          have hget : (sws ++ [sw])[k] = sw := by
            simp [List.getElem_append_right (le_of_eq hsws_len), hsws_len]
          rw [hget]
          exact ⟨hrule_lt, hsw_lens', hfo_lt', htm_le'⟩
      · intro i hi
        by_cases hik : i ≤ k
        · rw [List.take_append_of_le_length (by omega)]
          exact hsws_run i hik
        · have hik_eq : i = k + 1 := by omega
          subst hik_eq
          have htake : (sws ++ [sw]).take (k + 1) = sws ++ [sw] :=
            List.take_of_length_le (by simp [hsws_len])
          refine ⟨S_next, if (τc.steps[k]).rule == .tick then ticks_k + 1 else ticks_k, ?_,
            by rw [hSnext_eq, hcfg_succ], htk_succ.symm⟩
          rw [htake]
          unfold runTracePrefix
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hrun_k' :
              sws.foldl (runTraceStep K maxTicks critOpt A) (initTraceState K critOpt A) =
                some ((S_k, ticks_k), k) := by
            simpa [runTracePrefix, List.take_of_length_le (le_of_eq hsws_len)] using hrun_k
          rw [hrun_k']
          unfold runTraceStep
          dsimp only [Option.elim_some]
          have hlt' : decide (k < (maxTicks + 1) * A.initConfig.length) = true :=
            decide_eq_true (by omega)
          rw [hlt']
          simp only [↓reduceIte, hexec, Option.elim_some, decide_eq_true htk_le_max, hcrit_ok,
            Bool.and_self]
  obtain ⟨sws, hlen, hbd_s, hrun_s⟩ := hpref τc.steps.length le_rfl
  exact ⟨sws, hlen, fun i hi hi' => hbd_s i hi hi' hi, hrun_s⟩

end Papers.arxiv_2401_05585
