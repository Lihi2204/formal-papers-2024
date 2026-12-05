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

public import Papers.arxiv_2401_05585.TraceReplay
public import CslibFrontier.Computability.Complexity.Classes.PH

import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Polynomial-Hierarchy Upper Bound for Time-Bounded Resilience

Proves Theorem `thm:upper-bound` and the companion remark at `main.tex:595-597` of
*Technical Report: Time-Bounded Resilience* (`arXiv:2401.05585`):

* For fixed $\eta, K, n, a, b \in \mathbb{N}$, the $(n, a, b)$-resilience problem for
  $\eta$-simple progressing planning scenarios with facts of size at most $K$ belongs to
  $\Sigma^\mathrm{P}_{2n+1}$.
* Without assuming $\eta$-simplicity, the $(n, a, b)$-resilience problem for progressing planning
  scenarios with facts of size at most $K$ belongs to $\Sigma^\mathrm{P}_{2n+2}$.

## Main definitions

* `Papers.arxiv_2401_05585.traceWitnessPoly`, `Papers.arxiv_2401_05585.auxWitnessPoly`:
  explicit polynomial witness-length bounds in `(encPlanningScenario A).length`.
* `Papers.arxiv_2401_05585.checkTrace0`, `Papers.arxiv_2401_05585.checkNonCritWitness`,
  `Papers.arxiv_2401_05585.applyUpdateAt`: polynomial-time base-trace, criticality-counterexample,
  and update-transition verifiers.

## Main results

* `Papers.arxiv_2401_05585.resilienceProblem_mem_SigmaP` (**Theorem `thm:upper-bound`**):
  `ResilienceProblem η K n a b ∈ Cslib.Complexity.SigmaP (2 * n + 1) encPlanningScenario`.
* `Papers.arxiv_2401_05585.unboundedSimpleResilienceProblem_mem_SigmaP`
  (**Remark `main.tex:595-597`**):
  `UnboundedSimpleResilienceProblem K n a b ∈ Cslib.Complexity.SigmaP (2 * n + 2)
  encPlanningScenario`.
-/

public section

namespace Papers.arxiv_2401_05585

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial Witness-Size Bounds -/

private theorem groundTerm_subterms_length_le_size :
    ∀ t : GroundTerm, t.subterms.length ≤ t.size
  | .gconst _ => by simp [GroundTerm.subterms, GroundTerm.size, GroundTerm.tokens]
  | .const _ => by simp [GroundTerm.subterms, GroundTerm.size, GroundTerm.tokens]
  | .app fn args => by
    simp only [GroundTerm.subterms, GroundTerm.subtermsList_eq_flatMap, GroundTerm.size,
      GroundTerm.tokens_app, List.length_cons, List.length_flatMap]
    have hle : (args.map fun a => a.subterms.length).sum ≤
        (args.map fun a => a.tokens.length).sum := by
      have haux : ∀ l : List GroundTerm,
          (∀ a ∈ l, a.subterms.length ≤ a.size) →
          (l.map fun a => a.subterms.length).sum ≤ (l.map fun a => a.tokens.length).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro h
          have hx := h x List.mem_cons_self
          have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
          simp only [List.map_cons, List.sum_cons]
          have hsz : x.size = x.tokens.length := rfl
          omega
      refine haux args fun a ha => ?_
      have _hlt : a.size < (GroundTerm.app fn args).size := by
        simp only [GroundTerm.size_eq_length_tokens, GroundTerm.tokens_app, List.length_cons,
          List.length_flatMap]
        have hle' : a.tokens.length ≤ (args.map fun u => u.tokens.length).sum := by
          induction args with
          | nil => cases ha
          | cons e es ih =>
            rcases List.mem_cons.mp ha with rfl | h'
            · simp
            · have := ih h'; simp; omega
        omega
      exact groundTerm_subterms_length_le_size a
    omega

private theorem configSubterms_length_le {K : ℕ} {S : List TimestampedFact}
    (hK : ∀ f ∈ S, f.size ≤ K) : (configSubterms S).length ≤ S.length * K := by
  simp only [configSubterms_eq_flatMap]
  induction S with
  | nil => simp
  | cons f fs ih =>
    have hf := hK f List.mem_cons_self
    have hfs := ih fun g hg => hK g (List.mem_cons_of_mem _ hg)
    have hf_sub : f.subterms.length ≤ f.size := by
      simp only [TimestampedFact.subterms_eq_atom_subterms, AtomicFact.subterms_eq_flatMap,
        TimestampedFact.size_eq_atom_size, AtomicFact.size_eq_succ_sum]
      rw [List.length_flatMap]
      have hsum : (f.atom.args.map fun a => a.subterms.length).sum ≤
          (f.atom.args.map GroundTerm.size).sum := by
        induction f.atom.args with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, List.sum_cons]
          have := groundTerm_subterms_length_le_size a
          omega
      omega
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith

private theorem length_encList_nat_le {B : ℕ} {l : List ℕ}
    (hl : ∀ x ∈ l, (encNat x).length ≤ B) :
    (encList encNat l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

private theorem length_encList_elem_le' {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | h'
    · omega
    · have := ih h'; omega

private theorem foVars_length_le_encList {l : List TimestampedFormula} :
    (l.flatMap fun f => f.atom.foVars).length ≤ (encList encTimestampedFormula l).length := by
  induction l with
  | nil => simp
  | cons u us ih =>
    have hu : u.atom.foVars.length ≤ (encTimestampedFormula u).length := by
      have hargs : ∀ ts : List Term,
          (ts.flatMap Term.foVars).length ≤ (encList encTerm ts).length := by
        intro ts
        induction ts with
        | nil => simp
        | cons t0 ts0 iht =>
          have ht0 : t0.foVars.length ≤ (encTerm t0).length :=
            (List.length_filterMap_le ..).trans (length_le_length_encList encTermToken t0.tokens)
          simp only [List.flatMap_cons, List.length_append, encList_cons, length_frame]
          omega
      exact (hargs u.atom.args).trans
        ((encAtomicFormula_args_length_le u.atom).trans (encTimestampedFormula_atom_length_le u))
    simp only [List.flatMap_cons, List.length_append, encList_cons, length_frame]
    omega

private theorem preFoVars_length_le_encIR (r : InstantaneousRule) :
    r.preFoVars.length ≤ (encInstantaneousRule r).length := by
  have h1 : r.preFoVars.length ≤
      ((r.sideCond ++ r.consumed).flatMap fun f => f.atom.foVars).length :=
    List.Sublist.length_le (List.pwFilter_sublist _)
  have h2 := foVars_length_le_encList (l := r.sideCond)
  have h3 := foVars_length_le_encList (l := r.consumed)
  have h4 : (encList encTimestampedFormula r.sideCond).length +
      (encList encTimestampedFormula r.consumed).length ≤ (encInstantaneousRule r).length := by
    simp only [encInstantaneousRule_apply, encInstantaneousRuleFields, length_encPair]
    omega
  simp only [List.flatMap_append, List.length_append] at h1
  omega

private theorem preTimeVars_length_le_encIR (r : InstantaneousRule) :
    r.preTimeVars.length ≤ (encInstantaneousRule r).length := by
  have h1 : r.preTimeVars.length ≤ 1 + r.sideCond.length + r.consumed.length := by
    have hsub : r.preTimeVars.length ≤
        (r.globalTimeVar :: (r.sideCond ++ r.consumed).map TimestampedFormula.timeVar).length :=
      List.Sublist.length_le (List.pwFilter_sublist _)
    simp only [List.length_cons, List.length_map, List.length_append] at hsub
    omega
  have h2 := length_le_length_encList encTimestampedFormula r.sideCond
  have h3 := length_le_length_encList encTimestampedFormula r.consumed
  have h4 : 1 + (encList encTimestampedFormula r.sideCond).length +
      (encList encTimestampedFormula r.consumed).length ≤ (encInstantaneousRule r).length := by
    simp only [encInstantaneousRule_apply, encInstantaneousRuleFields, length_encPair]
    omega
  omega

private theorem configSpec_vars_length_le (p : ConfigSpec) :
    p.foVars.length ≤ (encConfigSpec p).length ∧ p.timeVars.length ≤ (encConfigSpec p).length := by
  have hfacts : (encList encTimestampedFormula p.facts).length ≤ (encConfigSpec p).length := by
    simp only [encConfigSpec_apply, encConfigSpecFields, length_encPair]
    omega
  refine ⟨?_, ?_⟩
  · exact (List.Sublist.length_le (List.pwFilter_sublist _)).trans
      (foVars_length_le_encList.trans hfacts)
  · have h1 : p.timeVars.length ≤ p.facts.length := by
      have hsub : p.timeVars.length ≤ (p.facts.map TimestampedFormula.timeVar).length :=
        List.Sublist.length_le (List.pwFilter_sublist _)
      simpa using hsub
    exact h1.trans ((length_le_length_encList encTimestampedFormula p.facts).trans hfacts)

private theorem timestamp_bitLen_of_configBitBound {A : PlanningScenario} {K steps ticks : ℕ}
    {S : List TimestampedFact} (hbd : ConfigBitBound A K steps ticks S) {f : TimestampedFact}
    (hf : f ∈ S) :
    (encNat f.timestamp).length ≤ (encPlanningScenario A).length + ticks + 2 := by
  set M := (encPlanningScenario A).length
  have hmaxTs_len :
      (encNat ((A.initConfig.map TimestampedFact.timestamp).foldl max 0)).length ≤ M := by
    have hfold : ∀ (u : List ℕ) (init : ℕ),
        (encNat init).length ≤ M → (∀ x ∈ u, (encNat x).length ≤ M) →
        (encNat (u.foldl max init)).length ≤ M := by
      intro u
      induction u with
      | nil => intro init hi _; exact hi
      | cons x xs ih =>
        intro init hi hxs
        simp only [List.foldl_cons]
        apply ih
        · rcases le_total init x with hle | hle
          · rw [max_eq_right hle]; exact hxs x List.mem_cons_self
          · rw [max_eq_left hle]; exact hi
        · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    exact hfold _ 0 (by simp [encNat_apply]) fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact (encTimestampedFact_timestamp_length_le g).trans
        ((length_encList_elem_le' encTimestampedFact hg).trans
          (encPlanningScenario_initConfig_length_le A))
  have hmaxOff_len :
      (encNat (((A.systemRules.flatMap fun
          | .tick => []
          | .inst r => r.created.map TimestampedFormula.offset) ++
        (A.updateRules.flatMap fun r => r.created.map TimestampedFormula.offset)).foldl max
          0)).length ≤ M := by
    have hfold : ∀ (u : List ℕ) (init : ℕ),
        (encNat init).length ≤ M → (∀ x ∈ u, (encNat x).length ≤ M) →
        (encNat (u.foldl max init)).length ≤ M := by
      intro u
      induction u with
      | nil => intro init hi _; exact hi
      | cons x xs ih =>
        intro init hi hxs
        simp only [List.foldl_cons]
        apply ih
        · rcases le_total init x with hle | hle
          · rw [max_eq_right hle]; exact hxs x List.mem_cons_self
          · rw [max_eq_left hle]; exact hi
        · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    refine hfold _ 0 (by simp [encNat_apply]) fun x hx => ?_
    rcases List.mem_append.mp hx with hsys | hupd
    · obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hsys
      cases r with
      | tick => cases hxr
      | inst ir =>
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxr
        have hir_le : (encInstantaneousRule ir).length ≤ (encRule (.inst ir)).length := by
          change (encInstantaneousRule ir).length ≤
            (encOption encInstantaneousRule (ruleToOption (.inst ir))).length
          simp [ruleToOption_inst, encOption]
        exact (encTimestampedFormula_offset_length_le q).trans
          ((length_encList_elem_le' encTimestampedFormula hq).trans
            ((encInstantaneousRule_created_length_le ir).trans
              (hir_le.trans
                ((length_encList_elem_le' encRule hr).trans
                  (encPlanningScenario_systemRules_length_le A)))))
    · obtain ⟨ir, hir, hxr⟩ := List.mem_flatMap.mp hupd
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxr
      exact (encTimestampedFormula_offset_length_le q).trans
        ((length_encList_elem_le' encTimestampedFormula hq).trans
          ((encInstantaneousRule_created_length_le ir).trans
            ((length_encList_elem_le' encInstantaneousRule hir).trans
              (encPlanningScenario_updateRules_length_le A))))
  have h1 := length_encNat_mono (hbd.2.2.2.1 f hf)
  have h2 := length_encNat_add_le
    ((A.initConfig.map TimestampedFact.timestamp).foldl max 0 + ticks)
    (((A.systemRules.flatMap fun
        | .tick => []
        | .inst r => r.created.map TimestampedFormula.offset) ++
      (A.updateRules.flatMap fun r => r.created.map TimestampedFormula.offset)).foldl max 0)
  have h12 := h1.trans h2
  have h3 := length_encNat_add_le
    ((A.initConfig.map TimestampedFact.timestamp).foldl max 0) ticks
  have h4 := length_encNat_le_self ticks
  dsimp only [M] at hmaxTs_len hmaxOff_len
  omega

private theorem length_encStepWitness_le {A : PlanningScenario} {K maxTicks steps ticks : ℕ}
    {S : List TimestampedFact} {sw : StepWitness}
    (hbd : ConfigBitBound A K steps ticks S) (htk : ticks ≤ maxTicks)
    (hidx : sw.ruleIdx ≤ (encPlanningScenario A).length)
    (hfoLen : sw.foIdxs.length ≤ (encPlanningScenario A).length)
    (htmLen : sw.timeVals.length ≤ (encPlanningScenario A).length)
    (hfoLt : ∀ idx ∈ sw.foIdxs, idx < (configSubterms S).length)
    (htmLe : ∀ t ∈ sw.timeVals, ∃ f ∈ S, t ≤ f.timestamp) :
    let M := (encPlanningScenario A).length
    (encStepWitness sw).length ≤
      2 * M + 2 + (2 * (M * (2 * (M * K) + 1)) + 1) + M * (2 * (M + maxTicks + 2) + 1) := by
  intro M
  have hS_len : S.length ≤ M := by
    rw [hbd.1]
    exact (length_le_length_encList encTimestampedFact A.initConfig).trans
      (encPlanningScenario_initConfig_length_le A)
  have hsub_len : (configSubterms S).length ≤ M * K :=
    (configSubterms_length_le hbd.2.1).trans (Nat.mul_le_mul_right K hS_len)
  have h1 : (encNat sw.ruleIdx).length ≤ M := (length_encNat_le_self _).trans hidx
  have h2 : (encList encNat sw.foIdxs).length ≤ M * (2 * (M * K) + 1) :=
    (length_encList_nat_le fun idx h =>
      (length_encNat_le_self idx).trans ((Nat.le_of_lt (hfoLt idx h)).trans hsub_len)).trans
      (Nat.mul_le_mul_right _ hfoLen)
  have h3 : (encList encNat sw.timeVals).length ≤ M * (2 * (M + maxTicks + 2) + 1) :=
    (length_encList_nat_le fun t ht => by
      obtain ⟨f, hf, hle⟩ := htmLe t ht
      exact (length_encNat_mono hle).trans
        ((timestamp_bitLen_of_configBitBound hbd hf).trans (by omega))).trans
      (Nat.mul_le_mul_right _ htmLen)
  simp only [encStepWitness_apply, encStepWitnessFields, length_encPair]
  omega

private theorem length_encSpecWitness_le {A : PlanningScenario} {K maxTicks steps ticks : ℕ}
    {S : List TimestampedFact} {sw : SpecWitness}
    (hbd : ConfigBitBound A K steps ticks S) (htk : ticks ≤ maxTicks)
    (hidx : sw.specIdx ≤ (encPlanningScenario A).length)
    (hfoLen : sw.foIdxs.length ≤ (encPlanningScenario A).length)
    (htmLen : sw.timeVals.length ≤ (encPlanningScenario A).length)
    (hfoLt : ∀ idx ∈ sw.foIdxs, idx < (configSubterms S).length)
    (htmLe : ∀ t ∈ sw.timeVals, ∃ f ∈ S, t ≤ f.timestamp) :
    let M := (encPlanningScenario A).length
    (encSpecWitness sw).length ≤
      2 * M + 2 + (2 * (M * (2 * (M * K) + 1)) + 1) + M * (2 * (M + maxTicks + 2) + 1) := by
  intro M
  have hS_len : S.length ≤ M := by
    rw [hbd.1]
    exact (length_le_length_encList encTimestampedFact A.initConfig).trans
      (encPlanningScenario_initConfig_length_le A)
  have hsub_len : (configSubterms S).length ≤ M * K :=
    (configSubterms_length_le hbd.2.1).trans (Nat.mul_le_mul_right K hS_len)
  have h1 : (encNat sw.specIdx).length ≤ M := (length_encNat_le_self _).trans hidx
  have h2 : (encList encNat sw.foIdxs).length ≤ M * (2 * (M * K) + 1) :=
    (length_encList_nat_le fun idx h =>
      (length_encNat_le_self idx).trans ((Nat.le_of_lt (hfoLt idx h)).trans hsub_len)).trans
      (Nat.mul_le_mul_right _ hfoLen)
  have h3 : (encList encNat sw.timeVals).length ≤ M * (2 * (M + maxTicks + 2) + 1) :=
    (length_encList_nat_le fun t ht => by
      obtain ⟨f, hf, hle⟩ := htmLe t ht
      exact (length_encNat_mono hle).trans
        ((timestamp_bitLen_of_configBitBound hbd hf).trans (by omega))).trans
      (Nat.mul_le_mul_right _ htmLen)
  simp only [encSpecWitness_apply, encSpecWitnessFields, length_encPair]
  omega

/-- Polynomial bound for framed `TraceWitness` bitstrings. -/
@[expose] noncomputable def traceWitnessPoly (K a b : ℕ) : Polynomial ℕ :=
  let stepP : Polynomial ℕ :=
    Polynomial.C (4 * K + 4) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (a + b) + 12) * Polynomial.X + Polynomial.C 4
  Polynomial.C (8 * (a + b + 1)) * Polynomial.X * stepP +
    Polynomial.C (4 * (a + b + 1)) * Polynomial.X +
    Polynomial.C 4 * stepP + Polynomial.C 8

/-- Polynomial bound for framed `UpdateWitness` and `NonCritWitness` bitstrings. -/
@[expose] noncomputable def auxWitnessPoly (K a b : ℕ) : Polynomial ℕ :=
  let stepP : Polynomial ℕ :=
    Polynomial.C (4 * K + 4) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (a + b) + 12) * Polynomial.X + Polynomial.C 4
  Polynomial.C (4 * (a + b + 1)) * Polynomial.X + Polynomial.C 2 * stepP + Polynomial.C 8

private theorem stepBound_le_stepP (K maxTicks M : ℕ) :
    2 * M + 2 + (2 * (M * (2 * (M * K) + 1)) + 1) + M * (2 * (M + maxTicks + 2) + 1) ≤
      (4 * K + 4) * M ^ 2 + (2 * maxTicks + 12) * M + 4 := by
  have h1 : 2 * (M * (2 * (M * K) + 1)) = 4 * K * M ^ 2 + 2 * M := by ring
  have h2 : M * (2 * (M + maxTicks + 2) + 1) = 2 * M ^ 2 + (2 * maxTicks + 5) * M := by ring
  nlinarith

/-! ### Executable Base-Trace, Criticality-Counterexample, and Update Verifiers -/

/-- Verify that a `TraceWitness` encodes a valid `(0, a, b)`-resilient canonical trace of `A`
(checking $\eta$-simple non-criticality along the trace when `critOpt = some η`). -/
@[expose] def checkTrace0 (K a b : ℕ) (critOpt : Option ℕ) (A : PlanningScenario)
    (tw : TraceWitness) : Bool :=
  (runTracePrefix K (a + b) critOpt A tw.steps).elim false fun p =>
    checkSpecWitness A.alphabet A.goalSpec p.1.1 tw.goal

/-- Verify that a `NonCritWitness` fails to witness criticality along `tw` (used when
`critOpt = none` for the $\Sigma^\mathrm{P}_{2n+2}$ remark at `main.tex:595-597`). -/
@[expose] def checkNonCritWitness (K a b : ℕ) (A : PlanningScenario)
    (tw : TraceWitness) (cw : NonCritWitness) : Bool :=
  (capBinaryToUnary tw.steps.length cw.stepIdx).elim true fun idx =>
    (runTracePrefix K (a + b) none A (tw.steps.take idx)).elim true fun p =>
      !checkSpecWitness A.alphabet A.critSpec p.1.1 cw.crit

/-- Apply an update witness `uw` at tick offset `d` along trace `tw`: returns
`some (A.withInitConfig S')` if `uw` names a valid step index `i ≤ tw.steps.length` with tick
count `d`, a valid update rule `r ∈ A.updateRules`, and a valid $K$-bounded canonical update step
`S_i →_r S'`, and returns `none` otherwise. -/
@[expose] def applyUpdateAt (K a b d : ℕ) (critOpt : Option ℕ)
    (x : (PlanningScenario × List Bool) × List Bool) : Option PlanningScenario :=
  let A := x.1.1
  let tw := decodeFramed decoderTraceWitness x.1.2
  let uw := decodeFramed decoderUpdateWitness x.2
  (capBinaryToUnary tw.steps.length uw.stepIdx).elim none fun idx =>
    (runTracePrefix K (a + b) critOpt A (tw.steps.take idx)).elim none fun p =>
      if p.1.2 == d then
        (A.updateRules[uw.step.ruleIdx]?).elim none fun r =>
          (execInstCanon K A.alphabet r p.1.1 uw.step.foIdxs uw.step.timeVals).map fun S' =>
            A.withInitConfig S'
      else none

private theorem computableInPolyTime_withInitConfig {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → PlanningScenario} {S : γ → List TimestampedFact}
    (hA : ComputableInPolyTime A encIn encPlanningScenario)
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact)) :
    ComputableInPolyTime (fun x => (A x).withInitConfig (S x)) encIn encPlanningScenario := by
  simp only [PlanningScenario.withInitConfig_eq_mk]
  fun_prop

private theorem computableInPolyTime_checkTrace0 (K a b : ℕ) (critOpt : Option ℕ) :
    ComputableInPolyTime
      (fun x : PlanningScenario × List Bool =>
        checkTrace0 K a b critOpt x.1 (decodeFramed decoderTraceWitness x.2))
      (encPair encPlanningScenario encBits) encBool := by
  unfold checkTrace0
  have hrun : ComputableInPolyTime
      (fun x : PlanningScenario × List Bool =>
        runTracePrefix K (a + b) critOpt x.1 (decodeFramed decoderTraceWitness x.2).steps)
      (encPair encPlanningScenario encBits) encTraceState :=
    computableInPolyTime_runTracePrefix K (a + b) critOpt (by fun_prop) (by fun_prop)
  exact optionElimWithInput hrun (const false) (by fun_prop)

private theorem computableInPolyTime_checkNonCritWitness (K a b : ℕ) :
    ComputableInPolyTime
      (fun x : (PlanningScenario × List Bool) × List Bool =>
        checkNonCritWitness K a b x.1.1
          (decodeFramed decoderTraceWitness x.1.2)
          (decodeFramed decoderNonCritWitness x.2))
      (encPair (encPair encPlanningScenario encBits) encBits) encBool := by
  unfold checkNonCritWitness
  have hcap : ComputableInPolyTime
      (fun x : (PlanningScenario × List Bool) × List Bool =>
        capBinaryToUnary (decodeFramed decoderTraceWitness x.1.2).steps.length
          (decodeFramed decoderNonCritWitness x.2).stepIdx)
      (encPair (encPair encPlanningScenario encBits) encBits) (encOption encUnary) :=
    computableInPolyTime_capBinaryToUnary.comp
      ((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
        (by fun_prop : ComputableInPolyTime _ _ encNat))
  refine optionElimWithInput hcap (const true) ?_
  have htake : ComputableInPolyTime
      (fun p : ((PlanningScenario × List Bool) × List Bool) × ℕ =>
        (decodeFramed decoderTraceWitness p.1.1.2).steps.take p.2)
      (encPair (encPair (encPair encPlanningScenario encBits) encBits) encUnary)
      (encList encStepWitness) :=
    listTakeWithInput (by fun_prop) (snd _ _)
  have hrun : ComputableInPolyTime
      (fun p : ((PlanningScenario × List Bool) × List Bool) × ℕ =>
        runTracePrefix K (a + b) none p.1.1.1
          ((decodeFramed decoderTraceWitness p.1.1.2).steps.take p.2))
      (encPair (encPair (encPair encPlanningScenario encBits) encBits) encUnary)
      encTraceState :=
    computableInPolyTime_runTracePrefix K (a + b) none (by fun_prop) htake
  exact optionElimWithInput hrun (const true) (by fun_prop)

private theorem computableInPolyTime_applyUpdateAt (K a b d : ℕ) (critOpt : Option ℕ) :
    ComputableInPolyTime (applyUpdateAt K a b d critOpt)
      (encPair (encPair encPlanningScenario encBits) encBits)
      (encOption encPlanningScenario) := by
  unfold applyUpdateAt
  have hcap : ComputableInPolyTime
      (fun x : (PlanningScenario × List Bool) × List Bool =>
        capBinaryToUnary (decodeFramed decoderTraceWitness x.1.2).steps.length
          (decodeFramed decoderUpdateWitness x.2).stepIdx)
      (encPair (encPair encPlanningScenario encBits) encBits) (encOption encUnary) :=
    computableInPolyTime_capBinaryToUnary.comp
      ((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
        (by fun_prop : ComputableInPolyTime _ _ encNat))
  refine optionElimWithInput hcap (const none) ?_
  have htake : ComputableInPolyTime
      (fun p : ((PlanningScenario × List Bool) × List Bool) × ℕ =>
        (decodeFramed decoderTraceWitness p.1.1.2).steps.take p.2)
      (encPair (encPair (encPair encPlanningScenario encBits) encBits) encUnary)
      (encList encStepWitness) :=
    listTakeWithInput (by fun_prop) (snd _ _)
  have hrun : ComputableInPolyTime
      (fun p : ((PlanningScenario × List Bool) × List Bool) × ℕ =>
        runTracePrefix K (a + b) critOpt p.1.1.1
          ((decodeFramed decoderTraceWitness p.1.1.2).steps.take p.2))
      (encPair (encPair (encPair encPlanningScenario encBits) encBits) encUnary)
      encTraceState :=
    computableInPolyTime_runTracePrefix K (a + b) critOpt (by fun_prop) htake
  refine optionElimWithInput hrun (const none) ?_
  have htk : ComputableInPolyTime
      (fun q : (((PlanningScenario × List Bool) × List Bool) × ℕ) ×
          ((List TimestampedFact × ℕ) × ℕ) =>
        q.2.1.2 == d)
      (encPair (encPair (encPair (encPair encPlanningScenario encBits) encBits) encUnary)
        (encPair (encPair (encList encTimestampedFact) encUnary) encUnary)) encBool :=
    unary_beq (by fun_prop) (const d)
  refine htk.ite' ?_ (const none)
  have hrule : ComputableInPolyTime
      (fun q : (((PlanningScenario × List Bool) × List Bool) × ℕ) ×
          ((List TimestampedFact × ℕ) × ℕ) =>
        q.1.1.1.1.updateRules[(decodeFramed decoderUpdateWitness q.1.1.2).step.ruleIdx]?)
      (encPair (encPair (encPair (encPair encPlanningScenario encBits) encBits) encUnary)
        (encPair (encPair (encList encTimestampedFact) encUnary) encUnary))
      (encOption encInstantaneousRule) := by fun_prop
  refine optionElimWithInput hrule (const none) ?_
  have hex : ComputableInPolyTime
      (fun s : ((((PlanningScenario × List Bool) × List Bool) × ℕ) ×
          ((List TimestampedFact × ℕ) × ℕ)) × InstantaneousRule =>
        execInstCanon K s.1.1.1.1.1.alphabet s.2 s.1.2.1.1
          (decodeFramed decoderUpdateWitness s.1.1.1.2).step.foIdxs
          (decodeFramed decoderUpdateWitness s.1.1.1.2).step.timeVals)
      (encPair
        (encPair (encPair (encPair (encPair encPlanningScenario encBits) encBits) encUnary)
          (encPair (encPair (encList encTimestampedFact) encUnary) encUnary))
        encInstantaneousRule)
      (encOption (encList encTimestampedFact)) := by fun_prop
  refine optionMapWithInput hex ?_
  exact computableInPolyTime_withInitConfig (by fun_prop) (by fun_prop)

/-! ### Finite Intersection Helper and Witness Padding Lemmas -/

private theorem biInter_range_mem_SigmaP {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    (m : ℕ) (S : ℕ → Set α) (hS : ∀ d < m, S d ∈ SigmaP k enc) :
    {x | ∀ d < m, x ∈ S d} ∈ SigmaP k enc := by
  induction m with
  | zero =>
    have huniv : ({x : α | ∀ d < 0, x ∈ S d}) = Set.univ := by ext x; simp
    rw [huniv]
    exact SigmaP_mono (Nat.zero_le k) (P_subset_SigmaP_zero
      ⟨fun _ => true, const true, fun _ => by simp⟩)
  | succ m ih =>
    have hEq : {x | ∀ d < m + 1, x ∈ S d} = {x | ∀ d < m, x ∈ S d} ∩ S m := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨fun d hd => h d (by omega), h m (Nat.lt_succ_self m)⟩
      · rintro ⟨hm, hlast⟩ d hd
        rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
        · exact hm d hlt
        · exact hlast
    rw [hEq]
    exact inter_mem_SigmaP (ih fun d hd => hS d (by omega)) (hS m (Nat.lt_succ_self m))

private theorem canonTrace_steps_le {a b : ℕ} {A : PlanningScenario}
    (hPPS : A.IsPPS) {τc : CanonTrace}
    (hstart : τc.start = A.initConfig)
    (hval : τc.IsValid A.alphabet A.systemRules)
    (hticks : τc.toTrace.tickCount ≤ a + b) :
    τc.steps.length ≤ (a + b + 1) * A.initConfig.length := by
  obtain ⟨t0, ht0⟩ := (Config.isValid_ofList_of_validScenario hPPS.1).2
  have hstart_t : τc.toTrace.start = (A.initConfig : Config) := by
    simp [CanonTrace.toTrace_eq_mk, hstart]
  rw [← hstart_t] at ht0
  have hm : τc.toTrace.start.card = A.initConfig.length := by rw [hstart_t]; simp
  have hprog := progressing_trace_length_le
    (fun r hr => (hPPS.1.2.1 r hr).1) hPPS.2.1 (τc.toTrace_isValid hval) ht0 hm
  have hmul : (τc.toTrace.tickCount + 1) * A.initConfig.length ≤
      (a + b + 1) * A.initConfig.length := Nat.mul_le_mul_right _ (by omega)
  have hcfg : τc.toTrace.steps.length + 1 ≤ (a + b + 1) * A.initConfig.length := hprog.trans hmul
  simp only [CanonTrace.toTrace_eq_mk, List.length_map] at hcfg
  omega

private theorem exists_padded_traceWitness {K a b : ℕ} {critOpt : Option ℕ} {A : PlanningScenario}
    (hPPS : A.IsPPS) (hK : A.IsInitBounded K)
    (heta : ∀ η, critOpt = some η → A.IsEtaSimple η)
    {τc : CanonTrace}
    (hstart : τc.start = A.initConfig)
    (hval : τc.IsValid A.alphabet A.systemRules)
    (hbd : τc.toTrace.SatisfiesBound (some K))
    (hcomp : ∀ η, critOpt = some η → τc.toTrace.IsCompliant A.alphabet A.critSpec)
    (hgoal : IsGoal A.alphabet A.goalSpec τc.toTrace.last)
    (hticks : τc.toTrace.tickCount ≤ a + b) :
    ∃ w : List Bool,
      w.length = (traceWitnessPoly K a b).eval (encPlanningScenario A).length ∧
      let tw := decodeFramed decoderTraceWitness w
      checkTrace0 K a b critOpt A tw = true ∧
      tw.steps.length = τc.steps.length ∧
      (∀ i ≤ τc.steps.length, ∃ S_i ticks_i,
        runTracePrefix K (a + b) critOpt A (tw.steps.take i) = some ((S_i, ticks_i), i) ∧
        (S_i : Config) = (τc.configListAt i : Config) ∧
        ticks_i = (τc.toTrace.steps.take i).countP
          (fun s => match s.rule with | .tick => true | .inst _ => false)) := by
  obtain ⟨sws, hsws_len, hsws_bd, hsws_run⟩ :=
    runTracePrefix_complete hPPS hK heta hstart hval hbd hticks hcomp
  obtain ⟨S_last, ticks_last, hrun_last, hSlast_eq, htk_last⟩ := hsws_run τc.steps.length le_rfl
  have hrun_full : runTracePrefix K (a + b) critOpt A sws =
      some ((S_last, ticks_last), τc.steps.length) := by
    simpa [List.take_of_length_le (le_of_eq hsws_len)] using hrun_last
  obtain ⟨_, _, _, _, htk_full_le, τr, _, _, _, _, _, _, _, hpref_r⟩ :=
    runTracePrefix_sound hrun_full
  have hgoal_last : IsGoal A.alphabet A.goalSpec (S_last : Config) := by
    rw [hSlast_eq]
    rw [Trace.last_eq_configAt] at hgoal
    have hlen_to : τc.toTrace.steps.length = τc.steps.length := List.length_map ..
    rwa [hlen_to, CanonTrace.toTrace_configAt] at hgoal
  obtain ⟨gw, hgw_idx, ⟨gp, hgp_mem, hgw_fo, hgw_tm⟩, hgw_folt, hgw_tmle, hgw_chk⟩ :=
    checkSpecWitness_complete hPPS.1.2.2.1 hgoal_last
  let tw : TraceWitness := ⟨sws, gw⟩
  set M := (encPlanningScenario A).length
  set Sbd := (4 * K + 4) * M ^ 2 + (2 * (a + b) + 12) * M + 4
  have hsw_len_each : ∀ sw ∈ sws, (encStepWitness sw).length ≤ Sbd := by
    intro sw hsw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsw
    have hi' : i < τc.steps.length := by omega
    obtain ⟨hidx_lt, hlens, hfolt, htmle⟩ := hsws_bd i hi' hi
    obtain ⟨tk_i, hrun_i, htk_i_le, _, hbd_i, _, _⟩ := hpref_r i (by omega)
    obtain ⟨S_i, tk_i', hrun_i2, hSi_eq, _⟩ := hsws_run i (by omega)
    rw [hrun_i] at hrun_i2
    injection hrun_i2 with heq_p
    have hSi_cfg : (τr.configListAt i : Config) = (τc.configListAt i : Config) := by
      have h1 : τr.configListAt i = S_i := congrArg (fun z => z.1.1) heq_p
      rw [h1, hSi_eq]
    have hsub_eq : (configSubterms (τr.configListAt i)).length =
        (configSubterms (τc.configListAt i)).length := by
      have hperm := Multiset.coe_eq_coe.mp hSi_cfg
      simp only [configSubterms_eq_flatMap]
      have hfm : ∀ l : List TimestampedFact,
          (l.flatMap TimestampedFact.subterms).length =
            (l.map TimestampedFact.subterms).flatten.length := fun l => by
        induction l with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_cons, ih]
      rw [hfm, hfm]
      exact (hperm.map TimestampedFact.subterms).flatten.length_eq
    have hfolt' : ∀ idx ∈ sws[i].foIdxs, idx < (configSubterms (τr.configListAt i)).length :=
      fun idx hidx => hsub_eq.symm ▸ hfolt idx hidx
    have htmle' : ∀ t ∈ sws[i].timeVals, ∃ f ∈ τr.configListAt i, t ≤ f.timestamp := by
      intro t ht
      obtain ⟨f, hf, hle⟩ := htmle t ht
      exact ⟨f, Multiset.mem_coe.mp (hSi_cfg.symm ▸ Multiset.mem_coe.mpr hf), hle⟩
    have hidx_le : sws[i].ruleIdx ≤ M :=
      (Nat.le_of_lt hidx_lt).trans
        ((length_le_length_encList encRule A.systemRules).trans
          (encPlanningScenario_systemRules_length_le A))
    have hvars_le : sws[i].foIdxs.length ≤ M ∧ sws[i].timeVals.length ≤ M := by
      cases hrl : (τc.steps[i]).rule with
      | tick =>
        rw [hrl] at hlens
        simp [hlens.1, hlens.2]
      | inst ir =>
        rw [hrl] at hlens
        have hir_mem : Rule.inst ir ∈ A.systemRules := hrl ▸ (hval i hi').1
        have hir_le : (encInstantaneousRule ir).length ≤ M := by
          have h1 : (encInstantaneousRule ir).length ≤ (encRule (.inst ir)).length := by
            change (encInstantaneousRule ir).length ≤
              (encOption encInstantaneousRule (ruleToOption (.inst ir))).length
            simp [ruleToOption_inst, encOption]
          exact h1.trans ((length_encList_elem_le' encRule hir_mem).trans
            (encPlanningScenario_systemRules_length_le A))
        exact ⟨hlens.1 ▸ (preFoVars_length_le_encIR ir).trans hir_le,
          hlens.2 ▸ (preTimeVars_length_le_encIR ir).trans hir_le⟩
    exact (length_encStepWitness_le hbd_i (htk_i_le.trans htk_full_le) hidx_le
      hvars_le.1 hvars_le.2 hfolt' htmle').trans (stepBound_le_stepP K (a + b) M)
  have hgw_len : (encSpecWitness gw).length ≤ Sbd := by
    obtain ⟨tk_f, hrun_f, htk_f_le, _, hbd_f, _, _⟩ := hpref_r sws.length le_rfl
    have hrun_f' : runTracePrefix K (a + b) critOpt A sws =
        some ((τr.configListAt sws.length, tk_f), sws.length) := by
      simpa [List.take_length] using hrun_f
    rw [hrun_full] at hrun_f'
    injection hrun_f' with heq_f
    have hSlast_r : τr.configListAt sws.length = S_last := congrArg (fun z => z.1.1) heq_f.symm
    rw [hSlast_r] at hbd_f
    have hidx_le : gw.specIdx ≤ M :=
      (Nat.le_of_lt hgw_idx).trans
        ((length_le_length_encList encConfigSpec A.goalSpec).trans
          (encPlanningScenario_goalSpec_length_le A))
    have hgp_le : (encConfigSpec gp).length ≤ M :=
      (length_encList_elem_le' encConfigSpec hgp_mem).trans
        (encPlanningScenario_goalSpec_length_le A)
    have hvars := configSpec_vars_length_le gp
    exact (length_encSpecWitness_le hbd_f (htk_f_le.trans htk_full_le) hidx_le
      (hgw_fo ▸ hvars.1.trans hgp_le) (hgw_tm ▸ hvars.2.trans hgp_le) hgw_folt hgw_tmle).trans
      (stepBound_le_stepP K (a + b) M)
  have hsws_enc_le : (encList encStepWitness sws).length ≤ (a + b + 1) * M * (2 * Sbd + 1) := by
    have hlen_sws : sws.length ≤ (a + b + 1) * M := by
      have hinit_le : A.initConfig.length ≤ M :=
        (length_le_length_encList encTimestampedFact A.initConfig).trans
          (encPlanningScenario_initConfig_length_le A)
      rw [hsws_len]
      exact (canonTrace_steps_le hPPS hstart hval hticks).trans (Nat.mul_le_mul_left _ hinit_le)
    have hsum_go : ∀ l : List StepWitness, (∀ sw ∈ l, (encStepWitness sw).length ≤ Sbd) →
        (encList encStepWitness l).length ≤ l.length * (2 * Sbd + 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ihx =>
        have hx := hl x List.mem_cons_self
        have hxs := ihx fun y hy => hl y (List.mem_cons_of_mem _ hy)
        simp only [encList_cons, List.length_append, length_frame, List.length_cons]
        nlinarith
    exact (hsum_go sws hsw_len_each).trans (Nat.mul_le_mul_right _ hlen_sws)
  have hframe_le : (frame (encTraceWitness tw)).length ≤ (traceWitnessPoly K a b).eval M := by
    have htw_len : (encTraceWitness tw).length =
        2 * (encList encStepWitness sws).length + 1 + (encSpecWitness gw).length := by
      simp [tw, encTraceWitness_apply, encTraceWitnessFields]
    rw [length_frame, htw_len]
    have hpoly_val : (traceWitnessPoly K a b).eval M =
        8 * (a + b + 1) * M * Sbd + 4 * (a + b + 1) * M + 4 * Sbd + 8 := by
      simp only [traceWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Sbd]
    rw [hpoly_val]
    have hmul_eq : 4 * ((a + b + 1) * M * (2 * Sbd + 1)) =
        8 * (a + b + 1) * M * Sbd + 4 * (a + b + 1) * M := by ring
    omega
  let N := (traceWitnessPoly K a b).eval M
  let w := frame (encTraceWitness tw) ++
    List.replicate (N - (frame (encTraceWitness tw)).length) false
  have hw_len : w.length = N := by
    dsimp only [w]
    rw [List.length_append, List.length_replicate, Nat.add_sub_of_le hframe_le]
  refine ⟨w, hw_len, ?_, ?_, ?_⟩
  · have hdec : decodeFramed decoderTraceWitness w = tw := decodeFramed_frame_append ..
    rw [hdec]
    unfold checkTrace0
    simp [tw, hrun_full, hgw_chk]
  · rw [decodeFramed_frame_append]; exact hsws_len
  · rw [decodeFramed_frame_append]; exact hsws_run

private theorem isCompliant_of_forall_nonCritWitness {K a b : ℕ} {A : PlanningScenario}
    {tw : TraceWitness} {S_last : List TimestampedFact} {ticks steps : ℕ}
    (hrun : runTracePrefix K (a + b) none A tw.steps = some ((S_last, ticks), steps))
    (hnc : ∀ wc : List Bool,
      wc.length = (auxWitnessPoly K a b).eval (encPlanningScenario A).length →
      checkNonCritWitness K a b A tw (decodeFramed decoderNonCritWitness wc) = true) :
    ∀ τc : CanonTrace,
      τc.start = A.initConfig →
      τc.steps.length = tw.steps.length →
      τc.IsValid A.alphabet A.systemRules →
      τc.toTrace.tickCount ≤ a + b →
      (∀ i ≤ tw.steps.length, ∃ tk_i,
        runTracePrefix K (a + b) none A (tw.steps.take i) = some ((τc.configListAt i, tk_i), i) ∧
        tk_i ≤ ticks ∧ ConfigBitBound A K i tk_i (τc.configListAt i)) →
      τc.toTrace.IsCompliant A.alphabet A.critSpec := by
  obtain ⟨hPPS, _, _, _, htk_le, _, _, _, _, _, _, _, _, _⟩ := runTracePrefix_sound hrun
  intro τc hstart hτlen hval hticks hpref S hS hc
  obtain ⟨i, hi, rfl⟩ := (Trace.mem_configs_iff τc.toTrace S).mp hS
  simp only [CanonTrace.toTrace_eq_mk, List.length_map] at hi
  rw [CanonTrace.toTrace_configAt] at hc
  have hi' : i ≤ tw.steps.length := by omega
  obtain ⟨tk_i, hrun_i, htk_i_le, hbd_i⟩ := hpref i hi'
  obtain ⟨cw_s, hcw_idx, ⟨cp, hcp_mem, hcw_fo, hcw_tm⟩, hcw_folt, hcw_tmle, hcw_chk⟩ :=
    checkSpecWitness_complete hPPS.1.2.2.2.1 hc
  let cw : NonCritWitness := ⟨i, cw_s⟩
  set M := (encPlanningScenario A).length
  have hcw_frame_le : (frame (encNonCritWitness cw)).length ≤ (auxWitnessPoly K a b).eval M := by
    set Sbd := (4 * K + 4) * M ^ 2 + (2 * (a + b) + 12) * M + 4
    have hsw_len : (encSpecWitness cw_s).length ≤ Sbd := by
      have hidx_le : cw_s.specIdx ≤ M :=
        (Nat.le_of_lt hcw_idx).trans
          ((length_le_length_encList encConfigSpec A.critSpec).trans
            (encPlanningScenario_critSpec_length_le A))
      have hcp_le : (encConfigSpec cp).length ≤ M :=
        (length_encList_elem_le' encConfigSpec hcp_mem).trans
          (encPlanningScenario_critSpec_length_le A)
      have hvars := configSpec_vars_length_le cp
      exact (length_encSpecWitness_le hbd_i (htk_i_le.trans htk_le) hidx_le
        (hcw_fo ▸ hvars.1.trans hcp_le) (hcw_tm ▸ hvars.2.trans hcp_le)
        hcw_folt hcw_tmle).trans (stepBound_le_stepP K (a + b) M)
    have hi_le : i ≤ (a + b + 1) * M := by
      have hinit_le : A.initConfig.length ≤ M :=
        (length_le_length_encList encTimestampedFact A.initConfig).trans
          (encPlanningScenario_initConfig_length_le A)
      exact hi.trans ((canonTrace_steps_le hPPS hstart hval hticks).trans
        (Nat.mul_le_mul_left _ hinit_le))
    have hi_bit : (encNat i).length ≤ (a + b + 1) * M := (length_encNat_le_self i).trans hi_le
    have hpoly_val : (auxWitnessPoly K a b).eval M = 4 * ((a + b + 1) * M) + 2 * Sbd + 8 := by
      simp only [auxWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Sbd]
      ring
    rw [length_frame, hpoly_val]
    simp only [cw, encNonCritWitness_apply, encNonCritWitnessFields, length_encPair]
    omega
  let N := (auxWitnessPoly K a b).eval M
  let wc := frame (encNonCritWitness cw) ++
    List.replicate (N - (frame (encNonCritWitness cw)).length) false
  have hwc_len : wc.length = N := by
    dsimp only [wc]
    rw [List.length_append, List.length_replicate, Nat.add_sub_of_le hcw_frame_le]
  have hwc_ok := hnc wc hwc_len
  rw [decodeFramed_frame_append] at hwc_ok
  unfold checkNonCritWitness at hwc_ok
  dsimp only [cw] at hwc_ok
  rw [capBinaryToUnary_eq] at hwc_ok
  simp only [hi', ↓reduceIte, Option.elim_some, hrun_i, hcw_chk, Bool.not_true] at hwc_ok
  exact Bool.noConfusion hwc_ok

/-! ### Main Polynomial-Hierarchy Upper Bounds -/

private def resilienceLang (K : ℕ) (critOpt : Option ℕ) (n a b : ℕ) : Set PlanningScenario :=
  match critOpt with
  | some η => ResilienceProblem η K n a b
  | none => UnboundedSimpleResilienceProblem K n a b

private def levelOf (critOpt : Option ℕ) (n : ℕ) : ℕ :=
  match critOpt with
  | some _ => 2 * n + 1
  | none => 2 * n + 2

private theorem levelOf_succ (critOpt : Option ℕ) (n : ℕ) :
    levelOf critOpt (n + 1) = levelOf critOpt n + 2 := by
  cases critOpt <;> simp [levelOf] <;> omega

private theorem resilienceLang_mem_SigmaP (K : ℕ) (critOpt : Option ℕ) (b : ℕ) :
    ∀ (n a : ℕ),
      resilienceLang K critOpt n a b ∈ SigmaP (levelOf critOpt n) encPlanningScenario := by
  intro n
  induction n with
  | zero =>
    intro a
    cases critOpt with
    | some η =>
      have hV : ({x : PlanningScenario × List Bool |
          checkTrace0 K a b (some η) x.1 (decodeFramed decoderTraceWitness x.2) = true}) ∈
          PiP 0 (encPair encPlanningScenario encBits) := by
        rw [PiP_zero]
        exact ⟨_, computableInPolyTime_checkTrace0 K a b (some η), fun _ => Iff.rfl⟩
      refine mem_SigmaP_succ_iff.mpr ⟨traceWitnessPoly K a b, _, hV, ?_⟩
      ext A
      simp only [resilienceLang, mem_resilienceProblem_iff, Set.mem_ofPred_eq,
        isResilientBounded_iff,
        ← isResilientCanon_iff_isResilientOpt, isResilientCanon_iff, isResilientCanonTrace_zero_iff]
      constructor
      · rintro ⟨hPPS, hη, hK, τc, hstart, hval, hbd, hcomp, hgoal, hticks⟩
        obtain ⟨w, hw_len, hchk, _, _⟩ :=
          exists_padded_traceWitness (critOpt := some η) hPPS hK (fun _ h => by cases h; exact hη)
            hstart hval hbd (fun _ h => by cases h; exact hcomp) hgoal hticks
        exact ⟨w, hw_len, hchk⟩
      · rintro ⟨w, _, hchk⟩
        unfold checkTrace0 at hchk
        cases hrun : runTracePrefix K (a + b) (some η) A
            (decodeFramed decoderTraceWitness w).steps with
        | none => rw [hrun] at hchk; simp at hchk
        | some p =>
          rcases p with ⟨⟨S_last, ticks⟩, steps⟩
          rw [hrun] at hchk
          dsimp only [Option.elim_some] at hchk
          obtain ⟨hPPS, hK, heta, _, htk_le, τc, hstart, hτlen, hlast, hval, hbd, htick_eq,
            hcomp, _⟩ := runTracePrefix_sound hrun
          refine ⟨hPPS, heta η rfl, hK, τc, hstart, hval, hbd, hcomp η rfl, ?_, by omega⟩
          have hgoal := checkSpecWitness_sound hchk
          rw [Trace.last_eq_configAt]
          have hlen_to : τc.toTrace.steps.length = τc.steps.length := List.length_map ..
          rwa [hlen_to, CanonTrace.toTrace_configAt, hτlen, hlast]
    | none =>
      have hTrace : ({x : PlanningScenario × List Bool |
          checkTrace0 K a b none x.1 (decodeFramed decoderTraceWitness x.2) = true}) ∈
          PiP 1 (encPair encPlanningScenario encBits) := by
        apply PiP_mono (Nat.zero_le 1)
        dsimp only
        rw [PiP_zero]
        exact ⟨_, computableInPolyTime_checkTrace0 K a b none, fun _ => Iff.rfl⟩
      have hNC_inner : ({x : (PlanningScenario × List Bool) × List Bool |
          checkNonCritWitness K a b x.1.1
            (decodeFramed decoderTraceWitness x.1.2)
            (decodeFramed decoderNonCritWitness x.2) = true}) ∈
          PiP 1 (encPair (encPair encPlanningScenario encBits) encBits) := by
        apply PiP_mono (Nat.zero_le 1)
        dsimp only
        rw [PiP_zero]
        exact ⟨_, computableInPolyTime_checkNonCritWitness K a b, fun _ => Iff.rfl⟩
      have hN_nc : ComputableInPolyTime
          (fun x : PlanningScenario × List Bool =>
            (auxWitnessPoly K a b).eval (encPlanningScenario x.1).length)
          (encPair encPlanningScenario encBits) encUnary :=
        (unary_eval (auxWitnessPoly K a b)).comp
          ((encoding_length encPlanningScenario).comp (fst encPlanningScenario encBits))
      have hNC := mem_PiP_of_forall_length le_rfl hN_nc hNC_inner
      refine mem_SigmaP_succ_iff.mpr
        ⟨traceWitnessPoly K a b, _, inter_mem_PiP hTrace hNC, ?_⟩
      ext A
      simp only [resilienceLang, mem_unboundedSimpleResilienceProblem_iff, Set.mem_ofPred_eq,
        Set.mem_inter_iff, isResilientBounded_iff, ← isResilientCanon_iff_isResilientOpt,
        isResilientCanon_iff, isResilientCanonTrace_zero_iff]
      constructor
      · rintro ⟨hPPS, hK, τc, hstart, hval, hbd, hcomp, hgoal, hticks⟩
        obtain ⟨w, hw_len, hchk, htw_len, htw_run⟩ :=
          exists_padded_traceWitness (critOpt := none) hPPS hK (fun _ h => by cases h)
            hstart hval hbd (fun _ h => by cases h) hgoal hticks
        refine ⟨w, hw_len, hchk, fun wc _ => ?_⟩
        set tw := decodeFramed decoderTraceWitness w
        set cw := decodeFramed decoderNonCritWitness wc
        unfold checkNonCritWitness
        rw [capBinaryToUnary_eq]
        by_cases hle : cw.stepIdx ≤ tw.steps.length
        · simp only [hle, ↓reduceIte, Option.elim_some]
          obtain ⟨S_i, ticks_i, hrun_i, hSi_eq, _⟩ := htw_run cw.stepIdx (by omega)
          rw [hrun_i]
          dsimp only [Option.elim_some]
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro hcrit_w
          have hc := checkSpecWitness_sound hcrit_w
          rw [hSi_eq, ← CanonTrace.toTrace_configAt] at hc
          exact hcomp _
            (Trace.configAt_mem_configs _ (by simp [CanonTrace.toTrace_eq_mk]; omega)) hc
        · simp [hle]
      · rintro ⟨w, _, hchk, hnc⟩
        unfold checkTrace0 at hchk
        cases hrun : runTracePrefix K (a + b) none A
            (decodeFramed decoderTraceWitness w).steps with
        | none => rw [hrun] at hchk; simp at hchk
        | some p =>
          rcases p with ⟨⟨S_last, ticks⟩, steps⟩
          rw [hrun] at hchk
          dsimp only [Option.elim_some] at hchk
          obtain ⟨hPPS, hK, _, _, htk_le, τc, hstart, hτlen, hlast, hval, hbd, htick_eq,
            _, hpref⟩ := runTracePrefix_sound hrun
          have hcomp := isCompliant_of_forall_nonCritWitness hrun hnc τc hstart hτlen hval
            (by omega) (fun i hi => by
              obtain ⟨tk_i, hri, htle, _, hbdi, _, _⟩ := hpref i hi
              exact ⟨tk_i, hri, htle, hbdi⟩)
          refine ⟨hPPS, hK, τc, hstart, hval, hbd, hcomp, ?_, by omega⟩
          have hgoal := checkSpecWitness_sound hchk
          rw [Trace.last_eq_configAt]
          have hlen_to : τc.toTrace.steps.length = τc.steps.length := List.length_map ..
          rwa [hlen_to, CanonTrace.toTrace_configAt, hτlen, hlast]
  | succ n ih =>
    intro a
    let k := levelOf critOpt n
    have hGood : ∀ d < a + 1,
        ({x : (PlanningScenario × List Bool) × List Bool |
          (applyUpdateAt K a b d critOpt x).isNone = true ∨
          ∃ A', applyUpdateAt K a b d critOpt x = some A' ∧
            A' ∈ resilienceLang K critOpt n (a - d) b}) ∈
        SigmaP k (encPair (encPair encPlanningScenario encBits) encBits) := by
      intro d _
      let f := applyUpdateAt K a b d critOpt
      have hf := computableInPolyTime_applyUpdateAt K a b d critOpt
      have hisNone_poly : ComputableInPolyTime (fun x => (f x).isNone)
          (encPair (encPair encPlanningScenario encBits) encBits) encBool := by
        have heq : (fun x => (f x).isNone) = fun x => (f x).elim true fun _ => false := by
          funext x; cases f x <;> rfl
        rw [heq]
        exact optionElimWithInput hf (const true) (const false)
      have hNone : {x | (f x).isNone = true} ∈
          SigmaP k (encPair (encPair encPlanningScenario encBits) encBits) :=
        SigmaP_mono (Nat.zero_le k) (P_subset_SigmaP_zero ⟨_, hisNone_poly, fun _ => Iff.rfl⟩)
      have hRed : PolyTimeReducible
          (encPair (encPair encPlanningScenario encBits) encBits) encPlanningScenario
          ((fun x => (f x).getD noScenario) ⁻¹' resilienceLang K critOpt n (a - d) b)
          (resilienceLang K critOpt n (a - d) b) :=
        ⟨fun x => (f x).getD noScenario,
          optionGetDWithInput hf (const noScenario), fun _ => Iff.rfl⟩
      have hSome : ((fun x => (f x).getD noScenario) ⁻¹' resilienceLang K critOpt n (a - d) b) ∈
          SigmaP k (encPair (encPair encPlanningScenario encBits) encBits) :=
        hRed.mem_SigmaP (ih (a - d))
      have hEq : {x | (f x).isNone = true ∨
            ∃ A', f x = some A' ∧ A' ∈ resilienceLang K critOpt n (a - d) b} =
          {x | (f x).isNone = true} ∪
            ((fun x => (f x).getD noScenario) ⁻¹' resilienceLang K critOpt n (a - d) b) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage]
        cases hfx : f x with
        | none =>
          simp only [Option.isNone_none, Option.getD_none, true_or, reduceCtorEq]
        | some A' =>
          simp only [Option.isNone_some, Bool.false_eq_true, Option.some.injEq, exists_eq_left',
            Option.getD_some, false_or]
      rw [hEq]
      exact union_mem_SigmaP hNone hSome
    have hAllGood : {x : (PlanningScenario × List Bool) × List Bool |
        ∀ d < a + 1, (applyUpdateAt K a b d critOpt x).isNone = true ∨
          ∃ A', applyUpdateAt K a b d critOpt x = some A' ∧
            A' ∈ resilienceLang K critOpt n (a - d) b} ∈
        PiP (k + 1) (encPair (encPair encPlanningScenario encBits) encBits) :=
      SigmaP_subset_PiP_succ k (biInter_range_mem_SigmaP (a + 1) _ hGood)
    have hN_upd : ComputableInPolyTime
        (fun x : PlanningScenario × List Bool =>
          (auxWitnessPoly K a b).eval (encPlanningScenario x.1).length)
        (encPair encPlanningScenario encBits) encUnary :=
      (unary_eval (auxWitnessPoly K a b)).comp
        ((encoding_length encPlanningScenario).comp (fst encPlanningScenario encBits))
    have hForallUpd := mem_PiP_of_forall_length (Nat.succ_pos k) hN_upd hAllGood
    have hBase : ({x : PlanningScenario × List Bool |
        checkTrace0 K a b critOpt x.1 (decodeFramed decoderTraceWitness x.2) = true}) ∈
        PiP (k + 1) (encPair encPlanningScenario encBits) := by
      apply PiP_mono (Nat.zero_le _)
      dsimp only
      rw [PiP_zero]
      exact ⟨_, computableInPolyTime_checkTrace0 K a b critOpt, fun _ => Iff.rfl⟩
    let Inner : Set (PlanningScenario × List Bool) :=
      {x | checkTrace0 K a b critOpt x.1 (decodeFramed decoderTraceWitness x.2) = true} ∩
      ({x | ∀ wc : List Bool,
          wc.length = (auxWitnessPoly K a b).eval (encPlanningScenario x.1).length →
          critOpt = none →
          checkNonCritWitness K a b x.1
            (decodeFramed decoderTraceWitness x.2)
            (decodeFramed decoderNonCritWitness wc) = true} ∩
       {x | ∀ wu : List Bool,
          wu.length = (auxWitnessPoly K a b).eval (encPlanningScenario x.1).length →
          ∀ d < a + 1, (applyUpdateAt K a b d critOpt (x, wu)).isNone = true ∨
            ∃ A', applyUpdateAt K a b d critOpt (x, wu) = some A' ∧
              A' ∈ resilienceLang K critOpt n (a - d) b})
    have hInner : Inner ∈ PiP (k + 1) (encPair encPlanningScenario encBits) := by
      have hNC : ({x : PlanningScenario × List Bool | ∀ wc : List Bool,
          wc.length = (auxWitnessPoly K a b).eval (encPlanningScenario x.1).length →
          critOpt = none →
          checkNonCritWitness K a b x.1
            (decodeFramed decoderTraceWitness x.2)
            (decodeFramed decoderNonCritWitness wc) = true}) ∈
          PiP (k + 1) (encPair encPlanningScenario encBits) := by
        cases hco : critOpt with
        | some η =>
          have huniv : ({x : PlanningScenario × List Bool | ∀ wc : List Bool,
              wc.length = (auxWitnessPoly K a b).eval (encPlanningScenario x.1).length →
              some η = none →
              checkNonCritWitness K a b x.1
                (decodeFramed decoderTraceWitness x.2)
                (decodeFramed decoderNonCritWitness wc) = true}) = Set.univ := by
            ext x; simp
          rw [huniv]
          apply PiP_mono (Nat.zero_le _)
          dsimp only
          rw [PiP_zero]
          exact ⟨fun _ => true, const true, fun _ => by simp⟩
        | none =>
          have hNC_in : ({x : (PlanningScenario × List Bool) × List Bool |
              checkNonCritWitness K a b x.1.1
                (decodeFramed decoderTraceWitness x.1.2)
                (decodeFramed decoderNonCritWitness x.2) = true}) ∈
              PiP 1 (encPair (encPair encPlanningScenario encBits) encBits) := by
            apply PiP_mono (Nat.zero_le 1)
            dsimp only
            rw [PiP_zero]
            exact ⟨_, computableInPolyTime_checkNonCritWitness K a b, fun _ => Iff.rfl⟩
          have h1 := PiP_mono (by omega : 1 ≤ k + 1)
            (mem_PiP_of_forall_length le_rfl hN_upd hNC_in)
          convert h1 using 1
          ext x; simp
      exact inter_mem_PiP hBase (inter_mem_PiP hNC hForallUpd)
    rw [levelOf_succ]
    refine mem_SigmaP_succ_iff.mpr ⟨traceWitnessPoly K a b, Inner, hInner, ?_⟩
    ext A
    simp only [Set.mem_ofPred_eq, Inner, Set.mem_inter_iff]
    constructor
    · intro hA
      have hPPS : A.IsPPS := by cases critOpt <;> exact hA.1
      have hK : A.IsInitBounded K := by
        cases critOpt with
        | some _ => exact hA.2.2.1
        | none => exact hA.2.1
      have heta : ∀ η, critOpt = some η → A.IsEtaSimple η := by
        intro η hη; subst hη; exact hA.2.1
      have hres_opt : IsResilientOpt (some K) (n + 1) a b A := by
        cases critOpt with
        | some _ => exact hA.2.2.2
        | none => exact hA.2.2
      obtain ⟨τc, hres⟩ := (isResilientCanon_iff_isResilientOpt (bound := some K)).mpr hres_opt
      rw [isResilientCanonTrace_succ_iff] at hres
      rcases hres with ⟨h0, hupd⟩
      rw [isResilientCanonTrace_zero_iff] at h0
      rcases h0 with ⟨hstart, hval, hbd, hcomp, hgoal, hticks⟩
      obtain ⟨w, hw_len, hchk, htw_len, htw_run⟩ :=
        exists_padded_traceWitness (critOpt := critOpt) hPPS hK heta hstart hval hbd
          (fun _ _ => hcomp) hgoal hticks
      refine ⟨w, hw_len, hchk, ?_, ?_⟩
      · intro wc _ hnone
        subst hnone
        set tw := decodeFramed decoderTraceWitness w
        set cw := decodeFramed decoderNonCritWitness wc
        unfold checkNonCritWitness
        rw [capBinaryToUnary_eq]
        by_cases hle : cw.stepIdx ≤ tw.steps.length
        · simp only [hle, ↓reduceIte, Option.elim_some]
          obtain ⟨S_i, ticks_i, hrun_i, hSi_eq, _⟩ := htw_run cw.stepIdx (by omega)
          rw [hrun_i]
          dsimp only [Option.elim_some]
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro hcrit_w
          have hc := checkSpecWitness_sound hcrit_w
          rw [hSi_eq, ← CanonTrace.toTrace_configAt] at hc
          exact hcomp _
            (Trace.configAt_mem_configs _ (by simp [CanonTrace.toTrace_eq_mk]; omega)) hc
        · simp [hle]
      · intro wu _ d hd
        cases hres_u : applyUpdateAt K a b d critOpt ((A, w), wu) with
        | none => left; rfl
        | some A' =>
          right
          refine ⟨A', rfl, ?_⟩
          unfold applyUpdateAt at hres_u
          dsimp only at hres_u
          set tw := decodeFramed decoderTraceWitness w
          set uw := decodeFramed decoderUpdateWitness wu
          rw [capBinaryToUnary_eq] at hres_u
          by_cases hle_idx : uw.stepIdx ≤ tw.steps.length
          · simp only [hle_idx, ↓reduceIte, Option.elim_some] at hres_u
            obtain ⟨S_i, ticks_i, hrun_i, hSi_eq, htk_i⟩ := htw_run uw.stepIdx (by omega)
            rw [hrun_i] at hres_u
            dsimp only [Option.elim_some] at hres_u
            by_cases htd : (ticks_i == d) = true
            · simp only [htd, ↓reduceIte] at hres_u
              have htd_eq : ticks_i = d := beq_iff_eq.mp htd
              cases hru : A.updateRules[uw.step.ruleIdx]? with
              | none => rw [hru] at hres_u; cases hres_u
              | some r =>
                rw [hru] at hres_u
                dsimp only [Option.elim_some] at hres_u
                cases hex : execInstCanon K A.alphabet r S_i uw.step.foIdxs uw.step.timeVals with
                | none => rw [hex] at hres_u; cases hres_u
                | some S' =>
                  rw [hex] at hres_u
                  simp only [Option.map_some, Option.some.injEq] at hres_u
                  subst hres_u
                  have hr_mem : r ∈ A.updateRules := List.mem_of_getElem? hru
                  obtain ⟨hstep_c, hK'⟩ := execInstCanon_sound hex
                  have hstep_τc :
                      StepInstCanon A.alphabet r (τc.configListAt uw.stepIdx) (S' : Config) :=
                    (stepInstCanon_congr_list hSi_eq).mp hstep_c
                  obtain ⟨_, _, _, _, _, τi, _, _, _, _, _, _, _, hpref_i⟩ :=
                    runTracePrefix_sound hrun_i
                  obtain ⟨tk_last, hrun_last', _, hgt_diff_i, _, hwt_S_i, ⟨t0', _, hgt_S_i⟩⟩ :=
                    hpref_i (tw.steps.take uw.stepIdx).length le_rfl
                  have htake_id :
                      (tw.steps.take uw.stepIdx).take (tw.steps.take uw.stepIdx).length =
                        tw.steps.take uw.stepIdx := List.take_length
                  rw [htake_id] at hrun_last'
                  rw [hrun_i] at hrun_last'
                  injection hrun_last' with heq_last
                  have hSi_eq' : τi.configListAt (tw.steps.take uw.stepIdx).length = S_i :=
                    congrArg (fun z => z.1.1) heq_last.symm
                  have htk_eq' : tk_last = ticks_i := congrArg (fun z => z.1.2) heq_last.symm
                  rw [hSi_eq'] at hgt_diff_i hwt_S_i hgt_S_i
                  rw [htk_eq'] at hgt_diff_i hgt_S_i
                  have hgt_diff_τ :
                      Config.globalTime A.alphabet (τc.configListAt uw.stepIdx : Config) -
                        Config.globalTime A.alphabet (A.initConfig : Config) = d := by
                    rw [← hSi_eq, hgt_diff_i, htd_eq]
                  have hres_n := hupd uw.stepIdx (by omega) r hr_mem S' hstep_τc hK' (by omega)
                  rw [hgt_diff_τ] at hres_n
                  have hres_opt' :=
                    (isResilientCanon_iff_isResilientOpt (bound := some K)).mp hres_n
                  have hr_wf : r.WellFormed A.alphabet := (hPPS.1.2.2.2.2.1 r hr_mem).1
                  have hgt_S' : Config.HasGlobalTime A.alphabet (S' : Config) (t0' + ticks_i) :=
                    stepInst_hasGlobalTime hr_wf hgt_S_i (stepInst_of_canon hstep_c)
                  have hwt_S' : ∀ f ∈ S', f.WellTyped A.alphabet := fun f hf =>
                    step_preserves_wellTyped hPPS.1.1
                      (show Rule.WellFormed A.alphabet (.inst r) from hr_wf)
                      (fun g hg => hwt_S_i g (Multiset.mem_coe.mp hg))
                      (show Step A.alphabet (.inst r) (S_i : Config) (S' : Config) from
                        stepInst_of_canon hstep_c) f (Multiset.mem_coe.mpr hf)
                  have hPPS' := withInitConfig_isPPS hPPS hwt_S' hgt_S'
                  have hK'_init : (A.withInitConfig S').IsInitBounded K :=
                    fun f hf => hK' f (Multiset.mem_coe.mpr hf)
                  cases critOpt with
                  | some η => exact ⟨hPPS', heta η rfl, hK'_init, hres_opt'⟩
                  | none => exact ⟨hPPS', hK'_init, hres_opt'⟩
            · simp [htd] at hres_u
          · simp [hle_idx] at hres_u
    · rintro ⟨w, _, hchk, hnc, hupd_w⟩
      set tw := decodeFramed decoderTraceWitness w
      unfold checkTrace0 at hchk
      cases hrun : runTracePrefix K (a + b) critOpt A tw.steps with
      | none => rw [hrun] at hchk; simp at hchk
      | some p =>
        rcases p with ⟨⟨S_last, ticks⟩, steps⟩
        rw [hrun] at hchk
        dsimp only [Option.elim_some] at hchk
        obtain ⟨hPPS, hK, heta, _, htk_le, τc, hstart, hτlen, hlast, hval, hbd, htick_eq,
          hcomp_eta, hpref⟩ := runTracePrefix_sound hrun
        have hcomp_all : τc.toTrace.IsCompliant A.alphabet A.critSpec := by
          cases hco : critOpt with
          | some η => exact hcomp_eta η hco
          | none =>
            subst hco
            exact isCompliant_of_forall_nonCritWitness hrun (fun wc hwc => hnc wc hwc rfl)
              τc hstart hτlen hval (by omega) (fun i hi => by
                obtain ⟨tk_i, hri, htle, _, hbdi, _, _⟩ := hpref i hi
                exact ⟨tk_i, hri, htle, hbdi⟩)
        have hgoal_c : IsGoal A.alphabet A.goalSpec τc.toTrace.last := by
          have hgoal := checkSpecWitness_sound hchk
          rw [Trace.last_eq_configAt]
          have hlen_to : τc.toTrace.steps.length = τc.steps.length := List.length_map ..
          rwa [hlen_to, CanonTrace.toTrace_configAt, hτlen, hlast]
        have hres_c : IsResilientCanon (some K) (n + 1) a b A := by
          refine ⟨τc, ?_⟩
          rw [isResilientCanonTrace_succ_iff]
          refine ⟨?_, fun i hi r hr S'list hstep_c hS'bd hd => ?_⟩
          · rw [isResilientCanonTrace_zero_iff]
            exact ⟨hstart, hval, hbd, hcomp_all, hgoal_c, by omega⟩
          · have hi' : i ≤ tw.steps.length := by omega
            obtain ⟨d, hrun_i, hd_le_ticks, hgt_diff, hbd_i, _, _⟩ := hpref i hi'
            have hd_le_a : d ≤ a := by omega
            obtain ⟨rk, hrk_lt, hrk_eq⟩ := List.getElem_of_mem hr
            have hr_wf : r.WellFormed A.alphabet := (hPPS.1.2.2.2.2.1 r hr).1
            obtain ⟨foIdxs, timeVals, S'', hfoLen, htmLen, hfoLt, htmLe, hexec, hS''_eq⟩ :=
              execInstCanon_complete hr_wf hstep_c hS'bd
            let uw : UpdateWitness := ⟨i, ⟨rk, foIdxs, timeVals⟩⟩
            set M := (encPlanningScenario A).length
            have huw_frame_le : (frame (encUpdateWitness uw)).length ≤
                (auxWitnessPoly K a b).eval M := by
              set Sbd := (4 * K + 4) * M ^ 2 + (2 * (a + b) + 12) * M + 4
              have hsw_len : (encStepWitness uw.step).length ≤ Sbd := by
                have hidx_le : rk ≤ M :=
                  (Nat.le_of_lt hrk_lt).trans
                    ((length_le_length_encList encInstantaneousRule A.updateRules).trans
                      (encPlanningScenario_updateRules_length_le A))
                have hr_le : (encInstantaneousRule r).length ≤ M :=
                  (length_encList_elem_le' encInstantaneousRule hr).trans
                    (encPlanningScenario_updateRules_length_le A)
                exact (length_encStepWitness_le hbd_i (hd_le_ticks.trans htk_le) hidx_le
                  (hfoLen ▸ (preFoVars_length_le_encIR r).trans hr_le)
                  (htmLen ▸ (preTimeVars_length_le_encIR r).trans hr_le) hfoLt htmLe).trans
                  (stepBound_le_stepP K (a + b) M)
              have hi_le : i ≤ (a + b + 1) * M := by
                have hinit_le : A.initConfig.length ≤ M :=
                  (length_le_length_encList encTimestampedFact A.initConfig).trans
                    (encPlanningScenario_initConfig_length_le A)
                exact hi.trans ((canonTrace_steps_le hPPS hstart hval (by omega)).trans
                  (Nat.mul_le_mul_left _ hinit_le))
              have hi_bit : (encNat i).length ≤ (a + b + 1) * M :=
                (length_encNat_le_self i).trans hi_le
              have hpoly_val : (auxWitnessPoly K a b).eval M =
                  4 * ((a + b + 1) * M) + 2 * Sbd + 8 := by
                simp only [auxWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul,
                  Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Sbd]
                ring
              rw [length_frame, hpoly_val]
              dsimp only [uw] at hsw_len
              simp only [uw, encUpdateWitness_apply, encUpdateWitnessFields, length_encPair]
              omega
            let N := (auxWitnessPoly K a b).eval M
            let wu := frame (encUpdateWitness uw) ++
              List.replicate (N - (frame (encUpdateWitness uw)).length) false
            have hwu_len : wu.length = N := by
              dsimp only [wu]
              rw [List.length_append, List.length_replicate, Nat.add_sub_of_le huw_frame_le]
            have happ_eq : applyUpdateAt K a b d critOpt ((A, w), wu) =
                some (A.withInitConfig S'') := by
              unfold applyUpdateAt
              dsimp only
              rw [decodeFramed_frame_append, capBinaryToUnary_eq]
              dsimp only [uw]
              change (if i ≤ tw.steps.length then some i else none).elim none
                (fun idx => (runTracePrefix K (a + b) critOpt A (tw.steps.take idx)).elim none
                  fun p => if p.1.2 == d then
                    (A.updateRules[rk]?).elim none fun r' =>
                      (execInstCanon K A.alphabet r' p.1.1 foIdxs timeVals).map fun S' =>
                        A.withInitConfig S'
                  else none) = _
              simp only [hi', ↓reduceIte, Option.elim_some, hrun_i, beq_self_eq_true,
                List.getElem?_eq_getElem hrk_lt, hrk_eq, hexec, Option.map_some]
            have hgood_d := hupd_w wu hwu_len d (by omega)
            rw [happ_eq] at hgood_d
            rcases hgood_d with hnone | ⟨A', hA'eq, hA'mem⟩
            · simp at hnone
            · injection hA'eq with hA'eq'
              subst hA'eq'
              have hres_S'' : IsResilientOpt (some K) n (a - d) b (A.withInitConfig S'') := by
                cases critOpt with
                | some _ => exact hA'mem.2.2.2
                | none => exact hA'mem.2.2
              rw [hgt_diff]
              apply (isResilientCanon_iff_isResilientOpt (bound := some K)).mpr
              obtain ⟨τ', hτ'⟩ := hres_S''
              exact ⟨τ', (isResilientTraceOpt_congr_init hS''_eq).mp hτ'⟩
        have hres_opt := (isResilientCanon_iff_isResilientOpt (bound := some K)).mp hres_c
        cases critOpt with
        | some η => exact ⟨hPPS, heta η rfl, hK, hres_opt⟩
        | none => exact ⟨hPPS, hK, hres_opt⟩

/-- **Theorem `thm:upper-bound`** (`main.tex:585-588`):
for any fixed $\eta, K, n, a, b \in \mathbb{N}$ (in particular all $a \in \mathbb{Z}^+$ and
$n, b \in \mathbb{N}$), the $(n, a, b)$-resilience problem for $\eta$-simple progressing planning
scenarios with facts of size at most $K$ belongs to $\Sigma^\mathrm{P}_{2n+1}$. -/
theorem resilienceProblem_mem_SigmaP (η K n a b : ℕ) :
    ResilienceProblem η K n a b ∈ SigmaP (2 * n + 1) encPlanningScenario :=
  resilienceLang_mem_SigmaP K (some η) b n a

/-- **Remark (`main.tex:595-597`)**:
even without assuming $\eta$-simplicity, for any fixed $K, n, a, b \in \mathbb{N}$ the
$(n, a, b)$-resilience problem for progressing planning scenarios with facts of size at most $K$
belongs to $\Sigma^\mathrm{P}_{2n+2}$. -/
theorem unboundedSimpleResilienceProblem_mem_SigmaP (K n a b : ℕ) :
    UnboundedSimpleResilienceProblem K n a b ∈ SigmaP (2 * n + 2) encPlanningScenario :=
  resilienceLang_mem_SigmaP K none b n a

end Papers.arxiv_2401_05585
