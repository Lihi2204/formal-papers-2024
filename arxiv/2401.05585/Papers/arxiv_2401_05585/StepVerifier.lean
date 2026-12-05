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

public import Papers.arxiv_2401_05585.Criticality

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Witness Decoders and Executable Canonical Step Checkers

Defines binary-encoded witnesses (`StepWitness`, `SpecWitness`, `TraceWitness`, `UpdateWitness`,
`NonCritWitness`) with total polynomial-time `Turing.MultiTapeTM.Decoder`s, executable canonical
step and specification checkers (`execTickList`, `execInstCanon`, `execStepCanon`,
`checkSpecWitness`), polynomial-time certificates, and exact soundness and completeness theorems
for Theorem `thm:upper-bound` of *Technical Report: Time-Bounded Resilience* (`arXiv:2401.05585`).

## Main definitions

* `Papers.arxiv_2401_05585.StepWitness`, `Papers.arxiv_2401_05585.SpecWitness`,
  `Papers.arxiv_2401_05585.TraceWitness`, `Papers.arxiv_2401_05585.UpdateWitness`,
  `Papers.arxiv_2401_05585.NonCritWitness` and their encodings and total `Decoder`s.
* `Papers.arxiv_2401_05585.execTickList`, `Papers.arxiv_2401_05585.execInstCanon`,
  `Papers.arxiv_2401_05585.execStepCanon`, `Papers.arxiv_2401_05585.checkSpecWitness`.

## Main results

* `Papers.arxiv_2401_05585.execInstCanon_sound`,
  `Papers.arxiv_2401_05585.execInstCanon_complete`: exact soundness and completeness of
  executable canonical instantaneous steps relative to `StepInstCanon`.
* `Papers.arxiv_2401_05585.execStepCanon_sound`,
  `Papers.arxiv_2401_05585.execStepCanon_complete`: exact soundness and completeness of
  executable system steps relative to `StepCanon`.
* `Papers.arxiv_2401_05585.checkSpecWitness_sound`,
  `Papers.arxiv_2401_05585.checkSpecWitness_complete`: exact soundness and completeness of
  goal and critical specification witnesses.
-/

public section

namespace Papers.arxiv_2401_05585

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Witness Structures, Encodings, and Total Decoders -/

/-- Witness for one system or update transition step: rule index, subterm indices for
precondition first-order variables, and binary timestamp values for precondition time variables. -/
@[ext]
structure StepWitness where
  /-- Index of the applied rule in `systemRules` (or `updateRules`). -/
  ruleIdx : ℕ
  /-- Indices into `configSubterms S` for each variable in `r.preFoVars`. -/
  foIdxs : List ℕ
  /-- Natural-number timestamps for each variable in `r.preTimeVars`. -/
  timeVals : List ℕ
  deriving DecidableEq, Repr

/-- Witness for matching a `ConfigSpec` pair (used for both goal and critical specifications). -/
@[ext]
structure SpecWitness where
  /-- Index of the matched specification pair in `goalSpec` or `critSpec`. -/
  specIdx : ℕ
  /-- Indices into `configSubterms S` for each variable in `p.foVars`. -/
  foIdxs : List ℕ
  /-- Natural-number timestamps for each variable in `p.timeVars`. -/
  timeVals : List ℕ
  deriving DecidableEq, Repr

/-- Witness for a complete canonical system trace ending in a goal configuration. -/
@[ext]
structure TraceWitness where
  /-- Sequence of system step witnesses. -/
  steps : List StepWitness
  /-- Witness that the final configuration satisfies `A.goalSpec`. -/
  goal : SpecWitness
  deriving DecidableEq, Repr

/-- Witness for an adversarial update event along a trace. -/
@[ext]
structure UpdateWitness where
  /-- Configuration index `i ≤ τ.steps.length` at which the update fires. -/
  stepIdx : ℕ
  /-- Step witness naming the update rule index in `A.updateRules` and its substitution. -/
  step : StepWitness
  deriving DecidableEq, Repr

/-- Witness for a critical configuration occurring along a trace (used without $\eta$-simplicity).
-/
@[ext]
structure NonCritWitness where
  /-- Configuration index `i ≤ τ.steps.length` where criticality is witnessed. -/
  stepIdx : ℕ
  /-- Specification witness showing `S_i` matches `A.critSpec`. -/
  crit : SpecWitness
  deriving DecidableEq, Repr

/-- Binary encoding of `StepWitness`. -/
enc_structure encStepWitness : StepWitness where
  ruleIdx : encNat,
  foIdxs : (encList encNat),
  timeVals : (encList encNat)

/-- Binary encoding of `SpecWitness`. -/
enc_structure encSpecWitness : SpecWitness where
  specIdx : encNat,
  foIdxs : (encList encNat),
  timeVals : (encList encNat)

/-- Binary encoding of `TraceWitness`. -/
enc_structure encTraceWitness : TraceWitness where
  steps : (encList encStepWitness),
  goal : encSpecWitness

/-- Binary encoding of `UpdateWitness`. -/
enc_structure encUpdateWitness : UpdateWitness where
  stepIdx : encNat,
  step : encStepWitness

/-- Binary encoding of `NonCritWitness`. -/
enc_structure encNonCritWitness : NonCritWitness where
  stepIdx : encNat,
  crit : encSpecWitness

/-- Total polynomial-time decoder for `StepWitness`. -/
def decoderStepWitness : Decoder encStepWitness :=
  (Decoder.nat.pair (Decoder.nat.list.pair Decoder.nat.list)).map
    (fun t => ⟨t.1, t.2.1, t.2.2⟩)
    (fun w => (w.ruleIdx, (w.foIdxs, w.timeVals)))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Total polynomial-time decoder for `SpecWitness`. -/
def decoderSpecWitness : Decoder encSpecWitness :=
  (Decoder.nat.pair (Decoder.nat.list.pair Decoder.nat.list)).map
    (fun t => ⟨t.1, t.2.1, t.2.2⟩)
    (fun w => (w.specIdx, (w.foIdxs, w.timeVals)))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Total polynomial-time decoder for `TraceWitness`. -/
def decoderTraceWitness : Decoder encTraceWitness :=
  (decoderStepWitness.list.pair decoderSpecWitness).map
    (fun t => ⟨t.1, t.2⟩)
    (fun w => (w.steps, w.goal))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Total polynomial-time decoder for `UpdateWitness`. -/
def decoderUpdateWitness : Decoder encUpdateWitness :=
  (Decoder.nat.pair decoderStepWitness).map
    (fun t => ⟨t.1, t.2⟩)
    (fun w => (w.stepIdx, w.step))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Total polynomial-time decoder for `NonCritWitness`. -/
def decoderNonCritWitness : Decoder encNonCritWitness :=
  (Decoder.nat.pair decoderSpecWitness).map
    (fun t => ⟨t.1, t.2⟩)
    (fun w => (w.stepIdx, w.crit))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Decode a padded framed witness bitstring via a total `Decoder`. -/
@[expose] def decodeFramed {α : Type} {enc : α ↪ List Bool} (D : Decoder enc)
    (bits : List Bool) : α :=
  D.decode (unframe bits)

/-- `decodeFramed D` inverts `frame (enc w) ++ pad` for any padding `pad`. -/
theorem decodeFramed_frame_append {α : Type} {enc : α ↪ List Bool} (D : Decoder enc)
    (w : α) (pad : List Bool) :
    decodeFramed D (frame (enc w) ++ pad) = w := by
  simp [decodeFramed, unframe_frame_append, D.decode_enc]

/-- `decodeFramed D` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_decodeFramed {γ α : Type} {encIn : γ ↪ List Bool}
    {enc : α ↪ List Bool} (D : Decoder enc) {bits : γ → List Bool}
    (hbits : ComputableInPolyTime bits encIn encBits) :
    ComputableInPolyTime (fun x => decodeFramed D (bits x)) encIn enc :=
  D.computableInPolyTime.comp (unframe.comp hbits)

/-- Binary-indexed lookup `l[k]?` as a `scoped fun_prop` rule. -/
@[scoped fun_prop]
theorem listGetElem?_binary_poly {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {k : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (l x)[k x]?) encIn (encOption encA) :=
  computableInPolyTime_getElem?_binary hl hk

/-- Binary-indexed `getD` as a `scoped fun_prop` rule. -/
@[scoped fun_prop]
theorem listGetD_binary_poly {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    (d : α) {l : γ → List α} {k : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (l x).getD (k x) d) encIn encA :=
  listGetD_binary d hl hk

/-- `GroundTerm.gconst` as a `scoped fun_prop` rule. -/
@[scoped fun_prop]
theorem groundTerm_gconst_poly {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → GConst} (hg : ComputableInPolyTime g encIn encGConst) :
    ComputableInPolyTime (fun x => GroundTerm.gconst (g x)) encIn encGroundTerm :=
  computableInPolyTime_groundTerm_gconst.comp hg

/-- `List.zipIdx` as a `scoped fun_prop` rule. -/
@[scoped fun_prop]
theorem listZipIdx_poly {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).zipIdx) encIn (encList (encPair encA encUnary)) :=
  (zipIdx encA).comp hl

/-- `unary_to_binary` as a `scoped fun_prop` rule. -/
@[scoped fun_prop]
theorem unary_to_binary_poly {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime n encIn encNat :=
  unary_to_binary.comp hn

/-- Binary addition as a `scoped fun_prop` rule. -/
@[scoped fun_prop]
theorem binary_add_poly {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => f x + g x) encIn encNat :=
  computableInPolyTime_binary_add' hf hg

/-! ### Executable Canonical Tick, Instantaneous Step, and Specification Checkers -/

/-- Execute the global clock `tick` rule on a configuration list `S`, incrementing the unique
arity-0 `Time` fact's timestamp by `1` (returning `none` unless `S` has a unique `Time` fact
of arity `0`). -/
@[expose] def execTickList (sig : PlanningAlphabet) (S : List TimestampedFact) :
    Option (List TimestampedFact) :=
  if S.countP (fun f => f.atom.pred == sig.timePred && f.atom.args.isEmpty) == 1 &&
      S.countP (fun f => f.atom.pred == sig.timePred) == 1 then
    some (S.map fun f =>
      if f.atom.pred == sig.timePred && f.atom.args.isEmpty then
        ⟨f.atom, f.timestamp + 1⟩
      else f)
  else none

/-- Canonical fresh-constant association list for rule `r` on configuration list `S`. -/
@[expose] def canonFreshAssoc (S : List TimestampedFact) (r : InstantaneousRule) :
    List (FoVar × GroundTerm) :=
  let base := nextFreshIdx S
  r.freshFoVars.zipIdx.map fun q => (q.1, GroundTerm.gconst ⟨q.1.baseType, base + q.2⟩)

/-- Execute one canonical instantaneous step of rule `r` on `S` with witness `(foIdxs, timeVals)`,
enforcing fact-size bound `K` on the resulting configuration. -/
@[expose] def execInstCanon (K : ℕ) (sig : PlanningAlphabet) (r : InstantaneousRule)
    (S : List TimestampedFact) (foIdxs timeVals : List ℕ) : Option (List TimestampedFact) :=
  if foIdxs.length == r.preFoVars.length && timeVals.length == r.preTimeVars.length then
    let subs := configSubterms S
    let foVals := foIdxs.map fun idx => subs.getD idx defaultGroundTerm
    let preFoAssoc := r.preFoVars.zip foVals
    let tmAssoc := r.preTimeVars.zip timeVals
    if (preFoAssoc.all fun q => q.2.inferType sig == some q.1.baseType) &&
        (timeVals.all fun t => S.any fun f => f.timestamp == t) &&
        (r.guards.all (TimeConstraint.evalAssoc tmAssoc)) then
      let fullFoAssoc := preFoAssoc ++ canonFreshAssoc S r
      let preFacts := (r.precondition sig).map (TimestampedFormula.substAssoc fullFoAssoc tmAssoc)
      let postFacts :=
        (r.postcondition sig).map (TimestampedFormula.substAssoc fullFoAssoc tmAssoc)
      (subbagRemove S preFacts).elim none fun rem =>
        let S' := rem ++ postFacts
        if S'.all fun f => decide (f.size ≤ K) then some S' else none
    else none
  else none

/-- Execute one canonical system step of `A` on `S` using witness `sw`, returning `(S', isTick)`. -/
@[expose] def execStepCanon (K : ℕ) (A : PlanningScenario) (S : List TimestampedFact)
    (sw : StepWitness) : Option (List TimestampedFact × Bool) :=
  (A.systemRules[sw.ruleIdx]?).elim none fun r =>
    (ruleToOption r).elim
      ((execTickList A.alphabet S).map fun S' => (S', true))
      (fun ir => (execInstCanon K A.alphabet ir S sw.foIdxs sw.timeVals).map fun S' => (S', false))

/-- Verify that a `SpecWitness` witnesses matching `specs` on configuration list `S`. -/
@[expose] def checkSpecWitness (sig : PlanningAlphabet) (specs : List ConfigSpec)
    (S : List TimestampedFact) (sw : SpecWitness) : Bool :=
  (specs[sw.specIdx]?).elim false fun p =>
    (sw.foIdxs.length == p.foVars.length) &&
    (sw.timeVals.length == p.timeVars.length) &&
    let subs := configSubterms S
    let foVals := sw.foIdxs.map fun idx => subs.getD idx defaultGroundTerm
    matchesSpecAssocBool sig p S (p.foVars.zip foVals) (p.timeVars.zip sw.timeVals)

/-! ### Polynomial-Time Certificates for Executable Step and Specification Checkers -/

/-- `execTickList` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_execTickList {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {S : γ → List TimestampedFact}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact)) :
    ComputableInPolyTime (fun x => execTickList (sig x) (S x)) encIn
      (encOption (encList encTimestampedFact)) := by
  unfold execTickList
  fun_prop

/-- `canonFreshAssoc` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_canonFreshAssoc {γ : Type} {encIn : γ ↪ List Bool}
    {S : γ → List TimestampedFact} {r : γ → InstantaneousRule}
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact))
    (hr : ComputableInPolyTime r encIn encInstantaneousRule) :
    ComputableInPolyTime (fun x => canonFreshAssoc (S x) (r x)) encIn
      (encList (encPair encFoVar encGroundTerm)) := by
  unfold canonFreshAssoc
  fun_prop

/-- `execInstCanon` is computable in polynomial time for any fixed fact-size bound `K`. -/
@[scoped fun_prop]
theorem computableInPolyTime_execInstCanon (K : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {r : γ → InstantaneousRule}
    {S : γ → List TimestampedFact} {foIdxs timeVals : γ → List ℕ}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hr : ComputableInPolyTime r encIn encInstantaneousRule)
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact))
    (hfo : ComputableInPolyTime foIdxs encIn (encList encNat))
    (htm : ComputableInPolyTime timeVals encIn (encList encNat)) :
    ComputableInPolyTime (fun x => execInstCanon K (sig x) (r x) (S x) (foIdxs x) (timeVals x))
      encIn (encOption (encList encTimestampedFact)) := by
  unfold execInstCanon
  fun_prop

/-- `execStepCanon` is computable in polynomial time for any fixed `K`. -/
@[scoped fun_prop]
theorem computableInPolyTime_execStepCanon (K : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → PlanningScenario} {S : γ → List TimestampedFact} {sw : γ → StepWitness}
    (hA : ComputableInPolyTime A encIn encPlanningScenario)
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact))
    (hsw : ComputableInPolyTime sw encIn encStepWitness) :
    ComputableInPolyTime (fun x => execStepCanon K (A x) (S x) (sw x)) encIn
      (encOption (encPair (encList encTimestampedFact) encBool)) := by
  unfold execStepCanon
  fun_prop

/-- `checkSpecWitness` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_checkSpecWitness {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {specs : γ → List ConfigSpec}
    {S : γ → List TimestampedFact} {sw : γ → SpecWitness}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hspecs : ComputableInPolyTime specs encIn (encList encConfigSpec))
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact))
    (hsw : ComputableInPolyTime sw encIn encSpecWitness) :
    ComputableInPolyTime (fun x => checkSpecWitness (sig x) (specs x) (S x) (sw x))
      encIn encBool := by
  unfold checkSpecWitness
  fun_prop

/-! ### Exact Soundness and Completeness of Executable Checkers -/

private theorem lookupFo_append_of_mem_left {l₁ l₂ : List (FoVar × GroundTerm)} {v : FoVar}
    (hv : ∃ a, (v, a) ∈ l₁) :
    lookupFo (l₁ ++ l₂) v = lookupFo l₁ v := by
  simp only [lookupFo_eq_getD]
  cases h : l₁.find? (fun p => p.1 == v) with
  | some q =>
    rw [List.find?_append, h]; rfl
  | none =>
    rcases hv with ⟨a, ha⟩
    have := List.find?_eq_none.mp h (v, a) ha
    simp at this

private theorem lookupFo_append_of_notMem_left {l₁ l₂ : List (FoVar × GroundTerm)} {v : FoVar}
    (hv : ∀ a, (v, a) ∉ l₁) :
    lookupFo (l₁ ++ l₂) v = lookupFo l₂ v := by
  simp only [lookupFo_eq_getD]
  have hnone : l₁.find? (fun p => p.1 == v) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp only [beq_iff_eq]
    intro heq
    exact hv p.2 (by rwa [← heq])
  rw [List.find?_append, hnone]
  rfl


private theorem lookupFo_canonFreshAssoc {S : List TimestampedFact} {r : InstantaneousRule}
    {v : FoVar} (hv : v ∈ r.freshFoVars) :
    lookupFo (canonFreshAssoc S r) v =
      .gconst ⟨v.baseType, nextFreshIdx S + r.freshFoVars.idxOf v⟩ := by
  have hnd : r.freshFoVars.Nodup := List.Nodup.filter _ (List.nodup_dedup _)
  have hzip : canonFreshAssoc S r =
      r.freshFoVars.zip (r.freshFoVars.map fun w =>
        GroundTerm.gconst ⟨w.baseType, nextFreshIdx S + r.freshFoVars.idxOf w⟩) := by
    unfold canonFreshAssoc
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp only [List.length_map, List.length_zipIdx] at hi
    have hidx_eq : r.freshFoVars.idxOf r.freshFoVars[i] = i := by
      have hlt : r.freshFoVars.idxOf r.freshFoVars[i] < r.freshFoVars.length :=
        List.idxOf_lt_length_of_mem (List.getElem_mem hi)
      exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add, hidx_eq]
  rw [hzip]
  exact lookupFo_zip_map hnd _ hv

private theorem list_countP_beq_eq {sig : PlanningAlphabet} (S : List TimestampedFact) :
    (S : Config).countP (fun f => f.atom.pred = sig.timePred) =
      S.countP (fun f => f.atom.pred == sig.timePred) := by
  rw [Multiset.coe_countP]
  congr 1

/-- Soundness of `execTickList`: if `execTickList sig S = some S'`, then there is a global time `t`
such that `StepTick sig ↑S ↑S'`, `S'` preserves length and fact atoms, `HasGlobalTime sig ↑S t`,
and `HasGlobalTime sig ↑S' (t + 1)`. -/
theorem execTickList_sound {sig : PlanningAlphabet} {S S' : List TimestampedFact}
    (h : execTickList sig S = some S') :
    ∃ t : ℕ,
      StepTick sig (S : Config) (S' : Config) ∧
      S'.length = S.length ∧
      (∀ f ∈ S', ∃ g ∈ S,
        f.atom = g.atom ∧ (f.timestamp = g.timestamp ∨ f.timestamp = g.timestamp + 1)) ∧
      Config.HasGlobalTime sig (S : Config) t ∧
      Config.HasGlobalTime sig (S' : Config) (t + 1) := by
  unfold execTickList at h
  split_ifs at h with hcnt
  injection h with hS'
  subst hS'
  simp only [Bool.and_eq_true, beq_iff_eq] at hcnt
  obtain ⟨hcnt0, hcntAll⟩ := hcnt
  have hpos : 0 < S.countP (fun f => f.atom.pred == sig.timePred && f.atom.args.isEmpty) := by omega
  obtain ⟨tf, htf_mem, htf_p⟩ := List.countP_pos_iff.mp hpos
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at htf_p
  obtain ⟨htf_pred, htf_args⟩ := htf_p
  have htf_eq : tf = Config.timeFact sig tf.timestamp := by
    rcases tf with ⟨⟨p, a⟩, ts⟩
    simp only at htf_pred htf_args
    subst htf_pred; subst htf_args; rfl
  have hhas : Config.HasGlobalTime sig (S : Config) tf.timestamp := by
    refine ⟨?_, ?_⟩
    · rw [list_countP_beq_eq]; exact hcntAll
    · rw [← htf_eq]; exact Multiset.mem_coe.mpr htf_mem
  have huniq : ∀ g ∈ S, g.atom.pred = sig.timePred → g = tf := fun g hg hgp =>
    (Config.eq_timeFact_of_hasGlobalTime hhas (Multiset.mem_coe.mpr hg) hgp).trans htf_eq.symm
  have hcnt_tf : S.count tf = 1 := by
    have hge : 1 ≤ S.count tf := List.count_pos_iff.mpr htf_mem
    have hle : S.count tf ≤ S.countP (fun f => f.atom.pred == sig.timePred) := by
      rw [List.count_eq_countP]
      exact List.countP_mono_left fun x _ hx => by
        have hxe : x = tf := beq_iff_eq.mp hx
        subst hxe; exact beq_iff_eq.mpr htf_pred
    omega
  set fstep : TimestampedFact → TimestampedFact := fun f =>
    if f.atom.pred == sig.timePred && f.atom.args.isEmpty then ⟨f.atom, f.timestamp + 1⟩ else f
  have htf_next : fstep tf = Config.timeFact sig (tf.timestamp + 1) := by
    rcases tf with ⟨⟨p, a⟩, ts⟩
    simp only at htf_pred htf_args
    subst htf_pred; subst htf_args
    simp [fstep, Config.timeFact_eq_mk]
  have hother : ∀ g ∈ S, g ≠ tf → fstep g = g := by
    intro g hg hne
    have hnp : g.atom.pred ≠ sig.timePred := fun hp => hne (huniq g hg hp)
    simp [fstep, hnp]
  have hsplit : ∃ l₁ l₂, S = l₁ ++ tf :: l₂ ∧ tf ∉ l₁ ∧ tf ∉ l₂ := by
    obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem htf_mem
    have hcnt' : l₁.count tf + (1 + l₂.count tf) = 1 := by
      have := hcnt_tf
      rw [heq, List.count_append, List.count_cons_self] at this
      omega
    have h1 : tf ∉ l₁ := fun hm => by
      have := List.count_pos_iff.mpr hm; omega
    have h2 : tf ∉ l₂ := fun hm => by
      have := List.count_pos_iff.mpr hm; omega
    exact ⟨l₁, l₂, heq, h1, h2⟩
  obtain ⟨l₁, l₂, hS_eq, hnot1, hnot2⟩ := hsplit
  have hmap1 : l₁.map fstep = l₁ := by
    simpa [List.map_id] using List.map_congr_left (g := id) fun g hg =>
      hother g (hS_eq ▸ List.mem_append_left _ hg) (fun h => hnot1 (h ▸ hg))
  have hmap2 : l₂.map fstep = l₂ := by
    simpa [List.map_id] using List.map_congr_left (g := id) fun g hg =>
      hother g (hS_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hg))
        (fun h => hnot2 (h ▸ hg))
  have hmap_ms : (S.map fstep : Config) =
      ((S : Config) - ({Config.timeFact sig tf.timestamp} : Config)) +
      ({Config.timeFact sig (tf.timestamp + 1)} : Config) := by
    rw [hS_eq, List.map_append, List.map_cons, hmap1, hmap2, htf_next, ← htf_eq]
    have hsub : ((l₁ ++ tf :: l₂ : List TimestampedFact) : Config) - ({tf} : Config) =
        ((l₁ ++ l₂ : List TimestampedFact) : Config) := by
      have heq : ((l₁ ++ tf :: l₂ : List TimestampedFact) : Config) =
          ((l₁ ++ l₂ : List TimestampedFact) : Config) + ({tf} : Config) := by
        rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        ac_rfl
      rw [heq, Multiset.add_sub_cancel_right]
    rw [hsub]
    rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
    ac_rfl
  have hstep : StepTick sig (S : Config) (S.map fstep : Config) :=
    ⟨tf.timestamp, hhas, hmap_ms⟩
  have hhas' : Config.HasGlobalTime sig (S.map fstep : Config) (tf.timestamp + 1) :=
    stepTick_hasGlobalTime hhas hstep
  refine ⟨tf.timestamp, hstep, List.length_map .., fun f hf => ?_, hhas, hhas'⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  refine ⟨g, hg, ?_⟩
  dsimp only [fstep]
  split_ifs <;> simp

/-- Completeness of `execTickList`: if `StepTick sig ↑S T`, then `execTickList sig S = some S'`
with `(S' : Config) = T`. -/
theorem execTickList_complete {sig : PlanningAlphabet} {S : List TimestampedFact} {T : Config}
    (hstep : StepTick sig (S : Config) T) :
    ∃ S', execTickList sig S = some S' ∧ (S' : Config) = T := by
  rcases hstep with ⟨t, hhas, rfl⟩
  have hcntAll : S.countP (fun f => f.atom.pred == sig.timePred) = 1 := by
    rw [← list_countP_beq_eq]
    exact hhas.1
  have ht_list : Config.timeFact sig t ∈ S := Multiset.mem_coe.mp hhas.2
  have hcnt0 : S.countP (fun f => f.atom.pred == sig.timePred && f.atom.args.isEmpty) = 1 := by
    have hle : S.countP (fun f => f.atom.pred == sig.timePred && f.atom.args.isEmpty) ≤
        S.countP (fun f => f.atom.pred == sig.timePred) :=
      List.countP_mono_left fun f _ hf => (Bool.and_eq_true _ _ |>.mp hf).1
    have hge : 1 ≤ S.countP (fun f => f.atom.pred == sig.timePred && f.atom.args.isEmpty) :=
      Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨_, ht_list, by simp [Config.timeFact_eq_mk]⟩)
    omega
  have hex : ∃ S', execTickList sig S = some S' := by
    unfold execTickList
    simp [hcnt0, hcntAll]
  obtain ⟨S', hS'⟩ := hex
  obtain ⟨t', hstep', _, _, _, _⟩ := execTickList_sound hS'
  refine ⟨S', hS', ?_⟩
  rcases hstep' with ⟨t'', hhas'', hT'⟩
  have heq_t : t'' = t := hhas''.unique hhas
  subst heq_t
  exact hT'

/-- Soundness of `execInstCanon`: if `execInstCanon K sig r S foIdxs timeVals = some S'`, then
`StepInstCanon sig r S ↑S'` and `Config.BoundedSize K ↑S'`. -/
theorem execInstCanon_sound {K : ℕ} {sig : PlanningAlphabet} {r : InstantaneousRule}
    {S S' : List TimestampedFact} {foIdxs timeVals : List ℕ}
    (h : execInstCanon K sig r S foIdxs timeVals = some S') :
    StepInstCanon sig r S (S' : Config) ∧ Config.BoundedSize K (S' : Config) := by
  unfold execInstCanon at h
  split_ifs at h with hlen
  simp only [Bool.and_eq_true, beq_iff_eq] at hlen
  obtain ⟨hfoLen, htmLen⟩ := hlen
  dsimp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨hwt, htm_S⟩, hgds⟩ := hchk
  set subs := configSubterms S
  set foVals := foIdxs.map fun idx => subs.getD idx defaultGroundTerm
  set preFoAssoc := r.preFoVars.zip foVals
  set tmAssoc := r.preTimeVars.zip timeVals
  set fullFoAssoc := preFoAssoc ++ canonFreshAssoc S r
  set preFacts := (r.precondition sig).map (TimestampedFormula.substAssoc fullFoAssoc tmAssoc)
  set postFacts := (r.postcondition sig).map (TimestampedFormula.substAssoc fullFoAssoc tmAssoc)
  cases hsub : subbagRemove S preFacts with
  | none => rw [hsub] at h; cases h
  | some rem =>
    rw [hsub] at h
    dsimp only [Option.elim_some] at h
    split_ifs at h with hbd
    injection h with hS'
    subst hS'
    obtain ⟨hpre_le, hrem_eq⟩ := subbagRemove_eq_some_spec hsub
    let σ : GroundSubst := substOfAssocs preFoAssoc tmAssoc
    have hfoLen' : r.preFoVars.length = foVals.length := by simp [foVals, hfoLen]
    have htmLen' : r.preTimeVars.length = timeVals.length := htmLen.symm
    have hnd_pre : r.preFoVars.Nodup := List.nodup_dedup _
    have hnd_tm : r.preTimeVars.Nodup := List.nodup_dedup _
    have hdisj : ∀ v ∈ r.preFoVars, v ∉ r.freshFoVars := fun v hv hfr => by
      have hmem := (List.mem_filter.mp hfr).2
      simp [hv] at hmem
    have hfull_eq_canon : ∀ v ∈ r.postFoVars ++ r.preFoVars,
        lookupFo fullFoAssoc v = (canonFreshSubst S r σ).fo v := by
      intro v hv
      rw [canonFreshSubst_fo]
      by_cases hfr : v ∈ r.freshFoVars
      · have hfr_ct : r.freshFoVars.contains v = true := List.contains_iff_mem.mpr hfr
        simp only [hfr_ct, ↓reduceIte]
        have hnot_pre : v ∉ r.preFoVars := fun hp => hdisj v hp hfr
        rw [lookupFo_append_of_notMem_left (fun a ha => hnot_pre (List.of_mem_zip ha).1)]
        exact lookupFo_canonFreshAssoc hfr
      · have hfr_ct : r.freshFoVars.contains v = false := by
          rw [Bool.eq_false_iff]; intro hc; exact hfr (List.contains_iff_mem.mp hc)
        simp only [hfr_ct, Bool.false_eq_true, ↓reduceIte]
        by_cases hpre : v ∈ r.preFoVars
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpre
          have hmem_zip : (r.preFoVars[i], foVals[i]'(by omega)) ∈ preFoAssoc := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by simp [preFoAssoc, hi, ← hfoLen'],
              by simp only [preFoAssoc, List.getElem_zip]⟩
          rw [lookupFo_append_of_mem_left ⟨_, hmem_zip⟩]
          rfl
        · exfalso
          have hv_post : v ∈ r.postFoVars := by
            rcases List.mem_append.mp hv with hp | hp
            · exact hp
            · exact absurd hp hpre
          have hnot_ct : (!r.preFoVars.contains v) = true := by simp [hpre]
          exact hfr (List.mem_filter.mpr ⟨hv_post, hnot_ct⟩)
    have hpre_eq_canon : preFacts =
        (r.precondition sig).map (TimestampedFormula.subst (canonFreshSubst S r σ)) := by
      refine List.map_congr_left fun f hf => TimestampedFormula.subst_congr (fun v hv => ?_) rfl
      have hv_pre : v ∈ r.preFoVars := by
        simp only [InstantaneousRule.precondition_eq_cons_append, List.cons_append, List.mem_cons,
          List.mem_append] at hf
        rcases hf with rfl | hsc | hco
        · simp [InstantaneousRule.timeFormula_eq_mk, AtomicFormula.foVars_eq_flatMap] at hv
        · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f, List.mem_append_left _ hsc, hv⟩)
        · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f, List.mem_append_right _ hco, hv⟩)
      exact hfull_eq_canon v (List.mem_append_right _ hv_pre)
    have hpost_eq_canon : postFacts =
        (r.postcondition sig).map (TimestampedFormula.subst (canonFreshSubst S r σ)) := by
      refine List.map_congr_left fun f hf => TimestampedFormula.subst_congr (fun v hv => ?_) rfl
      have hv_post : v ∈ r.postFoVars := by
        simp only [InstantaneousRule.postcondition_eq_cons_append, List.cons_append, List.mem_cons,
          List.mem_append] at hf
        rcases hf with rfl | hsc | hcr
        · simp [InstantaneousRule.timeFormula_eq_mk, AtomicFormula.foVars_eq_flatMap] at hv
        · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f, List.mem_append_left _ hsc, hv⟩)
        · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f, List.mem_append_right _ hcr, hv⟩)
      exact hfull_eq_canon v (List.mem_append_left _ hv_post)
    have hpre_le_canon :
        (((r.precondition sig).map (TimestampedFormula.subst (canonFreshSubst S r σ))) : Config) ≤
          (S : Config) := by
      rwa [← hpre_eq_canon]
    have hmatch : MatchesRule sig r (S : Config) (canonFreshSubst S r σ) := by
      refine ⟨fun v hv => ?_, fun tv htv => ?_, fun v hv => ?_, fun v₁ hv₁ v₂ hv₂ heq => ?_,
        hpre_le_canon, fun c hc => hgds c hc⟩
      · have hnot_fr : v ∉ r.freshFoVars := hdisj v hv
        have hfo_eq : (canonFreshSubst S r σ).fo v = σ.fo v := by simp [canonFreshSubst_fo, hnot_fr]
        refine ⟨?_, ?_⟩
        · obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hv)
          obtain ⟨t, ht, hvt⟩ := List.mem_flatMap.mp hvf
          have hf_pre : f ∈ r.precondition sig := by
            simp only [InstantaneousRule.precondition_eq_cons_append, List.cons_append,
              List.mem_cons,
              List.mem_append]
            rcases List.mem_append.mp hf with hsc | hco
            · exact Or.inr (Or.inl hsc)
            · exact Or.inr (Or.inr hco)
          have hfact_S : f.subst (canonFreshSubst S r σ) ∈ (S : Config) :=
            Multiset.mem_of_le hpre_le_canon (Multiset.mem_coe.mpr (List.mem_map_of_mem hf_pre))
          exact ⟨f.subst (canonFreshSubst S r σ), hfact_S,
            List.mem_flatMap.mpr ⟨t.subst (canonFreshSubst S r σ).fo, List.mem_map_of_mem ht,
              GroundTerm.subst_mem_subterms _ t v hvt⟩⟩
        · rw [hfo_eq]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
          have hmem_zip : (r.preFoVars[i], foVals[i]'(by omega)) ∈ preFoAssoc := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by simp [preFoAssoc, hi, ← hfoLen'],
              by simp only [preFoAssoc, List.getElem_zip]⟩
          have hlk := lookup_zip_eq (d := defaultGroundTerm) hnd_pre hfoLen' hi
          have hty := beq_iff_eq.mp (hwt (r.preFoVars[i], foVals[i]'(by omega)) hmem_zip)
          have hσi : σ.fo r.preFoVars[i] = foVals[i]'(by omega) := hlk
          rw [hσi]
          exact hty
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htv
        have hlk := lookup_zip_eq (d := 0) hnd_tm htmLen' hi
        have hti : (canonFreshSubst S r σ).time r.preTimeVars[i] = timeVals[i]'(by omega) := hlk
        rw [hti]
        have hany := htm_S (timeVals[i]'(by omega)) (List.getElem_mem (by omega))
        obtain ⟨f, hf, hfeq⟩ := List.any_eq_true.mp hany
        exact ⟨f, Multiset.mem_coe.mpr hf, beq_iff_eq.mp hfeq⟩
      · refine ⟨⟨v.baseType, nextFreshIdx S + r.freshFoVars.idxOf v⟩,
          by simp [canonFreshSubst_fo, hv], rfl, fun hmem => ?_⟩
        have hlt := idx_lt_nextFreshIdx hmem
        simp only at hlt
        omega
      · simp only [canonFreshSubst_fo, List.contains_eq_mem, hv₁, hv₂, decide_true, ↓reduceIte,
          GroundTerm.gconst.injEq, GConst.mk.injEq] at heq
        have hidx : r.freshFoVars.idxOf v₁ = r.freshFoVars.idxOf v₂ := by omega
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv₁)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv₂)
        rw [← h1, ← h2]
        congr 1
    have hS'_eq : ((rem ++ postFacts : List TimestampedFact) : Config) =
        ((S : Config) -
          ((r.precondition sig).map
            (TimestampedFormula.subst (canonFreshSubst S r σ)) : Config)) +
        ((r.postcondition sig).map
          (TimestampedFormula.subst (canonFreshSubst S r σ)) : Config) := by
      rw [← Multiset.coe_add, hrem_eq, ← hpre_eq_canon, ← hpost_eq_canon]
    refine ⟨⟨σ, hmatch, hS'_eq⟩, fun f hf => ?_⟩
    simp only [List.all_eq_true, decide_eq_true_eq] at hbd
    exact hbd f (Multiset.mem_coe.mp hf)

/-- Completeness of `execInstCanon`: for any well-formed rule `r`, if `StepInstCanon sig r S T`
and `Config.BoundedSize K T`, there exist bounded witness lists `(foIdxs, timeVals)` (every index
`< (configSubterms S).length` and every timestamp `≤` the max timestamp of `S`) such that
`execInstCanon K sig r S foIdxs timeVals = some S'` with `(S' : Config) = T`. -/
theorem execInstCanon_complete {K : ℕ} {sig : PlanningAlphabet} {r : InstantaneousRule}
    {S : List TimestampedFact} {T : Config}
    (hr : r.WellFormed sig)
    (hstep : StepInstCanon sig r S T) (hbd : Config.BoundedSize K T) :
    ∃ (foIdxs timeVals : List ℕ) (S' : List TimestampedFact),
      foIdxs.length = r.preFoVars.length ∧
      timeVals.length = r.preTimeVars.length ∧
      (∀ idx ∈ foIdxs, idx < (configSubterms S).length) ∧
      (∀ t ∈ timeVals, ∃ f ∈ S, t ≤ f.timestamp) ∧
      execInstCanon K sig r S foIdxs timeVals = some S' ∧
      (S' : Config) = T := by
  rcases hstep with ⟨σ, ⟨hfo, htm, _, _, hpre_le, hgds⟩, rfl⟩
  set σc := canonFreshSubst S r σ
  set subs := configSubterms S
  have hsub_mem : ∀ v ∈ r.preFoVars, σc.fo v ∈ subs := by
    intro v hv
    obtain ⟨f, hf, hsub_f⟩ := (hfo v hv).1
    exact List.mem_flatMap.mpr ⟨f, Multiset.mem_coe.mp hf, hsub_f⟩
  let foIdxs := r.preFoVars.map fun v => subs.idxOf (σc.fo v)
  let timeVals := r.preTimeVars.map σc.time
  have hfoLen : foIdxs.length = r.preFoVars.length := List.length_map ..
  have htmLen : timeVals.length = r.preTimeVars.length := List.length_map ..
  have hfoIdxLt : ∀ idx ∈ foIdxs, idx < subs.length := by
    intro idx hidx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hidx
    exact List.idxOf_lt_length_iff.mpr (hsub_mem v hv)
  have htmLe : ∀ t ∈ timeVals, ∃ f ∈ S, t ≤ f.timestamp := by
    intro t ht
    obtain ⟨tv, htv, rfl⟩ := List.mem_map.mp ht
    obtain ⟨f, hf, hts⟩ := htm tv htv
    exact ⟨f, Multiset.mem_coe.mp hf, le_of_eq hts.symm⟩
  have hfoVals_eq : (foIdxs.map fun idx => subs.getD idx defaultGroundTerm) =
      r.preFoVars.map σc.fo := by
    simp only [foIdxs, List.map_map, Function.comp_def]
    refine List.map_congr_left fun v hv => ?_
    have hlt := List.idxOf_lt_length_iff.mpr (hsub_mem v hv)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_idxOf hlt]
  let preFoAssoc := r.preFoVars.zip (foIdxs.map fun idx => subs.getD idx defaultGroundTerm)
  let tmAssoc := r.preTimeVars.zip timeVals
  let fullFoAssoc := preFoAssoc ++ canonFreshAssoc S r
  have hpreFoAssoc_eq : preFoAssoc = r.preFoVars.zip (r.preFoVars.map σc.fo) := by
    dsimp only [preFoAssoc]
    rw [hfoVals_eq]
  have hnd_pre : r.preFoVars.Nodup := List.nodup_dedup _
  have hnd_tm : r.preTimeVars.Nodup := List.nodup_dedup _
  have htm_eq : ∀ tv ∈ r.preTimeVars, lookupTime tmAssoc tv = σc.time tv := fun tv htv =>
    lookupTime_zip_map hnd_tm σc.time htv
  have hfo_pre_eq : ∀ v ∈ r.preFoVars, lookupFo preFoAssoc v = σc.fo v := fun v hv => by
    rw [hpreFoAssoc_eq]
    exact lookupFo_zip_map hnd_pre σc.fo hv
  have hwt_bool : (preFoAssoc.all fun q => q.2.inferType sig == some q.1.baseType) = true := by
    rw [List.all_eq_true]
    intro q hq
    rw [hpreFoAssoc_eq] at hq
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, List.length_map, min_self] at hi
    rw [List.getElem_zip, List.getElem_map] at heq
    subst heq
    exact beq_iff_eq.mpr (hfo _ (List.getElem_mem hi)).2
  have hgds_bool : (r.guards.all (TimeConstraint.evalAssoc tmAssoc)) = true := by
    rw [List.all_eq_true]
    intro c hc
    have hwf := hr
    simp only [InstantaneousRule.wellFormed_iff_isWellFormedBool,
      InstantaneousRule.isWellFormedBool_eq_and, Bool.and_eq_true,
      List.all_eq_true, List.contains_iff_mem] at hwf
    have ⟨hlhs, hrhs⟩ := hwf.2 c hc
    simp only [TimeConstraint.evalAssoc_eq_eval]
    rw [TimeConstraint.eval_congr (htm_eq c.lhs hlhs) (htm_eq c.rhs hrhs)]
    exact hgds c hc
  have hfull_eq : ∀ v ∈ r.postFoVars ++ r.preFoVars,
      lookupFo fullFoAssoc v = σc.fo v := by
    intro v hv
    by_cases hfr : v ∈ r.freshFoVars
    · have hnot_pre : v ∉ r.preFoVars := by
        have hmem := (List.mem_filter.mp hfr).2
        simp only [Bool.not_eq_true', Bool.eq_false_iff, List.contains_eq_mem] at hmem
        simpa using hmem
      rw [lookupFo_append_of_notMem_left (fun a ha => hnot_pre (List.of_mem_zip ha).1),
        lookupFo_canonFreshAssoc hfr]
      simp [σc, canonFreshSubst_fo, hfr]
    · have hpre : v ∈ r.preFoVars := by
        rcases List.mem_append.mp hv with hp | hp
        · by_contra hnot
          exact hfr (List.mem_filter.mpr ⟨hp, by simp [hnot]⟩)
        · exact hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpre
      have hmem_zip : (r.preFoVars[i], σc.fo r.preFoVars[i]) ∈ preFoAssoc := by
        rw [hpreFoAssoc_eq, List.mem_iff_getElem]
        exact ⟨i, by simp [hi], by simp⟩
      rw [lookupFo_append_of_mem_left ⟨_, hmem_zip⟩]
      exact hfo_pre_eq _ hpre
  have hpre_map : (r.precondition sig).map (TimestampedFormula.substAssoc fullFoAssoc tmAssoc) =
      (r.precondition sig).map (TimestampedFormula.subst σc) := by
    refine List.map_congr_left fun f hf => TimestampedFormula.subst_congr (fun v hv => ?_) ?_
    · have hv_pre : v ∈ r.preFoVars := by
        simp only [InstantaneousRule.precondition_eq_cons_append, List.cons_append, List.mem_cons,
          List.mem_append] at hf
        rcases hf with rfl | hsc | hco
        · simp [InstantaneousRule.timeFormula_eq_mk, AtomicFormula.foVars_eq_flatMap] at hv
        · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f, List.mem_append_left _ hsc, hv⟩)
        · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f, List.mem_append_right _ hco, hv⟩)
      exact hfull_eq v (List.mem_append_right _ hv_pre)
    · have htv_pre : f.timeVar ∈ r.preTimeVars := by
        simp only [InstantaneousRule.precondition_eq_cons_append, List.cons_append, List.mem_cons,
          List.mem_append] at hf
        rcases hf with rfl | hsc | hco
        · exact List.mem_dedup.mpr List.mem_cons_self
        · exact List.mem_dedup.mpr (List.mem_cons_of_mem _
            (List.mem_map_of_mem (List.mem_append_left _ hsc)))
        · exact List.mem_dedup.mpr (List.mem_cons_of_mem _
            (List.mem_map_of_mem (List.mem_append_right _ hco)))
      exact htm_eq f.timeVar htv_pre
  have hpost_map : (r.postcondition sig).map (TimestampedFormula.substAssoc fullFoAssoc tmAssoc) =
      (r.postcondition sig).map (TimestampedFormula.subst σc) := by
    refine List.map_congr_left fun f hf => TimestampedFormula.subst_congr (fun v hv => ?_) ?_
    · have hv_post : v ∈ r.postFoVars := by
        simp only [InstantaneousRule.postcondition_eq_cons_append, List.cons_append, List.mem_cons,
          List.mem_append] at hf
        rcases hf with rfl | hsc | hcr
        · simp [InstantaneousRule.timeFormula_eq_mk, AtomicFormula.foVars_eq_flatMap] at hv
        · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f, List.mem_append_left _ hsc, hv⟩)
        · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f, List.mem_append_right _ hcr, hv⟩)
      exact hfull_eq v (List.mem_append_left _ hv_post)
    · have htv_pre : f.timeVar ∈ r.preTimeVars := by
        simp only [InstantaneousRule.postcondition_eq_cons_append, List.cons_append, List.mem_cons,
          List.mem_append] at hf
        rcases hf with rfl | hsc | hcr
        · exact List.mem_dedup.mpr List.mem_cons_self
        · exact List.mem_dedup.mpr (List.mem_cons_of_mem _
            (List.mem_map_of_mem (List.mem_append_left _ hsc)))
        · have hwf := hr
          simp only [InstantaneousRule.wellFormed_iff_isWellFormedBool,
            InstantaneousRule.isWellFormedBool_eq_and,
            Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
          rw [(hwf.1.1.2 f hcr).2]
          exact List.mem_dedup.mpr List.mem_cons_self
      exact htm_eq f.timeVar htv_pre
  obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.mp
    ((subbagRemove_isSome_iff S _).mpr (hpre_map ▸ hpre_le))
  obtain ⟨_, hrem_ms⟩ := subbagRemove_eq_some_spec hrem
  let S' := rem ++ (r.postcondition sig).map (TimestampedFormula.substAssoc fullFoAssoc tmAssoc)
  have hS'_ms : (S' : Config) =
      ((S : Config) - ((r.precondition sig).map (TimestampedFormula.subst σc) : Config)) +
      ((r.postcondition sig).map (TimestampedFormula.subst σc) : Config) := by
    change ((rem ++ _ : List TimestampedFact) : Config) = _
    rw [← Multiset.coe_add, hrem_ms, hpre_map, hpost_map]
  have hbd_bool : (S'.all fun f => decide (f.size ≤ K)) = true := by
    rw [List.all_eq_true]
    intro f hf
    exact decide_eq_true (hbd f (hS'_ms ▸ Multiset.mem_coe.mpr hf))
  have htm_bool : (timeVals.all fun t => S.any fun f => f.timestamp == t) = true := by
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨tv, htv, rfl⟩ := List.mem_map.mp ht
    obtain ⟨f, hf, hts⟩ := htm tv htv
    exact List.any_eq_true.mpr ⟨f, Multiset.mem_coe.mp hf, beq_iff_eq.mpr hts⟩
  refine ⟨foIdxs, timeVals, S', hfoLen, htmLen, hfoIdxLt, htmLe, ?_, hS'_ms⟩
  unfold execInstCanon
  change (if foIdxs.length == r.preFoVars.length && timeVals.length == r.preTimeVars.length then
    if (preFoAssoc.all fun q => q.2.inferType sig == some q.1.baseType) &&
        (timeVals.all fun t => S.any fun f => f.timestamp == t) &&
        r.guards.all (TimeConstraint.evalAssoc tmAssoc) then
      (subbagRemove S
        ((r.precondition sig).map (TimestampedFormula.substAssoc fullFoAssoc tmAssoc))).elim none
        fun rem' =>
          let T' := rem' ++
            (r.postcondition sig).map (TimestampedFormula.substAssoc fullFoAssoc tmAssoc)
          if T'.all fun f => decide (f.size ≤ K) then some T' else none
    else none else none) = some S'
  simp only [hfoLen, htmLen, beq_self_eq_true, Bool.and_self, ↓reduceIte, hwt_bool, htm_bool,
    hgds_bool, hrem, Option.elim_some]
  simpa [S'] using hbd_bool

/-- Soundness of `checkSpecWitness`. -/
theorem checkSpecWitness_sound {sig : PlanningAlphabet} {specs : List ConfigSpec}
    {S : List TimestampedFact} {sw : SpecWitness}
    (h : checkSpecWitness sig specs S sw = true) :
    ∃ p ∈ specs, ∃ σ, MatchesSpec sig p (S : Config) σ := by
  unfold checkSpecWitness at h
  cases hp : specs[sw.specIdx]? with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only [Option.elim_some, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hfoLen, _⟩, hmatch⟩ := h
    have hfoValsLen :
        (sw.foIdxs.map fun idx => (configSubterms S).getD idx defaultGroundTerm).length =
          p.foVars.length := by simp [hfoLen]
    exact ⟨p, List.mem_of_getElem? hp, _, (matchesSpecAssocBool_eq_true_iff hfoValsLen).mp hmatch⟩

/-- Completeness of `checkSpecWitness` with exact index and timestamp bounds. -/
theorem checkSpecWitness_complete {sig : PlanningAlphabet} {specs : List ConfigSpec}
    {S : List TimestampedFact} {kind : PredKind}
    (hwf : ∀ p ∈ specs, p.WellFormed sig kind)
    (h : ∃ p ∈ specs, ∃ σ, MatchesSpec sig p (S : Config) σ) :
    ∃ sw : SpecWitness,
      sw.specIdx < specs.length ∧
      (∃ p ∈ specs, sw.foIdxs.length = p.foVars.length ∧ sw.timeVals.length = p.timeVars.length) ∧
      (∀ idx ∈ sw.foIdxs, idx < (configSubterms S).length) ∧
      (∀ t ∈ sw.timeVals, ∃ f ∈ S, t ≤ f.timestamp) ∧
      checkSpecWitness sig specs S sw = true := by
  rcases h with ⟨p, hp, σ, hwt, hsub, hgds⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  set p := specs[k]
  have hp_mem : p ∈ specs := List.getElem_mem hk
  have hpw := hwf p hp_mem
  simp only [ConfigSpec.wellFormed_iff_isWellFormedBool, ConfigSpec.isWellFormedBool_eq_and,
    Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, List.contains_iff_mem] at hpw
  set subs := configSubterms S
  have hsub_mem : ∀ v ∈ p.foVars, σ.fo v ∈ subs := by
    intro v hv
    obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hv)
    obtain ⟨t, ht, hvt⟩ := List.mem_flatMap.mp hvf
    have hfact_S : f.subst σ ∈ S :=
      Multiset.mem_coe.mp (Multiset.mem_of_le hsub (Multiset.mem_coe.mpr (List.mem_map_of_mem hf)))
    exact List.mem_flatMap.mpr ⟨f.subst σ, hfact_S,
      List.mem_flatMap.mpr ⟨t.subst σ.fo, List.mem_map_of_mem ht,
        GroundTerm.subst_mem_subterms σ.fo t v hvt⟩⟩
  let sw : SpecWitness :=
    ⟨k, p.foVars.map fun v => subs.idxOf (σ.fo v), p.timeVars.map σ.time⟩
  have hfoLen : sw.foIdxs.length = p.foVars.length := List.length_map ..
  have htmLen : sw.timeVals.length = p.timeVars.length := List.length_map ..
  have hfoIdxLt : ∀ idx ∈ sw.foIdxs, idx < subs.length := by
    intro idx hidx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hidx
    exact List.idxOf_lt_length_iff.mpr (hsub_mem v hv)
  have htmLe : ∀ t ∈ sw.timeVals, ∃ f ∈ S, t ≤ f.timestamp := by
    intro t ht
    obtain ⟨tv, htv, rfl⟩ := List.mem_map.mp ht
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp htv)
    have hfact_S : f.subst σ ∈ S :=
      Multiset.mem_coe.mp (Multiset.mem_of_le hsub (Multiset.mem_coe.mpr (List.mem_map_of_mem hf)))
    exact ⟨f.subst σ, hfact_S, by simp [TimestampedFormula.subst_eq_mk]⟩
  have hfoVals_eq : (sw.foIdxs.map fun idx => subs.getD idx defaultGroundTerm) =
      p.foVars.map σ.fo := by
    simp only [sw, List.map_map, Function.comp_def]
    refine List.map_congr_left fun v hv => ?_
    have hlt := List.idxOf_lt_length_iff.mpr (hsub_mem v hv)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_idxOf hlt]
  refine ⟨sw, hk, ⟨p, hp_mem, hfoLen, htmLen⟩, hfoIdxLt, htmLe, ?_⟩
  unfold checkSpecWitness
  rw [List.getElem?_eq_getElem hk]
  change ((sw.foIdxs.length == p.foVars.length) && (sw.timeVals.length == p.timeVars.length) &&
    matchesSpecAssocBool sig p S
      (p.foVars.zip (sw.foIdxs.map fun idx => subs.getD idx defaultGroundTerm))
      (p.timeVars.zip sw.timeVals)) = true
  simp only [hfoLen, htmLen, beq_self_eq_true, Bool.and_self, Bool.true_and]
  rw [matchesSpecAssocBool_eq_true_iff (by simp [hfoLen]), hfoVals_eq]
  let σ' := substOfAssocs
    (p.foVars.zip (p.foVars.map σ.fo)) (p.timeVars.zip (p.timeVars.map σ.time))
  have hfoEq : ∀ v ∈ p.foVars, σ'.fo v = σ.fo v := fun v hv =>
    lookupFo_zip_map (List.nodup_dedup _) σ.fo hv
  have htmEq : ∀ tv ∈ p.timeVars, σ'.time tv = σ.time tv := fun tv htv =>
    lookupTime_zip_map (List.nodup_dedup _) σ.time htv
  refine ⟨fun v hv => by rw [hfoEq v hv]; exact hwt v hv, ?_, fun c hc => ?_⟩
  · have hmap : p.facts.map (TimestampedFormula.subst σ') =
        p.facts.map (TimestampedFormula.subst σ) :=
      List.map_congr_left fun f hf => TimestampedFormula.subst_congr
        (fun v hv => hfoEq v (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f, hf, hv⟩)))
        (htmEq f.timeVar (List.mem_dedup.mpr (List.mem_map_of_mem hf)))
    rwa [hmap]
  · have ⟨hlhs, hrhs⟩ := hpw.2 c hc
    rw [TimeConstraint.eval_congr (htmEq c.lhs hlhs) (htmEq c.rhs hrhs)]
    exact hgds c hc

/-- Soundness of `execStepCanon`: if `execStepCanon K A S sw = some (S', isTick)`, then there
exists `r ∈ A.systemRules` with `StepCanon A.alphabet r S ↑S'`, `isTick = (r == .tick)`, and
`Config.BoundedSize K ↑S'` (assuming `Config.BoundedSize K ↑S`). -/
theorem execStepCanon_sound {K : ℕ} {A : PlanningScenario} {S S' : List TimestampedFact}
    {sw : StepWitness} {isTick : Bool}
    (hK : Config.BoundedSize K (S : Config))
    (h : execStepCanon K A S sw = some (S', isTick)) :
    ∃ r ∈ A.systemRules,
      StepCanon A.alphabet r S (S' : Config) ∧
      isTick = (r == .tick) ∧
      Config.BoundedSize K (S' : Config) := by
  unfold execStepCanon at h
  cases hget : A.systemRules[sw.ruleIdx]? with
  | none => rw [hget] at h; cases h
  | some r =>
    rw [hget] at h
    have hr_mem : r ∈ A.systemRules := List.mem_of_getElem? hget
    cases r with
    | tick =>
      simp only [Option.elim_some, ruleToOption_tick, Option.elim_none, Option.map_eq_some_iff,
        Prod.mk.injEq] at h
      obtain ⟨T', htick, rfl, rfl⟩ := h
      obtain ⟨_, hstep, _, hfacts, _, _⟩ := execTickList_sound htick
      refine ⟨.tick, hr_mem, hstep, by simp, fun f hf => ?_⟩
      obtain ⟨g, hg, hat, _⟩ := hfacts f (Multiset.mem_coe.mp hf)
      have := hK g (Multiset.mem_coe.mpr hg)
      simpa [TimestampedFact.size_eq_atom_size, hat] using this
    | inst ir =>
      simp only [Option.elim_some, ruleToOption_inst, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨T', hinst, rfl, rfl⟩ := h
      obtain ⟨hstep, hK'⟩ := execInstCanon_sound hinst
      exact ⟨.inst ir, hr_mem, hstep, by simp, hK'⟩

/-- Completeness of `execStepCanon`: if `r ∈ A.systemRules`, `StepCanon A.alphabet r S T`,
`Config.BoundedSize K T`, and all instantaneous system rules of `A` are well-formed, then there
exist a bounded `StepWitness` `sw` and list `S'` with
`execStepCanon K A S sw = some (S', r == .tick)` and `(S' : Config) = T`. -/
theorem execStepCanon_complete {K : ℕ} {A : PlanningScenario} {r : Rule}
    {S : List TimestampedFact} {T : Config}
    (hr_mem : r ∈ A.systemRules)
    (hr_wf : ∀ ir, Rule.inst ir ∈ A.systemRules → ir.WellFormed A.alphabet)
    (hstep : StepCanon A.alphabet r S T)
    (hbd : Config.BoundedSize K T) :
    ∃ (sw : StepWitness) (S' : List TimestampedFact),
      sw.ruleIdx < A.systemRules.length ∧
      (match r with
        | .tick => sw.foIdxs = [] ∧ sw.timeVals = []
        | .inst ir =>
          sw.foIdxs.length = ir.preFoVars.length ∧
          sw.timeVals.length = ir.preTimeVars.length) ∧
      (∀ idx ∈ sw.foIdxs, idx < (configSubterms S).length) ∧
      (∀ t ∈ sw.timeVals, ∃ f ∈ S, t ≤ f.timestamp) ∧
      execStepCanon K A S sw = some (S', r == .tick) ∧
      (S' : Config) = T := by
  cases r with
  | tick =>
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hr_mem
    obtain ⟨S', htick, hS'⟩ := execTickList_complete hstep
    refine ⟨⟨k, [], []⟩, S', hk, ⟨rfl, rfl⟩, by simp, by simp, ?_, hS'⟩
    unfold execStepCanon
    rw [List.getElem?_eq_getElem hk, hget]
    simp [ruleToOption_tick, htick]
  | inst ir =>
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hr_mem
    obtain ⟨foIdxs, timeVals, S', hfoLen, htmLen, hfoLt, htmLe, hinst, hS'⟩ :=
      execInstCanon_complete (hr_wf ir hr_mem) hstep hbd
    refine ⟨⟨k, foIdxs, timeVals⟩, S', hk, ⟨hfoLen, htmLen⟩, hfoLt, htmLe, ?_, hS'⟩
    unfold execStepCanon
    rw [List.getElem?_eq_getElem hk, hget]
    simp [ruleToOption_inst, hinst]

/-- Expansion equation for `execStepCanon`. -/
theorem execStepCanon_eq_elim (K : ℕ) (A : PlanningScenario) (S : List TimestampedFact)
    (sw : StepWitness) :
    execStepCanon K A S sw =
      (A.systemRules[sw.ruleIdx]?).elim none fun r =>
        (ruleToOption r).elim
          ((execTickList A.alphabet S).map fun S' => (S', true))
          (fun ir =>
            (execInstCanon K A.alphabet ir S sw.foIdxs sw.timeVals).map fun S' => (S', false)) :=
  rfl

end Papers.arxiv_2401_05585
