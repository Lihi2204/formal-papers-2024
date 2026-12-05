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

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
public import Papers.arxiv_2401_05585.PolyTimeOps

/-!
# Polynomial-Time Criticality Decider for $\eta$-Simple Specifications (`prop:BPTS-poly`)

Formalizes Proposition `prop:BPTS-poly` (referenced at `main.tex:522`, Sections 2.3 and 4) of
*Technical Report: Time-Bounded Resilience* (`arXiv:2401.05585`): for any fixed bound $\eta$,
deciding whether a configuration is critical with respect to an $\eta$-simple critical
specification is solvable in polynomial time (`P`).

## Main definitions

* `Papers.arxiv_2401_05585.configSubterms`, `Papers.arxiv_2401_05585.configTimestamps`.
* `Papers.arxiv_2401_05585.matchesSpecAssocBool`,
  `Papers.arxiv_2401_05585.isCriticalPairBool`,
  `Papers.arxiv_2401_05585.isCriticalBool`.

## Main results

* `Papers.arxiv_2401_05585.isCriticalBool_eq_true_iff`,
  `Papers.arxiv_2401_05585.computableInPolyTime_isCriticalBool`.
* `Papers.arxiv_2401_05585.isCritical_mem_P_of_etaSimple`: **Proposition `prop:BPTS-poly`**.
-/

public section

namespace Papers.arxiv_2401_05585

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-- All ground subterms occurring anywhere in a configuration list `S`. -/
@[expose] def configSubterms (S : List TimestampedFact) : List GroundTerm :=
  S.flatMap TimestampedFact.subterms

/-- Expansion equation for `configSubterms`. -/
theorem configSubterms_eq_flatMap (S : List TimestampedFact) :
    configSubterms S = S.flatMap TimestampedFact.subterms := rfl

/-- `configSubterms` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_configSubterms {γ : Type} {encIn : γ ↪ List Bool}
    {S : γ → List TimestampedFact}
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact)) :
    ComputableInPolyTime (fun x => configSubterms (S x)) encIn (encList encGroundTerm) := by
  unfold configSubterms
  fun_prop

/-- All timestamps occurring in a configuration list `S`. -/
@[expose] def configTimestamps (S : List TimestampedFact) : List ℕ :=
  S.map TimestampedFact.timestamp

/-- Check whether a candidate finite association pair `(fo, tm)` witnesses `MatchesSpec sig p S`. -/
@[expose] def matchesSpecAssocBool (sig : PlanningAlphabet) (p : ConfigSpec)
    (S : List TimestampedFact) (fo : List (FoVar × GroundTerm)) (tm : List (ℕ × ℕ)) : Bool :=
  (fo.all fun q => q.2.inferType sig == some q.1.baseType) &&
  (subbagRemove S (p.facts.map (TimestampedFormula.substAssoc fo tm))).isSome &&
  (p.guards.all (TimeConstraint.evalAssoc tm))

/-- Bounded-variable criticality check for one specification pair `p` with at most `η` variables
(Proposition `prop:BPTS-poly`). -/
@[expose] def isCriticalPairBool (η : ℕ) (sig : PlanningAlphabet) (p : ConfigSpec)
    (S : List TimestampedFact) : Bool :=
  ((configSubterms S).listsUpTo η).any fun foVals =>
    (foVals.length == p.foVars.length) &&
    ((configTimestamps S).listsUpTo η).any fun tmVals =>
      (tmVals.length == p.timeVars.length) &&
      matchesSpecAssocBool sig p S (p.foVars.zip foVals) (p.timeVars.zip tmVals)

/-- Bounded-variable criticality check for a critical specification `CS` with every pair having
strictly fewer than `η` variables (Proposition `prop:BPTS-poly`). -/
@[expose] def isCriticalBool (η : ℕ) (sig : PlanningAlphabet) (CS : List ConfigSpec)
    (S : List TimestampedFact) : Bool :=
  CS.any fun p => isCriticalPairBool η sig p S

/-- Soundness and completeness of `matchesSpecAssocBool`: when `fo` and `tm` cover `p.foVars` and
`p.timeVars` (from zipped lists of matching lengths), `matchesSpecAssocBool` holds iff
`MatchesSpec sig p S (substOfAssocs fo tm)`. -/
theorem matchesSpecAssocBool_eq_true_iff {sig : PlanningAlphabet} {p : ConfigSpec}
    {S : List TimestampedFact} {foVals : List GroundTerm} {tmVals : List ℕ}
    (hfoLen : foVals.length = p.foVars.length) :
    matchesSpecAssocBool sig p S (p.foVars.zip foVals) (p.timeVars.zip tmVals) = true ↔
      MatchesSpec sig p (S : Config)
        (substOfAssocs (p.foVars.zip foVals) (p.timeVars.zip tmVals)) := by
  unfold matchesSpecAssocBool; simp only [matchesSpec_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, subbagRemove_isSome_iff,
    TimeConstraint.evalAssoc_eq_eval, GroundTerm.wellTyped_iff_inferType]
  constructor
  · rintro ⟨⟨hwt, hsub⟩, hgds⟩
    refine ⟨fun v hv => ?_, hsub, hgds⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hi' : i < foVals.length := by omega
    have hmem : (p.foVars[i], foVals[i]) ∈ p.foVars.zip foVals := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi, hi'], by simp⟩
    have hnd : p.foVars.Nodup := List.nodup_dedup _
    have hlk := lookup_zip_eq (d := defaultGroundTerm) hnd hfoLen.symm hi
    have hty := hwt (p.foVars[i], foVals[i]) hmem
    simpa [substOfAssocs_fo, lookupFo_eq_getD, hlk] using hty
  · rintro ⟨hwt, hsub, hgds⟩
    refine ⟨⟨fun q hq => ?_, hsub⟩, hgds⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, Nat.min_eq_left hfoLen.ge] at hi
    rw [List.getElem_zip] at heq
    subst heq
    have hnd : p.foVars.Nodup := List.nodup_dedup _
    have hlk := lookup_zip_eq (d := defaultGroundTerm) hnd hfoLen.symm hi
    have hty := hwt p.foVars[i] (List.getElem_mem hi)
    simpa [substOfAssocs_fo, lookupFo_eq_getD, hlk] using hty

/-- `isCriticalPairBool η` decides `∃ σ, MatchesSpec sig p S σ` whenever `p` has zero fact
offsets, all guard time variables occurring in `p.timeVars`, and `p.varCount ≤ η`. -/
theorem isCriticalPairBool_eq_true_iff {η : ℕ} {sig : PlanningAlphabet} {p : ConfigSpec}
    {S : List TimestampedFact}
    (hoff : ∀ f ∈ p.facts, f.offset = 0)
    (hguards : ∀ c ∈ p.guards, c.lhs ∈ p.timeVars ∧ c.rhs ∈ p.timeVars)
    (hvar : p.varCount ≤ η) :
    isCriticalPairBool η sig p S = true ↔ ∃ σ, MatchesSpec sig p (S : Config) σ := by
  unfold isCriticalPairBool
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨foVals, _, hfoLen, tmVals, _, _, hmatch⟩
    exact ⟨substOfAssocs (p.foVars.zip foVals) (p.timeVars.zip tmVals),
      (matchesSpecAssocBool_eq_true_iff hfoLen).mp hmatch⟩
  · rintro ⟨σ, hwt, hsub, hgds⟩
    let foVals := p.foVars.map σ.fo
    let tmVals := p.timeVars.map σ.time
    have hfoLen : foVals.length = p.foVars.length := List.length_map ..
    have htmLen : tmVals.length = p.timeVars.length := List.length_map ..
    have hfoMem : foVals ∈ (configSubterms S).listsUpTo η := by
      rw [List.mem_listsUpTo]
      refine ⟨by simp only [ConfigSpec.varCount_eq_add] at hvar; omega, fun a ha => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      have hv' : v ∈ p.facts.flatMap fun f => f.atom.foVars := List.mem_dedup.mp hv
      obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.mp hv'
      obtain ⟨t, ht, hvt⟩ := List.mem_flatMap.mp hvf
      have hfact_mem : f.subst σ ∈ S := by
        have h1 : f.subst σ ∈ ((p.facts.map (TimestampedFormula.subst σ)) : Config) :=
          Multiset.mem_coe.mpr (List.mem_map_of_mem hf)
        exact Multiset.mem_coe.mp (Multiset.mem_of_le hsub h1)
      refine List.mem_flatMap.mpr ⟨f.subst σ, hfact_mem, ?_⟩
      exact List.mem_flatMap.mpr
        ⟨t.subst σ.fo, List.mem_map_of_mem ht, GroundTerm.subst_mem_subterms σ.fo t v hvt⟩
    have htmMem : tmVals ∈ (configTimestamps S).listsUpTo η := by
      rw [List.mem_listsUpTo]
      refine ⟨by simp only [ConfigSpec.varCount_eq_add] at hvar; omega, fun t ht => ?_⟩
      obtain ⟨tv, htv, rfl⟩ := List.mem_map.mp ht
      have htv' : tv ∈ p.facts.map TimestampedFormula.timeVar := List.mem_dedup.mp htv
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp htv'
      have hfact_mem : f.subst σ ∈ S := by
        have h1 : f.subst σ ∈ ((p.facts.map (TimestampedFormula.subst σ)) : Config) :=
          Multiset.mem_coe.mpr (List.mem_map_of_mem hf)
        exact Multiset.mem_coe.mp (Multiset.mem_of_le hsub h1)
      refine List.mem_map.mpr ⟨f.subst σ, hfact_mem, ?_⟩
      simp [TimestampedFormula.subst_eq_mk, hoff f hf]
    refine ⟨foVals, hfoMem, hfoLen, tmVals, htmMem, htmLen, ?_⟩
    rw [matchesSpecAssocBool_eq_true_iff hfoLen]
    let σ' := substOfAssocs (p.foVars.zip foVals) (p.timeVars.zip tmVals)
    have hfoEq : ∀ v ∈ p.foVars, σ'.fo v = σ.fo v := fun v hv =>
      lookupFo_zip_map (List.nodup_dedup _) σ.fo hv
    have htmEq : ∀ tv ∈ p.timeVars, σ'.time tv = σ.time tv := fun tv htv =>
      lookupTime_zip_map (List.nodup_dedup _) σ.time htv
    refine ⟨fun v hv => ?_, ?_, ?_⟩
    · rw [hfoEq v hv]
      exact hwt v hv
    · have hmap : p.facts.map (TimestampedFormula.subst σ') =
          p.facts.map (TimestampedFormula.subst σ) :=
        List.map_congr_left fun f hf => TimestampedFormula.subst_congr
          (fun v hv => hfoEq v (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f, hf, hv⟩)))
          (htmEq f.timeVar (List.mem_dedup.mpr (List.mem_map_of_mem hf)))
      rwa [hmap]
    · intro c hc
      have ⟨hlhs, hrhs⟩ := hguards c hc
      rw [TimeConstraint.eval_congr (htmEq c.lhs hlhs) (htmEq c.rhs hrhs)]
      exact hgds c hc

/-- `isCriticalBool η` decides `IsCritical sig CS (S : Config)` for every well-formed critical
specification whose pairs have at most `η` variables. -/
theorem isCriticalBool_eq_true_iff {η : ℕ} {sig : PlanningAlphabet} {CS : List ConfigSpec}
    {S : List TimestampedFact}
    (hwf : ∀ p ∈ CS, p.WellFormed sig .critical)
    (hvar : ∀ p ∈ CS, p.varCount ≤ η) :
    isCriticalBool η sig CS S = true ↔ IsCritical sig CS (S : Config) := by
  unfold isCriticalBool; simp only [isCritical_iff]
  rw [List.any_eq_true]
  refine exists_congr fun p => and_congr_right fun hp => ?_
  have hpw := hwf p hp
  simp only [ConfigSpec.wellFormed_iff_isWellFormedBool, ConfigSpec.isWellFormedBool_eq_and,
    Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, List.contains_iff_mem] at hpw
  exact isCriticalPairBool_eq_true_iff
    (fun f hf => (hwf p hp |> fun h => by
      simp only [ConfigSpec.wellFormed_iff_isWellFormedBool, ConfigSpec.isWellFormedBool_eq_and,
        Bool.and_eq_true,
        List.all_eq_true, beq_iff_eq] at h
      exact (h.1.1 f hf).2))
    (fun c hc => hpw.2 c hc)
    (hvar p hp)

/-- `matchesSpecAssocBool` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_matchesSpecAssocBool {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {p : γ → ConfigSpec} {S : γ → List TimestampedFact}
    {fo : γ → List (FoVar × GroundTerm)} {tm : γ → List (ℕ × ℕ)}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hp : ComputableInPolyTime p encIn encConfigSpec)
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact))
    (hfo : ComputableInPolyTime fo encIn (encList (encPair encFoVar encGroundTerm)))
    (htm : ComputableInPolyTime tm encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x => matchesSpecAssocBool (sig x) (p x) (S x) (fo x) (tm x))
      encIn encBool := by
  unfold matchesSpecAssocBool
  fun_prop

/-- `isCriticalPairBool η` is computable in polynomial time for every fixed `η`. -/
@[scoped fun_prop]
theorem computableInPolyTime_isCriticalPairBool (η : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {p : γ → ConfigSpec} {S : γ → List TimestampedFact}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hp : ComputableInPolyTime p encIn encConfigSpec)
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact)) :
    ComputableInPolyTime (fun x => isCriticalPairBool η (sig x) (p x) (S x)) encIn encBool := by
  unfold isCriticalPairBool configSubterms configTimestamps
  have hsub : ComputableInPolyTime (fun x => (S x).flatMap TimestampedFact.subterms)
      encIn (encList encGroundTerm) := by fun_prop
  refine anyWithInput (listsUpTo hsub η) ?_
  have htm : ComputableInPolyTime
      (fun q : γ × List GroundTerm => (S q.1).map TimestampedFact.timestamp)
      (encPair encIn (encList encGroundTerm)) (encList encNat) := by fun_prop
  exact bool_and' (by fun_prop) (anyWithInput (listsUpTo htm η) (by fun_prop))

/-- `isCriticalBool η` is computable in polynomial time for every fixed `η`
(Proposition `prop:BPTS-poly`). -/
@[scoped fun_prop]
theorem computableInPolyTime_isCriticalBool (η : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {sig : γ → PlanningAlphabet} {CS : γ → List ConfigSpec} {S : γ → List TimestampedFact}
    (hsig : ComputableInPolyTime sig encIn encPlanningAlphabet)
    (hCS : ComputableInPolyTime CS encIn (encList encConfigSpec))
    (hS : ComputableInPolyTime S encIn (encList encTimestampedFact)) :
    ComputableInPolyTime (fun x => isCriticalBool η (sig x) (CS x) (S x)) encIn encBool := by
  unfold isCriticalBool
  fun_prop

/-- **Proposition `prop:BPTS-poly`** (`main.tex:522`, Sections 2.3 and 4): given an alphabet `sig`,
an $\eta$-simple well-formed critical specification `CS`, and a configuration `S`, deciding whether
`S` is critical with respect to `CS` belongs to `P` for every fixed $\eta \in \mathbb{N}$. -/
theorem isCritical_mem_P_of_etaSimple (η : ℕ) :
    {x : (PlanningAlphabet × List ConfigSpec) × List TimestampedFact |
      (∀ p ∈ x.1.2, p.WellFormed x.1.1 .critical ∧ p.varCount < η) ∧
      IsCritical x.1.1 x.1.2 (x.2 : Config)} ∈
      P (encPair (encPair encPlanningAlphabet (encList encConfigSpec))
        (encList encTimestampedFact)) := by
  refine ⟨fun x =>
      (x.1.2.all fun p => p.isWellFormedBool x.1.1 .critical && decide (p.varCount < η)) &&
      isCriticalBool η x.1.1 x.1.2 x.2, by fun_prop, fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    ConfigSpec.wellFormed_iff_isWellFormedBool]
  refine and_congr_right fun h => ?_
  exact (isCriticalBool_eq_true_iff (fun p hp => (h p hp).1) (fun p hp => (h p hp).2.le)).symm

end Papers.arxiv_2401_05585
