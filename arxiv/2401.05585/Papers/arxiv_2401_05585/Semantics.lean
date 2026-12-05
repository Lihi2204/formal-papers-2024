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

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Filter
public import Papers.arxiv_2401_05585.Syntax

import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Timed MSR Semantics, Progressing Length Bounds, and Time-Bounded Resilience

Multiset rewriting semantics, trace compliance, progressing trace length bounds, and recursive
$(n, a, b)$-resilience from Sections 2–4 of *Technical Report: Time-Bounded Resilience*
(`arXiv:2401.05585`).

## Main definitions

* `Papers.arxiv_2401_05585.Config`: configurations as finite multisets of timestamped facts
  (`Multiset TimestampedFact`).
* `Papers.arxiv_2401_05585.MatchesRule`, `Papers.arxiv_2401_05585.Step`: one-step rewrite
  relation $\mathcal{S} \longrightarrow_r \mathcal{S}'$ (Section 2.1).
* `Papers.arxiv_2401_05585.IsCritical`, `Papers.arxiv_2401_05585.IsGoal`,
  `Papers.arxiv_2401_05585.Trace.IsCompliant`: critical/goal configurations and compliant
  traces (Definitions `def:critical-goal-config` and `def:compliant`).
* `Papers.arxiv_2401_05585.IsResilientTraceOpt`, `Papers.arxiv_2401_05585.IsResilientTrace`,
  `Papers.arxiv_2401_05585.IsResilientTraceBounded`,
  `Papers.arxiv_2401_05585.ResilienceProblem`: recursive $(n, a, b)$-resilience
  (Definition `d-trace-ab-recursive`).

## Main results

* `Papers.arxiv_2401_05585.trace_card_eq_of_balanced`: Proposition `prop:balanced-config`.
* `Papers.arxiv_2401_05585.subtrace_between_ticks_length_le`: Proposition `prop:bounded-length`.
* `Papers.arxiv_2401_05585.resilientTrace_length_le`: Proposition `prop:small-traces`.
* `Papers.arxiv_2401_05585.resilientTrace_globalTime_le`,
  `Papers.arxiv_2401_05585.isResilientTrace_iff_forall_le_b`,
  `Papers.arxiv_2401_05585.isResilientTrace_mono_n`: Remark `remark:parameter-observations`.
-/

public section

namespace Papers.arxiv_2401_05585

/-! ### Configurations as Multisets of Timestamped Facts -/

/-- A timed MSR configuration is a finite multiset of timestamped facts (Section 2.1). -/
abbrev Config := Multiset TimestampedFact

namespace Config

/-- The $\mathsf{Time}@t$ fact under alphabet `sig`. -/
@[expose] def timeFact (sig : PlanningAlphabet) (t : ℕ) : TimestampedFact :=
  ⟨⟨sig.timePred, []⟩, t⟩

/-- Set of all ground terms (including subterms) occurring in a configuration $\mathcal{S}$. -/
@[expose] def groundTerms (S : Config) : Set GroundTerm :=
  {a | ∃ f ∈ S, a ∈ f.subterms}

/-- Set of all timestamps occurring in a configuration $\mathcal{S}$. -/
@[expose] def timestamps (S : Config) : Set ℕ :=
  {t | ∃ f ∈ S, f.timestamp = t}

/-- Set of all ground constants $\mathcal{G}$ occurring anywhere in a configuration
$\mathcal{S}$. -/
@[expose] def gconsts (S : Config) : Set GConst :=
  {g | ∃ f ∈ S, g ∈ f.gconsts}

/-- A configuration `S` has unique global time `t` under `sig` iff it contains exactly one
$\mathsf{Time}$ fact, and that fact is $\mathsf{Time}@t$. -/
@[expose] def HasGlobalTime (sig : PlanningAlphabet) (S : Config) (t : ℕ) : Prop :=
  S.countP (fun f => f.atom.pred = sig.timePred) = 1 ∧ timeFact sig t ∈ S

/-- A configuration is a valid planning configuration over `sig` iff every fact is well-typed and
there is a unique $\mathsf{Time}$ fact (Section 2.1, Definition `def:planning-config`). -/
@[expose] def IsValid (sig : PlanningAlphabet) (S : Config) : Prop :=
  (∀ f ∈ S, f.WellTyped sig) ∧ ∃ t, HasGlobalTime sig S t

/-- Global time of a configuration, computed as the sum of timestamps of its $\mathsf{Time}$
facts (which equals `t` whenever `HasGlobalTime sig S t`). -/
@[expose] def globalTime (sig : PlanningAlphabet) (S : Config) : ℕ :=
  Multiset.sum ((Multiset.filter (fun f : TimestampedFact => f.atom.pred = sig.timePred) S).map
    TimestampedFact.timestamp)

/-- Every fact in `S` has size at most `K`. -/
@[expose] def BoundedSize (K : ℕ) (S : Config) : Prop :=
  ∀ f ∈ S, f.size ≤ K

/-- Optional fact-size bound predicate (`none` = unbounded; `some K` = size $\le K$). -/
@[expose] def SatisfiesBound (bound : Option ℕ) (S : Config) : Prop :=
  match bound with
  | none => True
  | some K => BoundedSize K S

/-- Number of future facts in `S` relative to global time `t`, counting multiplicities
(Section 2.2). -/
@[expose] def futureCount (t : ℕ) (S : Config) : ℕ :=
  S.countP (fun f => t < f.timestamp)

/-- Apply a ground-constant renaming `π` to every fact in `S`. -/
@[expose] def mapGConst (π : GConst → GConst) (S : Config) : Config :=
  Multiset.map (TimestampedFact.mapGConst π) S

/-- Any fact in `S` whose predicate is `sig.timePred` must equal `timeFact sig t` when
`HasGlobalTime sig S t`. -/
theorem eq_timeFact_of_hasGlobalTime {sig : PlanningAlphabet} {S : Config} {t : ℕ}
    (h : HasGlobalTime sig S t) {f : TimestampedFact} (hf : f ∈ S)
    (hp : f.atom.pred = sig.timePred) : f = timeFact sig t := by
  have hfilt : (Multiset.filter (fun x : TimestampedFact => x.atom.pred = sig.timePred) S).card =
      1 := by
    rw [← Multiset.countP_eq_card_filter]
    exact h.1
  have hmem₁ : timeFact sig t ∈
      Multiset.filter (fun x : TimestampedFact => x.atom.pred = sig.timePred) S :=
    Multiset.mem_filter.mpr ⟨h.2, rfl⟩
  have hmem₂ : f ∈
      Multiset.filter (fun x : TimestampedFact => x.atom.pred = sig.timePred) S :=
    Multiset.mem_filter.mpr ⟨hf, hp⟩
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hfilt
  rw [hx, Multiset.mem_singleton] at hmem₁ hmem₂
  exact hmem₂.trans hmem₁.symm

/-- Global time is unique. -/
theorem HasGlobalTime.unique {sig : PlanningAlphabet} {S : Config} {t₁ t₂ : ℕ}
    (h₁ : HasGlobalTime sig S t₁) (h₂ : HasGlobalTime sig S t₂) : t₁ = t₂ := by
  have heq := eq_timeFact_of_hasGlobalTime h₁ h₂.2 rfl
  simpa [timeFact] using congrArg TimestampedFact.timestamp heq.symm

/-- When `HasGlobalTime sig S t`, `globalTime sig S` equals `t`. -/
theorem globalTime_eq {sig : PlanningAlphabet} {S : Config} {t : ℕ}
    (h : HasGlobalTime sig S t) : globalTime sig S = t := by
  have hfilt : (Multiset.filter (fun x : TimestampedFact => x.atom.pred = sig.timePred) S).card =
      1 := by
    rw [← Multiset.countP_eq_card_filter]
    exact h.1
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hfilt
  have hmem : timeFact sig t ∈
      Multiset.filter (fun x : TimestampedFact => x.atom.pred = sig.timePred) S :=
    Multiset.mem_filter.mpr ⟨h.2, rfl⟩
  rw [hx, Multiset.mem_singleton] at hmem
  unfold globalTime
  rw [hx, ← hmem]
  simp [timeFact]

/-- A valid configuration with global time `t` has at most `S.card - 1` future facts, because
$\mathsf{Time}@t$ has timestamp `t` (not strictly greater than `t`). -/
theorem futureCount_lt_card {sig : PlanningAlphabet} {S : Config} {t : ℕ}
    (h : HasGlobalTime sig S t) : futureCount t S + 1 ≤ S.card := by
  have hle : S.countP (fun f : TimestampedFact => t < f.timestamp) +
      S.countP (fun f : TimestampedFact => ¬ t < f.timestamp) = S.card := by
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter, ← Multiset.card_add,
      Multiset.filter_add_not]
  have hpos : 1 ≤ S.countP (fun f : TimestampedFact => ¬ t < f.timestamp) := by
    rw [Multiset.countP_eq_card_filter]
    have hmem : timeFact sig t ∈
        Multiset.filter (fun f : TimestampedFact => ¬ t < f.timestamp) S :=
      Multiset.mem_filter.mpr ⟨h.2, by simp [timeFact]⟩
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨_, hmem⟩
  unfold futureCount
  omega

/-- Well-formed initial configuration lists produce valid `Config` multisets. -/
theorem isValid_ofList_of_validScenario {A : PlanningScenario} (hA : A.IsValidScenario) :
    IsValid A.alphabet (A.initConfig : Config) := by
  refine ⟨fun f hf => hA.2.2.2.2.2.1 f (Multiset.mem_coe.mp hf), ?_⟩
  have hcnt : (A.initConfig : Config).countP (fun f => f.atom.pred = A.alphabet.timePred) = 1 := by
    rw [Multiset.coe_countP]
    have heq : (fun f : TimestampedFact => decide (f.atom.pred = A.alphabet.timePred)) =
        (fun f : TimestampedFact => f.atom.pred == A.alphabet.timePred) := by
      funext f
      exact (Bool.eq_iff_iff.mpr (by simp)).symm
    rw [heq]
    exact hA.2.2.2.2.2.2
  have hfilt : (Multiset.filter (fun f : TimestampedFact => f.atom.pred = A.alphabet.timePred)
      (A.initConfig : Config)).card = 1 := by
    rw [← Multiset.countP_eq_card_filter]; exact hcnt
  obtain ⟨f, hf⟩ := Multiset.card_eq_one.mp hfilt
  have hmem : f ∈ Multiset.filter (fun x : TimestampedFact => x.atom.pred = A.alphabet.timePred)
      (A.initConfig : Config) := by
    rw [hf]; exact Multiset.mem_singleton_self f
  rw [Multiset.mem_filter] at hmem
  have hwt := hA.2.2.2.2.2.1 f (Multiset.mem_coe.mp hmem.1)
  have hfind := PlanningAlphabet.findPred_timePred hA.1
  have hargs : f.atom.args = [] := by
    simp only [TimestampedFact.wellTyped_iff_atom_wellTyped,
      AtomicFact.wellTyped_iff_isWellTypedBool, AtomicFact.isWellTypedBool_eq_match] at hwt
    rw [hmem.2, hfind] at hwt
    simp only [List.length_nil, Bool.and_eq_true, beq_iff_eq] at hwt
    exact List.eq_nil_of_length_eq_zero hwt.1.symm
  refine ⟨f.timestamp, hcnt, ?_⟩
  have hfeq : f = timeFact A.alphabet f.timestamp := by
    cases f with
    | mk atom ts =>
      cases atom with
      | mk pred args =>
        simp only at hmem hargs
        subst hargs
        simp [timeFact, hmem.2]
  rw [← hfeq]
  exact hmem.1

/-- Ground constant membership in `Config.gconsts` corresponds to `GroundTerm.gconst g` in
`Config.groundTerms`. -/
theorem mem_gconsts_iff_mem_groundTerms {S : Config} {g : GConst} :
    g ∈ gconsts S ↔ GroundTerm.gconst g ∈ groundTerms S := by
  simp only [gconsts, groundTerms, Set.mem_ofPred_eq, TimestampedFact.gconsts_eq_atom_gconsts,
    TimestampedFact.subterms_eq_atom_subterms, AtomicFact.gconsts_eq_flatMap,
      AtomicFact.subterms_eq_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, a, ha, hg⟩
    exact ⟨f, hf, a, ha, (GroundTerm.mem_gconsts_iff a g).mp hg⟩
  · rintro ⟨f, hf, a, ha, hg⟩
    exact ⟨f, hf, a, ha, (GroundTerm.mem_gconsts_iff a g).mpr hg⟩

end Config

/-! ### Ground Substitutions, Matching, and One-Step Rewriting -/

/-- Ground substitution matching an instantaneous rule `r` to configuration `S` (Section 2.1):
precondition variables map into `values(S)` preserving types, fresh variables map injectively into
fresh ground constants $\mathcal{G} \setminus \mathrm{values}(\mathcal{S})$ preserving types,
the instantiated precondition is a submultiset of `S`, and all time constraints hold. -/
@[expose] def MatchesRule (sig : PlanningAlphabet) (r : InstantaneousRule) (S : Config)
    (σ : GroundSubst) : Prop :=
  (∀ v ∈ r.preFoVars, σ.fo v ∈ Config.groundTerms S ∧ (σ.fo v).WellTyped sig v.baseType) ∧
  (∀ tv ∈ r.preTimeVars, σ.time tv ∈ Config.timestamps S) ∧
  (∀ v ∈ r.freshFoVars, ∃ g : GConst,
    σ.fo v = .gconst g ∧ g.baseType = v.baseType ∧ g ∉ Config.gconsts S) ∧
  (∀ v₁ ∈ r.freshFoVars, ∀ v₂ ∈ r.freshFoVars, σ.fo v₁ = σ.fo v₂ → v₁ = v₂) ∧
  (((r.precondition sig).map (TimestampedFormula.subst σ) : Config) ≤ S) ∧
  (∀ c ∈ r.guards, c.eval σ.time = true)

/-- One-step application of the $\mathsf{Tick}$ rule $\mathsf{Time}@T \longrightarrow
\mathsf{Time}@(T+1)$ (Eq. `eq:tick`). -/
@[expose] def StepTick (sig : PlanningAlphabet) (S S' : Config) : Prop :=
  ∃ t, Config.HasGlobalTime sig S t ∧
    S' = (S - ({Config.timeFact sig t} : Config)) + ({Config.timeFact sig (t + 1)} : Config)

/-- One-step application of an instantaneous rule $r$ via a matching substitution $\sigma$
(Eq. `eq:instantaneous`): $\mathcal{S}' = (\mathcal{S} \setminus W\sigma) \cup W'\sigma$. -/
@[expose] def StepInst (sig : PlanningAlphabet) (r : InstantaneousRule) (S S' : Config) : Prop :=
  ∃ σ, MatchesRule sig r S σ ∧
    S' = (S - ((r.precondition sig).map (TimestampedFormula.subst σ) : Config)) +
      ((r.postcondition sig).map (TimestampedFormula.subst σ) : Config)

/-- One-step timed MSR rewrite relation $\mathcal{S} \longrightarrow_r \mathcal{S}'$. -/
@[expose] def Step (sig : PlanningAlphabet) : Rule → Config → Config → Prop
  | .tick, S, S' => StepTick sig S S'
  | .inst r, S, S' => StepInst sig r S S'

/-- Helper: `Multiset.countP` of `(S - A) + B` when `A ≤ S`. -/
theorem countP_sub_add {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {S A B : Multiset α} (h : A ≤ S) :
    ((S - A) + B).countP p + A.countP p = S.countP p + B.countP p := by
  rw [Multiset.countP_add]
  have hsub : (S - A).countP p + A.countP p = S.countP p := by
    rw [← Multiset.countP_add, Multiset.sub_add_cancel h]
  omega

/-- Helper: `Multiset.card` of `(S - A) + B` when `A ≤ S`. -/
theorem card_sub_add {α : Type*} [DecidableEq α] {S A B : Multiset α} (h : A ≤ S) :
    ((S - A) + B).card + A.card = S.card + B.card := by
  rw [Multiset.card_add]
  have hsub : (S - A).card + A.card = S.card := by
    rw [← Multiset.card_add, Multiset.sub_add_cancel h]
  omega

/-- A balanced rule step preserves the total number of facts in a configuration. -/
theorem step_card_eq_of_balanced {sig : PlanningAlphabet} {r : Rule} {S S' : Config}
    (hbal : r.IsBalanced) (hstep : Step sig r S S') : S'.card = S.card := by
  cases r with
  | tick =>
    rcases hstep with ⟨t, ht, rfl⟩
    have hle : ({Config.timeFact sig t} : Config) ≤ S :=
      Multiset.singleton_le.mpr ht.2
    have h := card_sub_add (B := {Config.timeFact sig (t + 1)}) hle
    simp only [Multiset.card_singleton] at h
    omega
  | inst r =>
    rcases hstep with ⟨σ, hmatch, rfl⟩
    have h := card_sub_add (B := ((r.postcondition sig).map (TimestampedFormula.subst σ) : Config))
      hmatch.2.2.2.2.1
    have hcard_eq :
        ((r.precondition sig).map (TimestampedFormula.subst σ) : Config).card =
        ((r.postcondition sig).map (TimestampedFormula.subst σ) : Config).card := by
      simp only [Multiset.coe_card, List.length_map, InstantaneousRule.precondition_eq_cons_append,
        InstantaneousRule.postcondition_eq_cons_append, List.cons_append, List.length_cons,
          List.length_append]
      rw [Rule.isBalanced_inst, InstantaneousRule.isBalanced_iff_length] at hbal
      omega
    omega

/-- A `Tick` step advances the global time from `t` to `t + 1`. -/
theorem stepTick_hasGlobalTime {sig : PlanningAlphabet} {S S' : Config} {t : ℕ}
    (ht : Config.HasGlobalTime sig S t) (hstep : StepTick sig S S') :
    Config.HasGlobalTime sig S' (t + 1) := by
  rcases hstep with ⟨t', ht', rfl⟩
  have heq : t' = t := ht'.unique ht
  subst t'
  have hle : ({Config.timeFact sig t} : Config) ≤ S := Multiset.singleton_le.mpr ht.2
  have hcnt := countP_sub_add (fun f : TimestampedFact => f.atom.pred = sig.timePred)
    (B := ({Config.timeFact sig (t + 1)} : Config)) hle
  have hc1 : Multiset.countP (fun f : TimestampedFact => f.atom.pred = sig.timePred)
      ({Config.timeFact sig t} : Config) = 1 := by
    change Multiset.countP (fun f : TimestampedFact => f.atom.pred = sig.timePred)
      (Config.timeFact sig t ::ₘ 0) = 1
    rw [Multiset.countP_cons_of_pos (p := fun f : TimestampedFact => f.atom.pred = sig.timePred)
      _ rfl, Multiset.countP_zero]
  have hc2 : Multiset.countP (fun f : TimestampedFact => f.atom.pred = sig.timePred)
      ({Config.timeFact sig (t + 1)} : Config) = 1 := by
    change Multiset.countP (fun f : TimestampedFact => f.atom.pred = sig.timePred)
      (Config.timeFact sig (t + 1) ::ₘ 0) = 1
    rw [Multiset.countP_cons_of_pos (p := fun f : TimestampedFact => f.atom.pred = sig.timePred)
      _ rfl, Multiset.countP_zero]
  rw [hc1, hc2] at hcnt
  refine ⟨by have := ht.1; omega, ?_⟩
  exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))

/-- An instantaneous step preserves the unique global time `t`, and binds `r.globalTimeVar` to
`t`. -/
theorem stepInst_hasGlobalTime {sig : PlanningAlphabet} {r : InstantaneousRule} {S S' : Config}
    {t : ℕ} (hr : r.WellFormed sig) (ht : Config.HasGlobalTime sig S t)
    (hstep : StepInst sig r S S') :
    Config.HasGlobalTime sig S' t := by
  rcases hstep with ⟨σ, hmatch, rfl⟩
  have hpre_le := hmatch.2.2.2.2.1
  have htime_mem : (r.timeFormula sig).subst σ ∈ S := by
    apply Multiset.mem_of_le hpre_le
    simp [InstantaneousRule.precondition_eq_cons_append]
  have htime_eq : (r.timeFormula sig).subst σ = Config.timeFact sig t :=
    Config.eq_timeFact_of_hasGlobalTime ht htime_mem rfl
  have hwf := hr
  simp only [InstantaneousRule.wellFormed_iff_isWellFormedBool,
    InstantaneousRule.isWellFormedBool_eq_and, Bool.and_eq_true,
    List.all_eq_true, bne_iff_ne] at hwf
  have hcnt := countP_sub_add (fun f : TimestampedFact => f.atom.pred = sig.timePred)
    (B := ((r.postcondition sig).map (TimestampedFormula.subst σ) : Config)) hpre_le
  have hcons0 : (r.consumed.map (TimestampedFormula.subst σ)).countP
      (fun f => decide (f.atom.pred = sig.timePred)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    simp [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, (hwf.1.1.1.2 f hf).1.2]
  have hcre0 : (r.created.map (TimestampedFormula.subst σ)).countP
      (fun f => decide (f.atom.pred = sig.timePred)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    simp [TimestampedFormula.subst_eq_mk, AtomicFormula.subst_eq_mk, (hwf.1.1.2 q hq).1.2]
  have hpre_eq : ((r.precondition sig).map (TimestampedFormula.subst σ) : Config).countP
      (fun f => f.atom.pred = sig.timePred) =
      ((r.postcondition sig).map (TimestampedFormula.subst σ) : Config).countP
        (fun f => f.atom.pred = sig.timePred) := by
    simp only [Multiset.coe_countP, InstantaneousRule.precondition_eq_cons_append,
      InstantaneousRule.postcondition_eq_cons_append,
      List.cons_append, List.map_cons, List.map_append, List.countP_cons, List.countP_append,
      hcons0, hcre0]
  refine ⟨by have := ht.1; omega, ?_⟩
  apply Multiset.mem_add.mpr
  right
  rw [← htime_eq]
  simp [InstantaneousRule.postcondition_eq_cons_append]

/-- Every progressing instantaneous step strictly increases the number of future facts relative to
the current global time `t` (key invariant for Proposition `prop:bounded-length`). -/
theorem stepInst_futureCount_lt {sig : PlanningAlphabet} {r : InstantaneousRule} {S S' : Config}
    {t : ℕ} (hr : r.WellFormed sig) (hprog : r.IsProgressing) (ht : Config.HasGlobalTime sig S t)
    (hstep : StepInst sig r S S') :
    Config.futureCount t S + 1 ≤ Config.futureCount t S' := by
  rcases hstep with ⟨σ, hmatch, rfl⟩
  have hpre_le := hmatch.2.2.2.2.1
  have hguards := hmatch.2.2.2.2.2
  have htime_mem : (r.timeFormula sig).subst σ ∈ S := by
    apply Multiset.mem_of_le hpre_le
    simp [InstantaneousRule.precondition_eq_cons_append]
  have htime_eq : (r.timeFormula sig).subst σ = Config.timeFact sig t :=
    Config.eq_timeFact_of_hasGlobalTime ht htime_mem rfl
  have hσT : σ.time r.globalTimeVar = t := by
    simpa [InstantaneousRule.timeFormula_eq_mk, TimestampedFormula.subst_eq_mk,
      Config.timeFact] using
      congrArg TimestampedFact.timestamp htime_eq
  have hwf := hr
  simp only [InstantaneousRule.wellFormed_iff_isWellFormedBool,
    InstantaneousRule.isWellFormedBool_eq_and, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq] at hwf
  have hcnt := countP_sub_add (fun f : TimestampedFact => t < f.timestamp)
    (B := ((r.postcondition sig).map (TimestampedFormula.subst σ) : Config)) hpre_le
  -- Consumed facts have timestamp ≤ t, hence contribute 0 to futureCount.
  have hcons0 : (r.consumed.map (TimestampedFormula.subst σ)).countP
      (fun f => decide (t < f.timestamp)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    have hge := hguards _ (hprog.2.1 f hf)
    rw [TimeConstraint.eval_geConstraint, hσT] at hge
    have hoff : f.offset = 0 := (hwf.1.1.1.2 f hf).2
    simp only [TimestampedFormula.subst_eq_mk, hoff, Nat.add_zero, decide_eq_true_eq]
    omega
  -- At least one created fact has offset ≥ 1, hence timestamp ≥ t + 1 > t.
  have hcre1 : 1 ≤ (r.created.map (TimestampedFormula.subst σ)).countP
      (fun f => decide (t < f.timestamp)) := by
    obtain ⟨q, hq, hoff⟩ := hprog.2.2
    have hqtv : q.timeVar = r.globalTimeVar := (hwf.1.1.2 q hq).2
    have hpos : 0 < (r.created.map (TimestampedFormula.subst σ)).countP
        (fun f => decide (t < f.timestamp)) := by
      rw [List.countP_pos_iff]
      refine ⟨q.subst σ, List.mem_map_of_mem hq, ?_⟩
      simp only [TimestampedFormula.subst_eq_mk, hqtv, hσT, decide_eq_true_eq]
      omega
    omega
  have hdiff :
      ((r.precondition sig).map (TimestampedFormula.subst σ) : Config).countP
          (fun f => t < f.timestamp) + 1 ≤
        ((r.postcondition sig).map (TimestampedFormula.subst σ) : Config).countP
          (fun f => t < f.timestamp) := by
    simp only [Multiset.coe_countP, InstantaneousRule.precondition_eq_cons_append,
      InstantaneousRule.postcondition_eq_cons_append,
      List.cons_append, List.map_cons, List.map_append, List.countP_cons, List.countP_append,
      hcons0]
    omega
  unfold Config.futureCount
  omega

/-! ### Critical and Goal Configurations -/

/-- Ground substitution matching a symbolic configuration pattern pair `p` to `S`
(Definition `def:critical-goal-config`). -/
@[expose] def MatchesSpec (sig : PlanningAlphabet) (p : ConfigSpec) (S : Config)
    (σ : GroundSubst) : Prop :=
  (∀ v ∈ p.foVars, (σ.fo v).WellTyped sig v.baseType) ∧
  ((p.facts.map (TimestampedFormula.subst σ) : Multiset TimestampedFact) ≤ S) ∧
  (∀ c ∈ p.guards, c.eval σ.time = true)

/-- A configuration `S` is **critical** w.r.t. $\mathcal{CS}$
(Definition `def:critical-goal-config`). -/
@[expose] def IsCritical (sig : PlanningAlphabet) (CS : List ConfigSpec) (S : Config) : Prop :=
  ∃ p ∈ CS, ∃ σ, MatchesSpec sig p S σ

/-- A configuration `S` is a **goal configuration** w.r.t. $\mathcal{GS}$
(Definition `def:critical-goal-config`). -/
@[expose] def IsGoal (sig : PlanningAlphabet) (GS : List ConfigSpec) (S : Config) : Prop :=
  ∃ p ∈ GS, ∃ σ, MatchesSpec sig p S σ

/-- Any matching substitution for a well-formed `ConfigSpec` automatically maps all FO variables
into `Config.groundTerms S` and all time variables into `Config.timestamps S`. -/
theorem matchesSpec_mem_values {sig : PlanningAlphabet} {p : ConfigSpec} {S : Config}
    {σ : GroundSubst} (hp : ∀ f ∈ p.facts, f.offset = 0) (hm : MatchesSpec sig p S σ) :
    (∀ v ∈ p.foVars, σ.fo v ∈ Config.groundTerms S) ∧
    (∀ tv ∈ p.timeVars, σ.time tv ∈ Config.timestamps S) := by
  constructor
  · intro v hv
    simp only [ConfigSpec.foVars_eq_dedup, List.mem_dedup, List.mem_flatMap,
      AtomicFormula.foVars_eq_flatMap] at hv
    rcases hv with ⟨f, hf, t, ht, hvt⟩
    have hfS : f.subst σ ∈ S :=
      Multiset.mem_of_le hm.2.1 (Multiset.mem_coe.mpr (List.mem_map_of_mem hf))
    refine ⟨f.subst σ, hfS, ?_⟩
    simp only [TimestampedFact.subterms_eq_atom_subterms, AtomicFact.subterms_eq_flatMap,
      TimestampedFormula.subst_eq_mk,
      AtomicFormula.subst_eq_mk, List.mem_flatMap, List.mem_map]
    exact ⟨t.subst σ.fo, ⟨t, ht, rfl⟩, GroundTerm.subst_mem_subterms σ.fo t v hvt⟩
  · intro tv htv
    simp only [ConfigSpec.timeVars_eq_dedup, List.mem_dedup, List.mem_map] at htv
    rcases htv with ⟨f, hf, rfl⟩
    have hfS : f.subst σ ∈ S :=
      Multiset.mem_of_le hm.2.1 (Multiset.mem_coe.mpr (List.mem_map_of_mem hf))
    exact ⟨f.subst σ, hfS, by simp [TimestampedFormula.subst_eq_mk, hp f hf]⟩

/-! ### Traces, Compliance, and Propositions `prop:balanced-config` & `prop:bounded-length` -/

/-- One annotated transition in a timed MSR trace (Section 2.1, line 403). -/
@[ext]
structure TraceStep where
  /-- The rule applied in this step. -/
  rule : Rule
  /-- Resulting configuration after applying `rule`. -/
  target : Config

/-- A finite trace $\mathcal{S}_0 \longrightarrow_{r_0} \mathcal{S}_1 \longrightarrow \dots
\longrightarrow_{r_{k-1}} \mathcal{S}_k$ annotated with its applied rules (Section 2.1). -/
@[ext]
structure Trace where
  /-- Initial configuration $\mathcal{S}_0$. -/
  start : Config
  /-- Sequence of transition steps. -/
  steps : List TraceStep

namespace Trace

/-- The list of configurations $[\mathcal{S}_0, \mathcal{S}_1, \dots, \mathcal{S}_k]$ visited by
the trace `τ`. -/
@[expose] def configs (τ : Trace) : List Config :=
  τ.start :: τ.steps.map TraceStep.target

/-- The final configuration $\mathcal{S}_k$ of a trace `τ`. -/
@[expose] def last (τ : Trace) : Config :=
  (τ.steps.getLast?).map TraceStep.target |>.getD τ.start

/-- The `i`-th configuration $\mathcal{S}_i$ of a trace `τ` (for `i ≤ τ.steps.length`). -/
@[expose] def configAt (τ : Trace) (i : ℕ) : Config :=
  τ.configs.getD i τ.start

/-- Number of $\mathsf{Tick}$ rule applications in `τ`. -/
@[expose] def tickCount (τ : Trace) : ℕ :=
  τ.steps.countP fun s =>
    match s.rule with
    | .tick => true
    | .inst _ => false

/-- Validity of a trace of rules from `R` starting at `τ.start`. -/
@[expose] def IsValid (sig : PlanningAlphabet) (R : List Rule) (τ : Trace) : Prop :=
  ∀ (i : ℕ) (hi : i < τ.steps.length),
    (τ.steps[i]).rule ∈ R ∧
    Step sig (τ.steps[i]).rule (τ.configAt i) (τ.steps[i]).target

/-- A trace is **compliant** w.r.t. $\mathcal{CS}$ iff it contains no critical configuration
(Definition `def:compliant`). -/
@[expose] def IsCompliant (sig : PlanningAlphabet) (CS : List ConfigSpec) (τ : Trace) : Prop :=
  ∀ S ∈ τ.configs, ¬ IsCritical sig CS S

/-- Every configuration in `τ` satisfies the optional fact-size bound `bound`. -/
@[expose] def SatisfiesBound (bound : Option ℕ) (τ : Trace) : Prop :=
  ∀ S ∈ τ.configs, Config.SatisfiesBound bound S

/-- `τ.configs.length = τ.steps.length + 1`. -/
@[simp] theorem length_configs (τ : Trace) : τ.configs.length = τ.steps.length + 1 := by
  simp [configs]

/-- `τ.configAt 0 = τ.start`. -/
@[simp] theorem configAt_zero (τ : Trace) : τ.configAt 0 = τ.start := rfl

/-- `τ.configAt (i + 1) = (τ.steps[i]).target` for `i < τ.steps.length`. -/
theorem configAt_succ (τ : Trace) {i : ℕ} (hi : i < τ.steps.length) :
    τ.configAt (i + 1) = (τ.steps[i]).target := by
  simp [configAt, configs, List.getD_eq_getElem?_getD, hi]

/-- `τ.last = τ.configAt τ.steps.length`. -/
theorem last_eq_configAt (τ : Trace) : τ.last = τ.configAt τ.steps.length := by
  unfold last configAt configs
  cases h : τ.steps with
  | nil => simp
  | cons s ss =>
    have hne : s :: ss ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast?_eq_some_getLast hne, Option.map_some, Option.getD_some,
      List.getLast_eq_getElem]
    simp only [List.length_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_map]
    have hlt : ss.length < (s :: ss).length := by simp
    rw [List.getElem?_eq_getElem hlt]
    simp

/-- `τ.configAt i ∈ τ.configs` for all `i ≤ τ.steps.length`. -/
theorem configAt_mem_configs (τ : Trace) {i : ℕ} (hi : i ≤ τ.steps.length) :
    τ.configAt i ∈ τ.configs := by
  have hi' : i < τ.configs.length := by simp; omega
  unfold configAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact List.getElem_mem hi'

/-- Every `S ∈ τ.configs` equals `τ.configAt i` for some `i ≤ τ.steps.length`. -/
theorem mem_configs_iff (τ : Trace) (S : Config) :
    S ∈ τ.configs ↔ ∃ i ≤ τ.steps.length, τ.configAt i = S := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hi' : i ≤ τ.steps.length := by simp at hi; omega
    exact ⟨i, hi', by
      unfold configAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩
  · rintro ⟨i, hi, rfl⟩
    exact configAt_mem_configs τ hi

end Trace

/-- **Proposition `prop:balanced-config`** (Kanovich et al. 2017; `main.tex:414-417`):
in any trace of balanced rules starting from a configuration $\mathcal{S}_0$ with exactly $m$
facts (counting multiplicities), every configuration $\mathcal{S}_i$ in the trace has exactly
$m$ facts. -/
theorem trace_card_eq_of_balanced {sig : PlanningAlphabet} {R : List Rule}
    (hbal : ∀ r ∈ R, r.IsBalanced) {τ : Trace} (hvalid : τ.IsValid sig R)
    {m : ℕ} (hm : τ.start.card = m) :
    ∀ S ∈ τ.configs, S.card = m := by
  intro S hS
  obtain ⟨i, hi, rfl⟩ := (Trace.mem_configs_iff τ S).mp hS
  clear hS
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    have hi_lt : i < τ.steps.length := by omega
    rw [Trace.configAt_succ τ hi_lt]
    have ⟨hr_mem, hstep⟩ := hvalid i hi_lt
    rw [step_card_eq_of_balanced (hbal _ hr_mem) hstep]
    exact ih (by omega)

/-- Global time tracking along any valid trace of well-formed rules: the global time of
$\mathcal{S}_i$ equals $t_0$ plus the number of $\mathsf{Tick}$ steps in the first $i$ steps. -/
theorem trace_hasGlobalTime_at {sig : PlanningAlphabet} {R : List Rule}
    (hR : ∀ r ∈ R, r.WellFormed sig) {τ : Trace} (hvalid : τ.IsValid sig R)
    {t₀ : ℕ} (ht₀ : Config.HasGlobalTime sig τ.start t₀) :
    ∀ i ≤ τ.steps.length,
      Config.HasGlobalTime sig (τ.configAt i)
        (t₀ + (τ.steps.take i).countP fun s =>
          match s.rule with | .tick => true | .inst _ => false) := by
  intro i hi
  induction i with
  | zero => simpa using ht₀
  | succ i ih =>
    have hi_lt : i < τ.steps.length := by omega
    have hprev := ih (by omega)
    rw [Trace.configAt_succ τ hi_lt, List.take_succ_eq_append_getElem hi_lt, List.countP_append,
      List.countP_singleton]
    have ⟨hr_mem, hstep⟩ := hvalid i hi_lt
    have hwf := hR _ hr_mem
    cases hrule : (τ.steps[i]).rule with
    | tick =>
      rw [hrule] at hstep
      have hnext := stepTick_hasGlobalTime hprev hstep
      simpa [Nat.add_assoc] using hnext
    | inst ir =>
      rw [hrule] at hstep hwf
      have hnext := stepInst_hasGlobalTime hwf hprev hstep
      simpa using hnext

/-- **Zero-tick segment length bound** for progressing rules: in any valid trace of well-formed
progressing rules starting from a configuration $\mathcal{S}_0$ with `m` facts and global time
`t₀`, any contiguous segment of instantaneous steps from index `p` to index `q` (containing no
`Tick` steps) satisfies `q - p + 1 ≤ m`. -/
theorem progressing_zeroTick_segment_le {sig : PlanningAlphabet} {R : List Rule}
    (hRwf : ∀ r ∈ R, r.WellFormed sig) (hRprog : ∀ r ∈ R, r.IsProgressing)
    {τ : Trace} (hvalid : τ.IsValid sig R)
    {t₀ : ℕ} (ht₀ : Config.HasGlobalTime sig τ.start t₀)
    {m : ℕ} (hm : τ.start.card = m)
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ τ.steps.length)
    (hnoTick : ∀ k, p ≤ k → (hk : k < q) → (τ.steps[k]'(by omega)).rule ≠ .tick) :
    q - p + 1 ≤ m := by
  set t := t₀ + (τ.steps.take p).countP fun s =>
    match s.rule with | .tick => true | .inst _ => false
  have hbal : ∀ r ∈ R, r.IsBalanced := fun r hr => by
    have hp := hRprog r hr
    cases r with
    | tick => trivial
    | inst ir => exact hp.1
  -- By induction on `d = k - p`, show `HasGlobalTime (configAt k) t` and
  -- `futureCount t (configAt p) + d ≤ futureCount t (configAt k)`.
  have hseg : ∀ d, p + d ≤ q →
      Config.HasGlobalTime sig (τ.configAt (p + d)) t ∧
      Config.futureCount t (τ.configAt p) + d ≤ Config.futureCount t (τ.configAt (p + d)) := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨?_, by simp⟩
      simpa [t] using trace_hasGlobalTime_at hRwf hvalid ht₀ p (by omega)
    | succ d ih =>
      have ⟨ht_prev, hf_prev⟩ := ih (by omega)
      have hk_lt : p + d < τ.steps.length := by omega
      have hne := hnoTick (p + d) (by omega) (by omega)
      have ⟨hr_mem, hstep⟩ := hvalid (p + d) hk_lt
      have hwf := hRwf _ hr_mem
      have hpr := hRprog _ hr_mem
      cases hrule : (τ.steps[p + d]).rule with
      | tick => exact absurd hrule hne
      | inst ir =>
        rw [hrule] at hstep hwf hpr
        have hgt := stepInst_hasGlobalTime hwf ht_prev hstep
        have hfc := stepInst_futureCount_lt hwf hpr ht_prev hstep
        rw [show p + (d + 1) = (p + d) + 1 by omega, Trace.configAt_succ τ hk_lt]
        exact ⟨hgt, by omega⟩
  have ⟨ht_q, hf_q⟩ := hseg (q - p) (by omega)
  rw [Nat.add_sub_of_le hpq] at ht_q hf_q
  have hcard_q : (τ.configAt q).card = m :=
    trace_card_eq_of_balanced hbal hvalid hm _ (Trace.configAt_mem_configs τ hq)
  have hlt := Config.futureCount_lt_card ht_q
  omega

/-- **Proposition `prop:bounded-length`** (Kanovich et al. 2016; `main.tex:561-566`):
for any set `R` of well-formed progressing rules, valid initial configuration $\mathcal{S}_0$ with
$m$ facts, and trace $\tau$ of `R` rules from $\mathcal{S}_0$, if
$\mathcal{S}_i \longrightarrow_{\mathsf{Tick}} \mathcal{S}_{i+1} \longrightarrow \dots
\longrightarrow \mathcal{S}_j \longrightarrow_{\mathsf{Tick}} \mathcal{S}_{j+1}$
is a subtrace whose only $\mathsf{Tick}$ steps are at positions `i` and `j`, then $j - i \le m$. -/
theorem subtrace_between_ticks_length_le {sig : PlanningAlphabet} {R : List Rule}
    (hRwf : ∀ r ∈ R, r.WellFormed sig) (hRprog : ∀ r ∈ R, r.IsProgressing)
    {τ : Trace} (hvalid : τ.IsValid sig R)
    {t₀ : ℕ} (ht₀ : Config.HasGlobalTime sig τ.start t₀)
    {m : ℕ} (hm : τ.start.card = m)
    {i j : ℕ} (hij : i < j) (hj : j < τ.steps.length)
    (_hi_tick : (τ.steps[i]'(by omega)).rule = .tick)
    (_hj_tick : (τ.steps[j]).rule = .tick)
    (hmid : ∀ k, i < k → (hk : k < j) → (τ.steps[k]'(by omega)).rule ≠ .tick) :
    j - i ≤ m := by
  have hseg := progressing_zeroTick_segment_le hRwf hRprog hvalid ht₀ hm
    (p := i + 1) (q := j) (by omega) (by omega)
    (fun k hk₁ hk₂ => hmid k (by omega) hk₂)
  omega

/-- **Total trace length bound from tick count** for progressing rules: any valid trace of
well-formed progressing rules starting from a valid configuration with `m` facts and using `T`
ticks has `τ.steps.length + 1 ≤ (T + 1) * m`. -/
theorem progressing_trace_length_le {sig : PlanningAlphabet} {R : List Rule}
    (hRwf : ∀ r ∈ R, r.WellFormed sig) (hRprog : ∀ r ∈ R, r.IsProgressing)
    {τ : Trace} (hvalid : τ.IsValid sig R)
    {t₀ : ℕ} (ht₀ : Config.HasGlobalTime sig τ.start t₀)
    {m : ℕ} (hm : τ.start.card = m) :
    τ.steps.length + 1 ≤ (τ.tickCount + 1) * m := by
  -- Strong induction on the remaining suffix starting at `p ≤ τ.steps.length`.
  suffices h : ∀ p ≤ τ.steps.length,
      (τ.steps.length - p) + 1 ≤
        ((τ.steps.drop p).countP (fun s =>
          match s.rule with | .tick => true | .inst _ => false) + 1) * m by
    simpa [Trace.tickCount] using h 0 (Nat.zero_le _)
  intro p hp
  -- Induct on `rem = τ.steps.length - p`.
  obtain ⟨rem, hrem⟩ : ∃ rem, τ.steps.length - p = rem := ⟨_, rfl⟩
  induction rem using Nat.strong_induction_on generalizing p with
  | ind rem ih =>
    by_cases htick : ∃ k, p ≤ k ∧ ∃ hk : k < τ.steps.length, (τ.steps[k]).rule = .tick
    · -- Let `q` be the smallest tick index ≥ p.
      classical
      let P : ℕ → Prop := fun k => p ≤ k ∧ ∃ hk : k < τ.steps.length, (τ.steps[k]).rule = .tick
      have hP : ∃ k, P k := htick
      let q := Nat.find hP
      have hq_spec : P q := Nat.find_spec hP
      have hq_min : ∀ k < q, ¬ P k := fun k hk => Nat.find_min hP hk
      have hq_lt : q < τ.steps.length := hq_spec.2.1
      have hnoTick : ∀ k, p ≤ k → (hk : k < q) → (τ.steps[k]'(by omega)).rule ≠ .tick := by
        intro k hpk hkq heq
        exact hq_min k hkq ⟨hpk, by omega, heq⟩
      have hseg := progressing_zeroTick_segment_le hRwf hRprog hvalid ht₀ hm
        (p := p) (q := q) hq_spec.1 (by omega) hnoTick
      have hrem_next : τ.steps.length - (q + 1) < rem := by omega
      have htail := ih (τ.steps.length - (q + 1)) hrem_next (q + 1) (by omega) rfl
      -- Split `τ.steps.drop p` at `q - p` to relate tick counts.
      have hdrop : τ.steps.drop p =
          (τ.steps.drop p).take (q - p) ++ [τ.steps[q]'hq_lt] ++ τ.steps.drop (q + 1) := by
        calc
          τ.steps.drop p = (τ.steps.drop p).take (q - p) ++ (τ.steps.drop p).drop (q - p) :=
            (List.take_append_drop (q - p) (τ.steps.drop p)).symm
          _ = (τ.steps.drop p).take (q - p) ++ τ.steps.drop q := by
            rw [List.drop_drop, Nat.add_sub_of_le hq_spec.1]
          _ = (τ.steps.drop p).take (q - p) ++ [τ.steps[q]'hq_lt] ++ τ.steps.drop (q + 1) := by
            rw [List.drop_eq_getElem_cons hq_lt, List.append_assoc]
            rfl
      have hcnt_q : (τ.steps.drop p).countP (fun s =>
          match s.rule with | .tick => true | .inst _ => false) ≥
          (τ.steps.drop (q + 1)).countP (fun s =>
            match s.rule with | .tick => true | .inst _ => false) + 1 := by
        rw [hdrop, List.countP_append, List.countP_append, List.countP_singleton]
        have hqt := hq_spec.2.2
        simp only [hqt, ↓reduceIte]
        omega
      have hmul :
          ((τ.steps.drop (q + 1)).countP (fun s =>
              match s.rule with | .tick => true | .inst _ => false) + 1) * m + m ≤
            ((τ.steps.drop p).countP (fun s =>
              match s.rule with | .tick => true | .inst _ => false) + 1) * m := by
        have hle :
            (τ.steps.drop (q + 1)).countP (fun s =>
              match s.rule with | .tick => true | .inst _ => false) + 2 ≤
            (τ.steps.drop p).countP (fun s =>
              match s.rule with | .tick => true | .inst _ => false) + 1 := by omega
        calc
          ((τ.steps.drop (q + 1)).countP (fun s =>
              match s.rule with | .tick => true | .inst _ => false) + 1) * m + m
            = ((τ.steps.drop (q + 1)).countP (fun s =>
                match s.rule with | .tick => true | .inst _ => false) + 2) * m := by ring
          _ ≤ ((τ.steps.drop p).countP (fun s =>
                match s.rule with | .tick => true | .inst _ => false) + 1) * m :=
            Nat.mul_le_mul_right m hle
      omega
    · push Not at htick
      have hseg := progressing_zeroTick_segment_le hRwf hRprog hvalid ht₀ hm
        (p := p) (q := τ.steps.length) hp le_rfl (fun k hpk hkl => htick k hpk hkl)
      have hmul : m ≤ ((τ.steps.drop p).countP (fun s =>
          match s.rule with | .tick => true | .inst _ => false) + 1) * m := by
        simpa using Nat.mul_le_mul_right m (Nat.le_add_left 1 _)
      omega

/-! ### Time-Bounded $(n, a, b)$-Resilience (Definition `d-trace-ab-recursive`) -/

/-- Recursive definition of an $(n, a, b)$-resilient trace w.r.t. planning scenario `A` and
optional fact-size bound `bound` (Definition `d-trace-ab-recursive`, `main.tex:533-542`).
Defined for all $a, b \in \mathbb{N}$ so that recursive calls with $a - d_i = 0$ are well-typed
without restriction. -/
@[expose] def IsResilientTraceOpt (bound : Option ℕ) :
    ℕ → ℕ → ℕ → PlanningScenario → Trace → Prop
  | 0, a, b, A, τ =>
      τ.start = (A.initConfig : Config) ∧
      τ.IsValid A.alphabet A.systemRules ∧
      τ.SatisfiesBound bound ∧
      τ.IsCompliant A.alphabet A.critSpec ∧
      IsGoal A.alphabet A.goalSpec τ.last ∧
      τ.tickCount ≤ a + b
  | n + 1, a, b, A, τ =>
      IsResilientTraceOpt bound 0 a b A τ ∧
      ∀ (i : ℕ) (_hi : i ≤ τ.steps.length) (r : InstantaneousRule),
        r ∈ A.updateRules →
        ∀ (S' : Config),
          StepInst A.alphabet r (τ.configAt i) S' →
          Config.SatisfiesBound bound S' →
          let t₀ := Config.globalTime A.alphabet (A.initConfig : Config)
          let tᵢ := Config.globalTime A.alphabet (τ.configAt i)
          tᵢ - t₀ ≤ a →
          ∃ (S'list : List TimestampedFact),
            (S'list : Config) = S' ∧
            ∃ τ', IsResilientTraceOpt bound n (a - (tᵢ - t₀)) b (A.withInitConfig S'list) τ'

/-- Unbounded $(n, a, b)$-resilient trace (Definition `d-trace-ab-recursive`). -/
@[expose] def IsResilientTrace (n a b : ℕ) (A : PlanningScenario) (τ : Trace) : Prop :=
  IsResilientTraceOpt none n a b A τ

/-- $K$-fact-size-bounded $(n, a, b)$-resilient trace (Sections 2.3 and 4). -/
@[expose] def IsResilientTraceBounded (K n a b : ℕ) (A : PlanningScenario) (τ : Trace) : Prop :=
  IsResilientTraceOpt (some K) n a b A τ

/-- A planning scenario `A` is $(n, a, b)$-resilient (w.r.t. optional fact-size bound `bound`) iff
an $(n, a, b)$-resilient trace exists (Definition `d-trace-ab-recursive`). -/
@[expose] def IsResilientOpt (bound : Option ℕ) (n a b : ℕ) (A : PlanningScenario) : Prop :=
  ∃ τ, IsResilientTraceOpt bound n a b A τ

/-- Unbounded $(n, a, b)$-resilience of a planning scenario `A`. -/
@[expose] def IsResilient (n a b : ℕ) (A : PlanningScenario) : Prop :=
  IsResilientOpt none n a b A

/-- $K$-bounded $(n, a, b)$-resilience of a planning scenario `A`. -/
@[expose] def IsResilientBounded (K n a b : ℕ) (A : PlanningScenario) : Prop :=
  IsResilientOpt (some K) n a b A

/-- The $(n, a, b)$-resilience decision problem for $\eta$-simple progressing planning scenarios
with facts of size at most $K$ (Section 4, Theorems `thm:upper-bound`, `thm:lower-bound`, and
Corollary `thm:sigma2n+1-complete`). -/
@[expose] def ResilienceProblem (η K n a b : ℕ) : Set PlanningScenario :=
  {A | A.IsPPS ∧ A.IsEtaSimple η ∧ A.IsInitBounded K ∧ IsResilientBounded K n a b A}

/-- The $(n, a, b)$-resilience decision problem for progressing planning scenarios with facts of
size at most $K$, without assuming $\eta$-simplicity (Remark at `main.tex:595-597`). -/
@[expose] def UnboundedSimpleResilienceProblem (K n a b : ℕ) : Set PlanningScenario :=
  {A | A.IsPPS ∧ A.IsInitBounded K ∧ IsResilientBounded K n a b A}

/-- Helper: `IsResilientTraceOpt` depends on `A.initConfig` only through its multiset. -/
theorem isResilientTraceOpt_congr_init {bound : Option ℕ} {n a b : ℕ}
    {A : PlanningScenario} {L₁ L₂ : List TimestampedFact}
    (hperm : (L₁ : Config) = (L₂ : Config)) {τ : Trace} :
    IsResilientTraceOpt bound n a b (A.withInitConfig L₁) τ ↔
      IsResilientTraceOpt bound n a b (A.withInitConfig L₂) τ := by
  cases n with
  | zero =>
    simp [IsResilientTraceOpt, PlanningScenario.withInitConfig_eq_mk, hperm]
  | succ n =>
    simp [IsResilientTraceOpt, PlanningScenario.withInitConfig_eq_mk, hperm]

/-- Any $(n, a, b)$-resilient trace is $(0, a, b)$-resilient. -/
theorem isResilientTraceOpt_zero_of_resilient {bound : Option ℕ} {n a b : ℕ}
    {A : PlanningScenario} {τ : Trace} (h : IsResilientTraceOpt bound n a b A τ) :
    IsResilientTraceOpt bound 0 a b A τ := by
  cases n with
  | zero => exact h
  | succ _ => exact (by simpa only [IsResilientTraceOpt] using h : _ ∧ _).1

/-- **Proposition `prop:small-traces`** (`main.tex:570-573`):
for any progressing planning scenario $A = (\mathcal{R}, \mathcal{GS}, \mathcal{CS}, \mathcal{E},
\mathcal{S}_0)$ with $m$ facts in $\mathcal{S}_0$, the length of any $(n, a, b)$-resilient trace
of $A$ is bounded by $(a + b + 1) m$ (both its configuration count $\le (a + b + 1) m$ and its
step count $< (a + b + 1) m$). -/
theorem resilientTrace_length_le {bound : Option ℕ} {n a b : ℕ} {A : PlanningScenario}
    (hPPS : A.IsPPS) {τ : Trace} (hres : IsResilientTraceOpt bound n a b A τ) :
    τ.configs.length ≤ (a + b + 1) * A.initConfig.length ∧
    τ.steps.length ≤ (a + b + 1) * A.initConfig.length := by
  have h0 := isResilientTraceOpt_zero_of_resilient hres
  rw [IsResilientTraceOpt] at h0
  rcases h0 with ⟨hstart, hvalid, _, _, _, hticks⟩
  have hinit := Config.isValid_ofList_of_validScenario hPPS.1
  obtain ⟨t₀, ht₀⟩ := hinit.2
  rw [← hstart] at ht₀
  have hm : τ.start.card = A.initConfig.length := by rw [hstart]; simp
  have hlen := progressing_trace_length_le
    (fun r hr => (hPPS.1.2.1 r hr).1) hPPS.2.1 hvalid ht₀ hm
  have hmul : (τ.tickCount + 1) * A.initConfig.length ≤ (a + b + 1) * A.initConfig.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hcfg : τ.configs.length ≤ (a + b + 1) * A.initConfig.length := by
    rw [Trace.length_configs]; omega
  exact ⟨hcfg, by rw [Trace.length_configs] at hcfg; omega⟩

/-! ### Remark `remark:parameter-observations` (`main.tex:549-552`) -/

/-- **Remark `remark:parameter-observations`, Part 1** (`main.tex:551`):
in any $(n, a, b)$-resilient trace of a valid planning scenario `A`, every configuration along the
trace (and in particular the final goal configuration with global time $t'$) satisfies
$t' - t_0 \le a + b$; moreover, every reaction trace reached after a disruption at time $t_i$
with $d_i = t_i - t_0 \le a$ ends at global time $t''$ still satisfying $t'' - t_0 \le a + b$. -/
theorem resilientTrace_globalTime_le {bound : Option ℕ} {n a b : ℕ} {A : PlanningScenario}
    (hA : A.IsValidScenario) {τ : Trace} (hres : IsResilientTraceOpt bound n a b A τ) :
    let t₀ := Config.globalTime A.alphabet (A.initConfig : Config)
    (∀ i ≤ τ.steps.length,
      Config.globalTime A.alphabet (τ.configAt i) - t₀ ≤ a + b) ∧
    Config.globalTime A.alphabet τ.last - t₀ ≤ a + b := by
  have h0 := isResilientTraceOpt_zero_of_resilient hres
  rw [IsResilientTraceOpt] at h0
  rcases h0 with ⟨hstart, hvalid, _, _, _, hticks⟩
  obtain ⟨t₀, ht₀⟩ := (Config.isValid_ofList_of_validScenario hA).2
  have ht₀_eq : Config.globalTime A.alphabet (A.initConfig : Config) = t₀ :=
    Config.globalTime_eq ht₀
  rw [← hstart] at ht₀
  have hall : ∀ i ≤ τ.steps.length,
      Config.globalTime A.alphabet (τ.configAt i) - t₀ ≤ a + b := by
    intro i hi
    have hti := trace_hasGlobalTime_at (fun r hr => (hA.2.1 r hr).1) hvalid ht₀ i hi
    rw [Config.globalTime_eq hti]
    have hcnt_le : (τ.steps.take i).countP (fun s =>
        match s.rule with | .tick => true | .inst _ => false) ≤ τ.tickCount := by
      unfold Trace.tickCount
      have hsplit : τ.steps = τ.steps.take i ++ τ.steps.drop i := (List.take_append_drop i _).symm
      conv_rhs => rw [hsplit, List.countP_append]
      exact Nat.le_add_right _ _
    omega
  refine ⟨by simpa [ht₀_eq] using hall, ?_⟩
  rw [Trace.last_eq_configAt, ht₀_eq]
  exact hall τ.steps.length le_rfl

/-- **Remark `remark:parameter-observations`, Part 1 (reaction trace time bound)**:
after a disruption at $\mathcal{S}_i$ with $d_i = t_i - t_0 \le a$, any $(n, a - d_i, b)$-resilient
reaction trace $\tau'$ starting from $\mathcal{S}'_{i+1}$ reaches its goal at global time $t'$
satisfying $t' - t_0 \le a + b$. -/
theorem reactionTrace_globalTime_le {bound : Option ℕ} {n a b : ℕ} {A : PlanningScenario}
    (hA : A.IsValidScenario) {t₀ tᵢ : ℕ} (ht₀_le : t₀ ≤ tᵢ) (hd : tᵢ - t₀ ≤ a)
    {S'list : List TimestampedFact} (hS' : Config.HasGlobalTime A.alphabet (S'list : Config) tᵢ)
    (hS'wt : ∀ f ∈ S'list, f.WellTyped A.alphabet)
    {τ' : Trace} (hres' : IsResilientTraceOpt bound n (a - (tᵢ - t₀)) b
      (A.withInitConfig S'list) τ') :
    Config.globalTime A.alphabet τ'.last - t₀ ≤ a + b := by
  have hA' : (A.withInitConfig S'list).IsValidScenario := by
    refine ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hS'wt, ?_⟩
    have hcnt := hS'.1
    rw [Multiset.coe_countP] at hcnt
    have heq : (fun f : TimestampedFact => decide (f.atom.pred = A.alphabet.timePred)) =
        (fun f : TimestampedFact => f.atom.pred == A.alphabet.timePred) := by
      funext f
      exact (Bool.eq_iff_iff.mpr (by simp)).symm
    simpa [PlanningScenario.withInitConfig_eq_mk, heq] using hcnt
  have hle := (resilientTrace_globalTime_le hA' hres').2
  have htᵢ_eq : Config.globalTime A.alphabet (S'list : Config) = tᵢ := Config.globalTime_eq hS'
  simp only [PlanningScenario.withInitConfig_eq_mk, htᵢ_eq] at hle
  omega

/-- Monotonicity of $(n, a, b)$-resilience in the recovery time $b$. -/
theorem isResilientTraceOpt_mono_b {bound : Option ℕ} {n a b b' : ℕ} (hb : b ≤ b')
    {A : PlanningScenario} {τ : Trace} (h : IsResilientTraceOpt bound n a b A τ) :
    IsResilientTraceOpt bound n a b' A τ := by
  induction n generalizing a A τ with
  | zero =>
    rw [IsResilientTraceOpt] at h ⊢
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, by omega⟩
  | succ n ih =>
    rw [IsResilientTraceOpt] at h ⊢
    rcases h with ⟨h0, hstep⟩
    refine ⟨?_, fun i hi r hr S' hS' hbd hd => ?_⟩
    · rw [IsResilientTraceOpt] at h0 ⊢
      rcases h0 with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, h4, h5, by omega⟩
    · obtain ⟨S'list, hS'eq, τ', hτ'⟩ := hstep i hi r hr S' hS' hbd hd
      exact ⟨S'list, hS'eq, τ', ih hτ'⟩

/-- **Remark `remark:parameter-observations`, Part 2** (`main.tex:551`):
a trace is $(n, a, b)$-resilient w.r.t. `A` if and only if it is $(n, a, b')$-resilient w.r.t. `A`
for all $b' \ge b$. -/
theorem isResilientTrace_iff_forall_le_b {bound : Option ℕ} {n a b : ℕ}
    {A : PlanningScenario} {τ : Trace} :
    IsResilientTraceOpt bound n a b A τ ↔
      ∀ b', b ≤ b' → IsResilientTraceOpt bound n a b' A τ :=
  ⟨fun h _ hb => isResilientTraceOpt_mono_b hb h, fun h => h b le_rfl⟩

/-- Monotonicity of $(n, a, b)$-resilience by one update count step. -/
theorem isResilientTraceOpt_of_succ {bound : Option ℕ} {n a b : ℕ}
    {A : PlanningScenario} {τ : Trace} (h : IsResilientTraceOpt bound (n + 1) a b A τ) :
    IsResilientTraceOpt bound n a b A τ := by
  induction n generalizing a A τ with
  | zero =>
    rw [IsResilientTraceOpt] at h
    exact h.1
  | succ n ih =>
    rw [IsResilientTraceOpt] at h ⊢
    refine ⟨h.1, fun i hi r hr S' hS' hbd hd => ?_⟩
    obtain ⟨S'list, hS'eq, τ', hτ'⟩ := h.2 i hi r hr S' hS' hbd hd
    exact ⟨S'list, hS'eq, τ', ih hτ'⟩

/-- **Remark `remark:parameter-observations`, Part 3** (`main.tex:551-552`):
every $(n, a, b)$-resilient trace w.r.t. `A` is $(n', a, b)$-resilient w.r.t. `A` for all
$n' \le n$. -/
theorem isResilientTrace_mono_n {bound : Option ℕ} {n n' a b : ℕ} (hn : n' ≤ n)
    {A : PlanningScenario} {τ : Trace} (h : IsResilientTraceOpt bound n a b A τ) :
    IsResilientTraceOpt bound n' a b A τ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← Nat.add_assoc] at h
    exact ih (isResilientTraceOpt_of_succ h)

/-- Equivalence between $K$-bounded and unbounded resilience when all reachable configurations of
`A` satisfy `BoundedSize K`. -/
theorem isResilientTraceBounded_iff_unbounded {K n a b : ℕ} {A : PlanningScenario}
    (hreach : ∀ S : Config, Config.BoundedSize K S →
      (∀ r ∈ A.systemRules, ∀ S', Step A.alphabet r S S' → Config.BoundedSize K S') ∧
      (∀ r ∈ A.updateRules, ∀ S', StepInst A.alphabet r S S' → Config.BoundedSize K S'))
    (hinit : Config.BoundedSize K (A.initConfig : Config)) {τ : Trace} :
    IsResilientTraceBounded K n a b A τ ↔ IsResilientTrace n a b A τ := by
  unfold IsResilientTraceBounded IsResilientTrace
  have hzero : ∀ (A' : PlanningScenario) (a' : ℕ) (τ' : Trace),
      A'.alphabet = A.alphabet → A'.systemRules = A.systemRules →
      Config.BoundedSize K (A'.initConfig : Config) →
      (IsResilientTraceOpt (some K) 0 a' b A' τ' ↔ IsResilientTraceOpt none 0 a' b A' τ') := by
    intro A' a' τ' halph hsys hinit'
    rw [IsResilientTraceOpt, IsResilientTraceOpt]
    constructor
    · rintro ⟨h1, h2, _, h4, h5, h6⟩
      exact ⟨h1, h2, fun _ _ => trivial, h4, h5, h6⟩
    · rintro ⟨h1, h2, _, h4, h5, h6⟩
      refine ⟨h1, h2, fun S hS => ?_, h4, h5, h6⟩
      obtain ⟨i, hi, rfl⟩ := (Trace.mem_configs_iff τ' S).mp hS
      clear hS
      change Config.BoundedSize K (τ'.configAt i)
      induction i with
      | zero => simpa [h1] using hinit'
      | succ i ih0 =>
        have hi_lt : i < τ'.steps.length := by omega
        rw [Trace.configAt_succ τ' hi_lt]
        have ⟨hr_mem, hstep⟩ := h2 i hi_lt
        rw [halph] at hstep
        rw [hsys] at hr_mem
        exact (hreach _ (ih0 (by omega))).1 _ hr_mem _ hstep
  induction n generalizing a A τ with
  | zero => exact hzero A a τ rfl rfl hinit
  | succ n ih =>
    have hbase := hzero A a τ rfl rfl hinit
    conv_lhs => rw [IsResilientTraceOpt]
    conv_rhs => rw [IsResilientTraceOpt]
    constructor
    · rintro ⟨h0, hstep⟩
      refine ⟨hbase.mp h0, fun i hi r hr S' hS' _ hd => ?_⟩
      have h0' := h0
      rw [IsResilientTraceOpt] at h0'
      have hSi_bd : Config.BoundedSize K (τ.configAt i) :=
        h0'.2.2.1 _ (Trace.configAt_mem_configs τ hi)
      have hS'_bd : Config.BoundedSize K S' := (hreach _ hSi_bd).2 r hr S' hS'
      obtain ⟨S'list, hS'eq, τ', hτ'⟩ := hstep i hi r hr S' hS' hS'_bd hd
      refine ⟨S'list, hS'eq, τ',
        (ih (A := A.withInitConfig S'list) hreach (by
          simpa [PlanningScenario.withInitConfig_eq_mk, hS'eq] using hS'_bd) hzero).mp hτ'⟩
    · rintro ⟨h0, hstep⟩
      have h0b := hbase.mpr h0
      refine ⟨h0b, fun i hi r hr S' hS' hS'_bd hd => ?_⟩
      obtain ⟨S'list, hS'eq, τ', hτ'⟩ := hstep i hi r hr S' hS' trivial hd
      refine ⟨S'list, hS'eq, τ',
        (ih (A := A.withInitConfig S'list) hreach (by
          simpa [PlanningScenario.withInitConfig_eq_mk, hS'eq, Config.SatisfiesBound]
            using hS'_bd) hzero).mpr hτ'⟩

/-! ### Semantic Projection and Characterization API -/

namespace Config

/-- Constructor form of `Config.timeFact`. -/
theorem timeFact_eq_mk (sig : PlanningAlphabet) (t : ℕ) :
    timeFact sig t = ⟨⟨sig.timePred, []⟩, t⟩ := rfl

/-- Membership characterization for `Config.groundTerms`. -/
theorem mem_groundTerms_iff {S : Config} {a : GroundTerm} :
    a ∈ groundTerms S ↔ ∃ f ∈ S, a ∈ f.subterms := Iff.rfl

/-- Membership characterization for `Config.timestamps`. -/
theorem mem_timestamps_iff {S : Config} {t : ℕ} :
    t ∈ timestamps S ↔ ∃ f ∈ S, f.timestamp = t := Iff.rfl

/-- Characterization of `Config.HasGlobalTime`. -/
theorem hasGlobalTime_iff (sig : PlanningAlphabet) (S : Config) (t : ℕ) :
    HasGlobalTime sig S t ↔
      S.countP (fun f => f.atom.pred = sig.timePred) = 1 ∧ timeFact sig t ∈ S := Iff.rfl

/-- Multiset-sum representation of `Config.globalTime`. -/
theorem globalTime_eq_sum (sig : PlanningAlphabet) (S : Config) :
    globalTime sig S =
      Multiset.sum ((Multiset.filter (fun f : TimestampedFact => f.atom.pred = sig.timePred)
        S).map TimestampedFact.timestamp) := rfl

/-- Characterization of `Config.BoundedSize`. -/
theorem boundedSize_iff (K : ℕ) (S : Config) :
    BoundedSize K S ↔ ∀ f ∈ S, f.size ≤ K := Iff.rfl

/-- Multiset-map expansion of `Config.mapGConst`. -/
theorem mapGConst_eq_map (π : GConst → GConst) (S : Config) :
    mapGConst π S = Multiset.map (TimestampedFact.mapGConst π) S := rfl

end Config

/-- Step relation for `Rule.tick`. -/
theorem step_tick_iff (sig : PlanningAlphabet) (S S' : Config) :
    Step sig .tick S S' ↔ StepTick sig S S' := Iff.rfl

/-- Step relation for `Rule.inst r`. -/
theorem step_inst_iff (sig : PlanningAlphabet) (r : InstantaneousRule) (S S' : Config) :
    Step sig (.inst r) S S' ↔ StepInst sig r S S' := Iff.rfl

/-- Characterization of `MatchesSpec`. -/
theorem matchesSpec_iff (sig : PlanningAlphabet) (p : ConfigSpec) (S : Config) (σ : GroundSubst) :
    MatchesSpec sig p S σ ↔
      (∀ v ∈ p.foVars, (σ.fo v).WellTyped sig v.baseType) ∧
      ((p.facts.map (TimestampedFormula.subst σ) : Multiset TimestampedFact) ≤ S) ∧
      (∀ c ∈ p.guards, c.eval σ.time = true) := Iff.rfl

/-- Characterization of `IsCritical`. -/
theorem isCritical_iff (sig : PlanningAlphabet) (CS : List ConfigSpec) (S : Config) :
    IsCritical sig CS S ↔ ∃ p ∈ CS, ∃ σ, MatchesSpec sig p S σ := Iff.rfl

namespace Trace

/-- Expansion of `Trace.configs`. -/
theorem configs_eq_cons_map (τ : Trace) :
    τ.configs = τ.start :: τ.steps.map TraceStep.target := rfl

/-- Expansion of `Trace.last`. -/
theorem last_eq_getLast? (τ : Trace) :
    τ.last = ((τ.steps.getLast?).map TraceStep.target).getD τ.start := rfl

/-- Expansion of `Trace.configAt`. -/
theorem configAt_eq_getD (τ : Trace) (i : ℕ) :
    τ.configAt i = τ.configs.getD i τ.start := rfl

/-- Expansion of `Trace.tickCount`. -/
theorem tickCount_eq_countP (τ : Trace) :
    τ.tickCount = τ.steps.countP fun s =>
      match s.rule with | .tick => true | .inst _ => false := rfl

end Trace

/-- Base case (`n = 0`) characterization of `IsResilientTraceOpt`. -/
theorem isResilientTraceOpt_zero_iff (bound : Option ℕ) (a b : ℕ) (A : PlanningScenario)
    (τ : Trace) :
    IsResilientTraceOpt bound 0 a b A τ ↔
      τ.start = (A.initConfig : Config) ∧
      τ.IsValid A.alphabet A.systemRules ∧
      τ.SatisfiesBound bound ∧
      τ.IsCompliant A.alphabet A.critSpec ∧
      IsGoal A.alphabet A.goalSpec τ.last ∧
      τ.tickCount ≤ a + b := by
  rw [IsResilientTraceOpt]

/-- Inductive step (`n + 1`) characterization of `IsResilientTraceOpt`. -/
theorem isResilientTraceOpt_succ_iff (bound : Option ℕ) (n a b : ℕ) (A : PlanningScenario)
    (τ : Trace) :
    IsResilientTraceOpt bound (n + 1) a b A τ ↔
      IsResilientTraceOpt bound 0 a b A τ ∧
      ∀ (i : ℕ) (_hi : i ≤ τ.steps.length) (r : InstantaneousRule),
        r ∈ A.updateRules →
        ∀ (S' : Config),
          StepInst A.alphabet r (τ.configAt i) S' →
          Config.SatisfiesBound bound S' →
          let t₀ := Config.globalTime A.alphabet (A.initConfig : Config)
          let tᵢ := Config.globalTime A.alphabet (τ.configAt i)
          tᵢ - t₀ ≤ a →
          ∃ (S'list : List TimestampedFact),
            (S'list : Config) = S' ∧
            ∃ τ', IsResilientTraceOpt bound n (a - (tᵢ - t₀)) b (A.withInitConfig S'list) τ' := by
  conv_lhs => rw [IsResilientTraceOpt]

/-- Characterization of `IsResilientBounded`. -/
theorem isResilientBounded_iff (K n a b : ℕ) (A : PlanningScenario) :
    IsResilientBounded K n a b A ↔ IsResilientOpt (some K) n a b A := Iff.rfl

/-- Membership characterization for `ResilienceProblem`. -/
theorem mem_resilienceProblem_iff (η K n a b : ℕ) (A : PlanningScenario) :
    A ∈ ResilienceProblem η K n a b ↔
      A.IsPPS ∧ A.IsEtaSimple η ∧ A.IsInitBounded K ∧ IsResilientBounded K n a b A := Iff.rfl

/-- Membership characterization for `UnboundedSimpleResilienceProblem`. -/
theorem mem_unboundedSimpleResilienceProblem_iff (K n a b : ℕ) (A : PlanningScenario) :
    A ∈ UnboundedSimpleResilienceProblem K n a b ↔
      A.IsPPS ∧ A.IsInitBounded K ∧ IsResilientBounded K n a b A := Iff.rfl

end Papers.arxiv_2401_05585
