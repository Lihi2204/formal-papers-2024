module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Adsul, Nehul Jain,
   "Non-deterministic asynchronous automata games and their undecidability", arXiv:2410.04420,
   https://arxiv.org/abs/2410.04420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04420.ChoiceTraces
import Mathlib.Data.Fintype.OfMap

/-!
# Reduction from Asynchronous Games to ATS Games (`Asyn < ATS`)

This module formalizes the reduction from asynchronous games to non-deterministic asynchronous
transition system (ATS) games in Section 2 (`main.tex:733-799`) of Bharat Adsul and Nehul Jain,
*Non-deterministic asynchronous automata games and their undecidability* (`arXiv:2410.04420`).

## Main definitions

* `baseGlobal`: underlying global state of a deterministic asynchronous automaton `B` extracted
  from a global state of `asynToATS_ats G`.
* `AdmissibleChoice`: admissibility of an action choice set `X ⊆ Σ_i` at local state `s_i`
  (`main.tex:764-766`), requiring every locally enabled environment action to lie in `X`.
* `asynToATS_ats`, `asynToATS_init`, `asynToATS`: the ATS game constructed from an asynchronous
  game `G` (`main.tex:747-778`).
* `toATSStrategy`, `fromATSStrategy`: canonical translations between asynchronous strategies in `G`
  and distributed strategies in `asynToATS G` (`main.tex:780-793`).
* `asynToATS_stateBased`: state-based ATS game lifting any state-based winning condition
  (`main.tex:734`).
* `IsDeadlockState`, `asynToATS_safety`: pure global safety ATS game equivalent to deadlock-free
  global safety in an asynchronous game (`main.tex:798-799`).

## Main results

* `asyn_lt_ats`: `G.HasWinningStrategy ↔ (asynToATS G).HasWinningStrategy` (`main.tex:733-735`).
* `asyn_lt_ats_state_based`: equivalence for arbitrary state-based winning conditions
  (`main.tex:734`).
* `asyn_lt_ats_deadlockFree_safety`: equivalence between deadlock-free global safety in
  asynchronous games and pure global state safety in ATS games (`main.tex:798-799`).

## References

* Bharat Adsul, Nehul Jain, *Non-deterministic asynchronous automata games and their
  undecidability*, `arXiv:2410.04420` (2024), Section 2 (`Lemma Asyn < ATS`).
-/

namespace Papers.arxiv_2410_04420

universe u v w

public section

/-! ### Construction of `asynToATS_ats` (`main.tex:747-773`) -/

section CoreReduction

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act}

/-- Admissible action set `X ⊆ Σ_i` chosen by process `i` in local state `s_i`: contains all
environment actions locally enabled at `s_i` (`main.tex:764-766`). -/
def AdmissibleChoice (G : AsynGame.{u, v, w} L) (i : P) (si : G.daa.LocalState i)
    (X : Set Act) : Prop :=
  (∀ a ∈ X, i ∈ L.loc a) ∧ (∀ a : Act, G.isEnv a → G.daa.locallyEnabled i si a → a ∈ X)

/-- Unfolding characterization of `AdmissibleChoice`. -/
theorem admissibleChoice_iff (G : AsynGame.{u, v, w} L) (i : P) (si : G.daa.LocalState i)
    (X : Set Act) :
    AdmissibleChoice G i si X ↔
      (∀ a ∈ X, i ∈ L.loc a) ∧ (∀ a : Act, G.isEnv a → G.daa.locallyEnabled i si a → a ∈ X) :=
  Iff.rfl

/-- The non-deterministic ATS constructed from asynchronous game `G` (`main.tex:747-773`). -/
@[expose] def asynToATS_ats (G : AsynGame.{u, v, w} L) :
    ATS.{u, max u v, max v w} (choiceAlpha L) where
  LocalState p := AugState (G.daa.LocalState p) Act
  nonempty_local p := ⟨.inl (G.daa.nonempty_local p).some⟩
  delta
    | .inr i, q, q' =>
      ∃ (si : G.daa.LocalState i) (X : Set Act),
        q ⟨i, Set.mem_singleton i⟩ = .inl si ∧
        q' ⟨i, Set.mem_singleton i⟩ = .inr (si, X) ∧
        AdmissibleChoice G i si X
    | .inl a, q, q' =>
      ∃ (sa : G.daa.ActState a) (Xa : L.loc a → Set Act) (sa' : G.daa.ActState a),
        (∀ i : L.loc a, q i = .inr (sa i, Xa i) ∧ a ∈ Xa i) ∧
        G.daa.delta a sa = some sa' ∧
        (∀ i : L.loc a, q' i = .inl (sa' i))

/-- Underlying global state of `G` extracted from a global state of `asynToATS G`. -/
def baseGlobal {G : AsynGame.{u, v, w} L}
    (q : (asynToATS_ats G).GlobalState) : G.daa.GlobalState :=
  fun p => baseState (q p)

theorem baseGlobal_apply {G : AsynGame.{u, v, w} L}
    (q : (asynToATS_ats G).GlobalState) (p : P) :
    baseGlobal q p = baseState (q p) := by
  rfl

/-- Initial global state of `asynToATS G`: every process starts in pure state `s₀(p)`. -/
def asynToATS_init (G : AsynGame.{u, v, w} L) : (asynToATS_ats G).GlobalState :=
  fun p => .inl (G.init p)

theorem asynToATS_init_apply (G : AsynGame.{u, v, w} L) (p : P) :
    asynToATS_init G p = .inl (G.init p) := by
  rfl

theorem baseGlobal_asynToATS_init (G : AsynGame.{u, v, w} L) :
    baseGlobal (asynToATS_init G) = G.init := by
  funext p
  rw [baseGlobal_apply, asynToATS_init_apply, baseState_inl]

theorem asynToATS_globalDelta_choice_iff (G : AsynGame.{u, v, w} L) (i : P)
    (q q' : (asynToATS_ats G).GlobalState) :
    (asynToATS_ats G).globalDelta (.inr i) q q' ↔
      ∃ (si : G.daa.LocalState i) (X : Set Act),
        q i = .inl si ∧ q' i = .inr (si, X) ∧ AdmissibleChoice G i si X ∧
        ∀ p : P, p ≠ i → q p = q' p := by
  rw [ATS.globalDelta_iff]
  constructor
  · rintro ⟨⟨si, X, hq, hq', hadm⟩, hother⟩
    rw [ATS.restrictAct_apply] at hq hq'
    exact ⟨si, X, hq, hq', hadm, fun p hp => hother p hp⟩
  · rintro ⟨si, X, hq, hq', hadm, hother⟩
    refine ⟨⟨si, X, ?_, ?_, hadm⟩, fun p hp => hother p hp⟩
    · rw [ATS.restrictAct_apply]; exact hq
    · rw [ATS.restrictAct_apply]; exact hq'

theorem asynToATS_globalDelta_reg_iff (G : AsynGame.{u, v, w} L) (a : Act)
    (q q' : (asynToATS_ats G).GlobalState) :
    (asynToATS_ats G).globalDelta (.inl a) q q' ↔
      (∀ i : P, i ∈ L.loc a → ∃ (si : G.daa.LocalState i) (Xi : Set Act),
        q i = .inr (si, Xi) ∧ a ∈ Xi) ∧
      ∃ s' : G.daa.GlobalState,
        G.daa.globalStep a (baseGlobal q) = some s' ∧
        (∀ i : P, i ∈ L.loc a → q' i = .inl (s' i)) ∧
        (∀ p : P, p ∉ L.loc a → q p = q' p) := by
  classical
  rw [ATS.globalDelta_iff]
  constructor
  · rintro ⟨⟨sa, Xa, sa', hq, hδ, hq'⟩, hother⟩
    have hq_i : ∀ i : L.loc a, q i.1 = .inr (sa i, Xa i) ∧ a ∈ Xa i := fun i => by
      have hi := hq i
      have hr := ATS.restrictAct_apply (A := asynToATS_ats G) (a := .inl a) q ⟨i.1, i.2⟩
      exact hr ▸ hi
    have hq'_i : ∀ i : L.loc a, q' i.1 = .inl (sa' i) := fun i => by
      have hi := hq' i
      have hr := ATS.restrictAct_apply (A := asynToATS_ats G) (a := .inl a) q' ⟨i.1, i.2⟩
      exact hr ▸ hi
    have hsa : sa = G.daa.restrictAct a (baseGlobal q) := by
      funext ⟨i, hi⟩
      rw [DAA.restrictAct_apply, baseGlobal_apply, (hq_i ⟨i, hi⟩).1, baseState_inr]
    rw [hsa] at hδ
    let s' : G.daa.GlobalState := fun p => if hp : p ∈ L.loc a then sa' ⟨p, hp⟩ else baseGlobal q p
    have hs' : G.daa.globalStep a (baseGlobal q) = some s' :=
      (G.daa.globalStep_eq_some_iff).2 ⟨sa', hδ,
        fun i => by simp only [s', i.2, ↓reduceDIte],
        fun p hp => by simp only [s', hp, ↓reduceDIte]⟩
    refine ⟨fun i hi => ⟨sa ⟨i, hi⟩, Xa ⟨i, hi⟩, hq_i ⟨i, hi⟩⟩, s', hs', ?_, hother⟩
    intro i hi
    simp only [s', hi, ↓reduceDIte]
    exact hq'_i ⟨i, hi⟩
  · rintro ⟨haug, s', hs', hq', hother⟩
    obtain ⟨t', ht', hs'loc, _⟩ := (G.daa.globalStep_eq_some_iff).1 hs'
    have hX : ∀ i : L.loc a, ∃ Xi : Set Act, q i.1 = .inr (baseGlobal q i.1, Xi) ∧ a ∈ Xi := by
      intro ⟨i, hi⟩
      obtain ⟨si, Xi, hqi, hai⟩ := haug i hi
      refine ⟨Xi, ?_, hai⟩
      rw [baseGlobal_apply, hqi, baseState_inr]
    choose Xa hXa using hX
    refine ⟨⟨G.daa.restrictAct a (baseGlobal q), Xa, t', ?_, ht', ?_⟩, hother⟩
    · intro i
      have hr := ATS.restrictAct_apply (A := asynToATS_ats G) (a := .inl a) q ⟨i.1, i.2⟩
      rw [DAA.restrictAct_apply]
      exact hr.symm ▸ hXa i
    · intro i
      have hr := ATS.restrictAct_apply (A := asynToATS_ats G) (a := .inl a) q' ⟨i.1, i.2⟩
      rw [← hs'loc i]
      exact hr.symm ▸ hq' i.1 i.2

theorem asynToATS_enabled_choice_iff (G : AsynGame.{u, v, w} L) (i : P)
    (q : (asynToATS_ats G).GlobalState) :
    (asynToATS_ats G).enabled q (.inr i) ↔ ∃ si : G.daa.LocalState i, q i = .inl si := by
  classical
  rw [ATS.enabled_iff]
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨si, _, hqi, _, _, _⟩ := (asynToATS_globalDelta_choice_iff G i q q').1 hq'
    exact ⟨si, hqi⟩
  · rintro ⟨si, hqi⟩
    let X : Set Act := {a : Act | i ∈ L.loc a}
    let q' : (asynToATS_ats G).GlobalState := fun p =>
      if hp : p = i then hp ▸ .inr (si, X) else q p
    refine ⟨q', (asynToATS_globalDelta_choice_iff G i q q').2 ⟨si, X, hqi, ?_, ?_, ?_⟩⟩
    · simp only [q', ↓reduceDIte]
      rfl
    · exact ⟨fun _ ha => ha, fun a _ hloc => (G.daa.locallyEnabled_iff i si a).1 hloc |>.1⟩
    · intro p hp
      simp only [q', hp, ↓reduceDIte]

theorem asynToATS_enabled_reg_iff (G : AsynGame.{u, v, w} L) (a : Act)
    (q : (asynToATS_ats G).GlobalState) :
    (asynToATS_ats G).enabled q (.inl a) ↔
      (∀ i : P, i ∈ L.loc a → ∃ (si : G.daa.LocalState i) (Xi : Set Act),
        q i = .inr (si, Xi) ∧ a ∈ Xi) ∧
      G.daa.enabled (baseGlobal q) a := by
  classical
  rw [ATS.enabled_iff, G.daa.enabled_iff_exists_globalStep]
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨haug, s', hs', _, _⟩ := (asynToATS_globalDelta_reg_iff G a q q').1 hq'
    exact ⟨haug, s', hs'⟩
  · rintro ⟨haug, s', hs'⟩
    let q' : (asynToATS_ats G).GlobalState := fun p =>
      if p ∈ L.loc a then .inl (s' p) else q p
    refine ⟨q', (asynToATS_globalDelta_reg_iff G a q q').2 ⟨haug, s', hs', ?_, ?_⟩⟩
    · intro i hi
      simp only [q', hi, ↓reduceIte]
      rfl
    · intro p hp
      simp only [q', hp, ↓reduceIte]

/-- Coordinate map of `toATSStrategy σ`. -/
private noncomputable def toATSStrategyVal {G : AsynGame.{u, v, w} L} (σ : AsynStrategy G)
    (u' : FinTrace (choiceAlpha L)) : (asynToATS_ats G).GlobalState := by
  classical
  intro i
  let s : G.daa.GlobalState :=
    match G.daa.runTrace G.init (eraseTrace u') with
    | some st => st
    | none => G.init
  exact if EndsInChoice i u' then
    .inr (s i, σ.choose i ((eraseTrace u').view {i}) ∪
      {a : Act | G.isEnv a ∧ G.daa.locallyEnabled i (s i) a})
  else
    .inl (s i)

private theorem toATSStrategyVal_of_endsInChoice {G : AsynGame.{u, v, w} L} (σ : AsynStrategy G)
    {u' : FinTrace (choiceAlpha L)} {s : G.daa.GlobalState}
    (hruns : G.daa.runTrace G.init (eraseTrace u') = some s) {i : P}
    (hodd : EndsInChoice i u') :
    toATSStrategyVal σ u' i =
      .inr (s i, σ.choose i ((eraseTrace u').view {i}) ∪
        {a : Act | G.isEnv a ∧ G.daa.locallyEnabled i (s i) a}) := by
  classical
  simp only [toATSStrategyVal, hruns, hodd, ↓reduceIte]
  rfl

private theorem toATSStrategyVal_of_not_endsInChoice {G : AsynGame.{u, v, w} L}
    (σ : AsynStrategy G) {u' : FinTrace (choiceAlpha L)} {s : G.daa.GlobalState}
    (hruns : G.daa.runTrace G.init (eraseTrace u') = some s) {i : P}
    (hnot : ¬ EndsInChoice i u') :
    toATSStrategyVal σ u' i = .inl (s i) := by
  classical
  simp only [toATSStrategyVal, hruns, hnot, ↓reduceIte]
  rfl

private theorem baseGlobal_toATSStrategyVal {G : AsynGame.{u, v, w} L} (σ : AsynStrategy G)
    {u' : FinTrace (choiceAlpha L)} {s : G.daa.GlobalState}
    (hruns : G.daa.runTrace G.init (eraseTrace u') = some s) :
    baseGlobal (toATSStrategyVal σ u') = s := by
  funext i
  rw [baseGlobal_apply]
  by_cases hodd : EndsInChoice i u'
  · rw [toATSStrategyVal_of_endsInChoice σ hruns hodd, baseState_inr]
  · rw [toATSStrategyVal_of_not_endsInChoice σ hruns hodd, baseState_inl]

/-- Natural distributed strategy in `asynToATS G` derived from an asynchronous strategy `σ`
in `G` (`main.tex:780-784`). -/
noncomputable def toATSStrategy {G : AsynGame.{u, v, w} L} (σ : AsynStrategy G) :
    DistStrategy (asynToATS_ats G) (asynToATS_init G) where
  dom := {u' : FinTrace (choiceAlpha L) | WellAlternating u' ∧ σ.IsConsistent (eraseTrace u')}
  val := toATSStrategyVal σ
  one_mem := ⟨wellAlternating_one, by rw [eraseTrace_one]; exact AsynStrategy.IsConsistent.one⟩
  init := by
    funext i
    have hnot : ¬ EndsInChoice i (1 : FinTrace (choiceAlpha L)) :=
      (not_endsInChoice_iff wellAlternating_one i).2 (by
        simp only [FinTrace.proj_one, eraseTrace_one, interleaveChoice_nil])
    have hrun1 :
        G.daa.runTrace G.init (eraseTrace (1 : FinTrace (choiceAlpha L))) = some G.init := by
      rw [eraseTrace_one, G.daa.runTrace_one]
    rw [toATSStrategyVal_of_not_endsInChoice σ hrun1 hnot, asynToATS_init_apply]
  down_closed := fun ⟨hw, hc⟩ hle =>
    ⟨wellAlternating_down_closed hw hle,
      AsynStrategy.isConsistent_down_closed hc (eraseTrace_mono hle)⟩
  enabled_mem := by
    intro u' x ⟨hw, hc⟩ hen
    obtain ⟨s, hruns⟩ := AsynStrategy.isConsistent_runTrace_isSome hc
    cases x with
    | inr i =>
      obtain ⟨si, hqi⟩ := (asynToATS_enabled_choice_iff G i _).1 hen
      have hnot : ¬ EndsInChoice i u' := by
        intro hodd
        rw [toATSStrategyVal_of_endsInChoice σ hruns hodd] at hqi
        cases hqi
      refine ⟨(wellAlternating_mul_inr_iff hw i).2 hnot, ?_⟩
      rw [eraseTrace_mul, eraseTrace_of_inr, mul_one]
      exact hc
    | inl a =>
      obtain ⟨haug, hen_a⟩ := (asynToATS_enabled_reg_iff G a _).1 hen
      rw [baseGlobal_toATSStrategyVal σ hruns] at hen_a
      have hodd_all : ∀ i : P, i ∈ L.loc a → EndsInChoice i u' := by
        intro i hi
        obtain ⟨si, Xi, hqi, _⟩ := haug i hi
        by_contra hnot
        rw [toATSStrategyVal_of_not_endsInChoice σ hruns hnot] at hqi
        cases hqi
      refine ⟨(wellAlternating_mul_inl_iff hw a).2 hodd_all, ?_⟩
      rw [eraseTrace_mul, eraseTrace_of_inl]
      obtain ⟨s', hs'⟩ := (G.daa.enabled_iff_exists_globalStep s a).1 hen_a
      refine AsynStrategy.IsConsistent.step hc hruns hs' ?_
      by_cases henv : G.isEnv a
      · exact Or.inl henv
      · refine Or.inr fun i hi => ?_
        obtain ⟨si, Xi, hqi, hai⟩ := haug i hi
        rw [toATSStrategyVal_of_endsInChoice σ hruns (hodd_all i hi)] at hqi
        rcases Prod.mk.inj (Sum.inr.inj hqi) with ⟨_, hX⟩
        rw [← hX] at hai
        rcases hai with hsys | ⟨ha_env, _⟩
        · exact hsys
        · exact absurd ha_env henv
  step := by
    intro u' x ⟨hw, hc⟩ ⟨hwx, hcx⟩
    obtain ⟨s, hruns⟩ := AsynStrategy.isConsistent_runTrace_isSome hc
    cases x with
    | inr i =>
      have hnot : ¬ EndsInChoice i u' := (wellAlternating_mul_inr_iff hw i).1 hwx
      have hruns' :
          G.daa.runTrace G.init (eraseTrace (u' * FinTrace.of (.inr i))) = some s := by
        rw [eraseTrace_mul, eraseTrace_of_inr, mul_one]
        exact hruns
      have hodd' : EndsInChoice i (u' * FinTrace.of (.inr i)) := by
        rw [endsInChoice_iff, FinTrace.proj_mul, FinTrace.proj_of_mem (Set.mem_singleton i),
          eraseTrace_mul, eraseTrace_of_inr, mul_one, (not_endsInChoice_iff hw i).1 hnot]
      rw [asynToATS_globalDelta_choice_iff]
      refine ⟨s i, σ.choose i ((eraseTrace u').view {i}) ∪
          {a : Act | G.isEnv a ∧ G.daa.locallyEnabled i (s i) a}, ?_, ?_, ?_, ?_⟩
      · exact toATSStrategyVal_of_not_endsInChoice σ hruns hnot
      · rw [toATSStrategyVal_of_endsInChoice σ hruns' hodd', eraseTrace_mul, eraseTrace_of_inr,
          mul_one]
      · refine ⟨fun a ha => ?_, fun a henv hloc => Or.inr ⟨henv, hloc⟩⟩
        rcases ha with hsys | ⟨_, hloc⟩
        · exact σ.choose_subset i _ a hsys
        · exact ((G.daa.locallyEnabled_iff i (s i) a).1 hloc).1
      · intro p hp
        have heq_end : EndsInChoice p (u' * FinTrace.of (.inr i)) ↔ EndsInChoice p u' := by
          simp only [endsInChoice_iff, FinTrace.proj_mul,
            FinTrace.proj_of_not_mem (show p ∉ (choiceAlpha L).loc (.inr i) from hp),
            List.append_nil, eraseTrace_mul, eraseTrace_of_inr, mul_one]
        by_cases hodd_p : EndsInChoice p u'
        · rw [toATSStrategyVal_of_endsInChoice σ hruns hodd_p,
            toATSStrategyVal_of_endsInChoice σ hruns' (heq_end.2 hodd_p),
            eraseTrace_mul, eraseTrace_of_inr, mul_one]
        · rw [toATSStrategyVal_of_not_endsInChoice σ hruns hodd_p,
            toATSStrategyVal_of_not_endsInChoice σ hruns' (mt heq_end.1 hodd_p)]
    | inl a =>
      have hodd_all : ∀ i : P, i ∈ L.loc a → EndsInChoice i u' :=
        (wellAlternating_mul_inl_iff hw a).1 hwx
      rw [eraseTrace_mul, eraseTrace_of_inl] at hcx
      obtain ⟨⟨s₁, s', hrun1, hstep1⟩, hallow⟩ := (σ.isConsistent_mul_of_iff hc a).1 hcx
      rw [hruns] at hrun1
      have hs1 : s = s₁ := Option.some.inj hrun1
      subst hs1
      have hruns' : G.daa.runTrace G.init (eraseTrace (u' * FinTrace.of (.inl a))) = some s' := by
        rw [eraseTrace_mul, eraseTrace_of_inl, G.daa.runTrace_mul_of, hruns]
        exact hstep1
      rw [asynToATS_globalDelta_reg_iff]
      refine ⟨fun i hi => ⟨s i, σ.choose i ((eraseTrace u').view {i}) ∪
          {b : Act | G.isEnv b ∧ G.daa.locallyEnabled i (s i) b}, ?_, ?_⟩, s', ?_, ?_, ?_⟩
      · exact toATSStrategyVal_of_endsInChoice σ hruns (hodd_all i hi)
      · rcases hallow with henv | hsys
        · exact Or.inr ⟨henv, G.daa.locallyEnabled_of_enabled
            ((G.daa.enabled_iff_exists_globalStep s a).2 ⟨s', hstep1⟩) hi⟩
        · exact Or.inl (hsys i hi)
      · rw [baseGlobal_toATSStrategyVal σ hruns]
        exact hstep1
      · intro i hi
        have hnot' : ¬ EndsInChoice i (u' * FinTrace.of (.inl a)) := by
          rw [not_endsInChoice_iff hwx i, FinTrace.proj_mul,
            FinTrace.proj_of_mem (show i ∈ (choiceAlpha L).loc (.inl a) from hi),
            (endsInChoice_iff i u').1 (hodd_all i hi), eraseTrace_mul, eraseTrace_of_inl,
            FinTrace.proj_mul, FinTrace.proj_of_mem hi, interleaveChoice_append,
            interleaveChoice_cons, interleaveChoice_nil, List.append_assoc]
          rfl
        exact toATSStrategyVal_of_not_endsInChoice σ hruns' hnot'
      · intro p hp
        have hsp : s' p = s p := by
          obtain ⟨_, _, _, hother⟩ := (G.daa.globalStep_eq_some_iff).1 hstep1
          exact hother p hp
        have hview_p : (eraseTrace (u' * FinTrace.of (.inl a))).view {p} =
            (eraseTrace u').view {p} := by
          rw [eraseTrace_mul, eraseTrace_of_inl]
          exact FinTrace.view_mul_of_disjoint _ _ fun q hq => by
            rw [Set.mem_singleton_iff.1 hq]
            exact FinTrace.proj_of_not_mem hp
        have heq_end : EndsInChoice p (u' * FinTrace.of (.inl a)) ↔ EndsInChoice p u' := by
          simp only [endsInChoice_iff, FinTrace.proj_mul,
            FinTrace.proj_of_not_mem (show p ∉ (choiceAlpha L).loc (.inl a) from hp),
            List.append_nil, eraseTrace_mul, eraseTrace_of_inl,
            FinTrace.proj_of_not_mem hp]
        by_cases hodd_p : EndsInChoice p u'
        · rw [toATSStrategyVal_of_endsInChoice σ hruns hodd_p,
            toATSStrategyVal_of_endsInChoice σ hruns' (heq_end.2 hodd_p), hsp, hview_p]
        · rw [toATSStrategyVal_of_not_endsInChoice σ hruns hodd_p,
            toATSStrategyVal_of_not_endsInChoice σ hruns' (mt heq_end.1 hodd_p), hsp]

/-- Invariant of any distributed strategy `σ'` in `asynToATS G`: every trace in `σ'.dom` is
well-alternating, its base global state matches `G.daa.runTrace`, and each coordinate is pure or
augmented according to `EndsInChoice`. -/
theorem atsStrategy_invariant {G : AsynGame.{u, v, w} L}
    (σ' : DistStrategy (asynToATS_ats G) (asynToATS_init G)) {u' : FinTrace (choiceAlpha L)}
    (hu' : u' ∈ σ'.dom) :
    WellAlternating u' ∧
    G.daa.runTrace G.init (eraseTrace u') = some (baseGlobal (σ'.val u')) ∧
    ∀ i : P, (EndsInChoice i u' ↔ (σ'.val u' i).isRight) := by
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList u'
  induction w using List.reverseRecOn with
  | nil =>
    rw [FinTrace.ofList_nil, σ'.init]
    refine ⟨wellAlternating_one, ?_, fun i => ?_⟩
    · rw [eraseTrace_one, G.daa.runTrace_one, baseGlobal_asynToATS_init]
    · constructor
      · intro hodd
        exact absurd hodd ((not_endsInChoice_iff wellAlternating_one i).2 (by
          simp only [FinTrace.proj_one, eraseTrace_one, interleaveChoice_nil]))
      · intro h
        rw [asynToATS_init_apply] at h
        cases h
  | append_singleton w x ih =>
    rw [FinTrace.ofList_append_singleton] at hu' ⊢
    set v' := FinTrace.ofList (L := choiceAlpha L) w
    have hv' : v' ∈ σ'.dom := σ'.down_closed hu' (FinTrace.le_mul_right _ _)
    obtain ⟨hwv, hrunv, hendv⟩ := ih hv'
    have hstep := σ'.step hv' hu'
    cases x with
    | inr i =>
      obtain ⟨si, X, hqi, hqi', _, hother⟩ :=
        (asynToATS_globalDelta_choice_iff G i _ _).1 hstep
      have hnot_i : ¬ EndsInChoice i v' := by
        intro hodd
        have hr := (hendv i).1 hodd
        rw [hqi] at hr; cases hr
      have hw' : WellAlternating (v' * FinTrace.of (.inr i)) :=
        (wellAlternating_mul_inr_iff hwv i).2 hnot_i
      have hbase_eq :
          baseGlobal (σ'.val (v' * FinTrace.of (.inr i))) = baseGlobal (σ'.val v') := by
        funext p
        by_cases hp : p = i
        · subst hp
          rw [baseGlobal_apply, baseGlobal_apply, hqi, hqi', baseState_inl, baseState_inr]
        · rw [baseGlobal_apply, baseGlobal_apply, hother p hp]
      refine ⟨hw', ?_, fun p => ?_⟩
      · rw [eraseTrace_mul, eraseTrace_of_inr, mul_one, hbase_eq]
        exact hrunv
      · by_cases hp : p = i
        · subst hp
          have hodd' : EndsInChoice p (v' * FinTrace.of (.inr p)) := by
            rw [endsInChoice_iff, FinTrace.proj_mul, FinTrace.proj_of_mem (Set.mem_singleton p),
              eraseTrace_mul, eraseTrace_of_inr, mul_one, (not_endsInChoice_iff hwv p).1 hnot_i]
          simp only [hodd', hqi', Sum.isRight_inr]
        · have heq_end : EndsInChoice p (v' * FinTrace.of (.inr i)) ↔ EndsInChoice p v' := by
            simp only [endsInChoice_iff, FinTrace.proj_mul,
              FinTrace.proj_of_not_mem (show p ∉ (choiceAlpha L).loc (.inr i) from hp),
              List.append_nil, eraseTrace_mul, eraseTrace_of_inr, mul_one]
          rw [heq_end, ← hother p hp]
          exact hendv p
    | inl a =>
      obtain ⟨haug, s', hs', hq', hother⟩ := (asynToATS_globalDelta_reg_iff G a _ _).1 hstep
      have hodd_all : ∀ i : P, i ∈ L.loc a → EndsInChoice i v' := by
        intro i hi
        obtain ⟨si, Xi, hqi, _⟩ := haug i hi
        exact (hendv i).2 (by rw [hqi]; rfl)
      have hw' : WellAlternating (v' * FinTrace.of (.inl a)) :=
        (wellAlternating_mul_inl_iff hwv a).2 hodd_all
      have hbase_eq : baseGlobal (σ'.val (v' * FinTrace.of (.inl a))) = s' := by
        funext p
        by_cases hp : p ∈ L.loc a
        · rw [baseGlobal_apply, hq' p hp, baseState_inl]
        · obtain ⟨_, _, _, hstep_other⟩ := (G.daa.globalStep_eq_some_iff).1 hs'
          rw [hstep_other p hp, baseGlobal_apply, ← hother p hp, baseGlobal_apply]
      refine ⟨hw', ?_, fun p => ?_⟩
      · rw [eraseTrace_mul, eraseTrace_of_inl, G.daa.runTrace_mul_of, hrunv, hbase_eq]
        exact hs'
      · by_cases hp : p ∈ L.loc a
        · have hnot' : ¬ EndsInChoice p (v' * FinTrace.of (.inl a)) := by
            rw [not_endsInChoice_iff hw' p, FinTrace.proj_mul,
              FinTrace.proj_of_mem (show p ∈ (choiceAlpha L).loc (.inl a) from hp),
              (endsInChoice_iff p v').1 (hodd_all p hp), eraseTrace_mul, eraseTrace_of_inl,
              FinTrace.proj_mul, FinTrace.proj_of_mem hp, interleaveChoice_append,
              interleaveChoice_cons, interleaveChoice_nil, List.append_assoc]
            rfl
          simp only [hnot', hq' p hp, Sum.isRight_inl, Bool.false_eq_true]
        · have heq_end : EndsInChoice p (v' * FinTrace.of (.inl a)) ↔ EndsInChoice p v' := by
            simp only [endsInChoice_iff, FinTrace.proj_mul,
              FinTrace.proj_of_not_mem (show p ∉ (choiceAlpha L).loc (.inl a) from hp),
              List.append_nil, eraseTrace_mul, eraseTrace_of_inl,
              FinTrace.proj_of_not_mem hp]
          rw [heq_end, ← hother p hp]
          exact hendv p

/-- State-based ATS game obtained by lifting `StateCond` along `baseGlobal` (`main.tex:734`). -/
@[expose] def asynToATS_stateBased (B : DAA.{u, v, w} L) (s₀ : B.GlobalState)
    (isEnv : Act → Prop) (StateCond : Set B.GlobalState → Prop) :
    ATSGame.{u, max u v, max v w} (choiceAlpha L) where
  ats := asynToATS_ats (AsynGame.stateBased B s₀ isEnv StateCond)
  init := asynToATS_init (AsynGame.stateBased B s₀ isEnv StateCond)
  Win T' ρ := StateCond {s : B.GlobalState | ∃ u' ∈ T'.mem, baseGlobal (ρ u') = s}

/-- A global state `q` of `asynToATS` is a strategy-induced deadlock state iff every process is
in an augmented state, some action of `B` is enabled at `baseGlobal q`, yet no regular action is
enabled at `q`. -/
def IsDeadlockState (G : AsynGame.{u, v, w} L) (q : (asynToATS_ats G).GlobalState) : Prop :=
  (∀ p : P, (q p).isRight) ∧
  (∃ a : Act, G.daa.enabled (baseGlobal q) a) ∧
  (∀ a : Act, ¬ (asynToATS_ats G).enabled q (.inl a))

/-- Unfolding characterization of `IsDeadlockState`. -/
theorem isDeadlockState_iff (G : AsynGame.{u, v, w} L) (q : (asynToATS_ats G).GlobalState) :
    IsDeadlockState G q ↔
      (∀ p : P, (q p).isRight) ∧
      (∃ a : Act, G.daa.enabled (baseGlobal q) a) ∧
      (∀ a : Act, ¬ (asynToATS_ats G).enabled q (.inl a)) :=
  Iff.rfl

/-- Pure global safety ATS game corresponding to deadlock-free global safety in an asynchronous
game (`main.tex:798-799`). -/
@[expose] def asynToATS_safety (B : DAA.{u, v, w} L) (s₀ : B.GlobalState)
    (isEnv : Act → Prop) (Safe : Set B.GlobalState) :
    ATSGame.{u, max u v, max v w} (choiceAlpha L) :=
  ATSGame.safety
    (asynToATS_ats (AsynGame.deadlockFreeSafety B s₀ isEnv Safe))
    (asynToATS_init (AsynGame.deadlockFreeSafety B s₀ isEnv Safe))
    {q | baseGlobal q ∈ Safe ∧
      ¬ IsDeadlockState (AsynGame.deadlockFreeSafety B s₀ isEnv Safe) q}

end CoreReduction

/-! ### Finite-Process Strategy Equivalence and Main Lemma `Asyn < ATS` (`main.tex:733-799`) -/

section FiniteReduction

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act} [Fintype P]

/-- The constructed ATS game `G' = asynToATS G` (`main.tex:747-778`). -/
@[expose] noncomputable def asynToATS (G : AsynGame.{u, v, w} L) :
    ATSGame.{u, max u v, max v w} (choiceAlpha L) where
  ats := asynToATS_ats G
  init := asynToATS_init G
  Win T' _ :=
    ∃ (h : ∀ u' ∈ T'.mem, WellAlternating u'), G.Win (eraseIdeal T' h)

/-- Natural asynchronous strategy in `G` derived from a distributed strategy `σ'` in
`asynToATS G` (`main.tex:786-790`). -/
noncomputable def fromATSStrategy {G : AsynGame.{u, v, w} L}
    (σ' : DistStrategy (asynToATS_ats G) (asynToATS_init G)) : AsynStrategy G where
  choose i t :=
    match σ'.val (liftTrace (t.view {i}) * FinTrace.of (.inr i)) i with
    | .inr (_, X) => X ∩ {a : Act | i ∈ L.loc a}
    | .inl _ => ∅
  choose_subset i t a ha := by
    cases h : σ'.val (liftTrace (t.view {i}) * FinTrace.of (.inr i)) i with
    | inl _ => rw [h] at ha; cases ha
    | inr p => rw [h] at ha; exact ha.2
  choose_view i t := by
    rw [FinTrace.view_view]

/-- Factor out the causal-past locality alignment for process `i` when `EndsInChoice i v'`. -/
private theorem val_eq_lift_choice_of_endsInChoice {G : AsynGame.{u, v, w} L}
    (σ' : DistStrategy (asynToATS_ats G) (asynToATS_init G))
    {v' : FinTrace (choiceAlpha L)} (hv' : v' ∈ σ'.dom) {i : P}
    (hodd_i : EndsInChoice i v') :
    liftTrace ((eraseTrace v').view {i}) ∈ σ'.dom ∧
    liftTrace ((eraseTrace v').view {i}) * FinTrace.of (.inr i) ∈ σ'.dom ∧
    σ'.val v' i = σ'.val (liftTrace ((eraseTrace v').view {i}) * FinTrace.of (.inr i)) i := by
  have hwv : WellAlternating v' := (atsStrategy_invariant σ' hv').1
  have hle_lift : liftTrace ((eraseTrace v').view {i}) ≤ v' :=
    le_trans (liftTrace_mono (FinTrace.view_le {i} (eraseTrace v'))) (liftTrace_erase_le hwv)
  have hlift_mem : liftTrace ((eraseTrace v').view {i}) ∈ σ'.dom := σ'.down_closed hv' hle_lift
  obtain ⟨_, _, hend_lift⟩ := atsStrategy_invariant σ' hlift_mem
  have hpure_lift : ∃ s₀, σ'.val (liftTrace ((eraseTrace v').view {i})) i = .inl s₀ := by
    have hnot_l : ¬ EndsInChoice i (liftTrace ((eraseTrace v').view {i})) :=
      (not_endsInChoice_iff (wellAlternating_liftTrace _) i).2 (by
        rw [proj_liftTrace, eraseTrace_liftTrace])
    cases hq0 : σ'.val (liftTrace ((eraseTrace v').view {i})) i with
    | inl s₀ => exact ⟨s₀, rfl⟩
    | inr p => exact absurd ((hend_lift i).2 (by rw [hq0]; rfl)) hnot_l
  have hci_mem : liftTrace ((eraseTrace v').view {i}) * FinTrace.of (.inr i) ∈ σ'.dom :=
    σ'.enabled_mem hlift_mem ((asynToATS_enabled_choice_iff G i _).2 hpure_lift)
  have hci_le : liftTrace ((eraseTrace v').view {i}) * FinTrace.of (.inr i) ≤ v' := by
    rw [FinTrace.le_iff_proj]
    intro p
    by_cases hp : p = i
    · subst hp
      rw [FinTrace.proj_mul, proj_liftTrace, FinTrace.proj_of_mem (Set.mem_singleton p),
        FinTrace.proj_view_eq (Set.mem_singleton p) (eraseTrace v'),
        (endsInChoice_iff p v').1 hodd_i]
    · rw [FinTrace.proj_mul,
        FinTrace.proj_of_not_mem (show p ∉ (choiceAlpha L).loc (.inr i) from hp),
        List.append_nil]
      exact FinTrace.le_iff_proj.1 hle_lift p
  obtain ⟨r', hr'⟩ := hci_le
  have hr'_proj : FinTrace.proj i r' = [] := by
    have h1 := congrArg (FinTrace.proj i) hr'
    rw [FinTrace.proj_mul, FinTrace.proj_mul, proj_liftTrace,
      FinTrace.proj_of_mem (Set.mem_singleton i),
      FinTrace.proj_view_eq (Set.mem_singleton i) (eraseTrace v'),
      (endsInChoice_iff i v').1 hodd_i] at h1
    exact List.append_right_eq_self.1 h1
  refine ⟨hlift_mem, hci_mem, ?_⟩
  conv_lhs => rw [← hr']
  exact σ'.val_mul_eq_of_proj_nil (hr'.symm ▸ hv') hr'_proj

/-- Exact domain equivalence for `fromATSStrategy σ'`: a trace `u'` belongs to `σ'.dom` iff it
is well-alternating and its erasure is consistent with `fromATSStrategy σ'`. -/
theorem fromATSStrategy_dom_iff {G : AsynGame.{u, v, w} L}
    (σ' : DistStrategy (asynToATS_ats G) (asynToATS_init G)) (u' : FinTrace (choiceAlpha L)) :
    u' ∈ σ'.dom ↔ WellAlternating u' ∧ (fromATSStrategy σ').IsConsistent (eraseTrace u') := by
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList u'
  induction w using List.reverseRecOn with
  | nil =>
    rw [FinTrace.ofList_nil]
    exact ⟨fun _ => ⟨wellAlternating_one, by
        rw [eraseTrace_one]; exact AsynStrategy.IsConsistent.one⟩,
      fun _ => σ'.one_mem⟩
  | append_singleton w x ih =>
    rw [FinTrace.ofList_append_singleton]
    set v' := FinTrace.ofList (L := choiceAlpha L) w
    constructor
    · intro hmem
      have hv' : v' ∈ σ'.dom := σ'.down_closed hmem (FinTrace.le_mul_right _ _)
      obtain ⟨_, hcv⟩ := ih.1 hv'
      obtain ⟨hw', _, _⟩ := atsStrategy_invariant σ' hmem
      obtain ⟨_, hrunv, hendv⟩ := atsStrategy_invariant σ' hv'
      refine ⟨hw', ?_⟩
      cases x with
      | inr i =>
        rw [eraseTrace_mul, eraseTrace_of_inr, mul_one]
        exact hcv
      | inl a =>
        rw [eraseTrace_mul, eraseTrace_of_inl]
        have hstep := σ'.step hv' hmem
        obtain ⟨haug, s', hs', _, _⟩ := (asynToATS_globalDelta_reg_iff G a _ _).1 hstep
        refine AsynStrategy.IsConsistent.step hcv hrunv hs' ?_
        by_cases henv : G.isEnv a
        · exact Or.inl henv
        · refine Or.inr fun i hi => ?_
          obtain ⟨si, Xi, hqi, hai⟩ := haug i hi
          have hodd_i : EndsInChoice i v' := (hendv i).2 (by rw [hqi]; rfl)
          obtain ⟨_, _, hval_eq⟩ := val_eq_lift_choice_of_endsInChoice σ' hv' hodd_i
          change a ∈ (fromATSStrategy σ').choose i ((eraseTrace v').view {i})
          simp only [fromATSStrategy, FinTrace.view_view]
          rw [← hval_eq, hqi]
          exact ⟨hai, hi⟩
    · rintro ⟨hw', hc'⟩
      have hwv : WellAlternating v' := wellAlternating_down_closed hw' (FinTrace.le_mul_right _ _)
      have hcv : (fromATSStrategy σ').IsConsistent (eraseTrace v') :=
        AsynStrategy.isConsistent_down_closed hc' (eraseTrace_mono (FinTrace.le_mul_right _ _))
      have hv' : v' ∈ σ'.dom := ih.2 ⟨hwv, hcv⟩
      obtain ⟨_, hrunv, hendv⟩ := atsStrategy_invariant σ' hv'
      cases x with
      | inr i =>
        have hnot_i : ¬ EndsInChoice i v' := (wellAlternating_mul_inr_iff hwv i).1 hw'
        have hpure : ∃ si, σ'.val v' i = .inl si := by
          cases hqi : σ'.val v' i with
          | inl si => exact ⟨si, rfl⟩
          | inr p => exact absurd ((hendv i).2 (by rw [hqi]; rfl)) hnot_i
        exact σ'.enabled_mem hv' ((asynToATS_enabled_choice_iff G i _).2 hpure)
      | inl a =>
        have hodd_all : ∀ i : P, i ∈ L.loc a → EndsInChoice i v' :=
          (wellAlternating_mul_inl_iff hwv a).1 hw'
        rw [eraseTrace_mul, eraseTrace_of_inl] at hc'
        obtain ⟨⟨s₁, s', hrun1, hstep1⟩, hallow⟩ :=
          ((fromATSStrategy σ').isConsistent_mul_of_iff hcv a).1 hc'
        rw [hrunv] at hrun1
        have hs1 : baseGlobal (σ'.val v') = s₁ := Option.some.inj hrun1
        subst hs1
        have hen_a : G.daa.enabled (baseGlobal (σ'.val v')) a :=
          (G.daa.enabled_iff_exists_globalStep _ a).2 ⟨s', hstep1⟩
        refine σ'.enabled_mem hv' ((asynToATS_enabled_reg_iff G a _).2 ⟨fun i hi => ?_, hen_a⟩)
        have hright := (hendv i).1 (hodd_all i hi)
        cases hqi : σ'.val v' i with
        | inl _ => rw [hqi] at hright; cases hright
        | inr p =>
          rcases p with ⟨si, Xi⟩
          refine ⟨si, Xi, rfl, ?_⟩
          obtain ⟨hlift_mem, hci_mem, hval_eq⟩ :=
            val_eq_lift_choice_of_endsInChoice σ' hv' (hodd_all i hi)
          rcases hallow with henv | hsys
          · have hstep_ci := σ'.step hlift_mem hci_mem
            obtain ⟨s₀, X₀, _, hq0', hadm, _⟩ :=
              (asynToATS_globalDelta_choice_iff G i _ _).1 hstep_ci
            rw [← hval_eq, hqi] at hq0'
            rcases Prod.mk.inj (Sum.inr.inj hq0') with ⟨rfl, rfl⟩
            have hloc : G.daa.locallyEnabled i si a := by
              have hbase_i : baseGlobal (σ'.val v') i = si := by
                rw [baseGlobal_apply, hqi, baseState_inr]
              rw [← hbase_i]
              exact G.daa.locallyEnabled_of_enabled hen_a hi
            exact hadm.2 a henv hloc
          · have hmem_sys := hsys i hi
            simp only [fromATSStrategy, FinTrace.view_view] at hmem_sys
            rw [← hval_eq, hqi] at hmem_sys
            exact hmem_sys.1

private theorem maximal_play_correspondence {G : AsynGame.{u, v, w} L}
    {σ : AsynStrategy G} {σ' : DistStrategy (asynToATS_ats G) (asynToATS_init G)}
    (hdom : ∀ u' : FinTrace (choiceAlpha L),
      u' ∈ σ'.dom ↔ WellAlternating u' ∧ σ.IsConsistent (eraseTrace u')) :
    (∀ T' : TraceIdeal (choiceAlpha L), σ'.IsMaximalConforming T' →
      ∃ h : ∀ u' ∈ T'.mem, WellAlternating u',
        σ.IsMaximalConforming (eraseIdeal T' h) ∧ T' = fullLiftIdeal (eraseIdeal T' h)) ∧
    (∀ T : TraceIdeal L, σ.IsMaximalConforming T →
      σ'.IsMaximalConforming (fullLiftIdeal T)) := by
  have hlift_conf : ∀ {T : TraceIdeal L}, σ.Conforms T → σ'.Conforms (fullLiftIdeal T) := by
    intro T hT
    rw [DistStrategy.conforms_iff]
    intro u' hu'
    obtain ⟨hw, he⟩ := (mem_fullLiftIdeal_iff T u').1 hu'
    exact (hdom u').2 ⟨hw, (AsynStrategy.conforms_iff σ T).1 hT _ he⟩
  have herase_conf : ∀ {T' : TraceIdeal (choiceAlpha L)} (hconf : σ'.Conforms T'),
      ∃ h : ∀ u' ∈ T'.mem, WellAlternating u', σ.Conforms (eraseIdeal T' h) := by
    intro T' hconf
    have hw : ∀ u' ∈ T'.mem, WellAlternating u' :=
      fun u' hu' => ((hdom u').1 ((DistStrategy.conforms_iff σ' T').1 hconf hu')).1
    refine ⟨hw, (AsynStrategy.conforms_iff σ _).2 ?_⟩
    intro t ht
    obtain ⟨u', hu', rfl⟩ := (mem_eraseIdeal_iff T' hw t).1 ht
    exact ((hdom u').1 ((DistStrategy.conforms_iff σ' T').1 hconf hu')).2
  constructor
  · intro T' hmax'
    obtain ⟨hconf', hmax_sub'⟩ := (DistStrategy.isMaximalConforming_iff σ' T').1 hmax'
    obtain ⟨hw, hconf_e⟩ := herase_conf hconf'
    have hT'_sub : T'.mem ⊆ (fullLiftIdeal (eraseIdeal T' hw)).mem := fun u' hu' =>
      (mem_fullLiftIdeal_iff _ u').2 ⟨hw u' hu', (mem_eraseIdeal_iff T' hw _).2 ⟨u', hu', rfl⟩⟩
    have hT'_eq : T' = fullLiftIdeal (eraseIdeal T' hw) :=
      TraceIdeal.ext (Set.Subset.antisymm hT'_sub (hmax_sub' _ (hlift_conf hconf_e) hT'_sub))
    refine ⟨hw, (AsynStrategy.isMaximalConforming_iff σ _).2 ⟨hconf_e, fun T₂ hconf₂ hsub => ?_⟩,
      hT'_eq⟩
    have hlift_sub : T'.mem ⊆ (fullLiftIdeal T₂).mem := by
      rw [hT'_eq]
      intro u' hu'
      obtain ⟨hwu', heu'⟩ := (mem_fullLiftIdeal_iff _ u').1 hu'
      exact (mem_fullLiftIdeal_iff T₂ u').2 ⟨hwu', hsub heu'⟩
    have hback := hmax_sub' _ (hlift_conf hconf₂) hlift_sub
    intro t ht
    have hlt : liftTrace t ∈ T'.mem := hback ((mem_fullLiftIdeal_iff T₂ _).2
      ⟨wellAlternating_liftTrace t, by rwa [eraseTrace_liftTrace]⟩)
    exact (mem_eraseIdeal_iff T' hw t).2 ⟨liftTrace t, hlt, eraseTrace_liftTrace t⟩
  · intro T hmax
    obtain ⟨hconf, hmax_sub⟩ := (AsynStrategy.isMaximalConforming_iff σ T).1 hmax
    refine (DistStrategy.isMaximalConforming_iff σ' _).2
      ⟨hlift_conf hconf, fun T₂' hconf₂' hsub => ?_⟩
    obtain ⟨hw₂, hconf_e₂⟩ := herase_conf hconf₂'
    have hsub_e : T.mem ⊆ (eraseIdeal T₂' hw₂).mem := fun t ht =>
      (mem_eraseIdeal_iff T₂' hw₂ t).2
        ⟨liftTrace t, hsub ((mem_fullLiftIdeal_iff T _).2
          ⟨wellAlternating_liftTrace t, by rwa [eraseTrace_liftTrace]⟩), eraseTrace_liftTrace t⟩
    have heq_e := hmax_sub _ hconf_e₂ hsub_e
    intro u' hu'
    exact (mem_fullLiftIdeal_iff T u').2
      ⟨hw₂ u' hu', heq_e ((mem_eraseIdeal_iff T₂' hw₂ _).2 ⟨u', hu', rfl⟩)⟩

/-- **Main Lemma (`Asyn < ATS`, `main.tex:733-735, 792`)**: for every asynchronous game `G` over
finite process set `P`, the constructed ATS game `asynToATS G` (on the exact same process set `P`
and action alphabet `Σ ⊕ P`) admits a winning distributed strategy if and only if `G` does. -/
theorem asyn_lt_ats (G : AsynGame.{u, v, w} L) :
    G.HasWinningStrategy ↔ (asynToATS G).HasWinningStrategy := by
  rw [AsynGame.hasWinningStrategy_iff, ATSGame.hasWinningStrategy_iff]
  constructor
  · rintro ⟨σ, hwin⟩
    refine ⟨toATSStrategy σ, (ATSGame.isWinningStrategy_iff _ _).2 fun T' hmax' => ?_⟩
    have hcorr :=
      (maximal_play_correspondence (σ := σ) (σ' := toATSStrategy σ) (fun _ => Iff.rfl)).1
    obtain ⟨hw, hmax_e, _⟩ := hcorr T' hmax'
    exact ⟨hw, (AsynGame.isWinningStrategy_iff G σ).1 hwin _ hmax_e⟩
  · rintro ⟨σ', hwin'⟩
    refine ⟨fromATSStrategy σ', (AsynGame.isWinningStrategy_iff G _).2 fun T hmax => ?_⟩
    have hcorr := (maximal_play_correspondence (σ := fromATSStrategy σ') (σ' := σ')
      (fromATSStrategy_dom_iff σ')).2
    have hmax' := hcorr T hmax
    obtain ⟨hw, hwin_e⟩ := (ATSGame.isWinningStrategy_iff _ σ').1 hwin' _ hmax'
    have heq : eraseIdeal (fullLiftIdeal T) hw = T := eraseIdeal_fullLiftIdeal T
    rwa [heq] at hwin_e

end FiniteReduction

/-! ### State-Based and Deadlock-Free Global Safety Equivalences (`main.tex:734, 798-799`) -/

section SafetyReduction

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act} [Finite P]

/-- **State-based `Asyn < ATS` (`main.tex:734`)**: for any state-based winning condition
`StateCond`, `AsynGame.stateBased` is equivalent to `asynToATS_stateBased` using the exact same
`StateCond` on underlying states. -/
theorem asyn_lt_ats_state_based (B : DAA.{u, v, w} L) (s₀ : B.GlobalState)
    (isEnv : Act → Prop) (StateCond : Set B.GlobalState → Prop) :
    (AsynGame.stateBased B s₀ isEnv StateCond).HasWinningStrategy ↔
      (asynToATS_stateBased B s₀ isEnv StateCond).HasWinningStrategy := by
  have : Fintype P := Fintype.ofFinite P
  let G := AsynGame.stateBased B s₀ isEnv StateCond
  have hvis : ∀ (σ' : DistStrategy (asynToATS_ats G) (asynToATS_init G))
      (T' : TraceIdeal (choiceAlpha L)) (hconf : σ'.Conforms T')
      (hw : ∀ u' ∈ T'.mem, WellAlternating u'),
      {s : B.GlobalState | ∃ u' ∈ T'.mem, baseGlobal (σ'.val u') = s} =
        AsynGame.visitedStates B s₀ (eraseIdeal T' hw) := by
    intro σ' T' hconf hw
    ext s
    rw [AsynGame.mem_visitedStates_iff]
    constructor
    · rintro ⟨u', hu', rfl⟩
      have hdom := (DistStrategy.conforms_iff σ' T').1 hconf hu'
      exact ⟨eraseTrace u', (mem_eraseIdeal_iff T' hw _).2 ⟨u', hu', rfl⟩,
        (atsStrategy_invariant σ' hdom).2.1⟩
    · rintro ⟨t, ht, hrun⟩
      obtain ⟨u', hu', rfl⟩ := (mem_eraseIdeal_iff T' hw t).1 ht
      have hdom := (DistStrategy.conforms_iff σ' T').1 hconf hu'
      have hrun' := (atsStrategy_invariant σ' hdom).2.1
      change B.runTrace s₀ (eraseTrace u') = some (baseGlobal (σ'.val u')) at hrun'
      rw [hrun] at hrun'
      exact ⟨u', hu', (Option.some.inj hrun').symm⟩
  rw [asyn_lt_ats G, ATSGame.hasWinningStrategy_iff, ATSGame.hasWinningStrategy_iff]
  constructor
  · rintro ⟨σ', hwin'⟩
    refine ⟨σ', (ATSGame.isWinningStrategy_iff
      (asynToATS_stateBased B s₀ isEnv StateCond) σ').2 fun T' hmax' => ?_⟩
    obtain ⟨hw, hwin_e⟩ := (ATSGame.isWinningStrategy_iff (asynToATS G) σ').1 hwin' T' hmax'
    have hconf' := ((DistStrategy.isMaximalConforming_iff σ' T').1 hmax').1
    change StateCond {s | ∃ u' ∈ T'.mem, baseGlobal (σ'.val u') = s}
    rw [hvis σ' T' hconf' hw]
    exact hwin_e
  · rintro ⟨σ', hwin'⟩
    refine ⟨σ', (ATSGame.isWinningStrategy_iff (asynToATS G) σ').2 fun T' hmax' => ?_⟩
    have hconf' := ((DistStrategy.isMaximalConforming_iff σ' T').1 hmax').1
    have hw : ∀ u' ∈ T'.mem, WellAlternating u' :=
      fun u' hu' => (atsStrategy_invariant σ' ((DistStrategy.conforms_iff σ' T').1 hconf' hu')).1
    refine ⟨hw, ?_⟩
    have hst := (ATSGame.isWinningStrategy_iff
      (asynToATS_stateBased B s₀ isEnv StateCond) σ').1 hwin' T' hmax'
    change StateCond {s | ∃ u' ∈ T'.mem, baseGlobal (σ'.val u') = s} at hst
    rw [hvis σ' T' hconf' hw] at hst
    exact hst

/-- **Deadlock-free global safety `Asyn < ATS` (`main.tex:798-799`)**: a deadlock-free global
safety asynchronous game has a winning strategy if and only if the constructed pure global
safety ATS game `asynToATS_safety` has a winning distributed strategy. -/
theorem asyn_lt_ats_deadlockFree_safety (B : DAA.{u, v, w} L) (s₀ : B.GlobalState)
    (isEnv : Act → Prop) (Safe : Set B.GlobalState) :
    (AsynGame.deadlockFreeSafety B s₀ isEnv Safe).HasWinningStrategy ↔
      (asynToATS_safety B s₀ isEnv Safe).HasWinningStrategy := by
  have : Fintype P := Fintype.ofFinite P
  let G := AsynGame.deadlockFreeSafety B s₀ isEnv Safe
  rw [asyn_lt_ats G, ATSGame.hasWinningStrategy_iff, ATSGame.hasWinningStrategy_iff]
  constructor
  · rintro ⟨σ', hwin'⟩
    refine ⟨σ', (ATSGame.isWinning_safety_iff σ').2 fun u' hu' => ?_⟩
    obtain ⟨T', hmax', hu'T'⟩ := σ'.exists_maximal_conforming_of_mem hu'
    obtain ⟨hw, hsafe, hnodead⟩ :=
      (ATSGame.isWinningStrategy_iff (asynToATS G) σ').1 hwin' T' hmax'
    obtain ⟨_, hrunu', _⟩ := atsStrategy_invariant σ' hu'
    refine ⟨hsafe (eraseTrace u') ((mem_eraseIdeal_iff T' hw _).2 ⟨u', hu'T', rfl⟩)
      (baseGlobal (σ'.val u')) hrunu', ?_⟩
    intro ⟨hall_right, ⟨a, hen_a⟩, hno_reg⟩
    have hterm : ∀ x : ChoiceAct P Act, ¬ (asynToATS_ats G).enabled (σ'.val u') x := by
      intro x hx
      cases x with
      | inl b => exact hno_reg b hx
      | inr p =>
        obtain ⟨si, hqp⟩ := (asynToATS_enabled_choice_iff G p _).1 hx
        have hr := hall_right p
        rw [hqp] at hr; cases hr
    have hT'_eq : T' = TraceIdeal.principal u' := by
      have hmax_u' := σ'.isMaximalConforming_principal_of_terminal hu' hterm
      have hsub : (TraceIdeal.principal u').mem ⊆ T'.mem :=
        fun v' hv' => T'.down_closed hu'T' (TraceIdeal.mem_principal_iff.1 hv')
      have hsup := ((DistStrategy.isMaximalConforming_iff σ' _).1 hmax_u').2 _
        ((DistStrategy.isMaximalConforming_iff σ' T').1 hmax').1 hsub
      exact TraceIdeal.ext (Set.Subset.antisymm hsup hsub)
    have he_eq : eraseIdeal T' hw = TraceIdeal.principal (eraseTrace u') := by
      ext t
      rw [mem_eraseIdeal_iff, TraceIdeal.mem_principal_iff]
      constructor
      · rintro ⟨v', hv', rfl⟩
        rw [hT'_eq, TraceIdeal.mem_principal_iff] at hv'
        exact eraseTrace_mono hv'
      · intro ht
        have hle : liftTrace t ≤ u' :=
          le_trans (liftTrace_mono ht) (liftTrace_erase_le (hw u' hu'T'))
        refine ⟨liftTrace t, ?_, eraseTrace_liftTrace t⟩
        rw [hT'_eq, TraceIdeal.mem_principal_iff]
        exact hle
    exact hnodead (eraseTrace u') he_eq (baseGlobal (σ'.val u')) hrunu' a hen_a
  · rintro ⟨σ', hwin'⟩
    have hsafe' := (ATSGame.isWinning_safety_iff σ').1 hwin'
    refine ⟨σ', (ATSGame.isWinningStrategy_iff (asynToATS G) σ').2 fun T' hmax' => ?_⟩
    have hconf' := ((DistStrategy.isMaximalConforming_iff σ' T').1 hmax').1
    have hw : ∀ u' ∈ T'.mem, WellAlternating u' :=
      fun u' hu' => (atsStrategy_invariant σ' ((DistStrategy.conforms_iff σ' T').1 hconf' hu')).1
    refine ⟨hw, ?_, ?_⟩
    · intro t ht s hrun
      obtain ⟨u', hu'T', rfl⟩ := (mem_eraseIdeal_iff T' hw t).1 ht
      have hu' := (DistStrategy.conforms_iff σ' T').1 hconf' hu'T'
      have hrun' := (atsStrategy_invariant σ' hu').2.1
      change B.runTrace s₀ (eraseTrace u') = some (baseGlobal (σ'.val u')) at hrun'
      rw [hrun] at hrun'
      have hs : s = baseGlobal (σ'.val u') := Option.some.inj hrun'
      rw [hs]
      exact (hsafe' u' hu').1
    · intro t he_eq s hrun a hen_a
      have hcorr := (maximal_play_correspondence (σ := fromATSStrategy σ') (σ' := σ')
        (fromATSStrategy_dom_iff σ')).1
      obtain ⟨hw₂, _, hT'_eq⟩ := hcorr T' hmax'
      have he_eq₂ : eraseIdeal T' hw₂ = TraceIdeal.principal t := he_eq
      let u' : FinTrace (choiceAlpha L) := liftTrace t * choiceBlock L Set.univ
      have hu'_alt : WellAlternating u' := (wellAlternating_iff u').2 fun i => by
        right
        rw [FinTrace.proj_mul, proj_liftTrace, proj_choiceBlock_mem Set.univ (Set.mem_univ i),
          eraseTrace_mul, eraseTrace_liftTrace, eraseTrace_choiceBlock, mul_one]
      have hu'_erase : eraseTrace u' = t := by
        rw [eraseTrace_mul, eraseTrace_liftTrace, eraseTrace_choiceBlock, mul_one]
      have hu'T' : u' ∈ T'.mem := by
        rw [hT'_eq, mem_fullLiftIdeal_iff]
        exact ⟨hu'_alt, by rw [hu'_erase, he_eq₂]; exact TraceIdeal.self_mem_principal t⟩
      have hu'dom : u' ∈ σ'.dom := (DistStrategy.conforms_iff σ' T').1 hconf' hu'T'
      obtain ⟨_, hrunu', hendu'⟩ := atsStrategy_invariant σ' hu'dom
      change B.runTrace s₀ (eraseTrace u') = some (baseGlobal (σ'.val u')) at hrunu'
      rw [hu'_erase, hrun] at hrunu'
      have hs : s = baseGlobal (σ'.val u') := Option.some.inj hrunu'
      have hall_right : ∀ p : P, (σ'.val u' p).isRight := fun p =>
        (hendu' p).1 (by
          rw [endsInChoice_iff, FinTrace.proj_mul, proj_liftTrace,
            proj_choiceBlock_mem Set.univ (Set.mem_univ p), hu'_erase])
      have hno_reg : ∀ b : Act, ¬ (asynToATS_ats G).enabled (σ'.val u') (.inl b) := by
        intro b hb
        have hT'_le : ∀ v' ∈ T'.mem, v' ≤ u' := by
          intro v' hv'
          have hve : eraseTrace v' ≤ t := by
            have hv_in : eraseTrace v' ∈ (eraseIdeal T' hw).mem :=
              (mem_eraseIdeal_iff T' hw _).2 ⟨v', hv', rfl⟩
            rw [he_eq] at hv_in
            exact TraceIdeal.mem_principal_iff.1 hv_in
          rw [FinTrace.le_iff_proj]
          intro p
          have hproj_le := FinTrace.le_iff_proj.1 hve p
          rw [FinTrace.proj_mul, proj_liftTrace, proj_choiceBlock_mem Set.univ (Set.mem_univ p)]
          rcases (wellAlternating_iff v').1 (hw v' hv') p with heven | hodd
          · rw [heven]
            exact (interleaveChoice_prefix_of_prefix hproj_le).trans (List.prefix_append _ _)
          · rw [hodd]
            exact interleaveChoice_snoc_prefix_of_prefix hproj_le
        have hT'_princ : T' = TraceIdeal.principal u' :=
          TraceIdeal.ext (Set.Subset.antisymm
            (fun v' hv' => TraceIdeal.mem_principal_iff.2 (hT'_le v' hv'))
            (fun v' hv' => T'.down_closed hu'T' (TraceIdeal.mem_principal_iff.1 hv')))
        rw [hT'_princ] at hmax'
        exact σ'.not_enabled_of_maximal_principal hmax' (.inl b) hb
      exact (hsafe' u' hu'dom).2 ⟨hall_right, ⟨a, hs ▸ hen_a⟩, hno_reg⟩

end SafetyReduction

end

end Papers.arxiv_2410_04420
