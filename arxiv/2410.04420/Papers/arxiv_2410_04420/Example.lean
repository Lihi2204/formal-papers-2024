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

public import Papers.arxiv_2410_04420.ATS

import Mathlib.Tactic.Basic

/-!
# Example 1: Separation Between Sequential and Distributed Strategies

Formalization of Example 1 (`ex:rollback`, Figure 1 `fig:det`, `main.tex:584-681`) of Bharat
Adsul and Nehul Jain, "Non-deterministic asynchronous automata games and their undecidability"
(`arXiv:2410.04420`).

The example consists of two independent processes `{q, r}` with local actions `Σ_q = {a}`,
`Σ_r = {b}`, local states `{0, 1, 2}` for each process, transitions `0 → 1` and `0 → 2` on
each process, initial state `(0, 0)`, and unsafe states `{(1, 0), (0, 2), (2, 1)}`.

## Main results

* `Papers.arxiv_2410_04420.ex_exists_winning_seqStrategy`: the system has a winning
  sequential safety strategy (`main.tex:594-598`).
* `Papers.arxiv_2410_04420.ex_no_winning_envScheduler_seq`: no sequential environment
  scheduler wins against all sequential strategies (`main.tex:599-600`).
* `Papers.arxiv_2410_04420.ex_no_winning_envScheduler_dist`: no sequential environment
  scheduler wins against all four distributed strategies under sequential play
  (`main.tex:601-602`).
* `Papers.arxiv_2410_04420.ex_distStrategy_structure`: every distributed strategy has
  conforming traces `{1, a, b, ab}` and unique maximal play `principal (a * b)`, determined by
  the four choices `(q_i, r_j) ∈ {1, 2} × {1, 2}` (`main.tex:613-624`).
* `Papers.arxiv_2410_04420.ex_all_maximal_plays_losing` and
  `Papers.arxiv_2410_04420.ex_no_winning_distStrategy`: every maximal trace play conforming to
  any distributed strategy visits an unsafe state, so no winning distributed strategy exists
  (`main.tex:627`).
-/

public section

namespace Papers.arxiv_2410_04420

/-- The two processes `{q, r}` of Example 1 (`main.tex:589`). -/
inductive ExProc : Type
  | q
  | r
  deriving DecidableEq

/-- The two local actions `{a, b}` of Example 1 (`main.tex:589`). -/
inductive ExAct : Type
  | a
  | b
  deriving DecidableEq

/-- Distributed alphabet for Example 1: `loc(a) = {q}`, `loc(b) = {r}` (`main.tex:589`). -/
@[expose] def exAlpha : DistAlphabet ExProc ExAct where
  loc
    | .a => {ExProc.q}
    | .b => {ExProc.r}
  loc_nonempty
    | .a => ⟨ExProc.q, Set.mem_singleton ExProc.q⟩
    | .b => ⟨ExProc.r, Set.mem_singleton ExProc.r⟩

theorem exAlpha_indep_ab : exAlpha.Indep ExAct.a ExAct.b := by
  rw [DistAlphabet.indep_iff]
  intro p hpa hpb
  have h1 : p = ExProc.q := hpa
  have h2 : p = ExProc.r := hpb
  rw [h1] at h2
  cases h2

/-- The asynchronous transition system of Example 1 (`main.tex:589, 639-670`). -/
@[expose] def exATS : ATS.{0, 0, 0} exAlpha where
  LocalState _ := Fin 3
  nonempty_local _ := ⟨0⟩
  delta
    | .a, s, s' =>
      s ⟨ExProc.q, Set.mem_singleton ExProc.q⟩ = 0 ∧
        (s' ⟨ExProc.q, Set.mem_singleton ExProc.q⟩ = 1 ∨
          s' ⟨ExProc.q, Set.mem_singleton ExProc.q⟩ = 2)
    | .b, s, s' =>
      s ⟨ExProc.r, Set.mem_singleton ExProc.r⟩ = 0 ∧
        (s' ⟨ExProc.r, Set.mem_singleton ExProc.r⟩ = 1 ∨
          s' ⟨ExProc.r, Set.mem_singleton ExProc.r⟩ = 2)

/-- Helper constructor for global states `(sq, sr)` of `exATS`. -/
def exState (sq sr : Fin 3) : exATS.GlobalState
  | .q => sq
  | .r => sr

/-- Initial global state `(q_0, r_0)` (`main.tex:589, 675`). -/
def exInit : exATS.GlobalState :=
  exState 0 0

/-- Safe states `𝕊 = {(q₁, r₂), (q₁, r₁), (q₀, r₀), (q₀, r₁), (q₂, r₂), (q₂, r₀)}`, i.e., all
states except the red unsafe states `(q₁, r₀), (q₀, r₂), (q₂, r₁)` (`main.tex:640-647, 675`). -/
def exSafe : Set exATS.GlobalState :=
  {s : exATS.GlobalState |
    ¬ (s .q = (1 : Fin 3) ∧ s .r = (0 : Fin 3)) ∧
    ¬ (s .q = (0 : Fin 3) ∧ s .r = (2 : Fin 3)) ∧
    ¬ (s .q = (2 : Fin 3) ∧ s .r = (1 : Fin 3))}

/-- The global safety ATS game of Example 1 (`main.tex:588-678`). -/
@[expose] def exGame : ATSGame.{0, 0, 0} exAlpha :=
  ATSGame.safety exATS exInit exSafe

theorem exATS_globalDelta_a_iff (s s' : exATS.GlobalState) :
    exATS.globalDelta .a s s' ↔
      s .q = (0 : Fin 3) ∧ (s' .q = (1 : Fin 3) ∨ s' .q = (2 : Fin 3)) ∧ s .r = s' .r := by
  rw [ATS.globalDelta_iff]
  constructor
  · rintro ⟨⟨hq0, hq'⟩, hother⟩
    simp only [ATS.restrictAct_apply] at hq0 hq'
    exact ⟨hq0, hq', hother .r (by intro h; cases h)⟩
  · rintro ⟨hq0, hq', hr⟩
    refine ⟨⟨?_, ?_⟩, fun p hp => ?_⟩
    · simp only [ATS.restrictAct_apply]; exact hq0
    · simp only [ATS.restrictAct_apply]; exact hq'
    · cases p with
      | q => exact absurd (Set.mem_singleton ExProc.q) hp
      | r => exact hr

theorem exATS_globalDelta_b_iff (s s' : exATS.GlobalState) :
    exATS.globalDelta .b s s' ↔
      s .r = (0 : Fin 3) ∧ (s' .r = (1 : Fin 3) ∨ s' .r = (2 : Fin 3)) ∧ s .q = s' .q := by
  rw [ATS.globalDelta_iff]
  constructor
  · rintro ⟨⟨hr0, hr'⟩, hother⟩
    simp only [ATS.restrictAct_apply] at hr0 hr'
    exact ⟨hr0, hr', hother .q (by intro h; cases h)⟩
  · rintro ⟨hr0, hr', hq⟩
    refine ⟨⟨?_, ?_⟩, fun p hp => ?_⟩
    · simp only [ATS.restrictAct_apply]; exact hr0
    · simp only [ATS.restrictAct_apply]; exact hr'
    · cases p with
      | q => exact hq
      | r => exact absurd (Set.mem_singleton ExProc.r) hp

theorem exATS_enabled_a_iff (s : exATS.GlobalState) :
    exATS.enabled s .a ↔ s .q = (0 : Fin 3) := by
  rw [ATS.enabled_iff]
  constructor
  · rintro ⟨s', hs'⟩
    exact ((exATS_globalDelta_a_iff s s').1 hs').1
  · intro hq0
    exact ⟨exState 1 (s .r), (exATS_globalDelta_a_iff _ _).2 ⟨hq0, Or.inl rfl, rfl⟩⟩

theorem exATS_enabled_b_iff (s : exATS.GlobalState) :
    exATS.enabled s .b ↔ s .r = (0 : Fin 3) := by
  rw [ATS.enabled_iff]
  constructor
  · rintro ⟨s', hs'⟩
    exact ((exATS_globalDelta_b_iff s s').1 hs').1
  · intro hr0
    exact ⟨exState (s .q) 1, (exATS_globalDelta_b_iff _ _).2 ⟨hr0, Or.inl rfl, rfl⟩⟩

/-! ### Sequential Strategy Exists (`main.tex:594-600`) -/

/-- The explicit winning sequential strategy of `main.tex:594-598`:
`(0,0) -b→ (0,1)`, `(0,0) -a→ (2,0)`, `(0,1) -a→ (1,1)`, `(2,0) -b→ (2,2)`. -/
def exSeqStrategy : SeqStrategy exATS exInit where
  dom := {[], [.a], [.b], [.a, .b], [.b, .a]}
  val
    | [] => exState 0 0
    | [.a] => exState 2 0
    | [.b] => exState 0 1
    | [.a, .b] => exState 2 2
    | [.b, .a] => exState 1 1
    | _ => exState 0 0
  nil_mem := by simp
  init := rfl
  prefix_closed := by
    intro u v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · rcases List.prefix_nil.1 huv with rfl; left; rfl
    · obtain ⟨t, ht⟩ := huv
      cases u with
      | nil => left; rfl
      | cons x u' =>
        cases u' with
        | nil =>
          rcases List.cons.inj ht with ⟨rfl, _⟩
          right; left; rfl
        | cons _ _ =>
          have hlen := congrArg List.length ht
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega
    · obtain ⟨t, ht⟩ := huv
      cases u with
      | nil => left; rfl
      | cons x u' =>
        cases u' with
        | nil =>
          rcases List.cons.inj ht with ⟨rfl, _⟩
          right; right; left; rfl
        | cons _ _ =>
          have hlen := congrArg List.length ht
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega
    · obtain ⟨t, ht⟩ := huv
      cases u with
      | nil => left; rfl
      | cons x u' =>
        cases u' with
        | nil =>
          rcases List.cons.inj ht with ⟨rfl, _⟩
          right; left; rfl
        | cons y u'' =>
          cases u'' with
          | nil =>
            rcases List.cons.inj ht with ⟨rfl, ht'⟩
            rcases List.cons.inj ht' with ⟨rfl, _⟩
            right; right; right; left; rfl
          | cons _ _ =>
            have hlen := congrArg List.length ht
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            omega
    · obtain ⟨t, ht⟩ := huv
      cases u with
      | nil => left; rfl
      | cons x u' =>
        cases u' with
        | nil =>
          rcases List.cons.inj ht with ⟨rfl, _⟩
          right; right; left; rfl
        | cons y u'' =>
          cases u'' with
          | nil =>
            rcases List.cons.inj ht with ⟨rfl, ht'⟩
            rcases List.cons.inj ht' with ⟨rfl, _⟩
            right; right; right; right; rfl
          | cons _ _ =>
            have hlen := congrArg List.length ht
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            omega
  enabled_mem := by
    intro w act hw hen
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · cases act <;> simp
    · cases act with
      | a =>
        have hq := (exATS_enabled_a_iff _).1 hen
        change (2 : Fin 3) = 0 at hq
        exact absurd hq (by decide)
      | b => right; right; right; left; rfl
    · cases act with
      | a => right; right; right; right; rfl
      | b =>
        have hr := (exATS_enabled_b_iff _).1 hen
        change (1 : Fin 3) = 0 at hr
        exact absurd hr (by decide)
    · cases act with
      | a =>
        have hq := (exATS_enabled_a_iff _).1 hen
        change (2 : Fin 3) = 0 at hq
        exact absurd hq (by decide)
      | b =>
        have hr := (exATS_enabled_b_iff _).1 hen
        change (2 : Fin 3) = 0 at hr
        exact absurd hr (by decide)
    · cases act with
      | a =>
        have hq := (exATS_enabled_a_iff _).1 hen
        change (1 : Fin 3) = 0 at hq
        exact absurd hq (by decide)
      | b =>
        have hr := (exATS_enabled_b_iff _).1 hen
        change (1 : Fin 3) = 0 at hr
        exact absurd hr (by decide)
  step := by
    intro w act hw hwa
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hwa
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> cases act
    · exact (exATS_globalDelta_a_iff _ _).2 ⟨rfl, Or.inr rfl, rfl⟩
    · exact (exATS_globalDelta_b_iff _ _).2 ⟨rfl, Or.inl rfl, rfl⟩
    · simp at hwa
    · exact (exATS_globalDelta_b_iff _ _).2 ⟨rfl, Or.inr rfl, rfl⟩
    · exact (exATS_globalDelta_a_iff _ _).2 ⟨rfl, Or.inl rfl, rfl⟩
    · simp at hwa
    · simp at hwa
    · simp at hwa
    · simp at hwa
    · simp at hwa

private theorem exState_mem_exSafe (sq sr : Fin 3)
    (h1 : ¬ (sq = 1 ∧ sr = 0)) (h2 : ¬ (sq = 0 ∧ sr = 2)) (h3 : ¬ (sq = 2 ∧ sr = 1)) :
    exState sq sr ∈ exSafe :=
  ⟨h1, h2, h3⟩

/-- In Example 1, the system has a winning sequential safety strategy from `(q₀, r₀)`
(`main.tex:594-598`). -/
theorem ex_exists_winning_seqStrategy :
    ∃ σ : SeqStrategy exATS exInit, σ.IsWinningSafety exSafe := by
  refine ⟨exSeqStrategy, (SeqStrategy.isWinningSafety_iff _ _).2 fun w hw => ?_⟩
  simp only [exSeqStrategy, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;>
    exact exState_mem_exSafe _ _ (by decide) (by decide) (by decide)

/-- Because the system has a winning sequential strategy, the environment has no winning
sequential scheduler (`main.tex:599-600`). -/
theorem ex_no_winning_envScheduler_seq :
    ¬ ∃ τ : SeqStrategy.EnvScheduler exATS,
      ∀ σ : SeqStrategy exATS exInit, SeqStrategy.EnvWinsAgainst τ σ exSafe :=
  SeqStrategy.no_winning_envScheduler_of_winning_seqStrategy ex_exists_winning_seqStrategy

/-! ### The Four Distributed Strategies and Non-Existence of a Winning Distributed Strategy -/

/-- The four explicit distributed strategies of Example 1 indexed by `(bq, br) : Bool × Bool`,
selecting `q₁`/`q₂` on `a` and `r₁`/`r₂` on `b` (`main.tex:613-624`). -/
noncomputable def exDistStrategyOf (bq br : Bool) : DistStrategy exATS exInit where
  dom := {t : FinTrace exAlpha |
    FinTrace.count .a t ≤ 1 ∧ FinTrace.count .b t ≤ 1}
  val t :=
    exState
      (if FinTrace.count .a t = 0 then 0 else if bq then 1 else 2)
      (if FinTrace.count .b t = 0 then 0 else if br then 1 else 2)
  one_mem := by
    simp only [Set.mem_ofPred_eq, FinTrace.count_one, Nat.zero_le, and_self]
  init := by
    simp only [FinTrace.count_one, ↓reduceIte]; rfl
  down_closed := by
    intro t u hu htu
    obtain ⟨r, rfl⟩ := htu
    simp only [Set.mem_ofPred_eq, FinTrace.count_mul] at hu ⊢
    exact ⟨by omega, by omega⟩
  enabled_mem := by
    intro t act ht hen
    simp only [Set.mem_ofPred_eq] at ht ⊢
    cases act with
    | a =>
      have hq : (if FinTrace.count .a t = 0 then (0 : Fin 3) else if bq then 1 else 2) = 0 :=
        (exATS_enabled_a_iff _).1 hen
      have ha0 : FinTrace.count .a t = 0 := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hq
        cases bq <;> simp at hq
      simp only [FinTrace.count_mul, FinTrace.count_of_self,
        FinTrace.count_of_ne (show ExAct.a ≠ ExAct.b by decide), ha0]
      exact ⟨by omega, by omega⟩
    | b =>
      have hr : (if FinTrace.count .b t = 0 then (0 : Fin 3) else if br then 1 else 2) = 0 :=
        (exATS_enabled_b_iff _).1 hen
      have hb0 : FinTrace.count .b t = 0 := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hr
        cases br <;> simp at hr
      simp only [FinTrace.count_mul, FinTrace.count_of_self,
        FinTrace.count_of_ne (show ExAct.b ≠ ExAct.a by decide), hb0]
      exact ⟨by omega, by omega⟩
  step := by
    intro t act ht hta
    simp only [Set.mem_ofPred_eq, FinTrace.count_mul] at ht hta
    cases act with
    | a =>
      rw [FinTrace.count_of_self,
        FinTrace.count_of_ne (show ExAct.a ≠ ExAct.b by decide)] at hta
      have ha0 : FinTrace.count .a t = 0 := by omega
      rw [exATS_globalDelta_a_iff]
      simp only [exState, FinTrace.count_mul, FinTrace.count_of_self,
        FinTrace.count_of_ne (show ExAct.a ≠ ExAct.b by decide), ha0, ↓reduceIte,
        Nat.zero_add, Nat.add_zero, one_ne_zero]
      refine ⟨rfl, ?_, rfl⟩
      cases bq
      · exact Or.inr rfl
      · exact Or.inl rfl
    | b =>
      rw [FinTrace.count_of_self,
        FinTrace.count_of_ne (show ExAct.b ≠ ExAct.a by decide)] at hta
      have hb0 : FinTrace.count .b t = 0 := by omega
      rw [exATS_globalDelta_b_iff]
      simp only [exState, FinTrace.count_mul, FinTrace.count_of_self,
        FinTrace.count_of_ne (show ExAct.b ≠ ExAct.a by decide), hb0, ↓reduceIte,
        Nat.zero_add, Nat.add_zero, one_ne_zero]
      refine ⟨rfl, ?_, rfl⟩
      cases br
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- Even under sequential scheduling against distributed strategies, no deterministic environment
scheduler can win against all distributed strategies (`main.tex:601-602`): if the scheduler
starts with `a`, `(2, 2)` stays safe along `[a, b]`; if it starts with `b`, `(1, 1)` stays safe
along `[b, a]`. -/
theorem ex_no_winning_envScheduler_dist :
    ¬ ∃ τ : SeqStrategy.EnvScheduler exATS,
      ∀ σ : DistStrategy exATS exInit,
        SeqStrategy.EnvWinsAgainst τ (SeqStrategy.ofDistStrategy σ) exSafe := by
  rintro ⟨τ, hτ⟩
  have hen0 : ∃ act, exATS.enabled exInit act :=
    ⟨.a, (exATS_enabled_a_iff _).2 rfl⟩
  have hsome := τ.choose_some_of_enabled [] exInit hen0
  cases h0 : τ.choose [] exInit with
  | none => simp [h0] at hsome
  | some act0 =>
    cases act0 with
    | a =>
      let σ := exDistStrategyOf false false
      obtain ⟨n, hn⟩ := (SeqStrategy.envWinsAgainst_iff _ _ _).1 (hτ σ)
      have hplay_safe : ∀ k, (SeqStrategy.ofDistStrategy σ).val
          (SeqStrategy.playWord (SeqStrategy.ofDistStrategy σ) τ k) ∈ exSafe := by
        have hword : ∀ k,
            SeqStrategy.playWord (SeqStrategy.ofDistStrategy σ) τ k = [] ∨
            SeqStrategy.playWord (SeqStrategy.ofDistStrategy σ) τ k = [.a] ∨
            SeqStrategy.playWord (SeqStrategy.ofDistStrategy σ) τ k = [.a, .b] := by
          intro k
          induction k with
          | zero => left; exact SeqStrategy.playWord_zero _ _
          | succ k ih =>
            rw [SeqStrategy.playWord_succ]
            rcases ih with h | h | h
            · rw [h]
              have hval0 : (SeqStrategy.ofDistStrategy σ).val [] = exInit :=
                (SeqStrategy.ofDistStrategy σ).init
              rw [hval0, h0]
              right; left; rfl
            · rw [h]
              cases h1 : τ.choose [.a] ((SeqStrategy.ofDistStrategy σ).val [.a]) with
              | none => right; left; rfl
              | some act1 =>
                have hen1 := τ.choose_enabled _ _ _ h1
                cases act1 with
                | a =>
                  have hq := (exATS_enabled_a_iff _).1 hen1
                  have hq2 : (SeqStrategy.ofDistStrategy σ).val [.a] .q = (2 : Fin 3) := by
                    rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_singleton]
                    simp only [σ, exDistStrategyOf, exState, FinTrace.count_of_self,
                      one_ne_zero, ↓reduceIte, Bool.false_eq_true]; rfl
                  rw [hq2] at hq
                  exact absurd hq (show (2 : Fin 3) ≠ 0 by decide)
                | b => right; right; rfl
            · rw [h]
              cases h2 : τ.choose [.a, .b] ((SeqStrategy.ofDistStrategy σ).val [.a, .b]) with
              | none => right; right; rfl
              | some act2 =>
                have hen2 := τ.choose_enabled _ _ _ h2
                cases act2 with
                | a =>
                  have hq := (exATS_enabled_a_iff _).1 hen2
                  have hq2 : (SeqStrategy.ofDistStrategy σ).val [.a, .b] .q = (2 : Fin 3) := by
                    rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_cons,
                      FinTrace.ofList_singleton]
                    simp only [σ, exDistStrategyOf, exState, FinTrace.count_mul,
                      FinTrace.count_of_self, FinTrace.count_of_ne (show ExAct.b ≠ ExAct.a by
                        decide), Nat.add_zero, one_ne_zero, ↓reduceIte, Bool.false_eq_true]; rfl
                  rw [hq2] at hq
                  exact absurd hq (show (2 : Fin 3) ≠ 0 by decide)
                | b =>
                  have hr := (exATS_enabled_b_iff _).1 hen2
                  have hr2 : (SeqStrategy.ofDistStrategy σ).val [.a, .b] .r = (2 : Fin 3) := by
                    rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_cons,
                      FinTrace.ofList_singleton]
                    simp only [σ, exDistStrategyOf, exState, FinTrace.count_mul,
                      FinTrace.count_of_self, FinTrace.count_of_ne (show ExAct.a ≠ ExAct.b by
                        decide), Nat.zero_add, one_ne_zero, ↓reduceIte, Bool.false_eq_true]; rfl
                  rw [hr2] at hr
                  exact absurd hr (show (2 : Fin 3) ≠ 0 by decide)
        intro k
        rcases hword k with h | h | h <;> rw [h]
        · rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_nil, σ.init]
          exact exState_mem_exSafe 0 0 (by decide) (by decide) (by decide)
        · rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_singleton]
          simp only [σ, exDistStrategyOf, FinTrace.count_of_self,
            FinTrace.count_of_ne (show ExAct.a ≠ ExAct.b by decide),
            one_ne_zero, ↓reduceIte, Bool.false_eq_true]
          exact exState_mem_exSafe 2 0 (by decide) (by decide) (by decide)
        · rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_cons, FinTrace.ofList_singleton]
          simp only [σ, exDistStrategyOf, FinTrace.count_mul, FinTrace.count_of_self,
            FinTrace.count_of_ne (show ExAct.a ≠ ExAct.b by decide),
            FinTrace.count_of_ne (show ExAct.b ≠ ExAct.a by decide),
            Nat.add_zero, Nat.zero_add, one_ne_zero, ↓reduceIte, Bool.false_eq_true]
          exact exState_mem_exSafe 2 2 (by decide) (by decide) (by decide)
      exact hn (hplay_safe n)
    | b =>
      let σ := exDistStrategyOf true true
      obtain ⟨n, hn⟩ := (SeqStrategy.envWinsAgainst_iff _ _ _).1 (hτ σ)
      have hplay_safe : ∀ k, (SeqStrategy.ofDistStrategy σ).val
          (SeqStrategy.playWord (SeqStrategy.ofDistStrategy σ) τ k) ∈ exSafe := by
        have hword : ∀ k,
            SeqStrategy.playWord (SeqStrategy.ofDistStrategy σ) τ k = [] ∨
            SeqStrategy.playWord (SeqStrategy.ofDistStrategy σ) τ k = [.b] ∨
            SeqStrategy.playWord (SeqStrategy.ofDistStrategy σ) τ k = [.b, .a] := by
          intro k
          induction k with
          | zero => left; exact SeqStrategy.playWord_zero _ _
          | succ k ih =>
            rw [SeqStrategy.playWord_succ]
            rcases ih with h | h | h
            · rw [h]
              have hval0 : (SeqStrategy.ofDistStrategy σ).val [] = exInit :=
                (SeqStrategy.ofDistStrategy σ).init
              rw [hval0, h0]
              right; left; rfl
            · rw [h]
              cases h1 : τ.choose [.b] ((SeqStrategy.ofDistStrategy σ).val [.b]) with
              | none => right; left; rfl
              | some act1 =>
                have hen1 := τ.choose_enabled _ _ _ h1
                cases act1 with
                | a => right; right; rfl
                | b =>
                  have hr := (exATS_enabled_b_iff _).1 hen1
                  have hr1 : (SeqStrategy.ofDistStrategy σ).val [.b] .r = (1 : Fin 3) := by
                    rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_singleton]
                    simp only [σ, exDistStrategyOf, exState, FinTrace.count_of_self,
                      one_ne_zero, ↓reduceIte]; rfl
                  rw [hr1] at hr
                  exact absurd hr (show (1 : Fin 3) ≠ 0 by decide)
            · rw [h]
              cases h2 : τ.choose [.b, .a] ((SeqStrategy.ofDistStrategy σ).val [.b, .a]) with
              | none => right; right; rfl
              | some act2 =>
                have hen2 := τ.choose_enabled _ _ _ h2
                cases act2 with
                | a =>
                  have hq := (exATS_enabled_a_iff _).1 hen2
                  have hq1 : (SeqStrategy.ofDistStrategy σ).val [.b, .a] .q = (1 : Fin 3) := by
                    rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_cons,
                      FinTrace.ofList_singleton]
                    simp only [σ, exDistStrategyOf, exState, FinTrace.count_mul,
                      FinTrace.count_of_self, FinTrace.count_of_ne (show ExAct.b ≠ ExAct.a by
                        decide), Nat.zero_add, one_ne_zero, ↓reduceIte]; rfl
                  rw [hq1] at hq
                  exact absurd hq (show (1 : Fin 3) ≠ 0 by decide)
                | b =>
                  have hr := (exATS_enabled_b_iff _).1 hen2
                  have hr1 : (SeqStrategy.ofDistStrategy σ).val [.b, .a] .r = (1 : Fin 3) := by
                    rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_cons,
                      FinTrace.ofList_singleton]
                    simp only [σ, exDistStrategyOf, exState, FinTrace.count_mul,
                      FinTrace.count_of_self, FinTrace.count_of_ne (show ExAct.a ≠ ExAct.b by
                        decide), Nat.add_zero, one_ne_zero, ↓reduceIte]; rfl
                  rw [hr1] at hr
                  exact absurd hr (show (1 : Fin 3) ≠ 0 by decide)
        intro k
        rcases hword k with h | h | h <;> rw [h]
        · rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_nil, σ.init]
          exact exState_mem_exSafe 0 0 (by decide) (by decide) (by decide)
        · rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_singleton]
          simp only [σ, exDistStrategyOf, FinTrace.count_of_self,
            FinTrace.count_of_ne (show ExAct.b ≠ ExAct.a by decide),
            one_ne_zero, ↓reduceIte]
          exact exState_mem_exSafe 0 1 (by decide) (by decide) (by decide)
        · rw [SeqStrategy.ofDistStrategy_val, FinTrace.ofList_cons, FinTrace.ofList_singleton]
          simp only [σ, exDistStrategyOf, FinTrace.count_mul, FinTrace.count_of_self,
            FinTrace.count_of_ne (show ExAct.a ≠ ExAct.b by decide),
            FinTrace.count_of_ne (show ExAct.b ≠ ExAct.a by decide),
            Nat.add_zero, Nat.zero_add, one_ne_zero, ↓reduceIte]
          exact exState_mem_exSafe 1 1 (by decide) (by decide) (by decide)
      exact hn (hplay_safe n)

private theorem ex_proj_q_eq_replicate (t : FinTrace exAlpha) :
    FinTrace.proj ExProc.q t = List.replicate (FinTrace.count ExAct.a t) ExAct.a := by
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList t
  rw [FinTrace.proj_ofList, FinTrace.count_ofList]
  induction w with
  | nil => rw [FinTrace.projList_nil]; rfl
  | cons x w ih =>
    cases x with
    | a =>
      rw [FinTrace.projList_cons_mem (Set.mem_singleton ExProc.q),
        List.count_cons_self, List.replicate_succ, ih]
    | b =>
      rw [FinTrace.projList_cons_not_mem (by intro h; cases h),
        List.count_cons_of_ne (by decide), ih]

private theorem ex_proj_r_eq_replicate (t : FinTrace exAlpha) :
    FinTrace.proj ExProc.r t = List.replicate (FinTrace.count ExAct.b t) ExAct.b := by
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList t
  rw [FinTrace.proj_ofList, FinTrace.count_ofList]
  induction w with
  | nil => rw [FinTrace.projList_nil]; rfl
  | cons x w ih =>
    cases x with
    | b =>
      rw [FinTrace.projList_cons_mem (Set.mem_singleton ExProc.r),
        List.count_cons_self, List.replicate_succ, ih]
    | a =>
      rw [FinTrace.projList_cons_not_mem (by intro h; cases h),
        List.count_cons_of_ne (by decide), ih]

private theorem replicate_prefix_of_le {α : Type*} {a : α} {m n : ℕ} (h : m ≤ n) :
    List.replicate m a <+: List.replicate n a :=
  ⟨List.replicate (n - m) a, by rw [← List.replicate_add, Nat.add_sub_cancel' h]⟩

/-- Every distributed strategy in Example 1 reaches `of a`, `of b`, and `of a * of b`, has
domain bounded by `of a * of b`, and has unique maximal play
`TraceIdeal.principal (of a * of b)`, determined by the four choices `(q_i, r_j)`
(`main.tex:605-627`). -/
theorem ex_distStrategy_structure (σ : DistStrategy exATS exInit) :
    FinTrace.of .a ∈ σ.dom ∧
    FinTrace.of .b ∈ σ.dom ∧
    FinTrace.of .a * FinTrace.of .b ∈ σ.dom ∧
    (σ.val (FinTrace.of .a) .q = (1 : Fin 3) ∨ σ.val (FinTrace.of .a) .q = (2 : Fin 3)) ∧
    σ.val (FinTrace.of .a) .r = (0 : Fin 3) ∧
    σ.val (FinTrace.of .b) .q = (0 : Fin 3) ∧
    (σ.val (FinTrace.of .b) .r = (1 : Fin 3) ∨ σ.val (FinTrace.of .b) .r = (2 : Fin 3)) ∧
    σ.val (FinTrace.of .a * FinTrace.of .b) .q = σ.val (FinTrace.of .a) .q ∧
    σ.val (FinTrace.of .a * FinTrace.of .b) .r = σ.val (FinTrace.of .b) .r ∧
    ∀ T : TraceIdeal exAlpha,
      σ.IsMaximalConforming T ↔ T = TraceIdeal.principal (FinTrace.of .a * FinTrace.of .b) := by
  have ha_en : exATS.enabled (σ.val 1) .a := by
    rw [σ.init, exATS_enabled_a_iff]; rfl
  have hb_en : exATS.enabled (σ.val 1) .b := by
    rw [σ.init, exATS_enabled_b_iff]; rfl
  have ha_mem : FinTrace.of .a ∈ σ.dom := by
    have h := σ.enabled_mem σ.one_mem ha_en
    rwa [one_mul] at h
  have hb_mem : FinTrace.of .b ∈ σ.dom := by
    have h := σ.enabled_mem σ.one_mem hb_en
    rwa [one_mul] at h
  have hstep_a : exATS.globalDelta .a exInit (σ.val (FinTrace.of .a)) := by
    have h := σ.step σ.one_mem (by rw [one_mul]; exact ha_mem)
    rwa [σ.init, one_mul] at h
  have hstep_b : exATS.globalDelta .b exInit (σ.val (FinTrace.of .b)) := by
    have h := σ.step σ.one_mem (by rw [one_mul]; exact hb_mem)
    rwa [σ.init, one_mul] at h
  have ha_spec := (exATS_globalDelta_a_iff _ _).1 hstep_a
  have hb_spec := (exATS_globalDelta_b_iff _ _).1 hstep_b
  have ha_r : σ.val (FinTrace.of .a) .r = (0 : Fin 3) := ha_spec.2.2.symm
  have hb_q : σ.val (FinTrace.of .b) .q = (0 : Fin 3) := hb_spec.2.2.symm
  have hab_mem : FinTrace.of .a * FinTrace.of .b ∈ σ.dom :=
    σ.enabled_mem ha_mem ((exATS_enabled_b_iff _).2 ha_r)
  have hcomm : FinTrace.of (L := exAlpha) .a * FinTrace.of .b =
      FinTrace.of .b * FinTrace.of .a :=
    FinTrace.of_mul_of_comm exAlpha_indep_ab
  have hstep_ab := (exATS_globalDelta_b_iff _ _).1 (σ.step ha_mem hab_mem)
  have hstep_ba := (exATS_globalDelta_a_iff _ _).1
    (σ.step hb_mem (hcomm ▸ hab_mem))
  have hab_q : σ.val (FinTrace.of .a * FinTrace.of .b) .q = σ.val (FinTrace.of .a) .q :=
    hstep_ab.2.2.symm
  have hab_r : σ.val (FinTrace.of .a * FinTrace.of .b) .r = σ.val (FinTrace.of .b) .r := by
    rw [hcomm]
    exact hstep_ba.2.2.symm
  have hdom_le : ∀ t ∈ σ.dom, t ≤ FinTrace.of (L := exAlpha) .a * FinTrace.of .b := by
    intro t ht
    have hca : FinTrace.count .a t ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ FinTrace.count .a t := by omega
      have hle : FinTrace.of (L := exAlpha) .a * FinTrace.of .a ≤ t := by
        rw [FinTrace.le_iff_proj]
        intro p
        cases p with
        | q =>
          rw [FinTrace.proj_mul, FinTrace.proj_of_mem (Set.mem_singleton ExProc.q),
            ex_proj_q_eq_replicate]
          exact replicate_prefix_of_le hge2
        | r =>
          rw [FinTrace.proj_mul, FinTrace.proj_of_not_mem (by intro h; cases h)]
          exact List.nil_prefix
      have haa : FinTrace.of (L := exAlpha) .a * FinTrace.of .a ∈ σ.dom :=
        σ.down_closed ht hle
      have hq0 := (exATS_enabled_a_iff _).1 ((σ.mul_of_mem_iff ha_mem .a).1 haa)
      rcases ha_spec.2.1 with h1 | h2
      · rw [h1] at hq0; exact absurd hq0 (show (1 : Fin 3) ≠ 0 by decide)
      · rw [h2] at hq0; exact absurd hq0 (show (2 : Fin 3) ≠ 0 by decide)
    have hcb : FinTrace.count .b t ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ FinTrace.count .b t := by omega
      have hle : FinTrace.of (L := exAlpha) .b * FinTrace.of .b ≤ t := by
        rw [FinTrace.le_iff_proj]
        intro p
        cases p with
        | q =>
          rw [FinTrace.proj_mul, FinTrace.proj_of_not_mem (by intro h; cases h)]
          exact List.nil_prefix
        | r =>
          rw [FinTrace.proj_mul, FinTrace.proj_of_mem (Set.mem_singleton ExProc.r),
            ex_proj_r_eq_replicate]
          exact replicate_prefix_of_le hge2
      have hbb : FinTrace.of (L := exAlpha) .b * FinTrace.of .b ∈ σ.dom :=
        σ.down_closed ht hle
      have hr0 := (exATS_enabled_b_iff _).1 ((σ.mul_of_mem_iff hb_mem .b).1 hbb)
      rcases hb_spec.2.1 with h1 | h2
      · rw [h1] at hr0; exact absurd hr0 (show (1 : Fin 3) ≠ 0 by decide)
      · rw [h2] at hr0; exact absurd hr0 (show (2 : Fin 3) ≠ 0 by decide)
    rw [FinTrace.le_iff_proj]
    intro p
    cases p with
    | q =>
      rw [ex_proj_q_eq_replicate, FinTrace.proj_mul,
        FinTrace.proj_of_mem (Set.mem_singleton ExProc.q),
        FinTrace.proj_of_not_mem (by intro h; cases h), List.append_nil]
      exact replicate_prefix_of_le hca
    | r =>
      rw [ex_proj_r_eq_replicate, FinTrace.proj_mul,
        FinTrace.proj_of_not_mem (by intro h; cases h),
        FinTrace.proj_of_mem (Set.mem_singleton ExProc.r), List.nil_append]
      exact replicate_prefix_of_le hcb
  have hterm : ∀ act : ExAct, ¬ exATS.enabled (σ.val (FinTrace.of .a * FinTrace.of .b)) act := by
    intro act hen
    cases act with
    | a =>
      have hq0 := (exATS_enabled_a_iff _).1 hen
      rw [hab_q] at hq0
      rcases ha_spec.2.1 with h1 | h2
      · rw [h1] at hq0; exact absurd hq0 (show (1 : Fin 3) ≠ 0 by decide)
      · rw [h2] at hq0; exact absurd hq0 (show (2 : Fin 3) ≠ 0 by decide)
    | b =>
      have hr0 := (exATS_enabled_b_iff _).1 hen
      rw [hab_r] at hr0
      rcases hb_spec.2.1 with h1 | h2
      · rw [h1] at hr0; exact absurd hr0 (show (1 : Fin 3) ≠ 0 by decide)
      · rw [h2] at hr0; exact absurd hr0 (show (2 : Fin 3) ≠ 0 by decide)
  have hmax_ab : σ.IsMaximalConforming (TraceIdeal.principal (FinTrace.of .a * FinTrace.of .b)) :=
    σ.isMaximalConforming_principal_of_terminal hab_mem hterm
  refine ⟨ha_mem, hb_mem, hab_mem, ha_spec.2.1, ha_r, hb_q, hb_spec.2.1, hab_q, hab_r, ?_⟩
  intro T
  constructor
  · intro hT
    have hT' := (DistStrategy.isMaximalConforming_iff σ T).1 hT
    have hsub : T.mem ⊆ (TraceIdeal.principal (FinTrace.of .a * FinTrace.of .b)).mem :=
      fun u hu =>
        TraceIdeal.mem_principal_iff.2 (hdom_le u ((DistStrategy.conforms_iff σ T).1 hT'.1 hu))
    have hsup := hT'.2 _ ((DistStrategy.isMaximalConforming_iff σ _).1 hmax_ab).1 hsub
    exact TraceIdeal.ext (Set.Subset.antisymm hsub hsup)
  · rintro rfl
    exact hmax_ab

/-- In Example 1, EVERY maximal play conforming to ANY distributed strategy is losing for the
system (`main.tex:627`: "In fact, the environment wins in all maximal plays"). -/
theorem ex_all_maximal_plays_losing (σ : DistStrategy exATS exInit)
    (T : TraceIdeal exAlpha) (hmax : σ.IsMaximalConforming T) :
    ¬ exGame.Win T σ.val := by
  obtain ⟨_, _, _, ha_q, ha_r, hb_q, hb_r, hab_q, hab_r, huniq⟩ := ex_distStrategy_structure σ
  rw [(huniq T).1 hmax]
  intro hwin
  have hsa : σ.val (FinTrace.of .a) ∈ exSafe :=
    hwin (FinTrace.of .a) (TraceIdeal.mem_principal_iff.2 (FinTrace.le_mul_right _ _))
  have hsb : σ.val (FinTrace.of .b) ∈ exSafe := by
    have hle : FinTrace.of (L := exAlpha) .b ≤ FinTrace.of .a * FinTrace.of .b := by
      rw [FinTrace.of_mul_of_comm exAlpha_indep_ab]
      exact FinTrace.le_mul_right _ _
    exact hwin (FinTrace.of .b) (TraceIdeal.mem_principal_iff.2 hle)
  have hsab : σ.val (FinTrace.of .a * FinTrace.of .b) ∈ exSafe :=
    hwin (FinTrace.of .a * FinTrace.of .b) (TraceIdeal.self_mem_principal _)
  rcases ha_q with hq1 | hq2
  · exact hsa.1 ⟨hq1, ha_r⟩
  · rcases hb_r with hr1 | hr2
    · exact hsab.2.2 ⟨hab_q.trans hq2, hab_r.trans hr1⟩
    · exact hsb.2.1 ⟨hb_q, hr2⟩

/-- In Example 1, the system has NO winning distributed strategy (`main.tex:627`). -/
theorem ex_no_winning_distStrategy : ¬ exGame.HasWinningStrategy := by
  rw [ATSGame.hasWinningStrategy_iff]
  rintro ⟨σ, hwin⟩
  obtain ⟨T, hmax, _⟩ := σ.exists_maximal_conforming_of_mem σ.one_mem
  exact ex_all_maximal_plays_losing σ T hmax ((ATSGame.isWinningStrategy_iff _ _).1 hwin T hmax)

end Papers.arxiv_2410_04420
