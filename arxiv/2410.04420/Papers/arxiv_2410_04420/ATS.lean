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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2410_04420.Traces

import Mathlib.Order.Zorn
import Mathlib.Tactic.Basic

/-!
# Asynchronous Transition Systems, Distributed Strategies, and ATS Games

Formalization of Sections 1.3–1.5 (`main.tex:424-582`) of Bharat Adsul and Nehul Jain,
"Non-deterministic asynchronous automata games and their undecidability" (`arXiv:2410.04420`).

## Main definitions

* `Papers.arxiv_2410_04420.ATS`: non-deterministic asynchronous transition system
  `A = ⟨{S_p}_{p ∈ P}, {δ_a}_{a ∈ Σ}⟩` (`main.tex:439-456`), with global transition relation
  `globalDelta` (`main.tex:459-462`), `enabled` actions, and bridge `toLTS` to `Cslib.LTS`.
* `Papers.arxiv_2410_04420.TraceRun`: trace run `(F, ρ)` of an ATS over a trace `F`
  (`main.tex:466-473`).
* `Papers.arxiv_2410_04420.CompleteDistStrategy`, `DistStrategy`: distributed strategies on
  `Tr*(Σ̃)` for complete and general ATSs (`main.tex:481-490`).
* `Papers.arxiv_2410_04420.ATSGame`: distributed ATS game `G = (A, s_0, Win)`
  (`main.tex:518-531`), `winningRegion` (`W_sys`, `main.tex:567-569`), and global safety games
  `ATSGame.safety`.
* `Papers.arxiv_2410_04420.SeqStrategy`: sequential strategies on words `List Act`
  (`main.tex:557-563, 594-602`).

## Main results

* `Papers.arxiv_2410_04420.DistStrategy.val_eq_view`: causal-past locality — every
  distributed strategy's `i`-state on a trace `t` depends solely on the `i`-view `↓ⁱ(t)`
  (`main.tex:495-497`).
* `Papers.arxiv_2410_04420.DistStrategy.exists_maximal_conforming_of_mem`: Zorn extension of
  every finite conforming trace to a maximal conforming play.
* `Papers.arxiv_2410_04420.ATSGame.isWinning_safety_iff`: a distributed strategy wins a
  global safety ATS game iff every reachable finite trace in its domain visits a safe state.
-/

public section

namespace Papers.arxiv_2410_04420

universe u v w

/-! ### Asynchronous Transition Systems (`main.tex:424-474`) -/

/-- A non-deterministic asynchronous transition system `A = ⟨{S_p}_{p ∈ P}, {δ_a}_{a ∈ Σ}⟩` over
distributed alphabet `L` (`main.tex:439-456`). -/
structure ATS {P : Type u} {Act : Type v} (L : DistAlphabet P Act) where
  /-- The set `S_p` of local states for each process `p ∈ P`. -/
  LocalState : P → Type w
  /-- Every process has at least one local state (`main.tex:427`). -/
  nonempty_local : ∀ p : P, Nonempty (LocalState p)
  /-- Local transition relation `δ_a ⊆ S_a × S_a` for each action `a ∈ Σ` (`main.tex:451-452`). -/
  delta : (a : Act) → (∀ i : L.loc a, LocalState i.1) → (∀ i : L.loc a, LocalState i.1) → Prop

namespace ATS

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act} (A : ATS.{u, v, w} L)

/-- A `Q`-state for a subset of processes `Q ⊆ P` (`main.tex:430-431`). -/
abbrev ProcState (Q : Set P) : Type (max u w) :=
  ∀ i : Q, A.LocalState i.1

/-- An `a`-state (a `loc(a)`-state, `main.tex:435-436`). -/
abbrev ActState (a : Act) : Type (max u w) :=
  A.ProcState (L.loc a)

/-- The set `S_P` of global states (`main.tex:432`). -/
abbrev GlobalState : Type (max u w) :=
  ∀ p : P, A.LocalState p

/-- Restriction of a global state to a process subset `Q ⊆ P` (`main.tex:434`). -/
def restrict (Q : Set P) (s : A.GlobalState) : A.ProcState Q :=
  fun i => s i.1

/-- Restriction of a global state to `loc(a)` (`main.tex:436`). -/
def restrictAct (a : Act) (s : A.GlobalState) : A.ActState a :=
  A.restrict (L.loc a) s

/-- Global transition relation `δ̂_a ⊆ S_P × S_P`: agrees with `δ_a` on `loc(a)` and leaves
processes outside `loc(a)` unchanged (`main.tex:459-462`). -/
def globalDelta (a : Act) (s s' : A.GlobalState) : Prop :=
  A.delta a (A.restrictAct a s) (A.restrictAct a s') ∧
    ∀ p : P, p ∉ L.loc a → s p = s' p

theorem globalDelta_iff (a : Act) (s s' : A.GlobalState) :
    A.globalDelta a s s' ↔
      A.delta a (A.restrictAct a s) (A.restrictAct a s') ∧
        ∀ p : P, p ∉ L.loc a → s p = s' p :=
  Iff.rfl

/-- An action `a` is enabled at global state `s` iff `δ̂_a(s) ≠ ∅` (`main.tex:463, 534`). -/
def enabled (s : A.GlobalState) (a : Act) : Prop :=
  ∃ s' : A.GlobalState, A.globalDelta a s s'

theorem enabled_iff (s : A.GlobalState) (a : Act) :
    A.enabled s a ↔ ∃ s' : A.GlobalState, A.globalDelta a s s' :=
  Iff.rfl

@[simp]
theorem restrictAct_apply (a : Act) (s : A.GlobalState) (i : L.loc a) :
    A.restrictAct a s i = s i.1 := by
  rfl

/-- Enabledness of `a` at `s` depends solely on `s|_{loc(a)}`. -/
theorem enabled_iff_delta (s : A.GlobalState) (a : Act) :
    A.enabled s a ↔ ∃ t' : A.ActState a, A.delta a (A.restrictAct a s) t' := by
  classical
  constructor
  · rintro ⟨s', hδ, _⟩
    exact ⟨A.restrictAct a s', hδ⟩
  · rintro ⟨t', ht'⟩
    let s' : A.GlobalState := fun p => if hp : p ∈ L.loc a then t' ⟨p, hp⟩ else s p
    refine ⟨s', ?_, ?_⟩
    · have hres : A.restrictAct a s' = t' := by
        funext ⟨p, hp⟩
        simp only [restrictAct, restrict, s', hp, ↓reduceDIte]
      rw [hres]
      exact ht'
    · intro p hp
      simp only [s', hp, ↓reduceDIte]

theorem enabled_congr_loc {s₁ s₂ : A.GlobalState} {a : Act}
    (h : A.restrictAct a s₁ = A.restrictAct a s₂) :
    A.enabled s₁ a ↔ A.enabled s₂ a := by
  rw [enabled_iff_delta, enabled_iff_delta, h]

/-- An ATS is complete if every action is enabled at every global state (`main.tex:477-479`). -/
def IsComplete : Prop :=
  ∀ (s : A.GlobalState) (a : Act), A.enabled s a

/-- The global labelled transition system (`Cslib.LTS`) associated with an ATS. -/
def toLTS : Cslib.LTS A.GlobalState Act where
  Tr s a s' := A.globalDelta a s s'

theorem toLTS_tr_iff (s : A.GlobalState) (a : Act) (s' : A.GlobalState) :
    A.toLTS.Tr s a s' ↔ A.globalDelta a s s' :=
  Iff.rfl

end ATS

/-- A trace run `(F, ρ)` of an ATS `A` from initial state `s₀` over a labeled partial order
trace `F` (`main.tex:466-473`). -/
structure TraceRun {P : Type u} {Act : Type v} {L : DistAlphabet P Act}
    (A : ATS.{u, v, w} L) (s₀ : A.GlobalState) (F : Trace L) where
  /-- Assignment of global states to configurations of `F`. -/
  rho : F.Config → A.GlobalState
  /-- The empty configuration is mapped to `s₀`. -/
  init : rho F.emptyConfig = s₀
  /-- Every action-based configuration transition corresponds to a global transition in `A`. -/
  step : ∀ {c c' : F.Config} {a : Act}, F.ActionStep c a c' → A.globalDelta a (rho c) (rho c')

/-! ### Distributed Strategies (`main.tex:476-510`) -/

/-- A distributed strategy for a complete ATS: a function `σ : Tr*(Σ̃) → S_P` mapping the empty
trace to `s₀` and every trace extension `t ↦ ta` to a `δ̂_a`-transition (`main.tex:481-490`). -/
@[ext]
structure CompleteDistStrategy {P : Type u} {Act : Type v} {L : DistAlphabet P Act}
    (A : ATS.{u, v, w} L) (s₀ : A.GlobalState) where
  /-- The global state selected on each finite trace. -/
  val : FinTrace L → A.GlobalState
  /-- Initial state condition `σ(∅) = s₀`. -/
  init : val 1 = s₀
  /-- Transition consistency `(σ(t), σ(ta)) ∈ δ̂_a`. -/
  step : ∀ (t : FinTrace L) (a : Act), A.globalDelta a (val t) (val (t * FinTrace.of a))

/-- A distributed strategy for a general (possibly non-complete) ATS `A` from `s₀`: assigns
global states on its prefix-closed domain `dom ⊆ Tr*(Σ̃)` of conforming finite traces, closed
under all enabled actions at each reached state (`main.tex:481-510, 542-563`). -/
structure DistStrategy {P : Type u} {Act : Type v} {L : DistAlphabet P Act}
    (A : ATS.{u, v, w} L) (s₀ : A.GlobalState) where
  /-- Prefix-closed set of finite traces conforming to the strategy. -/
  dom : Set (FinTrace L)
  /-- Global state selected on each finite trace (meaningful on `dom`). -/
  val : FinTrace L → A.GlobalState
  /-- The empty trace conforms to the strategy. -/
  one_mem : (1 : FinTrace L) ∈ dom
  /-- Initial state condition `σ(∅) = s₀`. -/
  init : val 1 = s₀
  /-- Prefix closure of the domain. -/
  down_closed : ∀ {t u : FinTrace L}, u ∈ dom → t ≤ u → t ∈ dom
  /-- Every action enabled at `val t` can be scheduled by the environment. -/
  enabled_mem : ∀ {t : FinTrace L} {a : Act}, t ∈ dom → A.enabled (val t) a →
    t * FinTrace.of a ∈ dom
  /-- Every one-step extension in `dom` satisfies `globalDelta`. -/
  step : ∀ {t : FinTrace L} {a : Act}, t ∈ dom → t * FinTrace.of a ∈ dom →
    A.globalDelta a (val t) (val (t * FinTrace.of a))

namespace DistStrategy

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act}
variable {A : ATS.{u, v, w} L} {s₀ : A.GlobalState}

/-- A one-step extension `t * a` belongs to `σ.dom` iff `a` is enabled at `σ.val t`. -/
theorem mul_of_mem_iff (σ : DistStrategy A s₀) {t : FinTrace L} (ht : t ∈ σ.dom) (a : Act) :
    t * FinTrace.of a ∈ σ.dom ↔ A.enabled (σ.val t) a :=
  ⟨fun h => ⟨σ.val (t * FinTrace.of a), σ.step ht h⟩, σ.enabled_mem ht⟩

/-- Embedding of a `CompleteDistStrategy` into `DistStrategy` with `dom = Set.univ`. -/
def ofComplete (σ : CompleteDistStrategy A s₀) : DistStrategy A s₀ where
  dom := Set.univ
  val := σ.val
  one_mem := trivial
  init := σ.init
  down_closed _ _ := trivial
  enabled_mem _ _ := trivial
  step _ _ := σ.step _ _

/-- For a complete ATS, every distributed strategy has domain `Set.univ`. -/
theorem dom_eq_univ_of_complete (hA : A.IsComplete) (σ : DistStrategy A s₀) :
    σ.dom = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true]
  refine FinTrace.inductionOn t fun w => ?_
  induction w using List.reverseRecOn with
  | nil => exact σ.one_mem
  | append_singleton w a ih =>
    rw [FinTrace.ofList_append_singleton]
    exact σ.enabled_mem ih (hA _ a)

/-- For a complete ATS, a `DistStrategy` restricts directly to a `CompleteDistStrategy`. -/
def toComplete (hA : A.IsComplete) (σ : DistStrategy A s₀) : CompleteDistStrategy A s₀ where
  val := σ.val
  init := σ.init
  step t a := by
    have hdom := dom_eq_univ_of_complete hA σ
    exact σ.step (by rw [hdom]; trivial) (by rw [hdom]; trivial)

private theorem val_mul_ofList_eq_of_proj_nil (σ : DistStrategy A s₀) (i : P) :
    ∀ {t : FinTrace L} {w : List Act},
      t * FinTrace.ofList w ∈ σ.dom → FinTrace.projList L i w = [] →
      σ.val (t * FinTrace.ofList w) i = σ.val t i
  | t, [], _, _ => by rw [FinTrace.ofList_nil, mul_one]
  | t, a :: w, hmem, hproj => by
    have ha_not : i ∉ L.loc a := by
      intro ha
      rw [FinTrace.projList_cons_mem ha] at hproj
      cases hproj
    rw [FinTrace.projList_cons_not_mem ha_not] at hproj
    have hmul : t * FinTrace.ofList (a :: w) = (t * FinTrace.of a) * FinTrace.ofList w := by
      rw [FinTrace.ofList_cons, mul_assoc]
    rw [hmul] at hmem ⊢
    have hta_mem : t * FinTrace.of a ∈ σ.dom :=
      σ.down_closed hmem (FinTrace.le_mul_right _ _)
    have ht_mem : t ∈ σ.dom :=
      σ.down_closed hta_mem (FinTrace.le_mul_right _ _)
    have hstep := σ.step ht_mem hta_mem
    have ih := val_mul_ofList_eq_of_proj_nil σ i hmem hproj
    exact ih.trans (hstep.2 i ha_not).symm

/-- Appending any suffix `r` disjoint from process `i` leaves process `i`'s state unchanged. -/
theorem val_mul_eq_of_proj_nil (σ : DistStrategy A s₀) {i : P} {t r : FinTrace L}
    (hmem : t * r ∈ σ.dom) (hproj : FinTrace.proj i r = []) :
    σ.val (t * r) i = σ.val t i := by
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList r
  rw [FinTrace.proj_ofList] at hproj
  exact val_mul_ofList_eq_of_proj_nil σ i hmem hproj

/-- **Causal-past locality** (`main.tex:495-497`): under any distributed strategy `σ`, the
local state of process `i` at any conforming trace `t` depends solely on the `i`-view `↓ⁱ(t)`. -/
theorem val_eq_view (σ : DistStrategy A s₀) {t : FinTrace L} (ht : t ∈ σ.dom) (i : P) :
    σ.val t i = σ.val (t.view {i}) i := by
  obtain ⟨r, hr, hdisj⟩ := FinTrace.exists_mul_disjoint_of_view ({i} : Set P) t
  have hmem : t.view {i} * r ∈ σ.dom := by rw [hr]; exact ht
  have h := val_mul_eq_of_proj_nil σ hmem (hdisj i (Set.mem_singleton i))
  rw [hr] at h
  exact h

/-- A play (trace ideal) `T` conforms to distributed strategy `σ` iff every finite configuration
of `T` belongs to `σ.dom` (`main.tex:500-501`). -/
def Conforms (σ : DistStrategy A s₀) (T : TraceIdeal L) : Prop :=
  T.mem ⊆ σ.dom

theorem conforms_iff (σ : DistStrategy A s₀) (T : TraceIdeal L) :
    σ.Conforms T ↔ T.mem ⊆ σ.dom :=
  Iff.rfl

/-- A play `T` is a maximal play conforming to `σ` iff it is maximal under inclusion among
all plays conforming to `σ` (`main.tex:501-502, 553`). -/
def IsMaximalConforming (σ : DistStrategy A s₀) (T : TraceIdeal L) : Prop :=
  σ.Conforms T ∧ ∀ T' : TraceIdeal L, σ.Conforms T' → T.mem ⊆ T'.mem → T'.mem ⊆ T.mem

theorem isMaximalConforming_iff (σ : DistStrategy A s₀) (T : TraceIdeal L) :
    σ.IsMaximalConforming T ↔
      σ.Conforms T ∧ ∀ T' : TraceIdeal L, σ.Conforms T' → T.mem ⊆ T'.mem → T'.mem ⊆ T.mem :=
  Iff.rfl

/-- Every finite conforming trace `t ∈ σ.dom` extends to a maximal conforming play `T`
(by Zorn's Lemma). -/
theorem exists_maximal_conforming_of_mem (σ : DistStrategy A s₀) {t : FinTrace L}
    (ht : t ∈ σ.dom) :
    ∃ T : TraceIdeal L, σ.IsMaximalConforming T ∧ t ∈ T.mem := by
  let S : Set (Set (FinTrace L)) :=
    {s : Set (FinTrace L) | ∃ T : TraceIdeal L, T.mem = s ∧ σ.Conforms T ∧ t ∈ T.mem}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    obtain ⟨s₀', hs₀'c⟩ := hne
    obtain ⟨T₀, hT₀eq, _, htT₀⟩ := hc hs₀'c
    let T_ub : TraceIdeal L :=
      { mem := ⋃ s ∈ c, s
        one_mem := Set.mem_biUnion hs₀'c (hT₀eq ▸ T₀.one_mem)
        down_closed := fun {u v} hv huv => by
          obtain ⟨s, hsc, hvs⟩ := Set.mem_iUnion₂.1 hv
          obtain ⟨T, rfl, _, _⟩ := hc hsc
          exact Set.mem_biUnion hsc (T.down_closed hvs huv)
        directed := fun {u v} hu hv => by
          obtain ⟨s₁, hs₁c, hus₁⟩ := Set.mem_iUnion₂.1 hu
          obtain ⟨s₂, hs₂c, hvs₂⟩ := Set.mem_iUnion₂.1 hv
          rcases hch.total hs₁c hs₂c with h12 | h21
          · obtain ⟨T₂, rfl, _, _⟩ := hc hs₂c
            obtain ⟨w, hw, huw, hvw⟩ := T₂.directed (h12 hus₁) hvs₂
            exact ⟨w, Set.mem_biUnion hs₂c hw, huw, hvw⟩
          · obtain ⟨T₁, rfl, _, _⟩ := hc hs₁c
            obtain ⟨w, hw, huw, hvw⟩ := T₁.directed hus₁ (h21 hvs₂)
            exact ⟨w, Set.mem_biUnion hs₁c hw, huw, hvw⟩ }
    refine ⟨T_ub.mem, ⟨T_ub, rfl, ?_, Set.mem_biUnion hs₀'c (hT₀eq ▸ htT₀)⟩,
      fun s hsc => Set.subset_biUnion_of_mem (u := id) hsc⟩
    intro u hu
    obtain ⟨s, hsc, hus⟩ := Set.mem_iUnion₂.1 hu
    obtain ⟨T, rfl, hconf, _⟩ := hc hsc
    exact hconf hus
  have hbase : (TraceIdeal.principal t).mem ∈ S :=
    ⟨TraceIdeal.principal t, rfl, fun u hu => σ.down_closed ht (TraceIdeal.mem_principal_iff.1 hu),
      TraceIdeal.self_mem_principal t⟩
  obtain ⟨m, hmSub, hmMax⟩ := zorn_subset_nonempty S hchain (TraceIdeal.principal t).mem hbase
  obtain ⟨T, rfl, hconf, htT⟩ := hmMax.prop
  refine ⟨T, ⟨hconf, fun T' hconf' hsub => ?_⟩, htT⟩
  have hT'mem : T'.mem ∈ S := ⟨T', rfl, hconf', hsub htT⟩
  exact hmMax.le_of_ge hT'mem hsub

/-- At the maximum trace of a finite maximal conforming play, no action of `A` is enabled. -/
theorem not_enabled_of_maximal_principal (σ : DistStrategy A s₀) {t : FinTrace L}
    (hmax : σ.IsMaximalConforming (TraceIdeal.principal t)) (a : Act) :
    ¬ A.enabled (σ.val t) a := by
  intro hen
  have ht_mem : t ∈ σ.dom := hmax.1 (TraceIdeal.self_mem_principal t)
  have hta_mem : t * FinTrace.of a ∈ σ.dom := σ.enabled_mem ht_mem hen
  have hconf' : σ.Conforms (TraceIdeal.principal (t * FinTrace.of a)) :=
    fun u hu => σ.down_closed hta_mem (TraceIdeal.mem_principal_iff.1 hu)
  have hsub : (TraceIdeal.principal t).mem ⊆ (TraceIdeal.principal (t * FinTrace.of a)).mem :=
    fun u hu => TraceIdeal.mem_principal_iff.2
      (le_trans (TraceIdeal.mem_principal_iff.1 hu) (FinTrace.le_mul_right t (FinTrace.of a)))
  have hle : t * FinTrace.of a ≤ t :=
    TraceIdeal.mem_principal_iff.1 (hmax.2 _ hconf' hsub (TraceIdeal.self_mem_principal _))
  have hlen := FinTrace.length_le_of_le hle
  simp only [FinTrace.length_mul, FinTrace.length_of] at hlen
  omega

/-- A principal ideal `principal t` with `t ∈ σ.dom` and no action enabled at `σ.val t` is
maximal conforming. -/
theorem isMaximalConforming_principal_of_terminal (σ : DistStrategy A s₀) {t : FinTrace L}
    (ht : t ∈ σ.dom) (hterm : ∀ a : Act, ¬ A.enabled (σ.val t) a) :
    σ.IsMaximalConforming (TraceIdeal.principal t) := by
  refine ⟨fun u hu => σ.down_closed ht (TraceIdeal.mem_principal_iff.1 hu),
    fun T' hconf' hsub u hu => ?_⟩
  obtain ⟨w, hw, htw, huw⟩ := T'.directed (hsub (TraceIdeal.self_mem_principal t)) hu
  obtain ⟨r, hr⟩ := htw
  have hr_one : r = 1 := by
    obtain ⟨l, rfl⟩ := FinTrace.exists_ofList r
    have hl : t * FinTrace.ofList l ∈ σ.dom := hr ▸ hconf' hw
    cases l with
    | nil => exact FinTrace.ofList_nil
    | cons a l' =>
      rw [FinTrace.ofList_cons, ← mul_assoc] at hl
      have hta : t * FinTrace.of a ∈ σ.dom := σ.down_closed hl (FinTrace.le_mul_right _ _)
      exact absurd ((σ.mul_of_mem_iff ht a).1 hta) (hterm a)
  rw [hr_one, mul_one] at hr
  rw [← hr] at huw
  exact TraceIdeal.mem_principal_iff.2 huw

end DistStrategy

/-! ### ATS Games and Global Safety (`main.tex:513-582`) -/

/-- An ATS game `G = (A, s₀, Win)` (`main.tex:518-531`). -/
structure ATSGame {P : Type u} {Act : Type v} (L : DistAlphabet P Act) where
  /-- The underlying asynchronous transition system. -/
  ats : ATS.{u, v, w} L
  /-- Initial global state `s₀`. -/
  init : ats.GlobalState
  /-- Winning condition on plays `(T, ρ)`. -/
  Win : TraceIdeal L → (FinTrace L → ats.GlobalState) → Prop

namespace ATSGame

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act}

/-- A distributed strategy `σ` is winning for `G` iff every maximal conforming play is winning
(`main.tex:501-502, 563`). -/
def IsWinningStrategy (G : ATSGame.{u, v, w} L) (σ : DistStrategy G.ats G.init) : Prop :=
  ∀ T : TraceIdeal L, σ.IsMaximalConforming T → G.Win T σ.val

/-- Decision problem for `G`: existence of a winning distributed strategy from `G.init`
(`main.tex:576-579`). -/
def HasWinningStrategy (G : ATSGame.{u, v, w} L) : Prop :=
  ∃ σ : DistStrategy G.ats G.init, G.IsWinningStrategy σ

theorem isWinningStrategy_iff (G : ATSGame.{u, v, w} L) (σ : DistStrategy G.ats G.init) :
    G.IsWinningStrategy σ ↔ ∀ T : TraceIdeal L, σ.IsMaximalConforming T → G.Win T σ.val :=
  Iff.rfl

theorem hasWinningStrategy_iff (G : ATSGame.{u, v, w} L) :
    G.HasWinningStrategy ↔ ∃ σ : DistStrategy G.ats G.init, G.IsWinningStrategy σ :=
  Iff.rfl

/-- The winning region `W_sys` of global states from which the system has a winning distributed
strategy (`main.tex:567-569`). -/
def winningRegion (A : ATS.{u, v, w} L)
    (Win : TraceIdeal L → (FinTrace L → A.GlobalState) → Prop) : Set A.GlobalState :=
  {s : A.GlobalState | (ATSGame.mk A s Win).HasWinningStrategy}

/-- Global safety ATS game: a play `(T, ρ)` wins iff every finite configuration `t ∈ T` maps to
a state in `Safe` (`main.tex:572, 675, 799`). -/
@[expose] def safety (A : ATS.{u, v, w} L) (s₀ : A.GlobalState) (Safe : Set A.GlobalState) :
    ATSGame.{u, v, w} L where
  ats := A
  init := s₀
  Win T ρ := ∀ t ∈ T.mem, ρ t ∈ Safe

/-- A distributed strategy wins a global safety ATS game if and only if every finite trace in
its domain maps to a safe state. -/
theorem isWinning_safety_iff {A : ATS.{u, v, w} L} {s₀ : A.GlobalState}
    {Safe : Set A.GlobalState} (σ : DistStrategy A s₀) :
    (safety A s₀ Safe).IsWinningStrategy σ ↔ ∀ t ∈ σ.dom, σ.val t ∈ Safe := by
  constructor
  · intro hwin t ht
    obtain ⟨T, hmax, htT⟩ := σ.exists_maximal_conforming_of_mem ht
    exact hwin T hmax t htT
  · intro hsafe T hmax t htT
    exact hsafe t (hmax.1 htT)

end ATSGame

/-! ### Sequential Strategies (`main.tex:557-563, 594-602`) -/

/-- A sequential (full-information) strategy for the system on an ATS `A` from `s₀`: responds
to arbitrary action histories `w : List Act` (without trace-equivalence constraints). -/
structure SeqStrategy {P : Type u} {Act : Type v} {L : DistAlphabet P Act}
    (A : ATS.{u, v, w} L) (s₀ : A.GlobalState) where
  /-- Prefix-closed set of valid action histories conforming to the strategy. -/
  dom : Set (List Act)
  /-- Global state reached after each history. -/
  val : List Act → A.GlobalState
  /-- The empty history belongs to `dom`. -/
  nil_mem : ([] : List Act) ∈ dom
  /-- Initial state condition. -/
  init : val [] = s₀
  /-- Prefix closure of `dom`. -/
  prefix_closed : ∀ {u v : List Act}, v ∈ dom → u <+: v → u ∈ dom
  /-- Every enabled action extends a conforming history. -/
  enabled_mem : ∀ {w : List Act} {a : Act}, w ∈ dom → A.enabled (val w) a → w ++ [a] ∈ dom
  /-- Every conforming step satisfies `globalDelta`. -/
  step : ∀ {w : List Act} {a : Act}, w ∈ dom → w ++ [a] ∈ dom →
    A.globalDelta a (val w) (val (w ++ [a]))

namespace SeqStrategy

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act}
variable {A : ATS.{u, v, w} L} {s₀ : A.GlobalState}

/-- A sequential strategy is winning for global safety `Safe` iff every conforming history
stays in `Safe`. -/
def IsWinningSafety (σ : SeqStrategy A s₀) (Safe : Set A.GlobalState) : Prop :=
  ∀ w ∈ σ.dom, σ.val w ∈ Safe

theorem isWinningSafety_iff (σ : SeqStrategy A s₀) (Safe : Set A.GlobalState) :
    σ.IsWinningSafety Safe ↔ ∀ w ∈ σ.dom, σ.val w ∈ Safe :=
  Iff.rfl

/-- A deterministic sequential environment scheduler: chooses an enabled action (when one
exists) as a function of the sequence of global states and actions observed so far. -/
structure EnvScheduler (A : ATS.{u, v, w} L) where
  /-- Next action chosen by the environment given the current history and current state. -/
  choose : List Act → A.GlobalState → Option Act
  /-- Whenever an action is chosen, it must be enabled at the current state. -/
  choose_enabled : ∀ w s a, choose w s = some a → A.enabled s a
  /-- Whenever some action is enabled, the scheduler chooses one. -/
  choose_some_of_enabled : ∀ w s, (∃ a, A.enabled s a) → (choose w s).isSome

/-- Finite prefix of the unique sequential play generated by a system sequential strategy `σ`
and an environment scheduler `τ`. -/
def playWord (σ : SeqStrategy A s₀) (τ : EnvScheduler A) : ℕ → List Act
  | 0 => []
  | n + 1 =>
    let w := playWord σ τ n
    match τ.choose w (σ.val w) with
    | none => w
    | some a => w ++ [a]

@[simp]
theorem playWord_zero (σ : SeqStrategy A s₀) (τ : EnvScheduler A) :
    playWord σ τ 0 = [] := by
  rfl

@[simp]
theorem playWord_succ (σ : SeqStrategy A s₀) (τ : EnvScheduler A) (n : ℕ) :
    playWord σ τ (n + 1) =
      match τ.choose (playWord σ τ n) (σ.val (playWord σ τ n)) with
      | none => playWord σ τ n
      | some a => playWord σ τ n ++ [a] := by
  rfl

theorem playWord_mem (σ : SeqStrategy A s₀) (τ : EnvScheduler A) :
    ∀ n : ℕ, playWord σ τ n ∈ σ.dom
  | 0 => σ.nil_mem
  | n + 1 => by
    have ih := playWord_mem σ τ n
    simp only [playWord]
    cases h : τ.choose (playWord σ τ n) (σ.val (playWord σ τ n)) with
    | none => exact ih
    | some a => exact σ.enabled_mem ih (τ.choose_enabled _ _ _ h)

/-- An environment scheduler wins a safety game against `σ` iff the generated sequential play
eventually visits an unsafe state. -/
def EnvWinsAgainst (τ : EnvScheduler A) (σ : SeqStrategy A s₀) (Safe : Set A.GlobalState) :
    Prop :=
  ∃ n : ℕ, σ.val (playWord σ τ n) ∉ Safe

theorem envWinsAgainst_iff (τ : EnvScheduler A) (σ : SeqStrategy A s₀)
    (Safe : Set A.GlobalState) :
    EnvWinsAgainst τ σ Safe ↔ ∃ n : ℕ, σ.val (playWord σ τ n) ∉ Safe :=
  Iff.rfl

/-- If the system has a winning sequential safety strategy, no environment scheduler can win
against all sequential strategies (`main.tex:599-600`). -/
theorem no_winning_envScheduler_of_winning_seqStrategy {Safe : Set A.GlobalState}
    (hsys : ∃ σ : SeqStrategy A s₀, σ.IsWinningSafety Safe) :
    ¬ ∃ τ : EnvScheduler A, ∀ σ : SeqStrategy A s₀, EnvWinsAgainst τ σ Safe := by
  rintro ⟨τ, hτ⟩
  obtain ⟨σ, hσ⟩ := hsys
  obtain ⟨n, hn⟩ := hτ σ
  exact hn (hσ _ (playWord_mem σ τ n))

/-- Every distributed strategy induces a sequential strategy by quotienting histories to
`FinTrace L`. -/
def ofDistStrategy (σ : DistStrategy A s₀) : SeqStrategy A s₀ where
  dom := {w : List Act | FinTrace.ofList w ∈ σ.dom}
  val w := σ.val (FinTrace.ofList w)
  nil_mem := by
    change FinTrace.ofList [] ∈ σ.dom
    rw [FinTrace.ofList_nil]
    exact σ.one_mem
  init := by
    rw [FinTrace.ofList_nil]
    exact σ.init
  prefix_closed hv huv := by
    obtain ⟨r, rfl⟩ := huv
    change FinTrace.ofList _ ∈ σ.dom
    change FinTrace.ofList (_ ++ r) ∈ σ.dom at hv
    rw [FinTrace.ofList_append] at hv
    exact σ.down_closed hv (FinTrace.le_mul_right _ _)
  enabled_mem hw hen := by
    change FinTrace.ofList (_ ++ [_]) ∈ σ.dom
    rw [FinTrace.ofList_append_singleton]
    exact σ.enabled_mem hw hen
  step hw hwa := by
    change FinTrace.ofList (_ ++ [_]) ∈ σ.dom at hwa
    rw [FinTrace.ofList_append_singleton] at hwa ⊢
    exact σ.step hw hwa

@[simp]
theorem ofDistStrategy_val (σ : DistStrategy A s₀) (w : List Act) :
    (ofDistStrategy σ).val w = σ.val (FinTrace.ofList w) := by
  rfl

end SeqStrategy

end Papers.arxiv_2410_04420
