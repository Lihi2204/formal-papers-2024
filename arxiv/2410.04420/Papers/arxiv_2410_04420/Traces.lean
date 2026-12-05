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

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Cover
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Basic

/-!
# Distributed Alphabets, Mazurkiewicz Traces, and Configurations

Formalization of Section 1 (`sec:game`, `main.tex:338-422`) of Bharat Adsul and Nehul Jain,
"Non-deterministic asynchronous automata games and their undecidability" (`arXiv:2410.04420`).

## Main definitions

* `Papers.arxiv_2410_04420.DistAlphabet`: a distributed alphabet `Σ̃ = (Σ_i)_{i ∈ P}` with
  location map `loc`, independence `Indep`, and dependence `Dep`.
* `Papers.arxiv_2410_04420.Trace`: labeled partial order `(E, ≤, λ)` satisfying the
  Mazurkiewicz trace axioms (`main.tex:349-374`).
* `Papers.arxiv_2410_04420.Trace.Config`, `iView`, `pView`, `maxProc`, `maxset`,
  `EventStep`, `ActionStep`: configurations, process views, and trace transitions
  (`main.tex:386-421`).
* `Papers.arxiv_2410_04420.FinTrace`: finite Mazurkiewicz trace monoid `Tr*(Σ̃)` as the
  quotient of `List Act` by commutation of adjacent independent actions, equipped with
  process projections `proj`, prefix order `≤`, and causal views `view`.
* `Papers.arxiv_2410_04420.TraceIdeal`: possibly infinite plays represented as directed
  ideals of finite traces, corresponding to finite-configuration sets of traces.

## Main results

* `Papers.arxiv_2410_04420.Trace.iView_eq_downElem_of_finite`: for every configuration `c`
  with finitely many `i`-events and nonempty `i`-view, `↓ⁱ(c) = ↓e` for the unique maximum
  `i`-event `e ∈ max_i(c)` (`main.tex:399-404`).
* `Papers.arxiv_2410_04420.exists_infinite_config_no_max_iView`: witness showing that
  finiteness of `c ∩ E_i` is necessary for the existence of a maximum `i`-event on infinite
  traces (`main.tex:399`).
* `Papers.arxiv_2410_04420.FinTrace.eq_iff_proj`: Cori–Perrin reconstruction theorem,
  characterizing trace equality via per-process projections.
* `Papers.arxiv_2410_04420.FinTrace.le_iff_proj`: characterization of trace prefix order
  via prefix order on per-process projections.
* `Papers.arxiv_2410_04420.FinTrace.exists_mul_disjoint_of_view`: causal-past decomposition
  `t = t.view S * r` where `r` touches no process in `S`.
-/

public section

namespace Papers.arxiv_2410_04420

universe u v w

/-! ### Distributed Alphabets -/

/-- A distributed alphabet `Σ̃ = (Σ_i)_{i ∈ P}` over a set of processes `P` and action set `Act`,
given by the location map `loc a = {i ∈ P | a ∈ Σ_i}` with every action involving at least one
process (`main.tex:338-341`). -/
@[ext]
structure DistAlphabet (P : Type u) (Act : Type v) where
  /-- The set of processes participating in action `a`. -/
  loc : Act → Set P
  /-- Every action in `Σ = ⋃_i Σ_i` belongs to at least one process. -/
  loc_nonempty : ∀ a : Act, (loc a).Nonempty

namespace DistAlphabet

variable {P : Type u} {Act : Type v} (L : DistAlphabet P Act)

/-- The local alphabet `Σ_i = {a ∈ Σ | i ∈ loc(a)}` of process `i`. -/
def localAlphabet (i : P) : Set Act :=
  {a : Act | i ∈ L.loc a}

/-- The independence relation `I = {(a, b) | loc(a) ∩ loc(b) = ∅}` (`main.tex:340-341`). -/
def Indep (a b : Act) : Prop :=
  Disjoint (L.loc a) (L.loc b)

/-- The dependence relation `D = (Σ × Σ) \ I` (`main.tex:341`). -/
def Dep (a b : Act) : Prop :=
  ¬ L.Indep a b

theorem dep_iff (a b : Act) : L.Dep a b ↔ ∃ i : P, i ∈ L.loc a ∧ i ∈ L.loc b := by
  simp only [Dep, Indep, Set.not_disjoint_iff]

theorem indep_iff (a b : Act) : L.Indep a b ↔ ∀ i : P, i ∈ L.loc a → i ∉ L.loc b :=
  Set.disjoint_left

theorem indep_symm {a b : Act} (h : L.Indep a b) : L.Indep b a :=
  h.symm

theorem dep_symm {a b : Act} (h : L.Dep a b) : L.Dep b a :=
  fun hi => h hi.symm

theorem dep_refl (a : Act) : L.Dep a a := by
  rw [dep_iff]
  obtain ⟨i, hi⟩ := L.loc_nonempty a
  exact ⟨i, hi, hi⟩

theorem not_indep_self (a : Act) : ¬ L.Indep a a :=
  L.dep_refl a

end DistAlphabet

/-! ### Labeled Partial Order Traces and Configurations (`main.tex:346-422`) -/

/-- A Mazurkiewicz trace over a distributed alphabet `L`: a labeled partial order
`F = (E, ≤, λ)` where dependent events are comparable, covering pairs are dependent, and
every principal downward closure `↓e` is finite (`main.tex:349-374`). -/
structure Trace {P : Type u} {Act : Type v} (L : DistAlphabet P Act) where
  /-- The (possibly infinite) carrier set of events `E`. -/
  E : Type w
  /-- Partial order on events. -/
  [partialOrder : PartialOrder E]
  /-- Action labeling function `λ : E → Σ`. -/
  label : E → Act
  /-- Dependent events are comparable. -/
  dep_comparable : ∀ e₁ e₂ : E, L.Dep (label e₁) (label e₂) → e₁ ≤ e₂ ∨ e₂ ≤ e₁
  /-- Covering pairs in `(E, ≤)` have dependent labels. -/
  covBy_dep : ∀ e₁ e₂ : E, e₁ ⋖ e₂ → L.Dep (label e₁) (label e₂)
  /-- Every principal downward closure `↓e = {y | y ≤ e}` is finite. -/
  finite_downward : ∀ e : E, (Set.Iic e).Finite

/-- Every trace carries its canonical partial order on events. -/
instance Trace.instPartialOrder {P : Type u} {Act : Type v} {L : DistAlphabet P Act}
    (F : Trace.{u, v, w} L) : PartialOrder F.E := F.partialOrder

namespace Trace

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act} (F : Trace.{u, v, w} L)

/-- The set of processes participating in event `e`: `loc(e) = loc(λ(e))` (`main.tex:378`). -/
def eventLoc (e : F.E) : Set P :=
  L.loc (F.label e)

/-- The downward closure `↓X = {y ∈ E | ∃ x ∈ X, y ≤ x}` (`main.tex:377`). -/
def downClosure (X : Set F.E) : Set F.E :=
  {y : F.E | ∃ x ∈ X, y ≤ x}

/-- Principal downward closure `↓e = ↓{e}` (`main.tex:378`). -/
def downElem (e : F.E) : Set F.E :=
  Set.Iic e

/-- Strict principal downward closure `↓e \ {e}` (`main.tex:390`). -/
def strictDownElem (e : F.E) : Set F.E :=
  Set.Iio e

theorem downClosure_singleton (e : F.E) : F.downClosure {e} = F.downElem e := by
  ext y
  simp only [downClosure, downElem, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_Iic]

theorem downClosure_isLowerSet (X : Set F.E) : IsLowerSet (F.downClosure X) := by
  intro y z hzy ⟨x, hx, hyx⟩
  exact ⟨x, hx, le_trans hzy hyx⟩

theorem isLowerSet_iff_downClosure_eq (c : Set F.E) :
    IsLowerSet c ↔ F.downClosure c = c := by
  constructor
  · intro hc
    ext y
    constructor
    · rintro ⟨x, hx, hyx⟩
      exact hc hyx hx
    · intro hy
      exact ⟨y, hy, le_rfl⟩
  · intro h
    rw [← h]
    exact F.downClosure_isLowerSet c

/-- A configuration of trace `F` is a downward-closed subset `c ⊆ E` (`main.tex:388`). -/
abbrev Config : Type w :=
  LowerSet F.E

/-- The empty configuration `∅ ∈ C_F` (`main.tex:389`). -/
def emptyConfig : F.Config :=
  ⟨∅, isLowerSet_empty⟩

/-- The full configuration `E ∈ C_F` (`main.tex:389`). -/
def fullConfig : F.Config :=
  ⟨Set.univ, isLowerSet_univ⟩

/-- The configuration `↓e` for an event `e ∈ E` (`main.tex:390`). -/
def downElemConfig (e : F.E) : F.Config :=
  ⟨F.downElem e, IsLowerSet.Iic e⟩

/-- The configuration `↓e \ {e}` for an event `e ∈ E` (`main.tex:390`). -/
def strictDownElemConfig (e : F.E) : F.Config :=
  ⟨F.strictDownElem e, IsLowerSet.Iio e⟩

/-- The set `E_i = {e ∈ E | i ∈ loc(e)}` of events in which process `i` participates
(`main.tex:396`). -/
def procEvents (i : P) : Set F.E :=
  {e : F.E | i ∈ F.eventLoc e}

/-- The `i`-view `↓ⁱ(c) = ↓(c ∩ E_i)` of a configuration `c` (`main.tex:397-398`). -/
def iView (i : P) (c : F.Config) : F.Config :=
  ⟨F.downClosure (c.carrier ∩ F.procEvents i), F.downClosure_isLowerSet _⟩

/-- The `P`-view `↓^Q(c) = ⋃_{i ∈ Q} ↓ⁱ(c)` of a configuration `c` for a process subset `Q`
(`main.tex:408-409`). -/
def pView (Q : Set P) (c : F.Config) : F.Config :=
  ⟨⋃ i ∈ Q, (F.iView i c).carrier,
    isLowerSet_iUnion₂ fun i _ => (F.iView i c).lower'⟩

/-- The set `max_i(c)` of maximal `i`-events in configuration `c` (`main.tex:403`). -/
def maxProc (i : P) (c : F.Config) : Set F.E :=
  {e : F.E | e ∈ c.carrier ∧ i ∈ F.eventLoc e ∧
    ∀ e' ∈ c.carrier, i ∈ F.eventLoc e' → e' ≤ e}

/-- The set `maxset(c) = ⋃_{p ∈ P} max_p(c)` (`main.tex:405`). -/
def maxset (c : F.Config) : Set F.E :=
  ⋃ p : P, F.maxProc p c

theorem iView_subset (i : P) (c : F.Config) : (F.iView i c).carrier ⊆ c.carrier := by
  rintro y ⟨x, ⟨hx, _⟩, hyx⟩
  exact c.lower' hyx hx

theorem pView_subset (Q : Set P) (c : F.Config) :
    (F.pView Q c).carrier ⊆ c.carrier := by
  intro y hy
  change y ∈ ⋃ i ∈ Q, (F.iView i c).carrier at hy
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨i, _, hyi⟩ := hy
  exact F.iView_subset i c hyi

/-- All `i`-events in a trace are pairwise comparable (`main.tex:401`). -/
theorem procEvents_comparable (i : P) {e₁ e₂ : F.E}
    (h₁ : e₁ ∈ F.procEvents i) (h₂ : e₂ ∈ F.procEvents i) : e₁ ≤ e₂ ∨ e₂ ≤ e₁ :=
  F.dep_comparable e₁ e₂ ((L.dep_iff _ _).2 ⟨i, h₁, h₂⟩)

/-- The set `max_i(c)` contains at most one event (`main.tex:402`). -/
theorem maxProc_subsingleton (i : P) (c : F.Config) : (F.maxProc i c).Subsingleton := by
  intro e₁ h₁ e₂ h₂
  exact le_antisymm (h₂.2.2 e₁ h₁.1 h₁.2.1) (h₁.2.2 e₂ h₂.1 h₂.2.1)

/-- Whenever `e ∈ max_i(c)`, the `i`-view `↓ⁱ(c)` equals `↓e` (`main.tex:404`). -/
theorem iView_eq_downElem_of_mem_maxProc {i : P} {c : F.Config} {e : F.E}
    (he : e ∈ F.maxProc i c) : (F.iView i c).carrier = F.downElem e := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxc, hxi⟩, hyx⟩
    exact le_trans hyx (he.2.2 x hxc hxi)
  · intro hye
    exact ⟨e, ⟨he.1, he.2.1⟩, hye⟩

/-- For any configuration `c` with finitely many `i`-events, if `↓ⁱ(c) ≠ ∅` then there exists a
unique event `e ∈ max_i(c)` and `↓ⁱ(c) = ↓e` (`main.tex:399-404`). -/
theorem iView_eq_downElem_of_finite {i : P} {c : F.Config}
    (hfin : (c.carrier ∩ F.procEvents i).Finite)
    (hne : (F.iView i c).carrier.Nonempty) :
    ∃! e : F.E, e ∈ F.maxProc i c ∧ (F.iView i c).carrier = F.downElem e := by
  classical
  have hneS : (c.carrier ∩ F.procEvents i).Nonempty := by
    obtain ⟨_, x, hx, _⟩ := hne
    exact ⟨x, hx⟩
  have hmax_finset : ∀ (s : Finset F.E),
      (∀ x ∈ s, x ∈ c.carrier ∩ F.procEvents i) → s.Nonempty →
      ∃ e ∈ s, ∀ e' ∈ s, e' ≤ e := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ hs; simp at hs
    | insert a s ha ih =>
      intro hs _
      by_cases hse : s.Nonempty
      · obtain ⟨e, hes, hmax⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)) hse
        have ha_mem := hs a (Finset.mem_insert_self a s)
        have he_mem := hs e (Finset.mem_insert_of_mem hes)
        rcases F.procEvents_comparable i ha_mem.2 he_mem.2 with hale | hela
        · refine ⟨e, Finset.mem_insert_of_mem hes, fun e' he' => ?_⟩
          rcases Finset.mem_insert.1 he' with rfl | he's
          · exact hale
          · exact hmax e' he's
        · refine ⟨a, Finset.mem_insert_self a s, fun e' he' => ?_⟩
          rcases Finset.mem_insert.1 he' with rfl | he's
          · exact le_rfl
          · exact le_trans (hmax e' he's) hela
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        exact ⟨a, Finset.mem_singleton_self a, fun e' he' =>
          le_of_eq (Finset.mem_singleton.1 he')⟩
  obtain ⟨e, he_mem, hmax⟩ := hmax_finset hfin.toFinset
    (fun x hx => hfin.mem_toFinset.1 hx)
    (by obtain ⟨x, hx⟩ := hneS; exact ⟨x, hfin.mem_toFinset.2 hx⟩)
  have heS : e ∈ c.carrier ∩ F.procEvents i := hfin.mem_toFinset.1 he_mem
  have heMax : e ∈ F.maxProc i c :=
    ⟨heS.1, heS.2, fun e' he'c he'i => hmax e' (hfin.mem_toFinset.2 ⟨he'c, he'i⟩)⟩
  refine ⟨e, ⟨heMax, F.iView_eq_downElem_of_mem_maxProc heMax⟩, ?_⟩
  rintro e' ⟨he'Max, _⟩
  exact F.maxProc_subsingleton i c he'Max heMax

/-- Event-based transition relation `c ⇒_F^e c'` on configurations: `e ∉ c` and `c ∪ {e} = c'`
(`main.tex:413-417`). -/
def EventStep (c : F.Config) (e : F.E) (c' : F.Config) : Prop :=
  e ∉ c.carrier ∧ c'.carrier = insert e c.carrier

/-- Action-based transition relation `c →_F^a c'` on configurations (`main.tex:418-421`). -/
def ActionStep (c : F.Config) (a : Act) (c' : F.Config) : Prop :=
  ∃ e : F.E, F.label e = a ∧ F.EventStep c e c'

theorem eventStep_strictDownElem_subset {c c' : F.Config} {e : F.E}
    (h : F.EventStep c e c') : F.strictDownElem e ⊆ c.carrier := by
  intro y hy
  have hyc' : y ∈ c'.carrier := by
    have hec' : e ∈ c'.carrier := by rw [h.2]; exact Set.mem_insert e _
    exact c'.lower' (le_of_lt hy) hec'
  rw [h.2] at hyc'
  rcases Set.mem_insert_iff.1 hyc' with rfl | hyc
  · exact absurd hy (lt_irrefl y)
  · exact hyc

end Trace

/-! ### Counterexample for Infinite Configurations (`main.tex:399`) -/

/-- Single-process distributed alphabet with one action, witnessing an infinite trace whose full
configuration has nonempty `i`-view with no maximum event (`main.tex:399`). -/
def singleProcAlpha : DistAlphabet Unit Unit where
  loc _ := {()}
  loc_nonempty _ := ⟨(), Set.mem_singleton ()⟩

/-- Infinite linear trace on `ℕ` over `singleProcAlpha`. -/
def natChainTrace : Trace singleProcAlpha where
  E := ℕ
  label _ := ()
  dep_comparable _ _ _ := le_total _ _
  covBy_dep _ _ _ := singleProcAlpha.dep_refl ()
  finite_downward n := Set.finite_le_nat n

/-- On an infinite trace, a configuration `c` can have nonempty `i`-view `↓ⁱ(c)` with no event
`e` satisfying `↓ⁱ(c) = ↓e` (since every `↓e` is finite), showing that `main.tex:399-404`
requires `c ∩ E_i` to be finite. -/
theorem exists_infinite_config_no_max_iView :
    ∃ (F : Trace.{0, 0, 0} singleProcAlpha) (c : F.Config),
      (F.iView () c).carrier.Nonempty ∧
      ∀ e : F.E, (F.iView () c).carrier ≠ F.downElem e := by
  refine ⟨natChainTrace, natChainTrace.fullConfig, ?_, ?_⟩
  · exact ⟨(0 : ℕ), (0 : ℕ), ⟨trivial, Set.mem_singleton ()⟩, le_rfl⟩
  · intro e heq
    have hinf : (natChainTrace.iView () natChainTrace.fullConfig).carrier.Infinite := by
      have huniv : (natChainTrace.iView () natChainTrace.fullConfig).carrier = Set.univ := by
        ext n
        simp only [Set.mem_univ, iff_true]
        exact ⟨n, ⟨trivial, Set.mem_singleton ()⟩, le_rfl⟩
      rw [huniv]
      exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
    rw [heq] at hinf
    exact hinf (natChainTrace.finite_downward e)

/-! ### Finite Mazurkiewicz Trace Monoid `Tr*(Σ̃)` (`main.tex:481-497`) -/

section FinTrace

variable {P : Type u} {Act : Type v} (L : DistAlphabet P Act)

/-- Single adjacent swap of independent letters in a word. -/
inductive TraceSwap : List Act → List Act → Prop
  | swap (u v : List Act) {a b : Act} (h : L.Indep a b) :
      TraceSwap (u ++ a :: b :: v) (u ++ b :: a :: v)

/-- Mazurkiewicz trace equivalence on `List Act`, generated by adjacent independent swaps. -/
def TraceEquiv : List Act → List Act → Prop :=
  Relation.EqvGen (TraceSwap L)

theorem traceEquiv_equivalence : Equivalence (TraceEquiv L) :=
  Relation.EqvGen.is_equivalence _

/-- Setoid of words modulo Mazurkiewicz trace equivalence. -/
def traceSetoid : Setoid (List Act) :=
  ⟨TraceEquiv L, traceEquiv_equivalence L⟩

/-- The finite Mazurkiewicz trace monoid `Tr*(Σ̃)` (`main.tex:485`). -/
def FinTrace : Type v :=
  Quotient (traceSetoid L)

namespace FinTrace

variable {L}

/-- Quotient map from words to finite traces. -/
def ofList (w : List Act) : FinTrace L :=
  Quotient.mk (traceSetoid L) w

/-- Single-action finite trace. -/
def of (a : Act) : FinTrace L :=
  ofList [a]

theorem ofList_eq_iff {w₁ w₂ : List Act} :
    ofList (L := L) w₁ = ofList w₂ ↔ TraceEquiv L w₁ w₂ :=
  Quotient.eq (r := traceSetoid L)

private theorem traceEquiv_append_left (u : List Act) {w₁ w₂ : List Act}
    (h : TraceEquiv L w₁ w₂) : TraceEquiv L (u ++ w₁) (u ++ w₂) := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | swap p q hab =>
      rw [← List.append_assoc, ← List.append_assoc]
      exact Relation.EqvGen.rel _ _ (TraceSwap.swap (u ++ p) q hab)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem traceEquiv_append_right {w₁ w₂ : List Act} (v : List Act)
    (h : TraceEquiv L w₁ w₂) : TraceEquiv L (w₁ ++ v) (w₂ ++ v) := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | swap p q hab =>
      simp only [List.append_assoc, List.cons_append]
      exact Relation.EqvGen.rel _ _ (TraceSwap.swap p (q ++ v) hab)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem traceEquiv_append {w₁ w₂ u₁ u₂ : List Act}
    (h₁ : TraceEquiv L w₁ w₂) (h₂ : TraceEquiv L u₁ u₂) :
    TraceEquiv L (w₁ ++ u₁) (w₂ ++ u₂) :=
  Relation.EqvGen.trans _ _ _ (traceEquiv_append_right u₁ h₁) (traceEquiv_append_left w₂ h₂)

/-- Concatenation of finite traces. -/
def mul (t₁ t₂ : FinTrace L) : FinTrace L :=
  Quotient.liftOn₂ t₁ t₂ (fun w₁ w₂ => ofList (w₁ ++ w₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (traceEquiv_append h₁ h₂))

instance instMonoid : Monoid (FinTrace L) where
  mul := mul
  one := ofList []
  mul_assoc t₁ t₂ t₃ := by
    refine Quotient.inductionOn₃ t₁ t₂ t₃ fun w₁ w₂ w₃ => ?_
    exact congrArg ofList (List.append_assoc w₁ w₂ w₃)
  one_mul t := by
    refine Quotient.inductionOn t fun w => ?_
    exact congrArg ofList (List.nil_append w)
  mul_one t := by
    refine Quotient.inductionOn t fun w => ?_
    exact congrArg ofList (List.append_nil w)

@[simp]
theorem ofList_nil : ofList (L := L) [] = 1 := by
  rfl

@[simp]
theorem ofList_append (w₁ w₂ : List Act) :
    ofList (L := L) (w₁ ++ w₂) = ofList w₁ * ofList w₂ := by
  rfl

theorem ofList_cons (a : Act) (w : List Act) :
    ofList (L := L) (a :: w) = of a * ofList w := by
  rfl

@[simp]
theorem ofList_singleton (a : Act) : ofList (L := L) [a] = of a := by
  rfl

theorem ofList_append_singleton (w : List Act) (a : Act) :
    ofList (L := L) (w ++ [a]) = ofList w * of a := by
  rfl

/-- Every finite trace has a word representative. -/
theorem exists_ofList (t : FinTrace L) : ∃ w : List Act, ofList w = t :=
  Quotient.exists_rep t

/-- Induction principle on `FinTrace L` via word representatives. -/
theorem inductionOn {motive : FinTrace L → Prop} (t : FinTrace L)
    (h : ∀ w : List Act, motive (ofList w)) : motive t :=
  Quotient.inductionOn t h

/-- Binary induction principle on `FinTrace L` via word representatives. -/
theorem inductionOn₂ {motive : FinTrace L → FinTrace L → Prop} (t₁ t₂ : FinTrace L)
    (h : ∀ w₁ w₂ : List Act, motive (ofList w₁) (ofList w₂)) : motive t₁ t₂ :=
  Quotient.inductionOn₂ t₁ t₂ h

/-- Lift a word function invariant under adjacent independent swaps to `FinTrace L`. -/
def liftOnSwap {β : Type*} (f : List Act → β)
    (hf : ∀ (u v : List Act) {a b : Act}, L.Indep a b →
      f (u ++ a :: b :: v) = f (u ++ b :: a :: v))
    (t : FinTrace L) : β :=
  Quotient.liftOn t f (fun _ _ h => by
    induction h with
    | rel _ _ hxy =>
      cases hxy with
      | swap u v hab => exact hf u v hab
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

@[simp]
theorem liftOnSwap_ofList {β : Type*} (f : List Act → β)
    (hf : ∀ (u v : List Act) {a b : Act}, L.Indep a b →
      f (u ++ a :: b :: v) = f (u ++ b :: a :: v)) (w : List Act) :
    liftOnSwap (L := L) f hf (ofList w) = f w := by
  rfl

theorem of_mul_of_comm {a b : Act} (h : L.Indep a b) :
    of (L := L) a * of b = of b * of a :=
  Quotient.sound (Relation.EqvGen.rel _ _ (TraceSwap.swap [] [] h))

/-- Projection of a word onto the actions involving process `p`. -/
noncomputable def projList (L : DistAlphabet P Act) (p : P) (w : List Act) : List Act := by
  classical
  exact w.filter (fun a => decide (p ∈ L.loc a))

theorem projList_nil (p : P) : projList L p [] = [] := by
  classical
  simp only [projList, List.filter_nil]

theorem projList_cons_mem {p : P} {a : Act} (h : p ∈ L.loc a) (w : List Act) :
    projList L p (a :: w) = a :: projList L p w := by
  classical
  simp only [projList, List.filter_cons, decide_eq_true h, ↓reduceIte]

theorem projList_cons_not_mem {p : P} {a : Act} (h : p ∉ L.loc a) (w : List Act) :
    projList L p (a :: w) = projList L p w := by
  classical
  simp only [projList, List.filter_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]

theorem projList_append (p : P) (w₁ w₂ : List Act) :
    projList L p (w₁ ++ w₂) = projList L p w₁ ++ projList L p w₂ := by
  classical
  simp only [projList, List.filter_append]

private theorem mem_of_mem_projList {p : P} {a : Act} {w : List Act}
    (h : a ∈ projList L p w) : a ∈ w ∧ p ∈ L.loc a := by
  classical
  simp only [projList, List.mem_filter, decide_eq_true_eq] at h
  exact h

private theorem mem_projList_of_mem {p : P} {a : Act} {w : List Act}
    (hw : a ∈ w) (hp : p ∈ L.loc a) : a ∈ projList L p w := by
  classical
  simp only [projList, List.mem_filter, decide_eq_true_eq]
  exact ⟨hw, hp⟩

private theorem projList_swap (p : P) {w₁ w₂ : List Act} (h : TraceSwap L w₁ w₂) :
    projList L p w₁ = projList L p w₂ := by
  cases h with
  | @swap u v a b hab =>
    rw [projList_append, projList_append]
    congr 1
    by_cases ha : p ∈ L.loc a
    · have hb : p ∉ L.loc b := Set.disjoint_left.1 hab ha
      rw [projList_cons_mem ha, projList_cons_not_mem hb,
        projList_cons_not_mem hb, projList_cons_mem ha]
    · by_cases hb : p ∈ L.loc b
      · rw [projList_cons_not_mem ha, projList_cons_mem hb,
          projList_cons_mem hb, projList_cons_not_mem ha]
      · rw [projList_cons_not_mem ha, projList_cons_not_mem hb,
          projList_cons_not_mem hb, projList_cons_not_mem ha]

private theorem projList_equiv (p : P) {w₁ w₂ : List Act} (h : TraceEquiv L w₁ w₂) :
    projList L p w₁ = projList L p w₂ := by
  induction h with
  | rel _ _ hxy => exact projList_swap p hxy
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Process projection of a finite trace onto process `p`. -/
noncomputable def proj (p : P) (t : FinTrace L) : List Act :=
  Quotient.liftOn t (projList L p) (fun _ _ h => projList_equiv p h)

@[simp]
theorem proj_ofList (p : P) (w : List Act) : proj p (ofList (L := L) w) = projList L p w := by
  rfl

@[simp]
theorem proj_one (p : P) : proj (L := L) p 1 = [] := by
  exact projList_nil p

@[simp]
theorem proj_mul (p : P) (t₁ t₂ : FinTrace L) :
    proj p (t₁ * t₂) = proj p t₁ ++ proj p t₂ :=
  Quotient.inductionOn₂ t₁ t₂ fun w₁ w₂ => projList_append p w₁ w₂

theorem proj_of_mem {p : P} {a : Act} (h : p ∈ L.loc a) :
    proj p (of (L := L) a) = [a] := by
  rw [of, proj_ofList, projList_cons_mem h, projList_nil]

theorem proj_of_not_mem {p : P} {a : Act} (h : p ∉ L.loc a) :
    proj p (of (L := L) a) = [] := by
  rw [of, proj_ofList, projList_cons_not_mem h, projList_nil]

private theorem traceSwap_length {w₁ w₂ : List Act} (h : TraceSwap L w₁ w₂) :
    w₁.length = w₂.length := by
  cases h with
  | swap u v _ => simp only [List.length_append, List.length_cons]

private theorem traceEquiv_length {w₁ w₂ : List Act} (h : TraceEquiv L w₁ w₂) :
    w₁.length = w₂.length := by
  induction h with
  | rel _ _ hxy => exact traceSwap_length hxy
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Length (number of events) of a finite trace. -/
def length (t : FinTrace L) : ℕ :=
  Quotient.liftOn t List.length (fun _ _ h => traceEquiv_length h)

@[simp]
theorem length_ofList (w : List Act) : (ofList (L := L) w).length = w.length := by
  rfl

@[simp]
theorem length_one : (1 : FinTrace L).length = 0 := by
  rfl

@[simp]
theorem length_of (a : Act) : (of (L := L) a).length = 1 := by
  rfl

@[simp]
theorem length_mul (t₁ t₂ : FinTrace L) : (t₁ * t₂).length = t₁.length + t₂.length :=
  Quotient.inductionOn₂ t₁ t₂ fun _ _ => List.length_append

theorem eq_one_of_length_eq_zero {t : FinTrace L} (h : t.length = 0) : t = 1 := by
  refine Quotient.inductionOn t (fun w hw => ?_) h
  cases w with
  | nil => rfl
  | cons _ _ =>
    change (_ + 1 : ℕ) = 0 at hw
    omega

private theorem traceEquiv_comm_list {a : Act} :
    ∀ {u : List Act}, (∀ b ∈ u, L.Indep b a) → TraceEquiv L (u ++ [a]) (a :: u)
  | [], _ => Relation.EqvGen.refl _
  | b :: u, h => by
    have hba : L.Indep b a := h b List.mem_cons_self
    have hu : TraceEquiv L (u ++ [a]) (a :: u) :=
      traceEquiv_comm_list fun c hc => h c (List.mem_cons_of_mem b hc)
    have h1 : TraceEquiv L (b :: (u ++ [a])) (b :: a :: u) :=
      traceEquiv_append_left [b] hu
    have h2 : TraceEquiv L (b :: a :: u) (a :: b :: u) :=
      Relation.EqvGen.rel _ _ (TraceSwap.swap [] u hba)
    exact Relation.EqvGen.trans _ _ _ h1 h2

private theorem split_first_of_proj_prefix {a : Act} {w : List Act}
    (h : ∀ p, p ∈ L.loc a → ∃ l, projList L p w = a :: l) :
    ∃ u v, w = u ++ a :: v ∧ ∀ b ∈ u, L.Indep b a := by
  obtain ⟨p₀, hp₀⟩ := L.loc_nonempty a
  have ha_mem : a ∈ w := by
    obtain ⟨l, hl⟩ := h p₀ hp₀
    have hmem : a ∈ projList L p₀ w := by rw [hl]; exact List.mem_cons_self
    exact (mem_of_mem_projList hmem).1
  induction w with
  | nil => simp at ha_mem
  | cons b w' ih =>
    by_cases hba : b = a
    · subst hba
      exact ⟨[], w', rfl, fun _ hc => by simp at hc⟩
    · have hind : L.Indep b a := by
        rw [DistAlphabet.indep_iff]
        intro p hpb hpa
        obtain ⟨l, hl⟩ := h p hpa
        rw [projList_cons_mem hpb] at hl
        exact hba (List.cons.inj hl).1
      have h' : ∀ p, p ∈ L.loc a → ∃ l, projList L p w' = a :: l := by
        intro p hpa
        have hpb : p ∉ L.loc b := Set.disjoint_right.1 hind hpa
        obtain ⟨l, hl⟩ := h p hpa
        rw [projList_cons_not_mem hpb] at hl
        exact ⟨l, hl⟩
      have ha_mem' : a ∈ w' := by
        rcases List.mem_cons.1 ha_mem with rfl | hw'
        · exact absurd rfl hba
        · exact hw'
      obtain ⟨u, v, hsplit, hu⟩ := ih h' ha_mem'
      refine ⟨b :: u, v, ?_, ?_⟩
      · rw [hsplit]; rfl
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hcu
        · exact hind
        · exact hu c hcu

private theorem exists_append_of_proj_prefix :
    ∀ {w₁ w₂ : List Act}, (∀ p, projList L p w₁ <+: projList L p w₂) →
      ∃ r, TraceEquiv L (w₁ ++ r) w₂
  | [], w₂, _ => ⟨w₂, Relation.EqvGen.refl _⟩
  | a :: w₁, w₂, h => by
    have hhead : ∀ p, p ∈ L.loc a → ∃ l, projList L p w₂ = a :: l := by
      intro p hpa
      obtain ⟨t, ht⟩ := h p
      rw [projList_cons_mem hpa, List.cons_append] at ht
      exact ⟨projList L p w₁ ++ t, ht.symm⟩
    obtain ⟨u, v, rfl, hu⟩ := split_first_of_proj_prefix hhead
    have hcomm : TraceEquiv L (u ++ a :: v) (a :: (u ++ v)) := by
      have h1 := traceEquiv_append_right v (traceEquiv_comm_list hu)
      simpa only [List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using h1
    have hproj' : ∀ p, projList L p w₁ <+: projList L p (u ++ v) := by
      intro p
      have heq := projList_equiv p hcomm
      have hp := h p
      rw [heq] at hp
      by_cases hpa : p ∈ L.loc a
      · rw [projList_cons_mem hpa, projList_cons_mem hpa] at hp
        exact (List.cons_prefix_cons.1 hp).2
      · rw [projList_cons_not_mem hpa, projList_cons_not_mem hpa] at hp
        exact hp
    obtain ⟨r, hr⟩ := exists_append_of_proj_prefix hproj'
    refine ⟨r, ?_⟩
    have h2 : TraceEquiv L (a :: (w₁ ++ r)) (a :: (u ++ v)) :=
      traceEquiv_append_left [a] hr
    exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ hcomm)

/-- **Cori–Perrin reconstruction theorem**: two finite traces are equal if and only if they have
identical projections onto every process. -/
theorem eq_iff_proj {t₁ t₂ : FinTrace L} :
    t₁ = t₂ ↔ ∀ p : P, proj p t₁ = proj p t₂ := by
  constructor
  · rintro rfl _; rfl
  · refine Quotient.inductionOn₂ t₁ t₂ fun w₁ w₂ h => ?_
    have h' : ∀ p, projList L p w₁ = projList L p w₂ := h
    have hpref : ∀ p, projList L p w₁ <+: projList L p w₂ := fun p =>
      (h' p) ▸ List.prefix_refl _
    obtain ⟨r, hr⟩ := exists_append_of_proj_prefix hpref
    have hr_nil : r = [] := by
      cases r with
      | nil => rfl
      | cons a r' =>
        obtain ⟨p, hp⟩ := L.loc_nonempty a
        have hpeq := projList_equiv p hr
        rw [projList_append, projList_cons_mem hp] at hpeq
        have hlen := congrArg List.length hpeq
        rw [h' p, List.length_append, List.length_cons] at hlen
        omega
    subst hr_nil
    rw [List.append_nil] at hr
    exact Quotient.sound hr

theorem mul_left_cancel {t u v : FinTrace L} (h : t * u = t * v) : u = v := by
  rw [eq_iff_proj] at h ⊢
  intro p
  have hp := h p
  simp only [proj_mul] at hp
  exact List.append_cancel_left hp

theorem mul_right_cancel {t u v : FinTrace L} (h : u * t = v * t) : u = v := by
  rw [eq_iff_proj] at h ⊢
  intro p
  have hp := h p
  simp only [proj_mul] at hp
  exact List.append_cancel_right hp

/-- Trace prefix order: `t₁ ≤ t₂ ↔ ∃ u, t₁ * u = t₂`. -/
instance instPartialOrder : PartialOrder (FinTrace L) where
  le t₁ t₂ := ∃ u : FinTrace L, t₁ * u = t₂
  le_refl t := ⟨1, mul_one t⟩
  le_trans _ _ _ := fun ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u * v, by rw [← mul_assoc, hu, hv]⟩
  le_antisymm t₁ t₂ := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
    have hlen : (t₁ * u).length = t₂.length := congrArg length hu
    have hlen2 : (t₂ * v).length = t₁.length := congrArg length hv
    simp only [length_mul] at hlen hlen2
    have hu0 : u = 1 := eq_one_of_length_eq_zero (by omega)
    rw [hu0, mul_one] at hu
    exact hu

theorem le_iff_exists_mul {t₁ t₂ : FinTrace L} :
    t₁ ≤ t₂ ↔ ∃ u : FinTrace L, t₁ * u = t₂ :=
  Iff.rfl

/-- Characterization of trace prefix order via prefix order on every process projection. -/
theorem le_iff_proj {t₁ t₂ : FinTrace L} :
    t₁ ≤ t₂ ↔ ∀ p : P, proj p t₁ <+: proj p t₂ := by
  constructor
  · rintro ⟨u, rfl⟩ p
    exact ⟨proj p u, (proj_mul p t₁ u).symm⟩
  · refine Quotient.inductionOn₂ t₁ t₂ fun w₁ w₂ h => ?_
    obtain ⟨r, hr⟩ := exists_append_of_proj_prefix h
    exact ⟨ofList r, Quotient.sound hr⟩

theorem one_le (t : FinTrace L) : (1 : FinTrace L) ≤ t :=
  ⟨t, one_mul t⟩

theorem le_mul_right (t u : FinTrace L) : t ≤ t * u :=
  ⟨u, rfl⟩

theorem mul_le_mul_left {t u₁ u₂ : FinTrace L} (h : u₁ ≤ u₂) : t * u₁ ≤ t * u₂ := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r, mul_assoc t u₁ r⟩

theorem length_le_of_le {t₁ t₂ : FinTrace L} (h : t₁ ≤ t₂) : t₁.length ≤ t₂.length := by
  obtain ⟨u, rfl⟩ := h
  simp only [length_mul]
  exact Nat.le_add_right _ _

/-- Action count of `a` in a finite trace `t`. -/
noncomputable def count (a : Act) (t : FinTrace L) : ℕ :=
  let _ := Classical.decEq Act
  Quotient.liftOn t (fun w => w.count a) (fun w₁ w₂ h => by
    obtain ⟨p₀, hp₀⟩ := L.loc_nonempty a
    have hproj := projList_equiv p₀ h
    have hfilter : ∀ w : List Act, (projList L p₀ w).count a = w.count a := by
      intro w
      induction w with
      | nil => rw [projList_nil]
      | cons b w ih =>
        by_cases hba : b = a
        · subst hba
          rw [projList_cons_mem hp₀, List.count_cons_self, List.count_cons_self, ih]
        · by_cases hbp : p₀ ∈ L.loc b
          · rw [projList_cons_mem hbp, List.count_cons_of_ne hba,
              List.count_cons_of_ne hba, ih]
          · rw [projList_cons_not_mem hbp, List.count_cons_of_ne hba, ih]
    rw [← hfilter w₁, ← hfilter w₂, hproj])

@[simp]
theorem count_ofList (a : Act) (w : List Act) [DecidableEq Act] :
    count a (ofList (L := L) w) = w.count a := by
  classical
  change (let _ := Classical.decEq Act; w.count a) = _
  congr!

@[simp]
theorem count_one (a : Act) : count a (1 : FinTrace L) = 0 := by
  classical
  exact count_ofList a []

@[simp]
theorem count_mul (a : Act) (t₁ t₂ : FinTrace L) :
    count a (t₁ * t₂) = count a t₁ + count a t₂ := by
  classical
  refine Quotient.inductionOn₂ t₁ t₂ fun w₁ w₂ => ?_
  change count a (ofList (L := L) (w₁ ++ w₂)) =
    count a (ofList (L := L) w₁) + count a (ofList (L := L) w₂)
  simp only [count_ofList, List.count_append]

@[simp]
theorem count_of_self (a : Act) : count a (of (L := L) a) = 1 := by
  classical
  change count a (ofList (L := L) [a]) = 1
  rw [count_ofList, List.count_singleton_self]

theorem count_of_ne {a b : Act} (h : b ≠ a) : count a (of (L := L) b) = 0 := by
  classical
  change count a (ofList (L := L) [b]) = 0
  rw [count_ofList, List.count_cons_of_ne h, List.count_nil]

/-- Backward causal-past scan on words: returns `(kept, activeProcs)` where `kept` consists of
all events causally preceding some process in `S`, and `activeProcs` is `S` augmented with the
locations of all kept events. -/
noncomputable def viewScan (L : DistAlphabet P Act) (S : Set P) : List Act → List Act × Set P
  | [] => ([], S)
  | a :: w =>
    let res := viewScan L S w
    let _ := Classical.dec (Disjoint (L.loc a) res.2)
    if Disjoint (L.loc a) res.2 then
      res
    else
      (a :: res.1, res.2 ∪ L.loc a)

theorem viewScan_nil (S : Set P) : viewScan L S [] = ([], S) := by
  rfl

theorem viewScan_cons_of_disjoint (S : Set P) (a : Act) (w : List Act)
    (h : Disjoint (L.loc a) (viewScan L S w).2) :
    viewScan L S (a :: w) = viewScan L S w := by
  classical
  change (let _ := Classical.dec (Disjoint (L.loc a) (viewScan L S w).2);
    if Disjoint (L.loc a) (viewScan L S w).2 then viewScan L S w
    else (a :: (viewScan L S w).1, (viewScan L S w).2 ∪ L.loc a)) = _
  exact ite_eq_left_iff.2 fun hn => absurd h hn

theorem viewScan_cons_of_not_disjoint (S : Set P) (a : Act) (w : List Act)
    (h : ¬ Disjoint (L.loc a) (viewScan L S w).2) :
    viewScan L S (a :: w) = (a :: (viewScan L S w).1, (viewScan L S w).2 ∪ L.loc a) := by
  classical
  change (let _ := Classical.dec (Disjoint (L.loc a) (viewScan L S w).2);
    if Disjoint (L.loc a) (viewScan L S w).2 then viewScan L S w
    else (a :: (viewScan L S w).1, (viewScan L S w).2 ∪ L.loc a)) = _
  exact ite_eq_right_iff.2 fun hd => absurd hd h

private theorem viewScan_subset_snd (S : Set P) (w : List Act) :
    S ⊆ (viewScan L S w).2 := by
  induction w with
  | nil => exact Set.Subset.rfl
  | cons a w ih =>
    by_cases h : Disjoint (L.loc a) (viewScan L S w).2
    · rw [viewScan_cons_of_disjoint S a w h]
      exact ih
    · rw [viewScan_cons_of_not_disjoint S a w h]
      exact ih.trans Set.subset_union_left

private theorem viewScan_swap (S : Set P) {w₁ w₂ : List Act} (h : TraceSwap L w₁ w₂) :
    TraceEquiv L (viewScan L S w₁).1 (viewScan L S w₂).1 ∧
    (viewScan L S w₁).2 = (viewScan L S w₂).2 := by
  cases h with
  | @swap u v a b hab =>
    induction u with
    | nil =>
      simp only [List.nil_append]
      set T := (viewScan L S v).2
      set res := (viewScan L S v).1
      by_cases hb : Disjoint (L.loc b) T
      · by_cases ha : Disjoint (L.loc a) T
        · have h1 : viewScan L S (a :: b :: v) = viewScan L S v := by
            rw [viewScan_cons_of_disjoint S a (b :: v)
              (by rw [viewScan_cons_of_disjoint S b v hb]; exact ha),
              viewScan_cons_of_disjoint S b v hb]
          have h2 : viewScan L S (b :: a :: v) = viewScan L S v := by
            rw [viewScan_cons_of_disjoint S b (a :: v)
              (by rw [viewScan_cons_of_disjoint S a v ha]; exact hb),
              viewScan_cons_of_disjoint S a v ha]
          rw [h1, h2]
          exact ⟨Relation.EqvGen.refl _, rfl⟩
        · have hb' : Disjoint (L.loc b) (T ∪ L.loc a) :=
            Set.disjoint_union_right.2 ⟨hb, hab.symm⟩
          have h1 : viewScan L S (a :: b :: v) = (a :: res, T ∪ L.loc a) := by
            rw [viewScan_cons_of_not_disjoint S a (b :: v)
              (by rw [viewScan_cons_of_disjoint S b v hb]; exact ha),
              viewScan_cons_of_disjoint S b v hb]
          have h2 : viewScan L S (b :: a :: v) = (a :: res, T ∪ L.loc a) := by
            rw [viewScan_cons_of_disjoint S b (a :: v)
              (by rw [viewScan_cons_of_not_disjoint S a v ha]; exact hb'),
              viewScan_cons_of_not_disjoint S a v ha]
          rw [h1, h2]
          exact ⟨Relation.EqvGen.refl _, rfl⟩
      · by_cases ha : Disjoint (L.loc a) T
        · have ha' : Disjoint (L.loc a) (T ∪ L.loc b) :=
            Set.disjoint_union_right.2 ⟨ha, hab⟩
          have h1 : viewScan L S (a :: b :: v) = (b :: res, T ∪ L.loc b) := by
            rw [viewScan_cons_of_disjoint S a (b :: v)
              (by rw [viewScan_cons_of_not_disjoint S b v hb]; exact ha'),
              viewScan_cons_of_not_disjoint S b v hb]
          have h2 : viewScan L S (b :: a :: v) = (b :: res, T ∪ L.loc b) := by
            rw [viewScan_cons_of_not_disjoint S b (a :: v)
              (by rw [viewScan_cons_of_disjoint S a v ha]; exact hb),
              viewScan_cons_of_disjoint S a v ha]
          rw [h1, h2]
          exact ⟨Relation.EqvGen.refl _, rfl⟩
        · have ha' : ¬ Disjoint (L.loc a) (T ∪ L.loc b) := fun hd =>
            ha (hd.mono_right Set.subset_union_left)
          have hb' : ¬ Disjoint (L.loc b) (T ∪ L.loc a) := fun hd =>
            hb (hd.mono_right Set.subset_union_left)
          have h1 : viewScan L S (a :: b :: v) = (a :: b :: res, T ∪ L.loc b ∪ L.loc a) := by
            rw [viewScan_cons_of_not_disjoint S a (b :: v)
              (by rw [viewScan_cons_of_not_disjoint S b v hb]; exact ha'),
              viewScan_cons_of_not_disjoint S b v hb]
          have h2 : viewScan L S (b :: a :: v) = (b :: a :: res, T ∪ L.loc a ∪ L.loc b) := by
            rw [viewScan_cons_of_not_disjoint S b (a :: v)
              (by rw [viewScan_cons_of_not_disjoint S a v ha]; exact hb'),
              viewScan_cons_of_not_disjoint S a v ha]
          rw [h1, h2]
          refine ⟨Relation.EqvGen.rel _ _ (TraceSwap.swap [] res hab), ?_⟩
          ext p; simp only [Set.mem_union]; tauto
    | cons c u ih =>
      simp only [List.cons_append]
      by_cases hc : Disjoint (L.loc c) (viewScan L S (u ++ a :: b :: v)).2
      · have hc' : Disjoint (L.loc c) (viewScan L S (u ++ b :: a :: v)).2 := by
          rw [← ih.2]; exact hc
        rw [viewScan_cons_of_disjoint S c _ hc, viewScan_cons_of_disjoint S c _ hc']
        exact ih
      · have hc' : ¬ Disjoint (L.loc c) (viewScan L S (u ++ b :: a :: v)).2 := by
          rw [← ih.2]; exact hc
        rw [viewScan_cons_of_not_disjoint S c _ hc, viewScan_cons_of_not_disjoint S c _ hc']
        exact ⟨traceEquiv_append_left [c] ih.1, congrArg (· ∪ L.loc c) ih.2⟩

private theorem viewScan_equiv (S : Set P) {w₁ w₂ : List Act} (h : TraceEquiv L w₁ w₂) :
    TraceEquiv L (viewScan L S w₁).1 (viewScan L S w₂).1 ∧
    (viewScan L S w₁).2 = (viewScan L S w₂).2 := by
  induction h with
  | rel _ _ hxy => exact viewScan_swap S hxy
  | refl _ => exact ⟨Relation.EqvGen.refl _, rfl⟩
  | symm _ _ _ ih => exact ⟨Relation.EqvGen.symm _ _ ih.1, ih.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨Relation.EqvGen.trans _ _ _ ih₁.1 ih₂.1, ih₁.2.trans ih₂.2⟩

/-- The causal `S`-view `↓^S(t)` of a finite trace `t` (`main.tex:397, 408`). -/
noncomputable def view (S : Set P) (t : FinTrace L) : FinTrace L :=
  Quotient.liftOn t (fun w => ofList (viewScan L S w).1)
    (fun _ _ h => Quotient.sound (viewScan_equiv S h).1)

@[simp]
theorem view_ofList (S : Set P) (w : List Act) :
    view S (ofList (L := L) w) = ofList (viewScan L S w).1 := by
  rfl

@[simp]
theorem view_one (S : Set P) : view S (1 : FinTrace L) = 1 := by
  rfl

private theorem viewScan_mem_subset (S : Set P) :
    ∀ (w : List Act) {x : Act}, x ∈ (viewScan L S w).1 → L.loc x ⊆ (viewScan L S w).2
  | [], _, hx => by simp [viewScan] at hx
  | a :: w, x, hx => by
    by_cases h : Disjoint (L.loc a) (viewScan L S w).2
    · rw [viewScan_cons_of_disjoint S a w h] at hx ⊢
      exact viewScan_mem_subset S w hx
    · rw [viewScan_cons_of_not_disjoint S a w h] at hx ⊢
      rcases List.mem_cons.1 hx with rfl | hxw
      · exact Set.subset_union_right
      · exact (viewScan_mem_subset S w hxw).trans Set.subset_union_left

private theorem traceEquiv_comm_list_left {a : Act} :
    ∀ {u : List Act}, (∀ b ∈ u, L.Indep a b) → TraceEquiv L (a :: u) (u ++ [a])
  | [], _ => Relation.EqvGen.refl _
  | b :: u, h => by
    have hab : L.Indep a b := h b List.mem_cons_self
    have hu : TraceEquiv L (a :: u) (u ++ [a]) :=
      traceEquiv_comm_list_left fun c hc => h c (List.mem_cons_of_mem b hc)
    have h1 : TraceEquiv L (a :: b :: u) (b :: a :: u) :=
      Relation.EqvGen.rel _ _ (TraceSwap.swap [] u hab)
    have h2 : TraceEquiv L (b :: a :: u) (b :: (u ++ [a])) :=
      traceEquiv_append_left [b] hu
    exact Relation.EqvGen.trans _ _ _ h1 h2

private theorem viewScan_split (S : Set P) :
    ∀ w : List Act, ∃ r : List Act,
      TraceEquiv L ((viewScan L S w).1 ++ r) w ∧
      (∀ b ∈ r, Disjoint (L.loc b) S)
  | [] => ⟨[], Relation.EqvGen.refl _, fun _ h => by simp at h⟩
  | a :: w => by
    obtain ⟨r, hr, hdisj⟩ := viewScan_split S w
    by_cases h : Disjoint (L.loc a) (viewScan L S w).2
    · rw [viewScan_cons_of_disjoint S a w h]
      have hcomm : TraceEquiv L (a :: (viewScan L S w).1) ((viewScan L S w).1 ++ [a]) :=
        traceEquiv_comm_list_left fun b hb => h.mono_right (viewScan_mem_subset S w hb)
      have h1 : TraceEquiv L ((viewScan L S w).1 ++ a :: r) (a :: ((viewScan L S w).1 ++ r)) := by
        have h' := traceEquiv_append_right r (Relation.EqvGen.symm _ _ hcomm)
        simpa only [List.append_assoc, List.singleton_append, List.cons_append,
          List.nil_append] using h'
      refine ⟨a :: r, Relation.EqvGen.trans _ _ _ h1 (traceEquiv_append_left [a] hr), ?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hbr
      · exact h.mono_right (viewScan_subset_snd S w)
      · exact hdisj b hbr
    · rw [viewScan_cons_of_not_disjoint S a w h]
      exact ⟨r, traceEquiv_append_left [a] hr, hdisj⟩

private theorem projList_eq_nil_of_disjoint {S : Set P} {p : P} (hp : p ∈ S) :
    ∀ {r : List Act}, (∀ b ∈ r, Disjoint (L.loc b) S) → projList L p r = []
  | [], _ => projList_nil p
  | b :: r', hdisj => by
    have hbp : p ∉ L.loc b := Set.disjoint_right.1 (hdisj b List.mem_cons_self) hp
    rw [projList_cons_not_mem hbp]
    exact projList_eq_nil_of_disjoint hp fun c hc => hdisj c (List.mem_cons_of_mem b hc)

/-- Decomposition `t = t.view S * r` where no action in `r` involves any process in `S`. -/
theorem exists_mul_disjoint_of_view (S : Set P) (t : FinTrace L) :
    ∃ r : FinTrace L, t.view S * r = t ∧ ∀ p ∈ S, proj p r = [] := by
  refine Quotient.inductionOn t fun w => ?_
  obtain ⟨r, hr, hdisj⟩ := viewScan_split S w
  exact ⟨ofList r, Quotient.sound hr, fun p hp => projList_eq_nil_of_disjoint hp hdisj⟩

theorem view_le (S : Set P) (t : FinTrace L) : t.view S ≤ t := by
  obtain ⟨r, hr, _⟩ := exists_mul_disjoint_of_view S t
  exact ⟨r, hr⟩

theorem proj_view_eq {S : Set P} {p : P} (hp : p ∈ S) (t : FinTrace L) :
    proj p (t.view S) = proj p t := by
  obtain ⟨r, hr, hdisj⟩ := exists_mul_disjoint_of_view S t
  calc proj p (t.view S)
      = proj p (t.view S) ++ [] := (List.append_nil _).symm
    _ = proj p (t.view S) ++ proj p r := by rw [hdisj p hp]
    _ = proj p (t.view S * r) := (proj_mul p _ _).symm
    _ = proj p t := by rw [hr]

private theorem viewScan_eq_nil_of_disjoint {S : Set P} :
    ∀ {w : List Act}, (∀ b ∈ w, Disjoint (L.loc b) S) → viewScan L S w = ([], S)
  | [], _ => rfl
  | b :: w, hdisj => by
    have ih := viewScan_eq_nil_of_disjoint fun c hc => hdisj c (List.mem_cons_of_mem b hc)
    have hb : Disjoint (L.loc b) (viewScan L S w).2 := by
      rw [ih]; exact hdisj b List.mem_cons_self
    rw [viewScan_cons_of_disjoint S b w hb, ih]

theorem view_mul_of_disjoint {S : Set P} (t r : FinTrace L)
    (hr : ∀ p ∈ S, proj p r = []) :
    (t * r).view S = t.view S := by
  refine Quotient.inductionOn₂ t r (fun w₁ w₂ h => ?_) hr
  have hdisj : ∀ b ∈ w₂, Disjoint (L.loc b) S := by
    intro b hb
    rw [Set.disjoint_left]
    intro p hpb hpS
    have hmem : b ∈ projList L p w₂ := mem_projList_of_mem hb hpb
    have hnil : projList L p w₂ = [] := h p hpS
    rw [hnil] at hmem
    simp at hmem
  have hscan : viewScan L S w₂ = ([], S) := viewScan_eq_nil_of_disjoint hdisj
  have happ : ∀ u : List Act, viewScan L S (u ++ w₂) = viewScan L S u := by
    intro u
    induction u with
    | nil => exact hscan
    | cons a u ih =>
      rw [List.cons_append]
      by_cases ha : Disjoint (L.loc a) (viewScan L S u).2
      · have ha' : Disjoint (L.loc a) (viewScan L S (u ++ w₂)).2 := by rw [ih]; exact ha
        rw [viewScan_cons_of_disjoint S a _ ha', viewScan_cons_of_disjoint S a u ha, ih]
      · have ha' : ¬ Disjoint (L.loc a) (viewScan L S (u ++ w₂)).2 := by rw [ih]; exact ha
        rw [viewScan_cons_of_not_disjoint S a _ ha', viewScan_cons_of_not_disjoint S a u ha, ih]
  change ofList (viewScan L S (w₁ ++ w₂)).1 = ofList (viewScan L S w₁).1
  rw [happ w₁]

theorem view_view (S : Set P) (t : FinTrace L) :
    (t.view S).view S = t.view S := by
  obtain ⟨r, hr, hdisj⟩ := exists_mul_disjoint_of_view S t
  have h := view_mul_of_disjoint (t.view S) r hdisj
  rw [hr] at h
  exact h.symm

/-- Single dependence edge in a linearization `w : List Act`: index `i < j` with dependent
labels. -/
def WordDepEdge (L : DistAlphabet P Act) (w : List Act) (i j : Fin w.length) : Prop :=
  i < j ∧ L.Dep (w.get i) (w.get j)

private theorem reflTransGen_wordDepEdge_le {w : List Act} {i j : Fin w.length}
    (h : Relation.ReflTransGen (WordDepEdge L w) i j) : i ≤ j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt hstep.1)

/-- The causal partial order on `Fin w.length` induced by a word `w : List Act`. -/
@[instance_reducible]
def wordTraceOrder (L : DistAlphabet P Act) (w : List Act) : PartialOrder (Fin w.length) where
  le := Relation.ReflTransGen (WordDepEdge L w)
  lt i j :=
    Relation.ReflTransGen (WordDepEdge L w) i j ∧ ¬ Relation.ReflTransGen (WordDepEdge L w) j i
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ :=
    le_antisymm (reflTransGen_wordDepEdge_le h₁) (reflTransGen_wordDepEdge_le h₂)

/-- The canonical finite Mazurkiewicz trace `(E, ≤, λ)` induced by a word `w : List Act`, with
event carrier `Fin w.length` and causal order generated by dependent earlier-to-later pairs. -/
def wordTrace (L : DistAlphabet P Act) (w : List Act) : Trace.{u, v, 0} L where
  E := Fin w.length
  partialOrder := wordTraceOrder L w
  label := w.get
  dep_comparable := fun i j hdep => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Or.inl (Relation.ReflTransGen.single ⟨hlt, hdep⟩)
    · exact Or.inl Relation.ReflTransGen.refl
    · exact Or.inr (Relation.ReflTransGen.single ⟨hgt, L.dep_symm hdep⟩)
  covBy_dep := fun i j hcov => by
    have hle : Relation.ReflTransGen (WordDepEdge L w) i j :=
      @CovBy.le _ (wordTraceOrder L w).toPreorder i j hcov
    have hlt : @LT.lt (Fin w.length) (wordTraceOrder L w).toLT i j :=
      @CovBy.lt _ (wordTraceOrder L w).toLT i j hcov
    have hne : i ≠ j := fun h => hlt.2 (h ▸ Relation.ReflTransGen.refl)
    rcases Relation.ReflTransGen.cases_head hle with rfl | ⟨k, hik, hkj⟩
    · exact absurd rfl hne
    · have hik_lt : @LT.lt (Fin w.length) (wordTraceOrder L w).toLT i k :=
        ⟨Relation.ReflTransGen.single hik, fun hki => by
          have h1 : i.val < k.val := hik.1
          have h2 : k.val ≤ i.val := reflTransGen_wordDepEdge_le hki
          omega⟩
      by_cases hkj_eq : k = j
      · subst hkj_eq
        exact hik.2
      · have hkj_lt : @LT.lt (Fin w.length) (wordTraceOrder L w).toLT k j :=
          ⟨hkj, fun hjk => hkj_eq (Fin.ext (le_antisymm (reflTransGen_wordDepEdge_le hkj)
            (reflTransGen_wordDepEdge_le hjk)))⟩
        exact absurd hkj_lt (hcov.2 hik_lt)
  finite_downward := fun _ => Set.toFinite _

/-- Every finite trace `t : FinTrace L` is realized by a finite labeled partial order
`Trace L` via any linearization representative. -/
noncomputable def toTrace (t : FinTrace L) : Trace.{u, v, 0} L :=
  wordTrace L (Quotient.out t)

end FinTrace

end FinTrace

/-! ### Possibly Infinite Plays as Directed Trace Ideals -/

/-- A possibly infinite Mazurkiewicz trace represented by its directed ideal of finite
configurations (prefixes) in `FinTrace L`. -/
@[ext]
structure TraceIdeal {P : Type u} {Act : Type v} (L : DistAlphabet P Act) where
  /-- Membership of a finite trace prefix in the ideal. -/
  mem : Set (FinTrace L)
  /-- The empty trace belongs to every trace ideal. -/
  one_mem : (1 : FinTrace L) ∈ mem
  /-- Downward closure under the trace prefix order. -/
  down_closed : ∀ {t u : FinTrace L}, u ∈ mem → t ≤ u → t ∈ mem
  /-- Directedness: any two finite prefixes admit a common extension in the ideal. -/
  directed : ∀ {t u : FinTrace L}, t ∈ mem → u ∈ mem → ∃ w ∈ mem, t ≤ w ∧ u ≤ w

namespace TraceIdeal

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act}

/-- The principal trace ideal generated by a finite trace `t`. -/
def principal (t : FinTrace L) : TraceIdeal L where
  mem := {u : FinTrace L | u ≤ t}
  one_mem := FinTrace.one_le t
  down_closed hu hle := le_trans hle hu
  directed ht hu := ⟨t, le_rfl (a := t), ht, hu⟩

theorem mem_principal_iff {t u : FinTrace L} :
    u ∈ (principal t).mem ↔ u ≤ t := by
  rfl

theorem self_mem_principal (t : FinTrace L) : t ∈ (principal t).mem := by
  exact le_rfl (a := t)

/-- A trace ideal `T` is finite (principal) iff it has a maximum finite trace. -/
def IsFinite (T : TraceIdeal L) : Prop :=
  ∃ t : FinTrace L, T = principal t

end TraceIdeal

end Papers.arxiv_2410_04420
