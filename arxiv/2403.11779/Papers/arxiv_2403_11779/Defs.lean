module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard Memmi, "Home Spaces and Invariants
   to Analyze Parameterized Petri Nets", arXiv:2403.11779, https://arxiv.org/abs/2403.11779.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.Group.Support
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Defs

/-!
# Core Definitions for Parameterized Petri Nets, Semiflows, and Home Spaces

This module provides the foundational definitions and basic semantic API for the formalization
of Gerard Memmi, *"Home Spaces and Invariants to Analyze Parameterized Petri Nets"*
(`arXiv:2403.11779`), covering Sections 2–5 (`main.tex`).

## Main definitions

- Transition-system reachability and home spaces built on `Cslib.LTS`:
  `ReachabilitySet`, `BackReachabilitySet`, `IsHomeSpace`, `IsWellStructuredHomeSpace`,
  `IsHomeState`, `IsSink`, `MutuallyReachable`, `IsSCC`, `IsSinkSCC`,
  `IsStronglyConnectedOn`, `TransDom`, `TransIm`, `IsLiveTransition`, `AppearsInLRG`.
- Petri nets and their semantics as deterministic `Cslib.LTS`:
  `PetriNet`, `PetriNet.IsEnabled`, `PetriNet.fire`, `PetriNet.toLTS`, `PetriNet.IsLiveNet`.
- Semiflows, supports, boundedness, generating sets, minimality, and extremums:
  `PetriNet.IsSemiflow`, `PetriNet.IsPosSemiflow`, `PetriNet.IsSubSemiflow`,
  `posSupport`, `negSupport`, `PetriNet.IsBoundedPlace`, `PetriNet.IsStructurallyBoundedPlace`,
  `PetriNet.IsStructurallyBoundedNet`, `semiflowHomeSpace`, `PetriNet.IsGeneratingSetOver`,
  `PetriNet.IsMinimalSupport`, `PetriNet.IsMinimalSemiflow`, `PetriNet.semiflowIntersection`,
  `semiflowRatio`, `PetriNet.semiflowRatios`, `PetriNet.maxSemiflowSupport`.
-/

public section

namespace Papers.arxiv_2403_11779

universe u v

/-! ### Transition Systems, Reachability, Home Spaces, and Liveness -/

section LTSDefs

variable {State : Type u} {Label : Type v}

/-- Transitivity of `Cslib.LTS.CanReach`. -/
theorem canReach_trans {lts : Cslib.LTS State Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.CanReach s₁ s₂) (h₂ : lts.CanReach s₂ s₃) : lts.CanReach s₁ s₃ := by
  rcases h₁ with ⟨μs₁, h₁⟩
  rcases h₂ with ⟨μs₂, h₂⟩
  exact ⟨μs₁ ++ μs₂, h₁.comp lts h₂⟩

/-- A single transition step implies reachability. -/
theorem canReach_of_tr {lts : Cslib.LTS State Label} {s₁ s₂ : State} {μ : Label}
    (h : lts.Tr s₁ μ s₂) : lts.CanReach s₁ s₂ :=
  ⟨[μ], Cslib.LTS.MTr.single lts h⟩

/-- Extending a reachable state by a single transition step. -/
theorem canReach_stepR {lts : Cslib.LTS State Label} {s₁ s₂ s₃ : State} {μ : Label}
    (h₁ : lts.CanReach s₁ s₂) (h₂ : lts.Tr s₂ μ s₃) : lts.CanReach s₁ s₃ :=
  canReach_trans h₁ (canReach_of_tr h₂)

/-- Prepending a single transition step to a reachability witness. -/
theorem canReach_stepL {lts : Cslib.LTS State Label} {s₁ s₂ s₃ : State} {μ : Label}
    (h₁ : lts.Tr s₁ μ s₂) (h₂ : lts.CanReach s₂ s₃) : lts.CanReach s₁ s₃ :=
  canReach_trans (canReach_of_tr h₁) h₂

/-- Reachability set `RS(M, A)` from a set of initial states `A` (`main.tex:323`). -/
def ReachabilitySet (lts : Cslib.LTS State Label) (init : Set State) : Set State :=
  { q | ∃ a ∈ init, lts.CanReach a q }

/-- Membership characterization for `ReachabilitySet`. -/
theorem mem_reachabilitySet_iff {lts : Cslib.LTS State Label} {init : Set State} {q : State} :
    q ∈ ReachabilitySet lts init ↔ ∃ a ∈ init, lts.CanReach a q :=
  Iff.rfl

/-- Membership characterization for `ReachabilitySet` from a singleton initial state. -/
@[simp]
theorem mem_reachabilitySet_singleton_iff {lts : Cslib.LTS State Label} {q₀ q : State} :
    q ∈ ReachabilitySet lts {q₀} ↔ lts.CanReach q₀ q := by
  simp only [mem_reachabilitySet_iff, Set.mem_singleton_iff, exists_eq_left]

/-- Every initial state lies in its own reachability set. -/
theorem subset_reachabilitySet (lts : Cslib.LTS State Label) (init : Set State) :
    init ⊆ ReachabilitySet lts init :=
  fun a ha => ⟨a, ha, Cslib.LTS.CanReach.refl lts a⟩

/-- Reachability sets are monotone in the initial set. -/
@[gcongr]
theorem reachabilitySet_mono {lts : Cslib.LTS State Label} {A B : Set State} (h : A ⊆ B) :
    ReachabilitySet lts A ⊆ ReachabilitySet lts B :=
  fun _ ⟨a, ha, hr⟩ => ⟨a, h ha, hr⟩

/-- Reachability sets distribute over binary unions. -/
theorem reachabilitySet_union (lts : Cslib.LTS State Label) (A B : Set State) :
    ReachabilitySet lts (A ∪ B) = ReachabilitySet lts A ∪ ReachabilitySet lts B := by
  ext q
  simp only [mem_reachabilitySet_iff, Set.mem_union]
  constructor
  · rintro ⟨a, ha | ha, hr⟩
    · exact Or.inl ⟨a, ha, hr⟩
    · exact Or.inr ⟨a, ha, hr⟩
  · rintro (⟨a, ha, hr⟩ | ⟨a, ha, hr⟩)
    · exact ⟨a, Or.inl ha, hr⟩
    · exact ⟨a, Or.inr ha, hr⟩

/-- Reachability sets are closed under forward reachability. -/
theorem reachabilitySet_closed_of_canReach {lts : Cslib.LTS State Label} {init : Set State}
    {q₁ q₂ : State} (hq₁ : q₁ ∈ ReachabilitySet lts init) (hr : lts.CanReach q₁ q₂) :
    q₂ ∈ ReachabilitySet lts init := by
  rcases hq₁ with ⟨a, ha, hq₁⟩
  exact ⟨a, ha, canReach_trans hq₁ hr⟩

/-- Reachability sets are closed under single transition steps. -/
theorem reachabilitySet_closed_of_tr {lts : Cslib.LTS State Label} {init : Set State}
    {q₁ q₂ : State} {μ : Label} (hq₁ : q₁ ∈ ReachabilitySet lts init) (htr : lts.Tr q₁ μ q₂) :
    q₂ ∈ ReachabilitySet lts init :=
  reachabilitySet_closed_of_canReach hq₁ (canReach_of_tr htr)

/-- Backward reachability set `RS⁻¹(M, S)` of states from which `S` can be reached
(`main.tex:716`). -/
def BackReachabilitySet (lts : Cslib.LTS State Label) (target : Set State) : Set State :=
  { q | ∃ h ∈ target, lts.CanReach q h }

/-- Membership characterization for `BackReachabilitySet`. -/
theorem mem_backReachabilitySet_iff {lts : Cslib.LTS State Label} {target : Set State}
    {q : State} :
    q ∈ BackReachabilitySet lts target ↔ ∃ h ∈ target, lts.CanReach q h :=
  Iff.rfl

/-- An `init`-home space (`main.tex:709-712`, Definition `\label{def: homespace}`):
`init` is nonempty and every state reachable from `init` can reach some state in `hs`. -/
def IsHomeSpace (lts : Cslib.LTS State Label) (init hs : Set State) : Prop :=
  init.Nonempty ∧ ∀ q ∈ ReachabilitySet lts init, ∃ h ∈ hs, lts.CanReach q h

/-- Characterization of `IsHomeSpace`. -/
theorem isHomeSpace_iff {lts : Cslib.LTS State Label} {init hs : Set State} :
    IsHomeSpace lts init hs ↔
      init.Nonempty ∧ ∀ q ∈ ReachabilitySet lts init, ∃ h ∈ hs, lts.CanReach q h :=
  Iff.rfl

/-- Characterization of `IsHomeSpace` for a singleton initial state `{q₀}`. -/
theorem isHomeSpace_singleton_iff {lts : Cslib.LTS State Label} {q₀ : State} {hs : Set State} :
    IsHomeSpace lts {q₀} hs ↔ ∀ q, lts.CanReach q₀ q → ∃ h ∈ hs, lts.CanReach q h := by
  simp only [isHomeSpace_iff, Set.singleton_nonempty, true_and, mem_reachabilitySet_singleton_iff]

/-- A well-structured home space (`main.tex:713-715`): every state in the state space can reach
an element of `hs`. -/
def IsWellStructuredHomeSpace (lts : Cslib.LTS State Label) (hs : Set State) : Prop :=
  ∀ q : State, ∃ h ∈ hs, lts.CanReach q h

/-- Characterization of `IsWellStructuredHomeSpace`. -/
theorem isWellStructuredHomeSpace_iff {lts : Cslib.LTS State Label} {hs : Set State} :
    IsWellStructuredHomeSpace lts hs ↔ ∀ q : State, ∃ h ∈ hs, lts.CanReach q h :=
  Iff.rfl

/-- A home state (`main.tex:726-730`, Definition `\label{def: home state}`):
`s` is a home state iff `{s}` is an `{s}`-home space. -/
def IsHomeState (lts : Cslib.LTS State Label) (s : State) : Prop :=
  IsHomeSpace lts {s} {s}

/-- Characterization of `IsHomeState`: every state reachable from `s` can return to `s`. -/
theorem isHomeState_iff {lts : Cslib.LTS State Label} {s : State} :
    IsHomeState lts s ↔ ∀ q, lts.CanReach s q → lts.CanReach q s := by
  simp only [IsHomeState, isHomeSpace_singleton_iff, Set.mem_singleton_iff, exists_eq_left]

/-- A sink state (`main.tex:756`) has no outgoing transition (`Cslib.LTS.IsTerminal`). -/
abbrev IsSink (lts : Cslib.LTS State Label) (q : State) : Prop :=
  lts.IsTerminal q

/-- A sink state can only reach itself. -/
theorem eq_of_isSink_of_canReach {lts : Cslib.LTS State Label} {q q' : State}
    (hsink : IsSink lts q) (h : lts.CanReach q q') : q' = q := by
  rcases h with ⟨μs, hm⟩
  cases hm with
  | refl => rfl
  | stepL htr _ => exact False.elim (hsink _ _ htr)

/-- Mutual reachability between two states. -/
def MutuallyReachable (lts : Cslib.LTS State Label) (u v : State) : Prop :=
  lts.CanReach u v ∧ lts.CanReach v u

/-- Characterization of `MutuallyReachable`. -/
theorem mutuallyReachable_iff {lts : Cslib.LTS State Label} {u v : State} :
    MutuallyReachable lts u v ↔ lts.CanReach u v ∧ lts.CanReach v u :=
  Iff.rfl

/-- A strongly connected component (SCC) of the reachability graph `RG(M, init)`:
a nonempty equivalence class of `MutuallyReachable` inside `ReachabilitySet lts init`. -/
def IsSCC (lts : Cslib.LTS State Label) (init C : Set State) : Prop :=
  C.Nonempty ∧ C ⊆ ReachabilitySet lts init ∧
    ∃ u ∈ C, C = { v ∈ ReachabilitySet lts init | MutuallyReachable lts u v }

/-- Characterization of `IsSCC`. -/
theorem isSCC_iff {lts : Cslib.LTS State Label} {init C : Set State} :
    IsSCC lts init C ↔
      C.Nonempty ∧ C ⊆ ReachabilitySet lts init ∧
        ∃ u ∈ C, C = { v ∈ ReachabilitySet lts init | MutuallyReachable lts u v } :=
  Iff.rfl

/-- A sink (terminal) strongly connected component of `RG(M, init)`: an SCC closed under all
outgoing transitions (`main.tex:759`). -/
def IsSinkSCC (lts : Cslib.LTS State Label) (init C : Set State) : Prop :=
  IsSCC lts init C ∧ ∀ u ∈ C, ∀ μ v, lts.Tr u μ v → v ∈ C

/-- Characterization of `IsSinkSCC`. -/
theorem isSinkSCC_iff {lts : Cslib.LTS State Label} {init C : Set State} :
    IsSinkSCC lts init C ↔
      IsSCC lts init C ∧ ∀ u ∈ C, ∀ μ v, lts.Tr u μ v → v ∈ C :=
  Iff.rfl

/-- A sink SCC is closed under multi-step reachability. -/
theorem isSinkSCC_closed_of_canReach {lts : Cslib.LTS State Label} {init C : Set State}
    (hC : IsSinkSCC lts init C) {u v : State} (hu : u ∈ C) (hr : lts.CanReach u v) : v ∈ C := by
  rcases hr with ⟨μs, hm⟩
  induction hm with
  | refl => exact hu
  | stepL htr _ ih => exact ih (hC.2 _ hu _ _ htr)

/-- A set of states is strongly connected if every pair of its elements is mutually reachable. -/
def IsStronglyConnectedOn (lts : Cslib.LTS State Label) (S : Set State) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, lts.CanReach u v

/-- Characterization of `IsStronglyConnectedOn`. -/
theorem isStronglyConnectedOn_iff {lts : Cslib.LTS State Label} {S : Set State} :
    IsStronglyConnectedOn lts S ↔ ∀ u ∈ S, ∀ v ∈ S, lts.CanReach u v :=
  Iff.rfl

/-- Reachability inside `lts.generatedBy q₀` coincides with reachability in `lts`. -/
theorem canReach_generatedBy_iff {lts : Cslib.LTS State Label} {q₀ : State}
    (u v : { s : State // lts.CanReach q₀ s }) :
    (lts.generatedBy q₀).CanReach u v ↔ lts.CanReach u.1 v.1 := by
  constructor
  · rintro ⟨μs, hm⟩
    refine ⟨μs, ?_⟩
    induction hm with
    | refl => exact Cslib.LTS.MTr.refl
    | stepL htr _ ih => exact Cslib.LTS.MTr.stepL htr.2.2 ih
  · rintro ⟨μs, hm⟩
    have hgen : ∀ {s₁ s₂ : State} {μs : List Label}, lts.MTr s₁ μs s₂ →
        ∀ (hs₁ : lts.CanReach q₀ s₁) (hs₂ : lts.CanReach q₀ s₂),
        (lts.generatedBy q₀).MTr ⟨s₁, hs₁⟩ μs ⟨s₂, hs₂⟩ := by
      intro s₁ s₂ μs h
      induction h with
      | refl => intro hs₁ _; exact Cslib.LTS.MTr.refl
      | @stepL a μ b μs' c htr _ ih =>
        intro hs₁ hs₂
        have hb : lts.CanReach q₀ b := canReach_stepR hs₁ htr
        exact Cslib.LTS.MTr.stepL ⟨hs₁, hb, htr⟩ (ih hb hs₂)
    exact ⟨μs, hgen hm u.2 v.2⟩

/-- Domain `Dom(t)` of a transition label `t`: states from which `t` is enabled (`main.tex:781`). -/
def TransDom (lts : Cslib.LTS State Label) (t : Label) : Set State :=
  { q | lts.HasOutLabel q t }

/-- Membership characterization for `TransDom`. -/
theorem mem_transDom_iff {lts : Cslib.LTS State Label} {t : Label} {q : State} :
    q ∈ TransDom lts t ↔ ∃ q', lts.Tr q t q' :=
  Iff.rfl

/-- Image `Im(t)` of a transition label `t`: states reachable by firing `t` (`main.tex:781`). -/
def TransIm (lts : Cslib.LTS State Label) (t : Label) : Set State :=
  { q' | ∃ q, lts.Tr q t q' }

/-- Membership characterization for `TransIm`. -/
theorem mem_transIm_iff {lts : Cslib.LTS State Label} {t : Label} {q' : State} :
    q' ∈ TransIm lts t ↔ ∃ q, lts.Tr q t q' :=
  Iff.rfl

/-- Liveness of a transition `t` from a nonempty initial set `init` (`main.tex:783`):
from every reachable state, `t` can eventually be enabled. -/
def IsLiveTransition (lts : Cslib.LTS State Label) (init : Set State) (t : Label) : Prop :=
  init.Nonempty ∧ ∀ q ∈ ReachabilitySet lts init, ∃ q₁ q₂, lts.CanReach q q₁ ∧ lts.Tr q₁ t q₂

/-- Characterization of `IsLiveTransition`. -/
theorem isLiveTransition_iff {lts : Cslib.LTS State Label} {init : Set State} {t : Label} :
    IsLiveTransition lts init t ↔
      init.Nonempty ∧
        ∀ q ∈ ReachabilitySet lts init, ∃ q₁ q₂, lts.CanReach q q₁ ∧ lts.Tr q₁ t q₂ :=
  Iff.rfl

/-- A transition label `t` appears as an edge label in the labeled reachability graph
`LRG(M, q₀)` (`main.tex:798`). -/
def AppearsInLRG (lts : Cslib.LTS State Label) (q₀ : State) (t : Label) : Prop :=
  ∃ q₁ ∈ ReachabilitySet lts {q₀}, ∃ q₂, lts.Tr q₁ t q₂

/-- Characterization of `AppearsInLRG`. -/
theorem appearsInLRG_iff {lts : Cslib.LTS State Label} {q₀ : State} {t : Label} :
    AppearsInLRG lts q₀ t ↔ ∃ q₁ ∈ ReachabilitySet lts {q₀}, ∃ q₂, lts.Tr q₁ t q₂ :=
  Iff.rfl

end LTSDefs

/-! ### Petri Nets and Their LTS Semantics -/

/-- A Petri net `PN = ⟨P, T, Pre, Post⟩` (`main.tex:315-318`) with places `P`, transitions `T`,
and pre/post incidence weight functions `pre, post : P → T → ℕ`. -/
@[ext]
structure PetriNet (P : Type u) (T : Type v) where
  /-- Input arc weights `Pre(p, t)`. -/
  pre : P → T → ℕ
  /-- Output arc weights `Post(p, t)`. -/
  post : P → T → ℕ

namespace PetriNet

variable {P : Type u} {T : Type v}

/-- Transition `t` is enabled at marking `q` iff every place has at least `pre p t` tokens. -/
def IsEnabled (pn : PetriNet P T) (q : P → ℕ) (t : T) : Prop :=
  ∀ p : P, pn.pre p t ≤ q p

/-- Characterization of `PetriNet.IsEnabled`. -/
theorem isEnabled_iff (pn : PetriNet P T) (q : P → ℕ) (t : T) :
    pn.IsEnabled q t ↔ ∀ p : P, pn.pre p t ≤ q p :=
  Iff.rfl

/-- Resulting marking after firing transition `t` at marking `q`. -/
def fire (pn : PetriNet P T) (q : P → ℕ) (t : T) : P → ℕ :=
  fun p => q p - pn.pre p t + pn.post p t

/-- Evaluation of `PetriNet.fire` at a place `p`. -/
theorem fire_apply (pn : PetriNet P T) (q : P → ℕ) (t : T) (p : P) :
    pn.fire q t p = q p - pn.pre p t + pn.post p t := by
  rfl

/-- The labeled transition system induced by a Petri net on markings `P → ℕ` (`main.tex:321`). -/
def toLTS (pn : PetriNet P T) : Cslib.LTS (P → ℕ) T where
  Tr q t q' := pn.IsEnabled q t ∧ ∀ p : P, q' p + pn.pre p t = q p + pn.post p t

/-- Transition relation characterization for `PetriNet.toLTS`. -/
theorem toLTS_tr_iff (pn : PetriNet P T) (q : P → ℕ) (t : T) (q' : P → ℕ) :
    pn.toLTS.Tr q t q' ↔ pn.IsEnabled q t ∧ ∀ p : P, q' p + pn.pre p t = q p + pn.post p t :=
  Iff.rfl

/-- Transition relation characterization via `PetriNet.fire`. -/
theorem toLTS_tr_iff_fire (pn : PetriNet P T) (q : P → ℕ) (t : T) (q' : P → ℕ) :
    pn.toLTS.Tr q t q' ↔ pn.IsEnabled q t ∧ q' = pn.fire q t := by
  constructor
  · rintro ⟨hen, heq⟩
    refine ⟨hen, funext fun p => ?_⟩
    have hpre := hen p
    have hp := heq p
    simp only [fire_apply]
    omega
  · rintro ⟨hen, rfl⟩
    refine ⟨hen, fun p => ?_⟩
    have hpre := hen p
    simp only [fire_apply]
    omega

/-- Firing an enabled transition produces a valid LTS step. -/
theorem toLTS_tr_fire {pn : PetriNet P T} {q : P → ℕ} {t : T} (hen : pn.IsEnabled q t) :
    pn.toLTS.Tr q t (pn.fire q t) :=
  (pn.toLTS_tr_iff_fire q t (pn.fire q t)).mpr ⟨hen, rfl⟩

/-- `HasOutLabel` in `pn.toLTS` coincides with `PetriNet.IsEnabled`. -/
theorem toLTS_hasOutLabel_iff (pn : PetriNet P T) (q : P → ℕ) (t : T) :
    pn.toLTS.HasOutLabel q t ↔ pn.IsEnabled q t := by
  constructor
  · rintro ⟨q', htr⟩
    exact htr.1
  · intro hen
    exact ⟨pn.fire q t, pn.toLTS_tr_fire hen⟩

/-- `TransDom pn.toLTS t` coincides with `{ q | pn.IsEnabled q t }`. -/
theorem transDom_toLTS_eq (pn : PetriNet P T) (t : T) :
    TransDom pn.toLTS t = { q | pn.IsEnabled q t } := by
  ext q
  exact pn.toLTS_hasOutLabel_iff q t

/-- Every Petri net transition system is deterministic. -/
instance toLTS_deterministic (pn : PetriNet P T) : pn.toLTS.Deterministic where
  deterministic q t q₁ q₂ h₁ h₂ := by
    rw [pn.toLTS_tr_iff_fire] at h₁ h₂
    exact h₁.2.trans h₂.2.symm

/-- Monotonicity of Petri net transitions: adding tokens preserves firing. -/
theorem toLTS_tr_add {pn : PetriNet P T} {q q' r : P → ℕ} {t : T}
    (htr : pn.toLTS.Tr q t q') : pn.toLTS.Tr (q + r) t (q' + r) := by
  refine ⟨fun p => le_trans (htr.1 p) (Nat.le_add_right _ _), fun p => ?_⟩
  have hp := htr.2 p
  simp only [Pi.add_apply]
  omega

/-- Monotonicity of multi-step Petri net executions. -/
theorem toLTS_mTr_add {pn : PetriNet P T} {q q' r : P → ℕ} {μs : List T}
    (hm : pn.toLTS.MTr q μs q') : pn.toLTS.MTr (q + r) μs (q' + r) := by
  induction hm with
  | refl => exact Cslib.LTS.MTr.refl
  | stepL htr _ ih => exact Cslib.LTS.MTr.stepL (toLTS_tr_add htr) ih

/-- Monotonicity of Petri net reachability. -/
theorem toLTS_canReach_add {pn : PetriNet P T} {q q' r : P → ℕ}
    (hr : pn.toLTS.CanReach q q') : pn.toLTS.CanReach (q + r) (q' + r) := by
  rcases hr with ⟨μs, hm⟩
  exact ⟨μs, toLTS_mTr_add hm⟩

/-- A Petri net is live from initial marking `q₀` iff every transition is live from `{q₀}`. -/
def IsLiveNet (pn : PetriNet P T) (q₀ : P → ℕ) : Prop :=
  ∀ t : T, IsLiveTransition pn.toLTS {q₀} t

/-- Characterization of `PetriNet.IsLiveNet`. -/
theorem isLiveNet_iff (pn : PetriNet P T) (q₀ : P → ℕ) :
    pn.IsLiveNet q₀ ↔ ∀ t : T, IsLiveTransition pn.toLTS {q₀} t :=
  Iff.rfl

/-- A place `p` is bounded from initial marking `q₀` iff its token count has a uniform upper bound
over all reachable markings. -/
def IsBoundedPlace (pn : PetriNet P T) (q₀ : P → ℕ) (p : P) : Prop :=
  ∃ B : ℕ, ∀ q ∈ ReachabilitySet pn.toLTS {q₀}, q p ≤ B

/-- Characterization of `PetriNet.IsBoundedPlace`. -/
theorem isBoundedPlace_iff (pn : PetriNet P T) (q₀ : P → ℕ) (p : P) :
    pn.IsBoundedPlace q₀ p ↔ ∃ B : ℕ, ∀ q ∈ ReachabilitySet pn.toLTS {q₀}, q p ≤ B :=
  Iff.rfl

/-- A place `p` is structurally bounded iff it is bounded from every initial marking
(`main.tex:392`). -/
def IsStructurallyBoundedPlace (pn : PetriNet P T) (p : P) : Prop :=
  ∀ q₀ : P → ℕ, pn.IsBoundedPlace q₀ p

/-- Characterization of `PetriNet.IsStructurallyBoundedPlace`. -/
theorem isStructurallyBoundedPlace_iff (pn : PetriNet P T) (p : P) :
    pn.IsStructurallyBoundedPlace p ↔ ∀ q₀ : P → ℕ, pn.IsBoundedPlace q₀ p :=
  Iff.rfl

/-- A Petri net is structurally bounded iff every place is structurally bounded (`main.tex:399`). -/
def IsStructurallyBoundedNet (pn : PetriNet P T) : Prop :=
  ∀ p : P, pn.IsStructurallyBoundedPlace p

/-- Characterization of `PetriNet.IsStructurallyBoundedNet`. -/
theorem isStructurallyBoundedNet_iff (pn : PetriNet P T) :
    pn.IsStructurallyBoundedNet ↔ ∀ p : P, pn.IsStructurallyBoundedPlace p :=
  Iff.rfl

end PetriNet

/-! ### Semiflows, Supports, Generating Sets, Minimality, and Extremums -/

section SemiflowDefs

variable {P : Type u} {T : Type v}

/-- Positive support `‖f‖₊ = {p ∈ P | f(p) > 0}` of an integer vector `f` (`main.tex:364`). -/
def posSupport (f : P → ℤ) : Set P :=
  { p | 0 < f p }

/-- Negative support `‖f‖₋ = {p ∈ P | f(p) < 0}` of an integer vector `f` (`main.tex:366`). -/
def negSupport (f : P → ℤ) : Set P :=
  { p | f p < 0 }

/-- Membership characterization for `posSupport`. -/
@[simp]
theorem mem_posSupport_iff {f : P → ℤ} {p : P} : p ∈ posSupport f ↔ 0 < f p :=
  Iff.rfl

/-- Membership characterization for `negSupport`. -/
@[simp]
theorem mem_negSupport_iff {f : P → ℤ} {p : P} : p ∈ negSupport f ↔ f p < 0 :=
  Iff.rfl

/-- The support of an integer vector is the union of its negative and positive supports
(`main.tex:368`). -/
theorem support_eq_negSupport_union_posSupport (f : P → ℤ) :
    Function.support f = negSupport f ∪ posSupport f := by
  ext p
  simp only [Function.mem_support, Set.mem_union, mem_negSupport_iff, mem_posSupport_iff]
  omega

/-- The positive and negative supports of an integer vector are disjoint. -/
theorem disjoint_posSupport_negSupport (f : P → ℤ) : Disjoint (posSupport f) (negSupport f) := by
  rw [Set.disjoint_left]
  intro p hp hn
  simp only [mem_posSupport_iff, mem_negSupport_iff] at hp hn
  omega

variable [Fintype P]

/-- An integer semiflow `f ∈ ℱ` (`main.tex:332-342`, Eq. `\label{eq:inv-semiflow}`):
`fᵀ Post(·, t) = fᵀ Pre(·, t)` for every transition `t ∈ T`. -/
def PetriNet.IsSemiflow (pn : PetriNet P T) (f : P → ℤ) : Prop :=
  ∀ t : T, dotProduct f (fun p => (pn.post p t : ℤ)) = dotProduct f (fun p => (pn.pre p t : ℤ))

/-- Characterization of `PetriNet.IsSemiflow`. -/
theorem PetriNet.isSemiflow_iff (pn : PetriNet P T) (f : P → ℤ) :
    pn.IsSemiflow f ↔
      ∀ t : T,
        dotProduct f (fun p => (pn.post p t : ℤ)) = dotProduct f (fun p => (pn.pre p t : ℤ)) :=
  Iff.rfl

/-- A non-negative semiflow `f ∈ ℱ⁺` (`main.tex:341`):
`fᵀ Post(·, t) = fᵀ Pre(·, t)` for every transition `t ∈ T`, with coefficients in `ℕ`. -/
def PetriNet.IsPosSemiflow (pn : PetriNet P T) (f : P → ℕ) : Prop :=
  ∀ t : T, dotProduct f (fun p => pn.post p t) = dotProduct f (fun p => pn.pre p t)

/-- Characterization of `PetriNet.IsPosSemiflow`. -/
theorem PetriNet.isPosSemiflow_iff (pn : PetriNet P T) (f : P → ℕ) :
    pn.IsPosSemiflow f ↔
      ∀ t : T, dotProduct f (fun p => pn.post p t) = dotProduct f (fun p => pn.pre p t) :=
  Iff.rfl

/-- A non-negative sub-semiflow weight function (`main.tex:391`,
Property `\label{prop: boundedness-alg}`):
`fᵀ Post(·, t) ≤ fᵀ Pre(·, t)` for every transition `t ∈ T`. -/
def PetriNet.IsSubSemiflow (pn : PetriNet P T) (f : P → ℕ) : Prop :=
  ∀ t : T, dotProduct f (fun p => pn.post p t) ≤ dotProduct f (fun p => pn.pre p t)

/-- Characterization of `PetriNet.IsSubSemiflow`. -/
theorem PetriNet.isSubSemiflow_iff (pn : PetriNet P T) (f : P → ℕ) :
    pn.IsSubSemiflow f ↔
      ∀ t : T, dotProduct f (fun p => pn.post p t) ≤ dotProduct f (fun p => pn.pre p t) :=
  Iff.rfl

/-- Every non-negative semiflow is a sub-semiflow. -/
theorem PetriNet.IsPosSemiflow.isSubSemiflow {pn : PetriNet P T} {f : P → ℕ}
    (hf : pn.IsPosSemiflow f) : pn.IsSubSemiflow f :=
  fun t => le_of_eq (hf t)

/-- A `ℕ`-valued vector is in `ℱ⁺` iff its coercion to `ℤ` is in `ℱ`. -/
theorem PetriNet.isPosSemiflow_iff_int (pn : PetriNet P T) (f : P → ℕ) :
    pn.IsPosSemiflow f ↔ pn.IsSemiflow (fun p => (f p : ℤ)) := by
  constructor <;> intro hf t
  · have h := congrArg (Int.ofNat) (hf t)
    simpa [dotProduct] using h
  · have h := hf t
    simp only [dotProduct] at h ⊢
    exact_mod_cast h

/-- Zero is a non-negative semiflow. -/
theorem PetriNet.isPosSemiflow_zero (pn : PetriNet P T) : pn.IsPosSemiflow 0 := by
  intro t
  simp [dotProduct]

/-- The sum of two non-negative semiflows is a non-negative semiflow. -/
theorem PetriNet.IsPosSemiflow.add {pn : PetriNet P T} {f g : P → ℕ}
    (hf : pn.IsPosSemiflow f) (hg : pn.IsPosSemiflow g) : pn.IsPosSemiflow (f + g) := by
  intro t
  simp only [add_dotProduct, hf t, hg t]

/-- A natural scalar multiple of a non-negative semiflow is a non-negative semiflow. -/
theorem PetriNet.IsPosSemiflow.smul {pn : PetriNet P T} {f : P → ℕ} (k : ℕ)
    (hf : pn.IsPosSemiflow f) : pn.IsPosSemiflow (k • f) := by
  intro t
  simp only [smul_dotProduct, hf t]

/-- A finite sum of non-negative semiflows is a non-negative semiflow. -/
theorem PetriNet.isPosSemiflow_sum {ι : Type*} (pn : PetriNet P T) (s : Finset ι)
    (f : ι → P → ℕ) (hf : ∀ i ∈ s, pn.IsPosSemiflow (f i)) :
    pn.IsPosSemiflow (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pn.isPosSemiflow_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Difference `f - g` of two non-negative semiflows with `g ≤ f` is a non-negative semiflow. -/
theorem PetriNet.IsPosSemiflow.sub {pn : PetriNet P T} {f g : P → ℕ}
    (hf : pn.IsPosSemiflow f) (hg : pn.IsPosSemiflow g) (hfg : g ≤ f) :
    pn.IsPosSemiflow (f - g) := by
  intro t
  have h1 : (f - g) + g = f := funext fun p => Nat.sub_add_cancel (hfg p)
  have h2 : dotProduct (f - g) (fun p => pn.post p t) + dotProduct g (fun p => pn.post p t) =
      dotProduct f (fun p => pn.post p t) := by
    rw [← add_dotProduct, h1]
  have h3 : dotProduct (f - g) (fun p => pn.pre p t) + dotProduct g (fun p => pn.pre p t) =
      dotProduct f (fun p => pn.pre p t) := by
    rw [← add_dotProduct, h1]
  have hft := hf t
  have hgt := hg t
  omega

/-- Fundamental invariant equation (`main.tex:345-349`, Eq. `\label{eq:inv}`) for `f ∈ ℱ`:
`fᵀ q = fᵀ q₀` for every reachable marking `q ∈ RS(PN, {q₀})`. -/
theorem PetriNet.IsSemiflow.dotProduct_eq {pn : PetriNet P T} {f : P → ℤ}
    (hf : pn.IsSemiflow f) {q₀ q : P → ℕ} (hq : q ∈ ReachabilitySet pn.toLTS {q₀}) :
    dotProduct f (fun p => (q p : ℤ)) = dotProduct f (fun p => (q₀ p : ℤ)) := by
  rw [mem_reachabilitySet_singleton_iff] at hq
  rcases hq with ⟨μs, hm⟩
  have hinv : pn.toLTS.TrInv (fun m => dotProduct f (fun p => (m p : ℤ)) =
      dotProduct f (fun p => (q₀ p : ℤ))) := by
    intro s₁ t s₂ htr hs₁
    have hstep : dotProduct f (fun p => (s₂ p : ℤ)) + dotProduct f (fun p => (pn.pre p t : ℤ)) =
        dotProduct f (fun p => (s₁ p : ℤ)) + dotProduct f (fun p => (pn.post p t : ℤ)) := by
      simp only [dotProduct, ← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp := htr.2 p
      congr 1
      exact_mod_cast hp
    rw [hf t] at hstep
    omega
  exact Cslib.LTS.mtrInv_of_trInv hinv q₀ μs q hm rfl

/-- Fundamental invariant equation (`main.tex:345-349`, Eq. `\label{eq:inv}`) for `f ∈ ℱ⁺`:
`fᵀ q = fᵀ q₀` for every reachable marking `q ∈ RS(PN, {q₀})`. -/
theorem PetriNet.IsPosSemiflow.dotProduct_eq {pn : PetriNet P T} {f : P → ℕ}
    (hf : pn.IsPosSemiflow f) {q₀ q : P → ℕ} (hq : q ∈ ReachabilitySet pn.toLTS {q₀}) :
    dotProduct f q = dotProduct f q₀ := by
  have hint := ((pn.isPosSemiflow_iff_int f).mp hf).dotProduct_eq hq
  simp only [dotProduct] at hint ⊢
  exact_mod_cast hint

/-- Semiflow home space `HS(f, q₀) = {q ∈ Q | fᵀ q = fᵀ q₀}` (`main.tex:601,805`)
defined for a rational weight vector `f : P → ℚ` so scaling and linear combinations over `ℚ`
are closed. -/
def semiflowHomeSpace (f : P → ℚ) (q₀ : P → ℕ) : Set (P → ℕ) :=
  { q | dotProduct f (fun p => (q p : ℚ)) = dotProduct f (fun p => (q₀ p : ℚ)) }

/-- Membership characterization for `semiflowHomeSpace`. -/
theorem mem_semiflowHomeSpace_iff {f : P → ℚ} {q₀ q : P → ℕ} :
    q ∈ semiflowHomeSpace f q₀ ↔
      dotProduct f (fun p => (q p : ℚ)) = dotProduct f (fun p => (q₀ p : ℚ)) :=
  Iff.rfl

/-- Membership characterization for `semiflowHomeSpace` of a `ℕ`-valued vector. -/
theorem mem_semiflowHomeSpace_nat_iff {f : P → ℕ} {q₀ q : P → ℕ} :
    q ∈ semiflowHomeSpace (fun p => (f p : ℚ)) q₀ ↔ dotProduct f q = dotProduct f q₀ := by
  simp only [mem_semiflowHomeSpace_iff, dotProduct]
  constructor <;> intro h
  · exact_mod_cast h
  · exact_mod_cast h

/-- Membership characterization for `semiflowHomeSpace` of a `ℤ`-valued vector. -/
theorem mem_semiflowHomeSpace_int_iff {f : P → ℤ} {q₀ q : P → ℕ} :
    q ∈ semiflowHomeSpace (fun p => (f p : ℚ)) q₀ ↔
      dotProduct f (fun p => (q p : ℤ)) = dotProduct f (fun p => (q₀ p : ℤ)) := by
  simp only [mem_semiflowHomeSpace_iff, dotProduct]
  constructor <;> intro h
  · exact_mod_cast h
  · exact_mod_cast h

/-- Generating set of `ℱ⁺` over a coefficient semiring `S` (typically `ℕ`, `ℚ≥0`, or `ℚ`)
(`main.tex:458-462`, Definition `\label{def: FG}`). -/
def PetriNet.IsGeneratingSetOver (pn : PetriNet P T) (S : Type*) [Semiring S]
    (G : Set (P → ℕ)) : Prop :=
  (∀ g ∈ G, pn.IsPosSemiflow g) ∧
    ∀ f, pn.IsPosSemiflow f →
      ∃ (s : Finset (P → ℕ)) (α : (P → ℕ) → S),
        (↑s : Set (P → ℕ)) ⊆ G ∧ ∀ p : P, (f p : S) = ∑ g ∈ s, α g * (g p : S)

/-- Characterization of `PetriNet.IsGeneratingSetOver`. -/
theorem PetriNet.isGeneratingSetOver_iff (pn : PetriNet P T) (S : Type*) [Semiring S]
    (G : Set (P → ℕ)) :
    pn.IsGeneratingSetOver S G ↔
      (∀ g ∈ G, pn.IsPosSemiflow g) ∧
        ∀ f, pn.IsPosSemiflow f →
          ∃ (s : Finset (P → ℕ)) (α : (P → ℕ) → S),
            (↑s : Set (P → ℕ)) ⊆ G ∧ ∀ p : P, (f p : S) = ∑ g ∈ s, α g * (g p : S) :=
  Iff.rfl

/-- Minimal support of a positive semiflow with respect to strict set inclusion
(`main.tex:498-501`). -/
def PetriNet.IsMinimalSupport (pn : PetriNet P T) (I : Set P) : Prop :=
  (∃ f, pn.IsPosSemiflow f ∧ Function.support f = I) ∧
    I.Nonempty ∧
    ∀ g, pn.IsPosSemiflow g → g ≠ 0 → ¬ (Function.support g ⊂ I)

/-- Characterization of `PetriNet.IsMinimalSupport`. -/
theorem PetriNet.isMinimalSupport_iff (pn : PetriNet P T) (I : Set P) :
    pn.IsMinimalSupport I ↔
      (∃ f, pn.IsPosSemiflow f ∧ Function.support f = I) ∧
        I.Nonempty ∧
        ∀ g, pn.IsPosSemiflow g → g ≠ 0 → ¬ (Function.support g ⊂ I) :=
  Iff.rfl

/-- Minimal non-null positive semiflow with respect to the componentwise partial order on `ℕ^P`
(`main.tex:503-505`). -/
def PetriNet.IsMinimalSemiflow (pn : PetriNet P T) (f : P → ℕ) : Prop :=
  pn.IsPosSemiflow f ∧ f ≠ 0 ∧ ∀ g, pn.IsPosSemiflow g → g ≠ 0 → g ≤ f → g = f

/-- Characterization of `PetriNet.IsMinimalSemiflow`. -/
theorem PetriNet.isMinimalSemiflow_iff (pn : PetriNet P T) (f : P → ℕ) :
    pn.IsMinimalSemiflow f ↔
      pn.IsPosSemiflow f ∧ f ≠ 0 ∧ ∀ g, pn.IsPosSemiflow g → g ≠ 0 → g ≤ f → g = f :=
  Iff.rfl

/-- Extremum `ι = ⋂_{f ∈ ℱ⁺} HS(f, q₀)` (`main.tex:601`). -/
def PetriNet.semiflowIntersection (pn : PetriNet P T) (q₀ : P → ℕ) : Set (P → ℕ) :=
  ⋂ (f : P → ℕ) (_ : pn.IsPosSemiflow f), semiflowHomeSpace (fun p => (f p : ℚ)) q₀

/-- Membership characterization for `PetriNet.semiflowIntersection`. -/
theorem PetriNet.mem_semiflowIntersection_iff {pn : PetriNet P T} {q₀ q : P → ℕ} :
    q ∈ pn.semiflowIntersection q₀ ↔
      ∀ f, pn.IsPosSemiflow f → dotProduct f q = dotProduct f q₀ := by
  simp only [semiflowIntersection, Set.mem_iInter, mem_semiflowHomeSpace_nat_iff]

/-- Rational upper-bound ratio `(fᵀ q₀) / f(p)` for a semiflow `f` and place `p`
(`main.tex:396,604`). -/
@[expose] def semiflowRatio (f q₀ : P → ℕ) (p : P) : ℚ :=
  ((dotProduct f q₀ : ℕ) : ℚ) / (f p : ℚ)

/-- When a semiflow has unit weight `f(p) = 1`, its bound ratio equals `fᵀ q₀`. -/
theorem semiflowRatio_of_eq_one {f q₀ : P → ℕ} {p : P} (h : f p = 1) :
    semiflowRatio f q₀ p = ((dotProduct f q₀ : ℕ) : ℚ) := by
  simp [semiflowRatio, h]

/-- The set of all semiflow bound ratios `{ (fᵀ q₀) / f(p) | f ∈ ℱ⁺, f(p) ≠ 0 }`
(`main.tex:408,604`). -/
def PetriNet.semiflowRatios (pn : PetriNet P T) (p : P) (q₀ : P → ℕ) : Set ℚ :=
  { r | ∃ f, pn.IsPosSemiflow f ∧ f p ≠ 0 ∧ r = semiflowRatio f q₀ p }

/-- Membership characterization for `PetriNet.semiflowRatios`. -/
theorem PetriNet.mem_semiflowRatios_iff {pn : PetriNet P T} {p : P} {q₀ : P → ℕ} {r : ℚ} :
    r ∈ pn.semiflowRatios p q₀ ↔
      ∃ f, pn.IsPosSemiflow f ∧ f p ≠ 0 ∧ r = semiflowRatio f q₀ p :=
  Iff.rfl

/-- Extremum `ρ = ⋃_{f ∈ ℱ⁺} ‖f‖`: the largest support of any positive semiflow
(`main.tex:605,623`). -/
def PetriNet.maxSemiflowSupport (pn : PetriNet P T) : Set P :=
  ⋃ (f : P → ℕ) (_ : pn.IsPosSemiflow f), Function.support f

/-- Membership characterization for `PetriNet.maxSemiflowSupport`. -/
theorem PetriNet.mem_maxSemiflowSupport_iff {pn : PetriNet P T} {p : P} :
    p ∈ pn.maxSemiflowSupport ↔ ∃ f, pn.IsPosSemiflow f ∧ f p ≠ 0 := by
  simp only [maxSemiflowSupport, Set.mem_iUnion, Function.mem_support, exists_prop]

end SemiflowDefs

end Papers.arxiv_2403_11779
