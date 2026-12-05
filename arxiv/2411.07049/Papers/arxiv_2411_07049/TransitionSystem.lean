module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shabnam Ghasemirad, Christoph Sprenger, Si
   Liu, Luca Multazzu, David Basin, "Pushing the Limit: Verified Performance-Optimal
   Causally-Consistent Database Transactions", arXiv:2411.07049,
   https://arxiv.org/abs/2411.07049. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.MapHom
public import Cslib.Foundations.Semantics.LTS.Simulation
import Mathlib.Data.Set.Image

/-!
# Labeled Transition Systems and Refinement

Formalization of Section 2.2 (`subsec:lts-refinement`) of Ghasemirad et al.,
"Pushing the Limit: Verified Performance-Optimal Causally-Consistent Database Transactions"
(`arXiv:2411.07049`).

We build directly on `Cslib.LTS` by pairing a labeled transition system with a nonempty set of
initial states and a designated idling (`skip`) event, and establish standard reachability,
invariance, and (invariant-strengthened) refinement theorems.

## Main definitions

* `TransitionSystem`: A labeled transition system (`Cslib.LTS`) equipped with nonempty initial
  states and an idling event `skip`.
* `TransitionSystem.reach`: The set of states reachable from some initial state via `Cslib.LTS.MTr`.
* `TransitionSystem.IsInvariant`: A state predicate containing `reach`.
* `TransitionSystem.Refines`: Direct LTS refinement `E₂ ≼_{r, π} E₁`.
* `TransitionSystem.RefinesWithInv`: Invariant-strengthened LTS refinement.

## Main results

* `TransitionSystem.isInvariant_of_trInv`: Inductive invariance from initial states and `LTS.TrInv`.
* `TransitionSystem.reach_subset_of_refines`: Refinement implies `r '' reach E₂ ⊆ reach E₁`.
* `TransitionSystem.reach_subset_of_refinesWithInv`: Invariant-strengthened refinement implies
  `r '' reach E₂ ⊆ reach E₁`.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

universe u v

/-- A labeled transition system with a nonempty set of initial states and an idling `skip` event,
matching Section 2.2 (`subsec:lts-refinement`) of `arXiv:2411.07049`. -/
structure TransitionSystem (State : Type u) (Event : Type v) where
  /-- The underlying labeled transition system from `Cslib.LTS`. -/
  lts : LTS State Event
  /-- The set of initial states. -/
  init : Set State
  /-- Initial states are nonempty. -/
  init_nonempty : init.Nonempty
  /-- The designated idling event `skip`. -/
  skip : Event
  /-- Every state admits a `skip` self-transition. -/
  tr_skip : ∀ s, lts.Tr s skip s

namespace TransitionSystem

variable {State : Type u} {Event : Type v}
variable {State₁ State₂ : Type*} {Event₁ Event₂ : Type*}

/-- The set of states reachable from some initial state of `ts`. -/
def reach (ts : TransitionSystem State Event) : Set State :=
  { s | ∃ s₀ ∈ ts.init, ts.lts.CanReach s₀ s }

/-- Membership characterization of `TransitionSystem.reach`. -/
theorem mem_reach_iff {ts : TransitionSystem State Event} {s : State} :
    s ∈ ts.reach ↔ ∃ s₀ ∈ ts.init, ts.lts.CanReach s₀ s :=
  Iff.rfl

/-- Every initial state is reachable. -/
theorem init_subset_reach (ts : TransitionSystem State Event) : ts.init ⊆ ts.reach :=
  fun s hs => ⟨s, hs, LTS.CanReach.refl ts.lts s⟩

/-- A reachable state remains reachable after a single transition. -/
theorem reach_step {ts : TransitionSystem State Event} {s s' : State} {e : Event}
    (hs : s ∈ ts.reach) (htr : ts.lts.Tr s e s') : s' ∈ ts.reach := by
  obtain ⟨s₀, h₀, μs, hmtr⟩ := hs
  exact ⟨s₀, h₀, μs ++ [e], hmtr.stepR ts.lts htr⟩

/-- A reachable state remains reachable after a multistep transition. -/
theorem reach_mTr {ts : TransitionSystem State Event} {s s' : State} {μs : List Event}
    (hs : s ∈ ts.reach) (hmtr : ts.lts.MTr s μs s') : s' ∈ ts.reach := by
  obtain ⟨s₀, h₀, μs₀, hmtr₀⟩ := hs
  exact ⟨s₀, h₀, μs₀ ++ μs, hmtr₀.comp ts.lts hmtr⟩

/-- A state predicate `J` is an invariant of `ts` if every reachable state satisfies `J`. -/
def IsInvariant (ts : TransitionSystem State Event) (J : State → Prop) : Prop :=
  ∀ s ∈ ts.reach, J s

/-- Apply an invariant `h : ts.IsInvariant J` to a reachable state `s ∈ ts.reach`. -/
theorem IsInvariant.apply {ts : TransitionSystem State Event} {J : State → Prop}
    (h : ts.IsInvariant J) {s : State} (hs : s ∈ ts.reach) : J s :=
  h s hs

/-- Inductive invariance principle: a predicate holding on initial states and preserved by every
single transition (`Cslib.LTS.TrInv`) is an invariant. -/
theorem isInvariant_of_trInv {ts : TransitionSystem State Event} {J : State → Prop}
    (hinit : ∀ s ∈ ts.init, J s) (htr : ts.lts.TrInv J) : ts.IsInvariant J := by
  intro s ⟨s₀, h₀, μs, hmtr⟩
  exact LTS.mtrInv_of_trInv htr s₀ μs s hmtr (hinit s₀ h₀)

/-- Direct LTS refinement `ts₂ ≼_{r, π} ts₁`: initial states map to initial states and `r` is a
simulation map into `ts₁.lts.mapLabel π`. -/
structure Refines (ts₂ : TransitionSystem State₂ Event₂) (r : State₂ → State₁)
    (π : Event₂ → Event₁) (ts₁ : TransitionSystem State₁ Event₁) : Prop where
  /-- Initial states of `ts₂` map to initial states of `ts₁`. -/
  init_map : ∀ s ∈ ts₂.init, r s ∈ ts₁.init
  /-- Every transition of `ts₂` maps under `(r, π)` to a transition of `ts₁`. -/
  step_map : LTS.IsSimulationMap ts₂.lts (ts₁.lts.mapLabel π) r

/-- Direct refinement guarantees reachability inclusion `r '' ts₂.reach ⊆ ts₁.reach`. -/
theorem reach_subset_of_refines {ts₂ : TransitionSystem State₂ Event₂}
    {ts₁ : TransitionSystem State₁ Event₁} {r : State₂ → State₁} {π : Event₂ → Event₁}
    (href : ts₂.Refines r π ts₁) : r '' ts₂.reach ⊆ ts₁.reach := by
  rintro _ ⟨s, ⟨s₀, h₀, μs, hmtr⟩, rfl⟩
  refine ⟨r s₀, href.init_map s₀ h₀, μs.map π, ?_⟩
  exact (LTS.mapLabel_mTr (lts := ts₁.lts) (f := π)).mp (href.step_map.sim_trace hmtr)

/-- Invariant-strengthened LTS refinement: `J` is an invariant of `ts₂`, initial states map into
initial states, and transitions from `J`-states map under `(r, π)` to transitions of `ts₁`. -/
structure RefinesWithInv (ts₂ : TransitionSystem State₂ Event₂) (J : State₂ → Prop)
    (r : State₂ → State₁) (π : Event₂ → Event₁)
    (ts₁ : TransitionSystem State₁ Event₁) : Prop where
  /-- `J` holds on all initial states of `ts₂`. -/
  inv_init : ∀ s ∈ ts₂.init, J s
  /-- `J` is preserved by all transitions of `ts₂`. -/
  inv_step : ts₂.lts.TrInv J
  /-- Initial states of `ts₂` map to initial states of `ts₁`. -/
  init_map : ∀ s ∈ ts₂.init, r s ∈ ts₁.init
  /-- Transitions from `J`-states map under `(r, π)` to transitions of `ts₁`. -/
  step_map : ∀ s e s', J s → ts₂.lts.Tr s e s' → ts₁.lts.Tr (r s) (π e) (r s')

/-- Invariant-strengthened refinement guarantees `r '' ts₂.reach ⊆ ts₁.reach`. -/
theorem reach_subset_of_refinesWithInv {ts₂ : TransitionSystem State₂ Event₂}
    {ts₁ : TransitionSystem State₁ Event₁} {J : State₂ → Prop}
    {r : State₂ → State₁} {π : Event₂ → Event₁}
    (href : ts₂.RefinesWithInv J r π ts₁) : r '' ts₂.reach ⊆ ts₁.reach := by
  rintro _ ⟨s, ⟨s₀, h₀, μs, hmtr⟩, rfl⟩
  have htr : ∀ {s₁ s₂ μs}, J s₁ → ts₂.lts.MTr s₁ μs s₂ → ts₁.lts.MTr (r s₁) (μs.map π) (r s₂) := by
    intro s₁ s₂ μs hJ hm
    induction hm with
    | refl => exact .refl
    | stepL hstep _ ih =>
      exact .stepL (href.step_map _ _ _ hJ hstep) (ih (href.inv_step _ _ _ hstep hJ))
  exact ⟨r s₀, href.init_map s₀ h₀, μs.map π, htr (href.inv_init s₀ h₀) hmtr⟩

/-- Guard/update refinement constructor matching Section 2.2 (guard strengthening and update
correspondence). -/
theorem refinesWithInv_of_guard_update {ts₂ : TransitionSystem State₂ Event₂}
    {ts₁ : TransitionSystem State₁ Event₁} {J : State₂ → Prop}
    {r : State₂ → State₁} {π : Event₂ → Event₁}
    {G₂ : Event₂ → State₂ → Prop} {U₂ : Event₂ → State₂ → State₂}
    {G₁ : Event₁ → State₁ → Prop} {U₁ : Event₁ → State₁ → State₁}
    (h₂ : ∀ s e s', ts₂.lts.Tr s e s' ↔ G₂ e s ∧ s' = U₂ e s)
    (h₁ : ∀ s e s', ts₁.lts.Tr s e s' ↔ G₁ e s ∧ s' = U₁ e s)
    (hinv_init : ∀ s ∈ ts₂.init, J s)
    (hinv_step : ts₂.lts.TrInv J)
    (hinit : ∀ s ∈ ts₂.init, r s ∈ ts₁.init)
    (hguard : ∀ s e, J s → G₂ e s → G₁ (π e) (r s))
    (hupd : ∀ s e, J s → G₂ e s → r (U₂ e s) = U₁ (π e) (r s)) :
    ts₂.RefinesWithInv J r π ts₁ where
  inv_init := hinv_init
  inv_step := hinv_step
  init_map := hinit
  step_map := fun s e s' hJ hstep => by
    obtain ⟨hg, rfl⟩ := (h₂ s e s').mp hstep
    exact (h₁ (r s) (π e) (r (U₂ e s))).mpr ⟨hguard s e hJ hg, hupd s e hJ hg⟩

end TransitionSystem

end Papers.arxiv_2411_07049
