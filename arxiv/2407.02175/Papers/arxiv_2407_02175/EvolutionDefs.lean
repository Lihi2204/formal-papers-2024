module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Giordano, "Interaction spaces:
   towards a universal mathematical theory of complex systems", arXiv:2407.02175 (v1),
   https://arxiv.org/abs/2407.02175. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2407_02175.Defs

/-!
# Interaction Run Data, Evolution Systems, and Interaction Spaces

This module formalizes Subsections 3.4-3.6 of Paolo Giordano's *Interaction spaces: towards a
universal mathematical theory of complex systems* (`arXiv:2407.02175v1`):

1. Start-arrival event pairs $(t_{\mathrm{s}}, t_{\mathrm{a}})$ and data $\mathcal{D}_i =
   (t_i^{\mathrm{s}}, t_i^{\mathrm{o}}, \mathcal{N}_i)$ to run an interaction $i \in I$.
2. First arrival times $t^1(t)$, active patient interaction sets $I_p(t)$, neighborhood history
   maps $\mathrm{n}_p x$ and $\mathrm{n}_p x_s$, and systems of evolution equations
   $\mathcal{EE} = (\Delta, f, \Omega, \mathcal{F}, P)$.
3. Complete interaction spaces $\mathfrak{I} = (\mathcal{EI}, \mathcal{SA}, \mathcal{D},
   \mathcal{EE})$.

## Main declarations

- `Papers.arxiv_2407_02175.IsStartArrivalEvent`,
  `Papers.arxiv_2407_02175.InteractionRunData`
- `Papers.arxiv_2407_02175.firstArrival`,
  `Papers.arxiv_2407_02175.activePatientInteractions`,
  `Papers.arxiv_2407_02175.InPatientNeighDomain`,
  `Papers.arxiv_2407_02175.neighState`,
  `Papers.arxiv_2407_02175.restrictedNeighState`
- `Papers.arxiv_2407_02175.EvolutionSystem`,
  `Papers.arxiv_2407_02175.InteractionSpace`

## Source correspondence

- `IS.tex`, Def. `\label{def:dataInt}` (lines 1252-1294)
- `IS.tex`, Def. `\label{def:EE}` (lines 1379-1431)
- `IS.tex`, Def. 3.12 (`\label{subsec:Interaction-spaces}`, lines 1551-1564)

## Formalization notes

In `IS.tex`, lines 1275-1277 write $t_t^{\mathrm{s}}(t)$ as a typographical slip for
$t_i^{\mathrm{s}}(t)$ in condition `(SA)`; `InteractionRunData.start_le_arrival` formalizes
$t_i^{\mathrm{s}}(t) \le t_i^{\mathrm{a}}(t)$. For the parenthetical remark in `IS.tex` lines
1388-1393 regarding whether $t^1$ is a clock function, see `Papers/arxiv_2407_02175/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_02175

universe u v uS uR uΩ

/-! ### Start-arrival events and data to run an interaction -/

/-- A pair $(t_{\mathrm{s}}, t_{\mathrm{a}})$ of time instants in $[t_{\mathrm{st}},
t_{\mathrm{end}}]$ forms start-arrival events at $t$ for starting clock $t^{\mathrm{s}}$ and
ongoing clock $t^{\mathrm{o}}$ when $t_{\mathrm{s}} = t^{\mathrm{s}}(t) = t \le t_{\mathrm{a}} =
t^{\mathrm{a}}(t) < +\infty$. -/
def IsStartArrivalEvent {tst : ℝ} {tend : EReal}
    (ts τo : TimePoint tst tend → EReal) (t tSubS tSubA : TimePoint tst tend) : Prop :=
  ts t = (t.1 : EReal) ∧ tSubS = t ∧ tSubS.1 ≤ tSubA.1 ∧ arrivalTime τo t = (tSubA.1 : EReal)

@[simp]
theorem isStartArrivalEvent_iff {tst : ℝ} {tend : EReal}
    {ts τo : TimePoint tst tend → EReal} {t tSubS tSubA : TimePoint tst tend} :
    IsStartArrivalEvent ts τo t tSubS tSubA ↔
      ts t = (t.1 : EReal) ∧ tSubS = t ∧ tSubS.1 ≤ tSubA.1 ∧
        arrivalTime τo t = (tSubA.1 : EReal) := by
  rfl

/-- Data $\mathcal{D}_i = (t_i^{\mathrm{s}}, t_i^{\mathrm{o}}, \mathcal{N}_i)$ to run an
interaction $i \in I$, satisfying the clock-function `(CF)`, start-arrival `(SA)`, cause-effect
`(CE)`, and neighborhood `(NE)` axioms. -/
structure InteractionRunData {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (i : EI.Ix) where
  /-- Starting-times clock function $t_i^{\mathrm{s}}$. -/
  startClock : EI.Time → EReal
  /-- Ongoing-times clock function $t_i^{\mathrm{o}}$. -/
  ongoingClock : EI.Time → EReal
  /-- Time-dependent neighborhood $\mathcal{N}_i(t) \subseteq E$ of interaction $i$. -/
  neighborhood : EI.Time → Set EI.Entity
  /-- `(CF)` $t_i^{\mathrm{s}}$ is a clock function. -/
  isClock_start : IsClockFunction EI.tst EI.tend startClock
  /-- `(CF)` $t_i^{\mathrm{o}}$ is a clock function. -/
  isClock_ongoing : IsClockFunction EI.tst EI.tend ongoingClock
  /-- `(SA)` Whenever $i$ starts at $t$ ($t_i^{\mathrm{s}}(t) = t$), its propagator does not arrive
  before $t$: $t_i^{\mathrm{s}}(t) \le t_i^{\mathrm{a}}(t)$. -/
  start_le_arrival : ∀ t : EI.Time,
    startClock t = (t.1 : EReal) → startClock t ≤ arrivalTime ongoingClock t
  /-- `(CE)` At any start-arrival pair $(t_{\mathrm{s}}, t_{\mathrm{a}})$, at least one agent and
  the propagator are active at $t_{\mathrm{s}}$, and both the propagator and patient are active at
  $t_{\mathrm{a}}$. -/
  cause_effect : ∀ t tSubS tSubA : EI.Time,
    IsStartArrivalEvent startClock ongoingClock t tSubS tSubA →
      (∃ a ∈ i.1.agents, S.activation i a tSubS ≠ 0) ∧
        S.activation i i.1.propagator tSubS ≠ 0 ∧
        S.activation i i.1.propagator tSubA ≠ 0 ∧
        S.activation i i.1.patient tSubA ≠ 0
  /-- `(NE)` Every entity of $i$ active for $i$ at time $t$ lies in $\mathcal{N}_i(t)$. -/
  active_subset_neighborhood : ∀ t : EI.Time, S.activeEntitiesOf i t ⊆ neighborhood t
  /-- `(NE)` Every entity in $\mathcal{N}_i(t)$ is active for some interaction at time $t$. -/
  neighborhood_subset_active : ∀ t : EI.Time, neighborhood t ⊆ S.activeEntities t

/-- Arrival-time function $t_i^{\mathrm{a}}$ of interaction $i$ induced by `D.ongoingClock`. -/
noncomputable def InteractionRunData.arrivalClock {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {i : EI.Ix} (D : InteractionRunData S i) :
    EI.Time → EReal :=
  arrivalTime D.ongoingClock

@[simp]
theorem InteractionRunData.arrivalClock_apply {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {i : EI.Ix} (D : InteractionRunData S i) (t : EI.Time) :
    D.arrivalClock t = arrivalTime D.ongoingClock t := by
  rfl

/-! ### Evolution equations and interaction spaces -/

/-- First arrival time $t^1(t) := \inf \{t_i^{\mathrm{a}}(t) \mid i \in I,\, t_i^{\mathrm{s}}(t) =
t\}$ among all interactions starting at time $t$. -/
noncomputable def firstArrival {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (t : EI.Time) : EReal :=
  sInf {y : EReal | ∃ i : EI.Ix, (D i).startClock t = (t.1 : EReal) ∧ y = (D i).arrivalClock t}

theorem firstArrival_def {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i) (t : EI.Time) :
    firstArrival D t = sInf {y : EReal |
      ∃ i : EI.Ix, (D i).startClock t = (t.1 : EReal) ∧ y = (D i).arrivalClock t} := by
  rfl

/-- The set $I_p(t) = \{i \in I \mid t^1(t) \le t_i^{\mathrm{a}}(t) \le t^1(t) + \Delta,\;
\mathrm{pa}(i) = p\}$ of interactions acting on patient $p$ whose arrival lies in
$[t^1(t), t^1(t) + \Delta]$. -/
def activePatientInteractions {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (Δ : EReal) (p : EI.Entity) (t : EI.Time) : Set EI.Ix :=
  {i : EI.Ix |
    firstArrival D t ≤ (D i).arrivalClock t ∧
      (D i).arrivalClock t ≤ firstArrival D t + Δ ∧
      i.1.patient = p}

@[simp]
theorem mem_activePatientInteractions_iff {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    {Δ : EReal} {p : EI.Entity} {t : EI.Time} {i : EI.Ix} :
    i ∈ activePatientInteractions D Δ p t ↔
      firstArrival D t ≤ (D i).arrivalClock t ∧
        (D i).arrivalClock t ≤ firstArrival D t + Δ ∧
        i.1.patient = p := by
  rfl

/-- Partial state-history type assigning to each $(\tau, \varepsilon) \in [t_{\mathrm{st}},
t_{\mathrm{end}}] \times E$ an optional full state in $\bar{S}_\varepsilon$ (`some` on the active
neighborhood history domain and `none` outside). -/
abbrev PartialHistory {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) : Type (max u v uS uR) :=
  EI.Time → ∀ ε : EI.Entity, Option (EntityFullState EI S.ProperState S.Resource ε)

/-- Domain predicate of the neighborhood state $\mathrm{n}_p x$ up to present time $u$: holds at
$(\tau, \varepsilon)$ when there exist $t' \le u$ and $i \in I$ with $\mathrm{pa}(i) = p$,
$t' = t_i^{\mathrm{a}}(t')$, $\varepsilon \in \mathcal{N}_i(t')$, and $\tau \in [t', u]$. -/
def InPatientNeighDomain {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (p : EI.Entity) (u τ : EI.Time) (ε : EI.Entity) : Prop :=
  ∃ t' : EI.Time, t'.1 ≤ u.1 ∧
    ∃ i : EI.Ix, i.1.patient = p ∧ (t'.1 : EReal) = (D i).arrivalClock t' ∧
      ε ∈ (D i).neighborhood t' ∧ t'.1 ≤ τ.1 ∧ τ.1 ≤ u.1

theorem inPatientNeighDomain_iff_of_le {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    {p : EI.Entity} {u τ : EI.Time} {ε : EI.Entity} (hτu : τ.1 ≤ u.1) :
    InPatientNeighDomain D p u τ ε ↔
      ∃ t' : EI.Time, ∃ i : EI.Ix, i.1.patient = p ∧
        (t'.1 : EReal) = (D i).arrivalClock t' ∧ ε ∈ (D i).neighborhood t' ∧ t'.1 ≤ τ.1 := by
  constructor
  · rintro ⟨t', _, i, hp, harr, hmem, ht'τ, _⟩
    exact ⟨t', i, hp, harr, hmem, ht'τ⟩
  · rintro ⟨t', i, hp, harr, hmem, ht'τ⟩
    exact ⟨t', ht'τ.trans hτu, i, hp, harr, hmem, ht'τ, hτu⟩

/-- Neighborhood state function $\mathrm{n}_p x$ evaluated at horizon $u \in [t_{\mathrm{st}},
t_{\mathrm{end}}]$. -/
noncomputable def neighState {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (p : EI.Entity) (u : EI.Time) : PartialHistory S :=
  fun τ ε ↦ by
    classical
    exact if InPatientNeighDomain D p u τ ε then some (S.state ε τ) else none

@[simp]
theorem neighState_apply_of_mem {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    {p : EI.Entity} {u τ : EI.Time} {ε : EI.Entity}
    (h : InPatientNeighDomain D p u τ ε) :
    neighState D p u τ ε = some (S.state ε τ) := by
  simp [neighState, h]

@[simp]
theorem neighState_apply_of_not_mem {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    {p : EI.Entity} {u τ : EI.Time} {ε : EI.Entity}
    (h : ¬ InPatientNeighDomain D p u τ ε) :
    neighState D p u τ ε = none := by
  simp [neighState, h]

/-- Restricted neighborhood state $\mathrm{n}_p x_s : \tau \in [t^1(t), s] \mapsto
\mathrm{n}_p x(\tau, -)$ appearing in the evolution equation `(EE)`. -/
noncomputable def restrictedNeighState {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i)
    (p : EI.Entity) (t s : EI.Time) : PartialHistory S :=
  fun τ ε ↦ by
    classical
    exact if firstArrival D t ≤ (τ.1 : EReal) ∧ τ.1 ≤ s.1 ∧ InPatientNeighDomain D p s τ ε
      then some (S.state ε τ) else none

@[simp]
theorem restrictedNeighState_apply_of_mem {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    {p : EI.Entity} {t s τ : EI.Time} {ε : EI.Entity}
    (h1 : firstArrival D t ≤ (τ.1 : EReal)) (h2 : τ.1 ≤ s.1)
    (h3 : InPatientNeighDomain D p s τ ε) :
    restrictedNeighState D p t s τ ε = some (S.state ε τ) := by
  dsimp only [restrictedNeighState]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨h1, h2, h3⟩)

theorem restrictedNeighState_apply_of_not_mem {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {D : ∀ i : EI.Ix, InteractionRunData S i}
    {p : EI.Entity} {t s τ : EI.Time} {ε : EI.Entity}
    (h : ¬ (firstArrival D t ≤ (τ.1 : EReal) ∧ τ.1 ≤ s.1 ∧ InPatientNeighDomain D p s τ ε)) :
    restrictedNeighState D p t s τ ε = none := by
  dsimp only [restrictedNeighState]
  split_ifs
  rfl

/-- A system $\mathcal{EE} = (\Delta, f, \Omega, \mathcal{F}, P)$ for the evolution equations of
$\mathcal{EI}$, $\mathcal{S}$, and $(\mathcal{D}_i)_{i \in I}$. -/
structure EvolutionSystem {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} (D : ∀ i : EI.Ix, InteractionRunData S i) where
  /-- Evolution duration $\Delta \in \mathbb{R}_{\ge 0} \cup \{+\infty\}$. -/
  delta : EReal
  /-- Non-negativity $\Delta \ge 0$. -/
  delta_nonneg : 0 ≤ delta
  /-- Sample space $\Omega_p$ for the stochastic evolution of each entity $p \in E$. -/
  SampleSpace : EI.Entity → Type uΩ
  /-- Measurable-space structure $\mathcal{F}_p$ on $\Omega_p$. -/
  [measurableSampleSpace : ∀ p, MeasurableSpace (SampleSpace p)]
  /-- Probability measure $P_p$ on $(\Omega_p, \mathcal{F}_p)$. -/
  prob : ∀ p, MeasureTheory.Measure (SampleSpace p)
  /-- Each $P_p$ is a probability measure. -/
  [isProbabilityMeasure : ∀ p, MeasureTheory.IsProbabilityMeasure (prob p)]
  /-- Transition function $f_p(\omega, s, \mathrm{n}_p x_s) \in \bar{S}_p$ for each $p \in E$. -/
  transition : ∀ p : EI.Entity,
    SampleSpace p → EI.Time → PartialHistory S → EntityFullState EI S.ProperState S.Resource p
  /-- Measurability of the proper-state component $\omega \mapsto f_p(\omega, s,
  \mathrm{n}_p x_s)_3 : \Omega_p \to S_p$ for all $t, s \in [t_{\mathrm{st}}, t_{\mathrm{end}}]$. -/
  measurable_transition_proper : ∀ (p : EI.Entity) (t s : EI.Time),
    Measurable (fun ω ↦ (transition p ω s (restrictedNeighState D p t s)).proper)
  /-- `(EE)` For each patient $p \in E$, there exists a sample outcome $\omega \in \Omega_p$
  governing $x_p(s) = f_p(\omega, s, \mathrm{n}_p x_s)$ whenever $t^1(t) < +\infty$,
  $I_p(t) \ne \emptyset$, and $t^1(t) \le s \le t^1(t) + \Delta \le t_{\mathrm{end}}$. -/
  evolution_eq : ∀ p : EI.Entity, ∃ ω : SampleSpace p, ∀ (t s : EI.Time),
    firstArrival D t < ⊤ →
    (activePatientInteractions D delta p t).Nonempty →
    firstArrival D t ≤ (s.1 : EReal) →
    (s.1 : EReal) ≤ firstArrival D t + delta →
    firstArrival D t + delta ≤ EI.tend →
      S.state p s = transition p ω s (restrictedNeighState D p t s)

attribute [scoped instance] EvolutionSystem.measurableSampleSpace
attribute [scoped instance] EvolutionSystem.isProbabilityMeasure

/-- An interaction space $\mathfrak{I} = (\mathcal{EI}, \mathcal{SA}, \mathcal{D}, \mathcal{EE})$
combining a system of entities and interactions, a system of states and activations, data to run
each interaction, and a system of evolution equations. -/
structure InteractionSpace where
  /-- Underlying system of entities and interactions $\mathcal{EI}$. -/
  entities : EntityInteractionSystem.{u, v}
  /-- Underlying system of states and activations $\mathcal{SA}$. -/
  states : StateSystem.{u, v, uS, uR} entities
  /-- Data $\mathcal{D}_i$ to run each interaction $i \in I$. -/
  runData : ∀ i : entities.Ix, InteractionRunData states i
  /-- System of evolution equations $\mathcal{EE}$. -/
  evolution : EvolutionSystem.{u, v, uS, uR, uΩ} runData

end Papers.arxiv_2407_02175
