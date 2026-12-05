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

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.MetricSpace.Basic

/-!
# Entities, States, Event Sets, and Clock Functions

This module formalizes the first three foundational layers of interaction spaces in Paolo
Giordano's *Interaction spaces: towards a universal mathematical theory of complex systems*
(`arXiv:2407.02175v1`, Subsections 3.1-3.3 and the arrival-time map of Subsection 3.4):

1. Time intervals $[t_{\mathrm{st}}, t_{\mathrm{end}}]$ with $t_{\mathrm{st}} < t_{\mathrm{end}}
   \le +\infty$, interpreted in $\mathbb{R}$ as $[t_{\mathrm{st}}, t_{\mathrm{end}}]$ when
   $t_{\mathrm{end}} < +\infty$ and $[t_{\mathrm{st}}, +\infty)$ when $t_{\mathrm{end}} = +\infty$.
2. Systems of entities and interactions $\mathcal{EI} = (E, t_{\mathrm{st}}, t_{\mathrm{end}},
   \mathcal{T}, I)$.
3. Systems of states and activations $\mathcal{S} = (S, \mathfrak{S}, R, x)$ together with the
   notion of zero resources $Z_i \subseteq R_i$.
4. Discrete/continuous sets of time events $T$, clock functions $\tau$, and canonical arrival-time
   maps $t^{\mathrm{a}}$.

## Main declarations

- `Papers.arxiv_2407_02175.timeInterval`, `Papers.arxiv_2407_02175.TimePoint`
- `Papers.arxiv_2407_02175.Interaction`, `Papers.arxiv_2407_02175.EntityInteractionSystem`
- `Papers.arxiv_2407_02175.EntityFullState`, `Papers.arxiv_2407_02175.StateSystem`,
  `Papers.arxiv_2407_02175.StateSystem.HasZeroResources`
- `Papers.arxiv_2407_02175.IsEventDecomposition`,
  `Papers.arxiv_2407_02175.IsDiscrContEventSet`,
  `Papers.arxiv_2407_02175.clockOfEvents`, `Papers.arxiv_2407_02175.IsClockFunction`,
  `Papers.arxiv_2407_02175.arrivalTime`

## Source correspondence

- `IS.tex`, Def. `\label{def:EntitiesAndInteractions}` and Rem. 3.2(a,d) (lines 1009-1058)
- `IS.tex`, Def. `\label{def:stateSpacesActivation}` and Rem. 3.4(b) (lines 1078-1136)
- `IS.tex`, Def. `\label{def:setOftimeEvents}` and Rem. 3.6(a,c) (lines 1162-1210)
- `IS.tex`, Def. `\label{def:dataInt}` arrival-time map (lines 1262-1272)

## Formalization Notes

In `IS.tex`, line 1289 writes $E_t := \{e \in E_i \mid \exists i \in I : \mathrm{ac}_i^e(t) \ne
0\}$ with a typographical subscript $E_i$ in place of $E$; `StateSystem.activeEntities` formalizes
the intended global set $\{e \in E \mid \exists j \in I,\, \mathrm{ac}_j^e(t) \ne 0\}$.
-/

public section

namespace Papers.arxiv_2407_02175

universe u v uS uR

/-! ### Time intervals and extended-real codomains -/

/-- The real time domain $[t_{\mathrm{st}}, t_{\mathrm{end}}]$ associated to a start time
$t_{\mathrm{st}} \in \mathbb{R}$ and end time $t_{\mathrm{end}} \in \mathbb{R} \cup \{+\infty\}$:
when $t_{\mathrm{end}} \in \mathbb{R}$ this is the closed interval $[t_{\mathrm{st}},
t_{\mathrm{end}}]$, and when $t_{\mathrm{end}} = +\infty$ this is $[t_{\mathrm{st}}, +\infty)$. -/
def timeInterval (tst : ℝ) (tend : EReal) : Set ℝ :=
  {t : ℝ | (tst : EReal) ≤ (t : EReal) ∧ (t : EReal) ≤ tend}

theorem timeInterval_def (tst : ℝ) (tend : EReal) :
    timeInterval tst tend = {t : ℝ | (tst : EReal) ≤ (t : EReal) ∧ (t : EReal) ≤ tend} := by
  rfl

@[simp]
theorem mem_timeInterval_iff {tst : ℝ} {tend : EReal} {t : ℝ} :
    t ∈ timeInterval tst tend ↔ tst ≤ t ∧ (t : EReal) ≤ tend := by
  simp [timeInterval]

theorem timeInterval_coe_eq_Icc (tst b : ℝ) :
    timeInterval tst (b : EReal) = Set.Icc tst b := by
  ext t
  simp [timeInterval]

@[simp]
theorem timeInterval_top_eq_Ici (tst : ℝ) :
    timeInterval tst ⊤ = Set.Ici tst := by
  ext t
  simp [timeInterval]

theorem tst_mem_timeInterval {tst : ℝ} {tend : EReal} (h : (tst : EReal) ≤ tend) :
    tst ∈ timeInterval tst tend :=
  mem_timeInterval_iff.mpr ⟨le_rfl, h⟩

theorem isClosed_timeInterval (tst : ℝ) (tend : EReal) :
    IsClosed (timeInterval tst tend) := by
  induction tend using EReal.rec with
  | bot =>
    have hEq : timeInterval tst ⊥ = ∅ := by
      ext t
      simp [timeInterval]
    rw [hEq]
    exact isClosed_empty
  | coe b =>
    rw [timeInterval_coe_eq_Icc]
    exact isClosed_Icc
  | top =>
    rw [timeInterval_top_eq_Ici]
    exact isClosed_Ici

/-- Subtype of real instants lying in $[t_{\mathrm{st}}, t_{\mathrm{end}}]$. -/
abbrev TimePoint (tst : ℝ) (tend : EReal) : Type :=
  ↥(timeInterval tst tend)

/-- The initial instant $t_{\mathrm{st}}$ as a point of `TimePoint tst tend`. -/
def startPoint {tst : ℝ} {tend : EReal} (h : (tst : EReal) < tend) : TimePoint tst tend :=
  ⟨tst, tst_mem_timeInterval h.le⟩

@[simp]
theorem coe_startPoint {tst : ℝ} {tend : EReal} (h : (tst : EReal) < tend) :
    ((startPoint h : TimePoint tst tend) : ℝ) = tst := by
  rfl

/-- The extended-real codomain $[t_{\mathrm{st}}, t_{\mathrm{end}}] \cup \{+\infty\}$ of a clock
or arrival-time function. -/
def clockCodomain (tst : ℝ) (tend : EReal) : Set EReal :=
  {y : EReal | (tst : EReal) ≤ y ∧ (y ≤ tend ∨ y = ⊤)}

theorem clockCodomain_def (tst : ℝ) (tend : EReal) :
    clockCodomain tst tend = {y : EReal | (tst : EReal) ≤ y ∧ (y ≤ tend ∨ y = ⊤)} := by
  rfl

@[simp]
theorem mem_clockCodomain_iff {tst : ℝ} {tend : EReal} {y : EReal} :
    y ∈ clockCodomain tst tend ↔ (tst : EReal) ≤ y ∧ (y ≤ tend ∨ y = ⊤) := by
  rfl

theorem top_mem_clockCodomain (tst : ℝ) (tend : EReal) :
    (⊤ : EReal) ∈ clockCodomain tst tend :=
  ⟨le_top, Or.inr rfl⟩

theorem coe_mem_clockCodomain_of_mem_timeInterval {tst : ℝ} {tend : EReal} {t : ℝ}
    (ht : t ∈ timeInterval tst tend) :
    (t : EReal) ∈ clockCodomain tst tend := by
  rcases mem_timeInterval_iff.mp ht with ⟨h1, h2⟩
  exact ⟨EReal.coe_le_coe_iff.mpr h1, Or.inl h2⟩

/-! ### Entities and interactions -/

/-- An elementary cause-effect interaction $i = (a_1, \dots, a_n, r, \alpha, p)$ in which a finite
tuple of agent entities `agents` acts on `patient` through `propagator` with interaction label
`interactionType`. -/
@[ext]
structure Interaction (E : Type u) (𝒯 : Type v) where
  /-- Ordered finite tuple $\mathrm{ag}(i) = (a_1, \dots, a_n)$ of agent entities ($n \ge 0$). -/
  agents : List E
  /-- Propagator entity $\mathrm{pr}(i) = r$. -/
  propagator : E
  /-- Interaction type $\alpha \in \mathcal{T}$. -/
  interactionType : 𝒯
  /-- Patient entity $\mathrm{pa}(i) = p$. -/
  patient : E

/-- The set $E_i = \{a_1, \dots, a_n, r, p\}$ of all entities involved in interaction $i$. -/
def Interaction.entities {E : Type u} {𝒯 : Type v} (i : Interaction E 𝒯) : Set E :=
  {e : E | e ∈ i.agents} ∪ {i.propagator, i.patient}

theorem Interaction.entities_def {E : Type u} {𝒯 : Type v} (i : Interaction E 𝒯) :
    i.entities = {e : E | e ∈ i.agents} ∪ {i.propagator, i.patient} := by
  rfl

@[simp]
theorem Interaction.mem_entities_iff {E : Type u} {𝒯 : Type v} {i : Interaction E 𝒯} {e : E} :
    e ∈ i.entities ↔ e ∈ i.agents ∨ e = i.propagator ∨ e = i.patient := by
  simp only [Interaction.entities, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]

theorem Interaction.propagator_mem_entities {E : Type u} {𝒯 : Type v} (i : Interaction E 𝒯) :
    i.propagator ∈ i.entities :=
  Interaction.mem_entities_iff.mpr (Or.inr (Or.inl rfl))

theorem Interaction.patient_mem_entities {E : Type u} {𝒯 : Type v} (i : Interaction E 𝒯) :
    i.patient ∈ i.entities :=
  Interaction.mem_entities_iff.mpr (Or.inr (Or.inr rfl))

theorem Interaction.agent_mem_entities {E : Type u} {𝒯 : Type v} {i : Interaction E 𝒯} {a : E}
    (ha : a ∈ i.agents) : a ∈ i.entities :=
  Interaction.mem_entities_iff.mpr (Or.inl ha)

/-- A system of entities and interactions $\mathcal{EI} = (E, t_{\mathrm{st}}, t_{\mathrm{end}},
\mathcal{T}, I)$ consisting of a type of entities $E$, a non-degenerate time interval
$[t_{\mathrm{st}}, t_{\mathrm{end}}]$ with $t_{\mathrm{st}} < t_{\mathrm{end}} \le +\infty$, a
finite set of interaction types $\mathcal{T}$, and a set $I$ of interactions. -/
structure EntityInteractionSystem where
  /-- Underlying type $E$ of interacting entities. -/
  Entity : Type u
  /-- Initial instant $t_{\mathrm{st}} \in \mathbb{R}$. -/
  tst : ℝ
  /-- Final instant $t_{\mathrm{end}} \in \mathbb{R} \cup \{+\infty\}$ with
  $t_{\mathrm{st}} < t_{\mathrm{end}}$. -/
  tend : EReal
  /-- Strict ordering $t_{\mathrm{st}} < t_{\mathrm{end}}$. -/
  tst_lt_tend : (tst : EReal) < tend
  /-- Finite type $\mathcal{T}$ of interaction labels. -/
  InteractionType : Type v
  /-- Finiteness of $\mathcal{T}$. -/
  [finite_interactionType : Finite InteractionType]
  /-- Set $I$ of interactions of the system. -/
  interactions : Set (Interaction Entity InteractionType)

attribute [scoped instance] EntityInteractionSystem.finite_interactionType

/-- Time instants $t \in [t_{\mathrm{st}}, t_{\mathrm{end}}]$ of an `EntityInteractionSystem`. -/
abbrev EntityInteractionSystem.Time (EI : EntityInteractionSystem.{u, v}) : Type :=
  TimePoint EI.tst EI.tend

/-- The initial time $t_{\mathrm{st}}$ of `EI`. -/
def EntityInteractionSystem.startTime (EI : EntityInteractionSystem.{u, v}) : EI.Time :=
  startPoint EI.tst_lt_tend

@[simp]
theorem EntityInteractionSystem.coe_startTime (EI : EntityInteractionSystem.{u, v}) :
    ((EI.startTime : EI.Time) : ℝ) = EI.tst := by
  rfl

/-- Subtype $I$ of interactions belonging to `EI`. -/
abbrev EntityInteractionSystem.Ix (EI : EntityInteractionSystem.{u, v}) : Type (max u v) :=
  ↥EI.interactions

/-- Subtype of interactions $i \in I$ whose propagator equals $e$. -/
abbrev EntityInteractionSystem.PropagatorFor (EI : EntityInteractionSystem.{u, v})
    (e : EI.Entity) : Type (max u v) :=
  {i : EI.Ix // i.1.propagator = e}

/-! ### State spaces, activations, goods, and zero resources -/

/-- The full state $\bar{S}_e = [0, 1]^I \times \prod_{i \in I,\, e = \mathrm{pr}(i)} R_i \times
S_e$ of an entity $e \in E$ at a single time instant. -/
@[ext]
structure EntityFullState (EI : EntityInteractionSystem.{u, v})
    (ProperState : EI.Entity → Type uS) (Resource : EI.Ix → Type uR) (e : EI.Entity) where
  /-- First component $x_e(t)_1 \in [0, 1]^I$: activation map $i \mapsto \mathrm{ac}_i^e(t)$. -/
  activation : EI.Ix → unitInterval
  /-- Second component $x_e(t)_2 \in \prod_{i \in I,\, \mathrm{pr}(i) = e} R_i$: goods carried by
  $e$ as propagator. -/
  propagatorGoods : ∀ i : EI.PropagatorFor e, Resource i.1
  /-- Third component $x_e(t)_3 \in S_e$: proper state of entity $e$. -/
  proper : ProperState e

/-- Canonical equivalence between `EntityFullState` and the Cartesian product
$[0, 1]^I \times \left(\prod_{i \in I,\, \mathrm{pr}(i) = e} R_i\right) \times S_e$. -/
def EntityFullState.equivProd {EI : EntityInteractionSystem.{u, v}}
    {ProperState : EI.Entity → Type uS} {Resource : EI.Ix → Type uR} (e : EI.Entity) :
    EntityFullState EI ProperState Resource e ≃
      (EI.Ix → unitInterval) × (∀ i : EI.PropagatorFor e, Resource i.1) × ProperState e where
  toFun s := (s.activation, s.propagatorGoods, s.proper)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

@[simp]
theorem EntityFullState.equivProd_apply {EI : EntityInteractionSystem.{u, v}}
    {ProperState : EI.Entity → Type uS} {Resource : EI.Ix → Type uR} {e : EI.Entity}
    (s : EntityFullState EI ProperState Resource e) :
    EntityFullState.equivProd e s = (s.activation, s.propagatorGoods, s.proper) := by
  rfl

@[simp]
theorem EntityFullState.equivProd_symm_apply {EI : EntityInteractionSystem.{u, v}}
    {ProperState : EI.Entity → Type uS} {Resource : EI.Ix → Type uR} {e : EI.Entity}
    (p : (EI.Ix → unitInterval) × (∀ i : EI.PropagatorFor e, Resource i.1) × ProperState e) :
    (EntityFullState.equivProd e).symm p = ⟨p.1, p.2.1, p.2.2⟩ := by
  rfl

/-- A system of states $\mathcal{S} = (S, \mathfrak{S}, R, x)$ for $\mathcal{EI}$, assigning to
each entity $e \in E$ a measurable proper state space $(S_e, \mathfrak{S}_e)$, to each interaction
$i \in I$ a resource space $R_i$, and to each $(e, t)$ a full state $x_e(t) \in \bar{S}_e$. -/
structure StateSystem (EI : EntityInteractionSystem.{u, v}) where
  /-- Proper state space $S_e$ for each entity $e \in E$. -/
  ProperState : EI.Entity → Type uS
  /-- Measurable-space structure $\mathfrak{S}_e$ on each proper state space $S_e$. -/
  [measurableProperState : ∀ e, MeasurableSpace (ProperState e)]
  /-- Space of resources $R_i$ for each interaction $i \in I$. -/
  Resource : EI.Ix → Type uR
  /-- State trajectory $x_e(t) \in \bar{S}_e$ for $e \in E$ and $t \in [t_{\mathrm{st}},
  t_{\mathrm{end}}]$. -/
  state : ∀ (e : EI.Entity), EI.Time → EntityFullState EI ProperState Resource e

attribute [scoped instance] StateSystem.measurableProperState

/-- Activation $\mathrm{ac}_i^e(t) := x_e(t)_{1, i} \in [0, 1]$ of entity $e$ for interaction $i$
at time $t$. -/
def StateSystem.activation {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (i : EI.Ix) (e : EI.Entity) (t : EI.Time) : unitInterval :=
  (S.state e t).activation i

theorem StateSystem.activation_def {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (i : EI.Ix) (e : EI.Entity) (t : EI.Time) :
    S.activation i e t = (S.state e t).activation i := by
  rfl

@[simp]
theorem StateSystem.activation_mk {EI : EntityInteractionSystem.{u, v}}
    (ProperState : EI.Entity → Type uS) [∀ e, MeasurableSpace (ProperState e)]
    (Resource : EI.Ix → Type uR)
    (state : ∀ e, EI.Time → EntityFullState EI ProperState Resource e)
    (i : EI.Ix) (e : EI.Entity) (t : EI.Time) :
    (StateSystem.mk ProperState Resource state).activation i e t = (state e t).activation i := by
  rfl

/-- Goods $\gamma_i(t) := x_{\mathrm{pr}(i)}(t)_{2, i} \in R_i$ of interaction $i$ at time $t$. -/
def StateSystem.goods {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (i : EI.Ix) (t : EI.Time) : S.Resource i :=
  (S.state i.1.propagator t).propagatorGoods ⟨i, rfl⟩

theorem StateSystem.goods_def {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (i : EI.Ix) (t : EI.Time) :
    S.goods i t = (S.state i.1.propagator t).propagatorGoods ⟨i, rfl⟩ := by
  rfl

@[simp]
theorem StateSystem.goods_mk {EI : EntityInteractionSystem.{u, v}}
    (ProperState : EI.Entity → Type uS) [∀ e, MeasurableSpace (ProperState e)]
    (Resource : EI.Ix → Type uR)
    (state : ∀ e, EI.Time → EntityFullState EI ProperState Resource e)
    (i : EI.Ix) (t : EI.Time) :
    (StateSystem.mk ProperState Resource state).goods i t =
      (state i.1.propagator t).propagatorGoods ⟨i, rfl⟩ := by
  rfl

/-- Proper state $x_e(t)_3 \in S_e$ of entity $e$ at time $t$. -/
def StateSystem.properState {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (e : EI.Entity) (t : EI.Time) : S.ProperState e :=
  (S.state e t).proper

theorem StateSystem.properState_def {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (e : EI.Entity) (t : EI.Time) :
    S.properState e t = (S.state e t).proper := by
  rfl

@[simp]
theorem StateSystem.properState_mk {EI : EntityInteractionSystem.{u, v}}
    (ProperState : EI.Entity → Type uS) [∀ e, MeasurableSpace (ProperState e)]
    (Resource : EI.Ix → Type uR)
    (state : ∀ e, EI.Time → EntityFullState EI ProperState Resource e)
    (e : EI.Entity) (t : EI.Time) :
    (StateSystem.mk ProperState Resource state).properState e t = (state e t).proper := by
  rfl

/-- The set $E_i^t = \{e \in E_i \mid \mathrm{ac}_i^e(t) \ne 0\}$ of entities of interaction $i$
that are active for $i$ at time $t$. -/
def StateSystem.activeEntitiesOf {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (i : EI.Ix) (t : EI.Time) : Set EI.Entity :=
  {e ∈ i.1.entities | S.activation i e t ≠ 0}

@[simp]
theorem StateSystem.mem_activeEntitiesOf_iff {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {i : EI.Ix} {t : EI.Time} {e : EI.Entity} :
    e ∈ S.activeEntitiesOf i t ↔ e ∈ i.1.entities ∧ S.activation i e t ≠ 0 := by
  rfl

/-- The set $E_t = \{e \in E \mid \exists j \in I,\, \mathrm{ac}_j^e(t) \ne 0\}$ of entities
active for at least one interaction at time $t$. -/
def StateSystem.activeEntities {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (t : EI.Time) : Set EI.Entity :=
  {e : EI.Entity | ∃ j : EI.Ix, S.activation j e t ≠ 0}

@[simp]
theorem StateSystem.mem_activeEntities_iff {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {t : EI.Time} {e : EI.Entity} :
    e ∈ S.activeEntities t ↔ ∃ j : EI.Ix, S.activation j e t ≠ 0 := by
  rfl

theorem StateSystem.activeEntitiesOf_subset_activeEntities {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (i : EI.Ix) (t : EI.Time) :
    S.activeEntitiesOf i t ⊆ S.activeEntities t := by
  intro e he
  exact ⟨i, he.2⟩

/-- An interaction $i \in I$ has a notion of zero resources $Z_i \subseteq R_i$ if $Z_i$ is
nonempty and whenever $\gamma_i(t) \in Z_i$, the patient $\mathrm{pa}(i)$ is inactive for $i$ at
time $t$ ($\mathrm{ac}_i^{\mathrm{pa}(i)}(t) = 0$). -/
def StateSystem.HasZeroResources {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (i : EI.Ix) (Z : Set (S.Resource i)) : Prop :=
  Z.Nonempty ∧ ∀ t : EI.Time, S.goods i t ∈ Z → S.activation i i.1.patient t = 0

theorem StateSystem.hasZeroResources_def {EI : EntityInteractionSystem.{u, v}}
    (S : StateSystem.{u, v, uS, uR} EI) (i : EI.Ix) (Z : Set (S.Resource i)) :
    S.HasZeroResources i Z =
      (Z.Nonempty ∧ ∀ t : EI.Time, S.goods i t ∈ Z → S.activation i i.1.patient t = 0) := by
  rfl

@[simp]
theorem StateSystem.hasZeroResources_iff {EI : EntityInteractionSystem.{u, v}}
    {S : StateSystem.{u, v, uS, uR} EI} {i : EI.Ix} {Z : Set (S.Resource i)} :
    S.HasZeroResources i Z ↔
      Z.Nonempty ∧ ∀ t : EI.Time, S.goods i t ∈ Z → S.activation i i.1.patient t = 0 := by
  rfl

/-! ### Discrete/continuous sets of time events and clock functions -/

/-- Explicit presentation of $T \subseteq [t_{\mathrm{st}}, t_{\mathrm{end}}]$ as a pairwise
disjoint union of single instants $\{t_j\}$ ($j \in N \subseteq \mathbb{N}$) and non-degenerate
closed intervals $[t_k^1, t_k^2]$ ($k \in M \subseteq \mathbb{N}$) such that every accumulation
point of $T$ lies in one of its intervals $[t_k^1, t_k^2]$. -/
structure IsEventDecomposition (tst : ℝ) (tend : EReal) (N M : Set ℕ)
    (pts ivlL ivlR : ℕ → ℝ) (T : Set ℝ) : Prop where
  /-- Inclusion $T \subseteq [t_{\mathrm{st}}, t_{\mathrm{end}}]$. -/
  subset_timeInterval : T ⊆ timeInterval tst tend
  /-- Non-degeneracy $t_k^1 < t_k^2$ of each continuous event interval ($k \in M$). -/
  ivl_lt : ∀ k ∈ M, ivlL k < ivlR k
  /-- Pairwise distinctness of discrete instants $\{t_j\}$ for $j \in N$. -/
  pts_injOn : N.InjOn pts
  /-- Pairwise disjointness of continuous intervals $[t_k^1, t_k^2]$ for $k \in M$. -/
  ivl_disjoint : M.PairwiseDisjoint (fun k ↦ Set.Icc (ivlL k) (ivlR k))
  /-- Disjointness between discrete instants and continuous intervals. -/
  pts_notMem_ivl : ∀ j ∈ N, ∀ k ∈ M, pts j ∉ Set.Icc (ivlL k) (ivlR k)
  /-- Decomposition $T = \bigcup_{j \in N} \{t_j\} \cup \bigcup_{k \in M} [t_k^1, t_k^2]$. -/
  eq_union : T = (⋃ j ∈ N, {pts j}) ∪ (⋃ k ∈ M, Set.Icc (ivlL k) (ivlR k))
  /-- Every accumulation point of $T$ lies in one of the subintervals $[t_k^1, t_k^2]$. -/
  accPt_mem_ivl : ∀ t : ℝ, AccPt t (Filter.principal T) →
    ∃ k ∈ M, t ∈ Set.Icc (ivlL k) (ivlR k)

/-- Equivalence between `AccPt t (Filter.principal T)` on $\mathbb{R}$ and the explicit
$\delta$-neighborhood definition $\forall \delta > 0,\, \exists \bar{t} \in T \cap (t - \delta,
t + \delta),\, \bar{t} \ne t$. -/
theorem accPt_principal_real_iff {T : Set ℝ} {t : ℝ} :
    AccPt t (Filter.principal T) ↔
      ∀ δ : ℝ, 0 < δ → ∃ s ∈ T ∩ Set.Ioo (t - δ) (t + δ), s ≠ t := by
  rw [accPt_iff_clusterPt, Filter.inf_principal, clusterPt_principal_iff]
  constructor
  · intro h δ hδ
    rcases h (Metric.ball t δ) (Metric.ball_mem_nhds t hδ) with ⟨s, hsBall, hsNe, hsT⟩
    rw [Real.ball_eq_Ioo] at hsBall
    exact ⟨s, ⟨hsT, hsBall⟩, hsNe⟩
  · intro h U hU
    rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hBall⟩
    rcases h δ hδ with ⟨s, ⟨hsT, hsIoo⟩, hsNe⟩
    refine ⟨s, hBall ?_, hsNe, hsT⟩
    rwa [Real.ball_eq_Ioo]

/-- Predicate stating that $T \subseteq [t_{\mathrm{st}}, t_{\mathrm{end}}]$ is a set of discrete
or continuous time events. -/
def IsDiscrContEventSet (tst : ℝ) (tend : EReal) (T : Set ℝ) : Prop :=
  ∃ (N M : Set ℕ) (pts ivlL ivlR : ℕ → ℝ),
    IsEventDecomposition tst tend N M pts ivlL ivlR T

theorem isDiscrContEventSet_def (tst : ℝ) (tend : EReal) (T : Set ℝ) :
    IsDiscrContEventSet tst tend T =
      ∃ (N M : Set ℕ) (pts ivlL ivlR : ℕ → ℝ),
        IsEventDecomposition tst tend N M pts ivlL ivlR T := by
  rfl

@[simp]
theorem isDiscrContEventSet_iff {tst : ℝ} {tend : EReal} {T : Set ℝ} :
    IsDiscrContEventSet tst tend T ↔
      ∃ (N M : Set ℕ) (pts ivlL ivlR : ℕ → ℝ),
        IsEventDecomposition tst tend N M pts ivlL ivlR T := by
  rfl

/-- The clock function $\tau_T(t) := \inf \{s \ge t \mid s \in T\}$ (valued in $\mathbb{R} \cup
\{\pm\infty\}$ with $\inf \emptyset = +\infty$) generated by $T \subseteq \mathbb{R}$. -/
noncomputable def clockOfEvents (tst : ℝ) (tend : EReal) (T : Set ℝ)
    (t : TimePoint tst tend) : EReal :=
  sInf {y : EReal | ∃ s ∈ T, t.1 ≤ s ∧ y = (s : EReal)}

theorem clockOfEvents_def (tst : ℝ) (tend : EReal) (T : Set ℝ) :
    clockOfEvents tst tend T =
      fun t : TimePoint tst tend ↦ sInf {y : EReal | ∃ s ∈ T, t.1 ≤ s ∧ y = (s : EReal)} := by
  rfl

@[simp]
theorem clockOfEvents_apply (tst : ℝ) (tend : EReal) (T : Set ℝ) (t : TimePoint tst tend) :
    clockOfEvents tst tend T t = sInf {y : EReal | ∃ s ∈ T, t.1 ≤ s ∧ y = (s : EReal)} := by
  rfl

/-- A map $\tau : [t_{\mathrm{st}}, t_{\mathrm{end}}] \to [t_{\mathrm{st}}, t_{\mathrm{end}}] \cup
\{+\infty\}$ is a clock function if it is generated as `clockOfEvents tst tend T` by a
discrete/continuous set of time events $T$. -/
def IsClockFunction (tst : ℝ) (tend : EReal) (τ : TimePoint tst tend → EReal) : Prop :=
  (∀ t, τ t ∈ clockCodomain tst tend) ∧
    ∃ T : Set ℝ, IsDiscrContEventSet tst tend T ∧ τ = clockOfEvents tst tend T

theorem isClockFunction_def (tst : ℝ) (tend : EReal) (τ : TimePoint tst tend → EReal) :
    IsClockFunction tst tend τ =
      ((∀ t, τ t ∈ clockCodomain tst tend) ∧
        ∃ T : Set ℝ, IsDiscrContEventSet tst tend T ∧ τ = clockOfEvents tst tend T) := by
  rfl

@[simp]
theorem isClockFunction_iff {tst : ℝ} {tend : EReal} {τ : TimePoint tst tend → EReal} :
    IsClockFunction tst tend τ ↔
      (∀ t, τ t ∈ clockCodomain tst tend) ∧
        ∃ T : Set ℝ, IsDiscrContEventSet tst tend T ∧ τ = clockOfEvents tst tend T := by
  rfl

/-- A clock function $\tau$ is said to occur at $t \in [t_{\mathrm{st}}, t_{\mathrm{end}}]$ when
$\tau(t) = t$. -/
def IsOccursAt {tst : ℝ} {tend : EReal} (τ : TimePoint tst tend → EReal)
    (t : TimePoint tst tend) : Prop :=
  τ t = (t.1 : EReal)

@[simp]
theorem isOccursAt_iff {tst : ℝ} {tend : EReal} {τ : TimePoint tst tend → EReal}
    {t : TimePoint tst tend} :
    IsOccursAt τ t ↔ τ t = (t.1 : EReal) := by
  rfl

/-- The set $\tau([t_{\mathrm{st}}, t_{\mathrm{end}}]) \setminus \{+\infty\}$ of finite real values
attained by $\tau$. -/
def clockEventSet {tst : ℝ} {tend : EReal} (τ : TimePoint tst tend → EReal) : Set ℝ :=
  {s : ℝ | (s : EReal) ∈ Set.range τ}

theorem clockEventSet_def {tst : ℝ} {tend : EReal} (τ : TimePoint tst tend → EReal) :
    clockEventSet τ = {s : ℝ | (s : EReal) ∈ Set.range τ} := by
  rfl

@[simp]
theorem mem_clockEventSet_iff {tst : ℝ} {tend : EReal} {τ : TimePoint tst tend → EReal} {s : ℝ} :
    s ∈ clockEventSet τ ↔ ∃ t : TimePoint tst tend, τ t = (s : EReal) := by
  rfl

/-! ### Arrival times and data to run an interaction -/

/-- Canonical arrival-time map $t_i^{\mathrm{a}}(t)$ associated to an ongoing clock function
$\tau_{\mathrm{o}}$: equals $+\infty$ when $\tau_{\mathrm{o}}(t) = +\infty$ (or $-\infty$), and
otherwise equals the minimum of the connected component of $\tau_{\mathrm{o}}(t)$ inside
$T^{\mathrm{o}} = \tau_{\mathrm{o}}([t_{\mathrm{st}}, t_{\mathrm{end}}]) \setminus \{+\infty\}$
(hence $t_j$ for a discrete instant and $t_k^1$ for a continuous interval $[t_k^1, t_k^2]$). -/
noncomputable def arrivalTime {tst : ℝ} {tend : EReal}
    (τo : TimePoint tst tend → EReal) (t : TimePoint tst tend) : EReal :=
  if τo t = ⊤ ∨ τo t = ⊥ then ⊤
  else ((sInf (connectedComponentIn (clockEventSet τo) (τo t).toReal) : ℝ) : EReal)

theorem arrivalTime_def {tst : ℝ} {tend : EReal} (τo : TimePoint tst tend → EReal)
    (t : TimePoint tst tend) :
    arrivalTime τo t =
      if τo t = ⊤ ∨ τo t = ⊥ then ⊤
      else ((sInf (connectedComponentIn (clockEventSet τo) (τo t).toReal) : ℝ) : EReal) := by
  rfl

@[simp]
theorem arrivalTime_of_eq_top {tst : ℝ} {tend : EReal} {τo : TimePoint tst tend → EReal}
    {t : TimePoint tst tend} (h : τo t = ⊤) :
    arrivalTime τo t = ⊤ := by
  simp [arrivalTime, h]

theorem arrivalTime_of_coe {tst : ℝ} {tend : EReal} {τo : TimePoint tst tend → EReal}
    {t : TimePoint tst tend} {u : ℝ} (h : τo t = (u : EReal)) :
    arrivalTime τo t = ((sInf (connectedComponentIn (clockEventSet τo) u) : ℝ) : EReal) := by
  simp [arrivalTime, h]

end Papers.arxiv_2407_02175
