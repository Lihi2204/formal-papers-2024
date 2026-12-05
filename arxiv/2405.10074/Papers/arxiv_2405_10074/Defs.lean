module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Schmidt, Anita Schöbel, "Planning and
   Optimizing Transit Lines", arXiv:2405.10074, https://arxiv.org/abs/2405.10074v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Basic Transit Line Planning Objects (`arXiv:2405.10074`, Section 2.1)

This module formalizes the foundational objects of transit line planning introduced in Section 2.1
of Schmidt and Schöbel, *Planning and Optimizing Transit Lines* (`arXiv:2405.10074`):

- **Public Transportation Network (PTN)**: `PublicTransportNetwork`, modeling stops/stations `V`,
  direct links `Arc : V → V → Type v`, and link weights (physical distances or driving times) via
  `TauCeti.Assignment Arc ℝ`, together with nonnegativity and positivity predicates.
- **Transit Lines & Line Pools**: `TransitLine` (directed walks in `TauCeti.ArrowWalk`),
  `TransitLine.IsSimple` (vertex-simple paths), `TransitLine.ContainsArc`,
  `TransitLine.ContainsStation`, line length `TransitLine.length`, and `LinePool` together with
  incidence sets `LinePool.arcLines`.
- **Line Plans, Frequencies & Line Concepts**: binary selection indicators `lineIndicator`,
  frequency vectors `L → ℕ`, induced active line plans `activeLinePlan`, bundled `LineConcept`
  with canonical equivalence `lineConceptEquivFreq`, and exact indicator equivalences
  (`y_l = 1 ↔ f_l > 0`).
- **Origin-Destination (OD) Matrices**: `ODMatrix`, active OD pair set `ODMatrix.activePairs`, and
  total demand conservation across all pairs vs. active OD pairs.
- **Intended-domain witness**: a concrete 4-station transit network (`corridorPTN`,
  `corridorLinePool`, `corridorLineConcept`) witnessing positive weights, simple lines, and active
  OD pairs.

## Main declarations

- `Papers.arxiv_2405_10074.PTNArc`, `Papers.arxiv_2405_10074.PublicTransportNetwork`
- `Papers.arxiv_2405_10074.TransitLine`, `Papers.arxiv_2405_10074.TransitLine.IsSimple`,
  `Papers.arxiv_2405_10074.TransitLine.ContainsArc`,
  `Papers.arxiv_2405_10074.TransitLine.ContainsStation`,
  `Papers.arxiv_2405_10074.TransitLine.endpoints_containsStation_of_containsArc`,
  `Papers.arxiv_2405_10074.TransitLine.length`
- `Papers.arxiv_2405_10074.LinePool`, `Papers.arxiv_2405_10074.LinePool.arcLines`,
  `Papers.arxiv_2405_10074.lineIndicator`, `Papers.arxiv_2405_10074.activeLinePlan`,
  `Papers.arxiv_2405_10074.lineIndicator_activeLinePlan_eq_one_iff`,
  `Papers.arxiv_2405_10074.LineConcept`, `Papers.arxiv_2405_10074.lineConceptEquivFreq`
- `Papers.arxiv_2405_10074.ODMatrix`, `Papers.arxiv_2405_10074.ODMatrix.activePairs`,
  `Papers.arxiv_2405_10074.ODMatrix.totalDemand_eq_sum_activePairs`

## Source correspondence

- `transit.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_10074

open Finset

universe u v w

/-! ### Public transportation networks -/

/-- A directed link in a public transportation network with explicit source and target stations. -/
abbrev PTNArc {V : Type u} (Arc : V → V → Type v) := Σ x y : V, Arc x y

/-- A public transportation network `G = (V, A)` consisting of stations `V`, direct links `Arc`,
and real-valued link weights (representing physical distance or travel time). -/
@[ext]
structure PublicTransportNetwork (V : Type u) (Arc : V → V → Type v) where
  /-- Distance or travel time associated with each direct link. -/
  linkWeight : TauCeti.Assignment Arc ℝ

namespace PublicTransportNetwork

variable {V : Type u} {Arc : V → V → Type v}

/-- Every link weight in the public transportation network is nonnegative. -/
def NonnegWeights (ptn : PublicTransportNetwork V Arc) : Prop :=
  ∀ u v (e : Arc u v), 0 ≤ ptn.linkWeight e

/-- Every link weight in the public transportation network is strictly positive. -/
def PosWeights (ptn : PublicTransportNetwork V Arc) : Prop :=
  ∀ u v (e : Arc u v), 0 < ptn.linkWeight e

/-- Every public transportation network with strictly positive link weights has nonnegative link
weights. -/
theorem nonnegWeights_of_posWeights {ptn : PublicTransportNetwork V Arc} (h : ptn.PosWeights) :
    ptn.NonnegWeights :=
  fun u v e ↦ le_of_lt (h u v e)

end PublicTransportNetwork

/-! ### Transit lines and line pools -/

/-- A transit line in a public transportation network `G = (V, A)`, modeled as a directed walk
from an origin terminal station to a destination terminal station. -/
structure TransitLine {V : Type u} (Arc : V → V → Type v) where
  /-- Origin terminal station of the line. -/
  origin : V
  /-- Destination terminal station of the line. -/
  destination : V
  /-- Sequence of direct links traversed by the line. -/
  walk : TauCeti.ArrowWalk Arc origin destination

namespace TransitLine

variable {V : Type u} {Arc : V → V → Type v}

@[ext]
theorem ext {l₁ l₂ : TransitLine Arc} (hOrig : l₁.origin = l₂.origin)
    (hDest : l₁.destination = l₂.destination) (hWalk : HEq l₁.walk l₂.walk) :
    l₁ = l₂ := by
  cases l₁
  cases l₂
  simp only at hOrig hDest
  subst hOrig hDest
  cases hWalk
  rfl

/-- A transit line is simple when its underlying walk visits no station more than once. -/
def IsSimple (l : TransitLine Arc) : Prop :=
  l.walk.IsPath

theorem isSimple_def (l : TransitLine Arc) :
    l.IsSimple ↔ l.walk.IsPath :=
  Iff.rfl

/-- A transit line is non-trivial when it traverses at least one direct link. -/
def IsNonTrivial (l : TransitLine Arc) : Prop :=
  0 < l.walk.length

/-- Link membership `a ∈ l` for a transit line `l`. -/
def ContainsArc (l : TransitLine Arc) (a : PTNArc Arc) : Prop :=
  a ∈ l.walk.arrows

theorem containsArc_def (l : TransitLine Arc) (a : PTNArc Arc) :
    l.ContainsArc a ↔ a ∈ l.walk.arrows :=
  Iff.rfl

/-- Station membership `v ∈ l` for a transit line `l`. -/
def ContainsStation (l : TransitLine Arc) (v : V) : Prop :=
  v ∈ l.walk.vertices

theorem containsStation_def (l : TransitLine Arc) (v : V) :
    l.ContainsStation v ↔ v ∈ l.walk.vertices :=
  Iff.rfl

/-- The origin terminal of a transit line belongs to its visited stations. -/
theorem origin_containsStation (l : TransitLine Arc) : l.ContainsStation l.origin := by
  rw [containsStation_def, TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_self

/-- The destination terminal of a transit line belongs to its visited stations. -/
theorem destination_containsStation (l : TransitLine Arc) :
    l.ContainsStation l.destination := by
  rw [containsStation_def]
  exact @Quiver.Path.end_mem_vertices V ⟨Arc⟩ l.origin l.destination l.walk

/-- If a transit line traverses a link `(u, w)`, then both endpoints `u` and `w` are stations of
the line. -/
theorem endpoints_containsStation_of_containsArc (l : TransitLine Arc) {u w : V}
    {e : Arc u w} (ha : l.ContainsArc ⟨u, w, e⟩) :
    l.ContainsStation u ∧ l.ContainsStation w := by
  refine ⟨TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows l.walk ha, ?_⟩
  rw [containsStation_def]
  have hmap : w ∈ l.walk.arrows.map (fun a ↦ a.2.1) :=
    List.mem_map.mpr ⟨⟨u, w, e⟩, ha, rfl⟩
  rw [TauCeti.ArrowWalk.map_target_arrows] at hmap
  exact List.mem_of_mem_tail hmap

/-- A simple transit line traverses each link at most once. -/
theorem nodup_arrows_of_isSimple {l : TransitLine Arc} (hl : l.IsSimple) :
    l.walk.arrows.Nodup :=
  TauCeti.ArrowWalk.IsPath.nodup_arrows hl

/-- Total distance or driving time along a transit line in a public transportation network. -/
def length (ptn : PublicTransportNetwork V Arc) (l : TransitLine Arc) : ℝ :=
  (l.walk.arrows.map fun a ↦ ptn.linkWeight a.2.2).sum

theorem length_def (ptn : PublicTransportNetwork V Arc) (l : TransitLine Arc) :
    l.length ptn = (l.walk.arrows.map fun a ↦ ptn.linkWeight a.2.2).sum :=
  rfl

private theorem walk_sum_nonneg {V : Type u} {Arc : V → V → Type v}
    {ptn : PublicTransportNetwork V Arc} (hptn : ptn.NonnegWeights)
    {s t : V} (p : TauCeti.ArrowWalk Arc s t) :
    0 ≤ (p.arrows.map fun a ↦ ptn.linkWeight a.2.2).sum := by
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    exact hptn a.1 a.2.1 a.2.2

/-- Total length of a transit line is nonnegative when all network link weights are nonnegative. -/
theorem length_nonneg {ptn : PublicTransportNetwork V Arc} (hptn : ptn.NonnegWeights)
    (l : TransitLine Arc) : 0 ≤ l.length ptn :=
  walk_sum_nonneg hptn l.walk

/-- Total length of a non-trivial transit line is strictly positive when all link weights are
strictly positive. -/
theorem length_pos {ptn : PublicTransportNetwork V Arc} (hptn : ptn.PosWeights)
    {l : TransitLine Arc} (hl : l.IsNonTrivial) : 0 < l.length ptn := by
  rcases l with ⟨s, t, p⟩
  rw [IsNonTrivial] at hl
  rw [length_def]
  dsimp only at hl ⊢
  induction p with
  | nil => simp at hl
  | @cons y z p' e _ =>
    let q : TauCeti.ArrowWalk Arc s y := p'
    have har : (TauCeti.ArrowWalk.cons q e).arrows = q.arrows ++ [⟨y, z, e⟩] :=
      TauCeti.ArrowWalk.arrows_cons q e
    change 0 < ((TauCeti.ArrowWalk.cons q e).arrows.map fun a ↦ ptn.linkWeight a.2.2).sum
    rw [har, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have h1 : 0 ≤ (q.arrows.map fun a ↦ ptn.linkWeight a.2.2).sum :=
      walk_sum_nonneg (ptn.nonnegWeights_of_posWeights hptn) q
    have h2 : 0 < ptn.linkWeight e := hptn y z e
    linarith

end TransitLine

/-- A line pool `L^Pool` indexing candidate transit lines in a public transportation network. -/
@[ext]
structure LinePool (V : Type u) (Arc : V → V → Type v) (L : Type w) where
  /-- Candidate line assigned to each index `l : L`. -/
  line : L → TransitLine Arc

namespace LinePool

variable {V : Type u} {Arc : V → V → Type v} {L : Type w}

/-- Every candidate line in the line pool is vertex-simple. -/
def IsSimple (pool : LinePool V Arc L) : Prop :=
  ∀ l, (pool.line l).IsSimple

/-- The finite subset of candidate lines in the pool that traverse link `a`. -/
noncomputable def arcLines [Fintype L] (pool : LinePool V Arc L) (a : PTNArc Arc) : Finset L := by
  classical
  exact Finset.univ.filter fun l ↦ (pool.line l).ContainsArc a

@[simp]
theorem mem_arcLines_iff [Fintype L] (pool : LinePool V Arc L) (a : PTNArc Arc) (l : L) :
    l ∈ pool.arcLines a ↔ (pool.line l).ContainsArc a := by
  classical
  simp [arcLines]

end LinePool

/-! ### Line plans, line concepts, and indicator variables -/

/-- Binary indicator `y_l ∈ {0, 1}` of whether line `l` belongs to a line plan `L^*`. -/
noncomputable def lineIndicator {L : Type w} (plan : Finset L) (l : L) : ℕ := by
  classical
  exact if l ∈ plan then 1 else 0

@[simp]
theorem lineIndicator_of_mem {L : Type w} {plan : Finset L} {l : L} (hl : l ∈ plan) :
    lineIndicator plan l = 1 := by
  classical
  simp [lineIndicator, hl]

@[simp]
theorem lineIndicator_of_notMem {L : Type w} {plan : Finset L} {l : L} (hl : l ∉ plan) :
    lineIndicator plan l = 0 := by
  classical
  simp [lineIndicator, hl]

/-- Binary selection indicator `lineIndicator plan l` is always at most `1`. -/
theorem lineIndicator_le_one {L : Type w} (plan : Finset L) (l : L) :
    lineIndicator plan l ≤ 1 := by
  classical
  by_cases hl : l ∈ plan <;> simp [lineIndicator, hl]

/-- Active line plan `L^* := {l ∈ L^Pool : f_l > 0}` induced by a frequency vector `f : L → ℕ`. -/
def activeLinePlan {L : Type w} [Fintype L] (f : L → ℕ) : Finset L :=
  Finset.univ.filter fun l ↦ 0 < f l

@[simp]
theorem mem_activeLinePlan_iff {L : Type w} [Fintype L] (f : L → ℕ) (l : L) :
    l ∈ activeLinePlan f ↔ 0 < f l := by
  simp [activeLinePlan]

/-- Binary selection equivalence `y_l = 1 ↔ f_l > 0` for the active line plan induced by `f`. -/
theorem lineIndicator_activeLinePlan_eq_one_iff {L : Type w} [Fintype L] (f : L → ℕ) (l : L) :
    lineIndicator (activeLinePlan f) l = 1 ↔ 0 < f l := by
  classical
  by_cases hl : 0 < f l <;> simp [lineIndicator, activeLinePlan, hl]

/-- Zero-frequency equivalence `y_l = 0 ↔ f_l = 0` for the active line plan induced by `f`. -/
theorem lineIndicator_activeLinePlan_eq_zero_iff {L : Type w} [Fintype L] (f : L → ℕ) (l : L) :
    lineIndicator (activeLinePlan f) l = 0 ↔ f l = 0 := by
  classical
  by_cases hl : 0 < f l
  · have hne : f l ≠ 0 := Nat.pos_iff_ne_zero.mp hl
    simp [lineIndicator, activeLinePlan, hl, hne]
  · have hzero : f l = 0 := Nat.eq_zero_of_not_pos hl
    simp [lineIndicator, activeLinePlan, hzero]

theorem activeLinePlan_eq_empty_iff {L : Type w} [Fintype L] (f : L → ℕ) :
    activeLinePlan f = ∅ ↔ ∀ l, f l = 0 := by
  simp [Finset.eq_empty_iff_forall_notMem, Nat.pos_iff_ne_zero]

/-- A line concept `(L^*, (f_l)_{l ∈ L^*})` pairing a selected line plan `selected : Finset L`
with a frequency assignment `freq : L → ℕ` supported on `selected` (`f_l > 0` for
`l ∈ selected` and `f_l = 0` for `l ∉ selected`). -/
@[ext]
structure LineConcept (L : Type w) where
  /-- Selected candidate lines forming the line plan `L^*`. -/
  selected : Finset L
  /-- Frequency `f_l` assigned to each line (`f_l > 0` on `selected`, `0` outside). -/
  freq : L → ℕ
  /-- Every selected line is operated with strictly positive frequency. -/
  pos_of_mem : ∀ l ∈ selected, 0 < freq l
  /-- Every unselected line has frequency zero. -/
  zero_of_notMem : ∀ l ∉ selected, freq l = 0

/-- Canonical equivalence between line concepts `(L^*, (f_l)_{l ∈ L^*})` and integrated
frequency vectors `f : L → ℕ` over the full line pool via `L^* = {l ∈ L^Pool : f_l > 0}`. -/
def lineConceptEquivFreq {L : Type w} [Fintype L] : LineConcept L ≃ (L → ℕ) where
  toFun c := c.freq
  invFun f :=
    { selected := activeLinePlan f
      freq := f
      pos_of_mem := fun l hl ↦ (mem_activeLinePlan_iff f l).mp hl
      zero_of_notMem := fun l hl ↦
        Nat.eq_zero_of_not_pos (fun hpos ↦ hl ((mem_activeLinePlan_iff f l).mpr hpos)) }
  left_inv c := by
    ext l
    · simp only [mem_activeLinePlan_iff]
      refine ⟨fun hpos ↦ ?_, c.pos_of_mem l⟩
      by_contra hnot
      have hz := c.zero_of_notMem l hnot
      omega
    · rfl
  right_inv _ := rfl

@[simp]
theorem lineConceptEquivFreq_apply {L : Type w} [Fintype L] (c : LineConcept L) :
    lineConceptEquivFreq c = c.freq :=
  rfl

@[simp]
theorem lineConceptEquivFreq_symm_apply_selected {L : Type w} [Fintype L] (f : L → ℕ) :
    (lineConceptEquivFreq.symm f).selected = activeLinePlan f :=
  rfl

@[simp]
theorem lineConceptEquivFreq_symm_apply_freq {L : Type w} [Fintype L] (f : L → ℕ) :
    (lineConceptEquivFreq.symm f).freq = f :=
  rfl

/-! ### Origin-destination (OD) matrices and active OD pairs -/

/-- Origin-destination (OD) demand matrix specifying passenger volume `OD_{s, t}` between pairs of
stations `(s, t) ∈ V × V`. -/
@[ext]
structure ODMatrix (V : Type u) (R : Type*) where
  /-- Passenger demand from origin station `s` to destination station `t`. -/
  demand : V → V → R

namespace ODMatrix

variable {V : Type u} {R : Type*}

/-- The active OD pair set `OD := {(s, t) ∈ V × V : OD_{s, t} > 0}`. -/
noncomputable def activePairs [Fintype V] [Zero R] [LT R] (od : ODMatrix V R) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p ↦ 0 < od.demand p.1 p.2

@[simp]
theorem mem_activePairs_iff [Fintype V] [Zero R] [LT R] (od : ODMatrix V R) (s t : V) :
    (s, t) ∈ od.activePairs ↔ 0 < od.demand s t := by
  classical
  simp [activePairs]

/-- Total passenger demand summed over all station pairs `(s, t) ∈ V × V`. -/
def totalDemand [Fintype V] [AddCommMonoid R] (od : ODMatrix V R) : R :=
  ∑ p : V × V, od.demand p.1 p.2

theorem totalDemand_def [Fintype V] [AddCommMonoid R] (od : ODMatrix V R) :
    od.totalDemand = ∑ p : V × V, od.demand p.1 p.2 :=
  rfl

/-- Total demand over `V × V` coincides with the sum over active OD pairs `(s, t) ∈ OD` whenever
all entries of the OD matrix are nonnegative. -/
theorem totalDemand_eq_sum_activePairs [Fintype V] [AddCommMonoid R] [LinearOrder R]
    (od : ODMatrix V R) (hnonneg : ∀ s t, 0 ≤ od.demand s t) :
    od.totalDemand = ∑ p ∈ od.activePairs, od.demand p.1 p.2 := by
  classical
  rw [totalDemand, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : V × V ↦ 0 < od.demand p.1 p.2)]
  have hzero : ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ ¬ 0 < od.demand p.1 p.2),
      od.demand p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    exact le_antisymm (not_lt.mp hp.2) (hnonneg p.1 p.2)
  rw [hzero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  rw [Finset.mem_filter, ← Prod.eta p, mem_activePairs_iff]
  exact and_iff_right (Finset.mem_univ _)

end ODMatrix

/-! ### Intended-domain non-vacuity witness: 4-station corridor network -/

/-- Direct link relation on a 4-station corridor `Fin 4` with adjacent bidirectional links. -/
inductive CorridorArc : Fin 4 → Fin 4 → Type
  | step01 : CorridorArc 0 1
  | step12 : CorridorArc 1 2
  | step23 : CorridorArc 2 3
  | step10 : CorridorArc 1 0
  | step21 : CorridorArc 2 1
  | step32 : CorridorArc 3 2
  deriving DecidableEq

/-- Concrete 4-station corridor PTN with positive link travel times. -/
def corridorPTN : PublicTransportNetwork (Fin 4) CorridorArc where
  linkWeight
    | _, _, .step01 => 4
    | _, _, .step12 => 6
    | _, _, .step23 => 5
    | _, _, .step10 => 4
    | _, _, .step21 => 6
    | _, _, .step32 => 5

/-- Every direct link in `corridorPTN` has strictly positive travel time. -/
theorem corridorPTN_posWeights : corridorPTN.PosWeights := by
  intro u v e
  cases e <;> simp [corridorPTN]

/-- Concrete 3-line pool on the 4-station corridor: two local overlapping lines (`0 → 1 → 2` and
`1 → 2 → 3`) and one express end-to-end line (`0 → 1 → 2 → 3`). -/
def corridorLinePool : LinePool (Fin 4) CorridorArc (Fin 3) where
  line
    | 0 =>
      { origin := 0
        destination := 2
        walk := (TauCeti.ArrowWalk.nil 0).cons .step01 |>.cons .step12 }
    | 1 =>
      { origin := 1
        destination := 3
        walk := (TauCeti.ArrowWalk.nil 1).cons .step12 |>.cons .step23 }
    | 2 =>
      { origin := 0
        destination := 3
        walk := ((TauCeti.ArrowWalk.nil 0).cons .step01 |>.cons .step12).cons .step23 }

/-- Every candidate line in `corridorLinePool` is vertex-simple. -/
theorem corridorLinePool_isSimple : corridorLinePool.IsSimple := by
  intro l
  fin_cases l <;>
    simp [TransitLine.IsSimple, TauCeti.ArrowWalk.isPath_def, corridorLinePool]

/-- Total travel time along the express corridor line `corridorLinePool.line 2` equals `15`. -/
theorem corridorLinePool_length_two :
    (corridorLinePool.line 2).length corridorPTN = 15 := by
  simp [TransitLine.length, corridorLinePool, corridorPTN]
  norm_num

/-- Concrete line concept on the 4-station corridor selecting local lines `0` (frequency `2`) and
`1` (frequency `1`) while leaving express line `2` unselected (`0`). -/
def corridorLineConcept : LineConcept (Fin 3) where
  selected := {0, 1}
  freq
    | 0 => 2
    | 1 => 1
    | 2 => 0
  pos_of_mem l hl := by
    fin_cases l <;> simp at hl ⊢
  zero_of_notMem l hl := by
    fin_cases l <;> simp at hl ⊢

end Papers.arxiv_2405_10074
