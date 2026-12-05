module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04554.Network

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Resource-Extension Labeling Algorithm

Formalization of the cyclic resource-extension labeling algorithm, sink-rule counterexamples,
repaired soundness and completeness, and the six-step execution trace for `arXiv:2409.04554v2`
(*The Strength of Flow Refueling Location Problem Formulations and an Extension to Cyclic
Routing*) under standard Lean axioms. All declarations reside in
`namespace Papers.arxiv_2409_04554`.

## Main declarations

- `CyclicLabel`, `initCyclicLabel`, `extendCyclicLabel`, `CanExtendArc`, `CanExtendSinkPaper`,
  `CanExtendSink`, `walkLabel`, `WalkExtensionAdmissible`: cyclic labeling resource-extension
  functions and arc/sink feasibility predicates.
- `erratum_sink_rule_accepts_without_dest`,
  `erratum_sink_rule_strongly_connected_counterexample`: counterexamples showing that
  `CanExtendSinkPaper` accepts destination-avoiding charger cycles, including on a strongly
  connected symmetric road network with a nonempty candidate OD cycle set.
- `walkLabel_admissible_and_canExtendSink_iff`, `labelScore`, `figLabelling_trace`: repaired
  soundness and completeness equivalence, best-first scoring function, and six-step execution
  trace.

## Source correspondence

Formalizes Section 4.2 Cyclic Labeling (`main.tex:1263-1325`) of
`main.tex` (`arXiv:2409.04554v2`):

- `CyclicLabel`, `initCyclicLabel`, `extendCyclicLabel`, `CanExtendArc`, `CanExtendSink`,
  `walkLabel`, `WalkExtensionAdmissible`, `walkLabel_admissible_and_canExtendSink_iff`,
  `labelScore`, and `figLabelling_trace`.

## Formalization Notes

See `README.md#formalization-notes` for the sink extension rule (`main.tex:1281, 1314`)
checking only `ℓ_c + δ ≤ d` (`CanExtendSinkPaper`) without `visitedDest = true`: this accepts
closed walks through an off-route charging station that never visit the destination
(`erratum_sink_rule_accepts_without_dest`,
`erratum_sink_rule_strongly_connected_counterexample`), whereas requiring `visitedDest = true`
(and `charged = true`) in `CanExtendSink` yields exact equivalence
(`walkLabel_admissible_and_canExtendSink_iff`).
-/

public section

open TauCeti

namespace Papers.arxiv_2409_04554

/-! ### Cyclic Labeling Algorithm, Sink-Rule Counterexamples, and Exact Equivalence -/

section CyclicLabeling

/-- Resource-extension label `(c, b, ℓ_s, ℓ_c, δ)` for cyclic routing, representing the
initial-charge requirement by `⊤ : WithTop ℝ` before any charging station is visited. -/
@[ext]
structure CyclicLabel where
  /-- Whether at least one charging station has been visited (`c ∈ {0, 1}`). -/
  charged : Bool
  /-- Whether the destination node has been visited along an arc (`b ∈ {0, 1}`). -/
  visitedDest : Bool
  /-- Cumulative distance `ℓ_s` from the origin node. -/
  distFromStart : ℝ
  /-- Distance `ℓ_c` since the most recent charging station (or origin if `charged = false`). -/
  distFromCharger : ℝ
  /-- Distance `δ` from the origin to the first charging station, or `⊤` if `charged = false`. -/
  chargeAtStart : WithTop ℝ

/-- Initial label at the origin `o`: `(true, false, 0, 0, 0)` if `o ∈ S`, else
`(false, false, 0, 0, ⊤)`. -/
noncomputable def initCyclicLabel {V : Type*} (S : Set V) (o : V) : CyclicLabel := by
  classical
  exact if o ∈ S then ⟨true, false, 0, 0, (0 : ℝ)⟩ else ⟨false, false, 0, 0, ⊤⟩

/-- Resource-extension step updating label `l` along an arc of length `len` entering node `u₂`. -/
noncomputable def extendCyclicLabel {V : Type*} (S : Set V) (dest : V) (len : ℝ)
    (l : CyclicLabel) (u₂ : V) : CyclicLabel := by
  classical
  exact
    { charged := l.charged || decide (u₂ ∈ S)
      visitedDest := l.visitedDest || decide (u₂ = dest)
      distFromStart := l.distFromStart + len
      distFromCharger := if u₂ ∈ S then 0 else l.distFromCharger + len
      chargeAtStart :=
        if l.charged = false ∧ u₂ ∈ S then ((l.distFromStart + len : ℝ) : WithTop ℝ)
        else l.chargeAtStart }

/-- Arc extension feasibility condition: `ℓ_s + len ≤ L` and `ℓ_c + len ≤ d`. -/
def CanExtendArc (d L : ℝ) (l : CyclicLabel) (len : ℝ) : Prop :=
  l.distFromStart + len ≤ L ∧ l.distFromCharger + len ≤ d

lemma canExtendArc_def (d L : ℝ) (l : CyclicLabel) (len : ℝ) :
    CanExtendArc d L l len ↔ l.distFromStart + len ≤ L ∧ l.distFromCharger + len ≤ d :=
  Iff.rfl

/-- Unconditional sink extension predicate checking only `ℓ_c + δ ≤ d`, without requiring
`visitedDest = true`. -/
def CanExtendSinkPaper (d : ℝ) (l : CyclicLabel) : Prop :=
  (l.distFromCharger : WithTop ℝ) + l.chargeAtStart ≤ (d : WithTop ℝ)

lemma canExtendSinkPaper_def (d : ℝ) (l : CyclicLabel) :
    CanExtendSinkPaper d l ↔
      (l.distFromCharger : WithTop ℝ) + l.chargeAtStart ≤ (d : WithTop ℝ) :=
  Iff.rfl

/-- Repaired sink extension rule requiring `charged = true`, `visitedDest = true`, and
`ℓ_c + δ ≤ d`. -/
def CanExtendSink (d : ℝ) (l : CyclicLabel) : Prop :=
  l.charged = true ∧ l.visitedDest = true ∧
    (l.distFromCharger : WithTop ℝ) + l.chargeAtStart ≤ (d : WithTop ℝ)

lemma canExtendSink_def (d : ℝ) (l : CyclicLabel) :
    CanExtendSink d l ↔
      l.charged = true ∧ l.visitedDest = true ∧
        (l.distFromCharger : WithTop ℝ) + l.chargeAtStart ≤ (d : WithTop ℝ) :=
  Iff.rfl

/-- Label produced by folding `initCyclicLabel` and `extendCyclicLabel` along an `ArrowWalk` from
origin `o` to `u`. -/
noncomputable def walkLabel {V : Type*} (dnet : DigraphNetwork V) (S : Set V) (dest : V) {o : V} :
    ∀ {u : V}, ArrowWalk dnet.digraph.AdjHom o u → CyclicLabel
  | _, @Quiver.Path.nil _ .(_) _ => initCyclicLabel S o
  | _, @Quiver.Path.cons _ .(_) _ t x p _ =>
      extendCyclicLabel S dest (dnet.arcLen t x) (walkLabel dnet S dest p) x

@[simp]
lemma walkLabel_nil {V : Type*} (dnet : DigraphNetwork V) (S : Set V) (dest o : V) :
    walkLabel dnet S dest (ArrowWalk.nil o : ArrowWalk dnet.digraph.AdjHom o o) =
      initCyclicLabel S o := by rw [walkLabel]

@[simp]
lemma walkLabel_cons {V : Type*} (dnet : DigraphNetwork V) (S : Set V) (dest : V) {o t x : V}
    (p : ArrowWalk dnet.digraph.AdjHom o t) (e : dnet.digraph.AdjHom t x) :
    walkLabel dnet S dest (p.cons e) =
      extendCyclicLabel S dest (dnet.arcLen t x) (walkLabel dnet S dest p) x := by rw [walkLabel]

/-- Every arc step along `p` satisfies `CanExtendArc d L` for the prefix label. -/
def WalkExtensionAdmissible {V : Type*} (dnet : DigraphNetwork V) (S : Set V) (dest : V)
    (d L : ℝ) {o : V} : ∀ {u : V}, ArrowWalk dnet.digraph.AdjHom o u → Prop
  | _, @Quiver.Path.nil _ .(_) _ => True
  | _, @Quiver.Path.cons _ .(_) _ t x p _ =>
      WalkExtensionAdmissible dnet S dest d L p ∧
        CanExtendArc d L (walkLabel dnet S dest p) (dnet.arcLen t x)

@[simp]
lemma walkExtensionAdmissible_nil {V : Type*} (dnet : DigraphNetwork V) (S : Set V) (dest : V)
    (d L : ℝ) (o : V) :
    WalkExtensionAdmissible dnet S dest d L
      (ArrowWalk.nil o : ArrowWalk dnet.digraph.AdjHom o o) ↔ True :=
  Iff.rfl

@[simp]
lemma walkExtensionAdmissible_cons {V : Type*} (dnet : DigraphNetwork V) (S : Set V) (dest : V)
    (d L : ℝ) {o t x : V} (p : ArrowWalk dnet.digraph.AdjHom o t)
    (e : dnet.digraph.AdjHom t x) :
    WalkExtensionAdmissible dnet S dest d L (p.cons e) ↔
      WalkExtensionAdmissible dnet S dest d L p ∧
        CanExtendArc d L (walkLabel dnet S dest p) (dnet.arcLen t x) :=
  Iff.rfl

/-- Best-first label score: `dist v o` if `visitedDest = true`, else `dist v dest + dist dest o`.
-/
def labelScore {V : Type*} (dist : V → V → ℝ) (o dest v : V) (l : CyclicLabel) : ℝ :=
  if l.visitedDest then dist v o else dist v dest + dist dest o

lemma labelScore_def {V : Type*} (dist : V → V → ℝ) (o dest v : V) (l : CyclicLabel) :
    labelScore dist o dest v l =
      if l.visitedDest then dist v o else dist v dest + dist dest o := by rw [labelScore]

/-- Boolean adjacency predicate on `Fin 3` with bidirectional arcs `0 ↔ 2` and isolated `1`. -/
def erratum4Adj (u v : Fin 3) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 0)

/-- Three-vertex directed graph with bidirectional arcs `0 ↔ 2` and isolated vertex `1`. -/
def erratum4Digraph : Digraph (Fin 3) where
  Adj u v := erratum4Adj u v = true

/-- Weighted three-vertex directed network with bidirectional arcs `0 ↔ 2` of length `d / 3` and
isolated vertex `1`. -/
noncomputable def erratum4Network (d : ℝ) (hd : 0 ≤ d) : DigraphNetwork (Fin 3) where
  digraph := erratum4Digraph
  arcLen _ _ := d / 3
  arcLen_nonneg := by intro _ _; linarith

/-- Closed two-arc walk `0 → 2 → 0` avoiding destination vertex `1`. -/
def erratum4Cycle (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (erratum4Network d hd).digraph.AdjHom 0 0 :=
  ((ArrowWalk.nil 0).cons
    ⟨show (erratum4Network d hd).digraph.Adj 0 2 from (by decide : erratum4Adj 0 2 = true)⟩).cons
    ⟨show (erratum4Network d hd).digraph.Adj 2 0 from (by decide : erratum4Adj 2 0 = true)⟩

private lemma erratum4_walk_avoid_one {d : ℝ} {hd : 0 ≤ d} :
    ∀ {u : Fin 3} (p : ArrowWalk (erratum4Network d hd).digraph.AdjHom 0 u),
      (u = 0 ∨ u = 2) ∧ (1 : Fin 3) ∉ p.vertices := by
  have hall : ∀ a b : Fin 3, erratum4Adj a b = true → b = 0 ∨ b = 2 := by decide
  intro u p
  induction p with
  | nil => exact ⟨Or.inl rfl, by simp⟩
  | @cons t x p e ih =>
    have htx : x = 0 ∨ x = 2 := hall t x e.down
    refine ⟨htx, ?_⟩
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (hm | rfl)
    · exact ih.2 hm
    · rcases htx with h0 | h2 <;> exact absurd ‹_› (by decide)

/-- The destination-blind sink predicate `CanExtendSinkPaper` accepts an extension-admissible
closed walk visiting a charging station without visiting the destination, even when no closed walk
from `o` to `o` visits `dest`. -/
theorem erratum_sink_rule_accepts_without_dest {d L : ℝ} (hd : 0 < d) (hdL : d ≤ L) :
    let dnet := erratum4Network d hd.le
    let S : Set (Fin 3) := {2}
    let o : Fin 3 := 0
    let dest : Fin 3 := 1
    let c := erratum4Cycle d hd.le
    0 < c.length ∧
      WalkExtensionAdmissible dnet S dest d L c ∧
      CanExtendSinkPaper d (walkLabel dnet S dest c) ∧
      ¬ CanExtendSink d (walkLabel dnet S dest c) ∧
      dest ∉ c.vertices ∧
      ¬ ∃ c' : ArrowWalk dnet.digraph.AdjHom o o,
        dest ∈ c'.vertices ∧ dnet.IsCycleTraversable d S c' ∧ dnet.walkLength c' ≤ L := by
  classical
  dsimp only
  have hlen : 0 < (erratum4Cycle d hd.le).length := by
    rw [show (erratum4Cycle d hd.le).length = 2 from rfl]; decide
  have h0S : (0 : Fin 3) ∉ ({2} : Set (Fin 3)) := by decide
  have h2S : (2 : Fin 3) ∈ ({2} : Set (Fin 3)) := rfl
  have h2ne1 : (2 : Fin 3) ≠ 1 := by decide
  have h0ne1 : (0 : Fin 3) ≠ 1 := by decide
  have harc : ∀ u v, (erratum4Network d hd.le).arcLen u v = d / 3 := fun _ _ ↦ rfl
  have hl0 : walkLabel (erratum4Network d hd.le) {2} 1 (ArrowWalk.nil 0) =
      ⟨false, false, 0, 0, ⊤⟩ := by simp [initCyclicLabel, h0S]
  let e02 : (erratum4Network d hd.le).digraph.AdjHom 0 2 :=
    ⟨by change erratum4Adj 0 2 = true; decide⟩
  let e20 : (erratum4Network d hd.le).digraph.AdjHom 2 0 :=
    ⟨by change erratum4Adj 2 0 = true; decide⟩
  have hcyc : erratum4Cycle d hd.le = ((ArrowWalk.nil 0).cons e02).cons e20 := rfl
  have hl1 : walkLabel (erratum4Network d hd.le) {2} 1 ((ArrowWalk.nil 0).cons e02) =
      ⟨true, false, d / 3, 0, ((d / 3 : ℝ) : WithTop ℝ)⟩ := by
    simp [extendCyclicLabel, hl0, harc, h2S, h2ne1]
  have hl2 : walkLabel (erratum4Network d hd.le) {2} 1 (erratum4Cycle d hd.le) =
      ⟨true, false, d / 3 + d / 3, d / 3, ((d / 3 : ℝ) : WithTop ℝ)⟩ := by
    rw [hcyc, walkLabel_cons, hl1]; simp [extendCyclicLabel, harc, h0S, h0ne1]
  have hadm :
      WalkExtensionAdmissible (erratum4Network d hd.le) {2} 1 d L (erratum4Cycle d hd.le) := by
    rw [hcyc, walkExtensionAdmissible_cons, walkExtensionAdmissible_cons,
      walkExtensionAdmissible_nil]
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · rw [hl0, canExtendArc_def, harc]; constructor <;> linarith
    · rw [hl1, canExtendArc_def, harc]; constructor <;> linarith
  have hpaper : CanExtendSinkPaper d
      (walkLabel (erratum4Network d hd.le) {2} 1 (erratum4Cycle d hd.le)) := by
    rw [hl2, canExtendSinkPaper_def]; dsimp only
    rw [← WithTop.coe_add, WithTop.coe_le_coe]; linarith
  have hnot_sink : ¬ CanExtendSink d (walkLabel (erratum4Network d hd.le) {2} 1
      (erratum4Cycle d hd.le)) := by rw [hl2, canExtendSink_def]; simp
  have hnot_mem : (1 : Fin 3) ∉ (erratum4Cycle d hd.le).vertices :=
    (erratum4_walk_avoid_one (erratum4Cycle d hd.le)).2
  have hno_ex : ¬ ∃ c' : ArrowWalk (erratum4Network d hd.le).digraph.AdjHom 0 0,
      (1 : Fin 3) ∈ c'.vertices ∧
      (erratum4Network d hd.le).IsCycleTraversable d {2} c' ∧
      (erratum4Network d hd.le).walkLength c' ≤ L :=
    fun ⟨c', hc', _⟩ ↦ (erratum4_walk_avoid_one c').2 hc'
  exact ⟨hlen, hadm, hpaper, hnot_sink, hnot_mem, hno_ex⟩

/-- Symmetric boolean adjacency predicate on `Fin 3` with bidirectional arcs `0 ↔ 1` and `0 ↔ 2`.
-/
def sinkRuleSCAdj (u v : Fin 3) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 0 && v == 2) || (u == 2 && v == 0)

/-- Strongly connected symmetric three-vertex directed graph with hub `0` adjacent to `1` and `2`.
-/
def sinkRuleSCDigraph : Digraph (Fin 3) where
  Adj u v := sinkRuleSCAdj u v = true

/-- Strongly connected symmetric three-vertex directed network with bidirectional arcs `0 ↔ 1` of
length `d / 2`, bidirectional arcs `0 ↔ 2` of length `d / 3`, and `0` elsewhere. -/
noncomputable def sinkRuleSCNetwork (d : ℝ) (hd : 0 ≤ d) : DigraphNetwork (Fin 3) where
  digraph := sinkRuleSCDigraph
  arcLen u v :=
    if (u == 0 && v == 1) || (u == 1 && v == 0) then d / 2
    else if (u == 0 && v == 2) || (u == 2 && v == 0) then d / 3
    else 0
  arcLen_nonneg := by intro u v; split_ifs <;> linarith

/-- Candidate destination-visiting closed walk `0 → 1 → 0` of length `d` on `sinkRuleSCNetwork`.
-/
def sinkRuleSCDestCycle (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (sinkRuleSCNetwork d hd).digraph.AdjHom 0 0 :=
  ((ArrowWalk.nil 0).cons
    ⟨show (sinkRuleSCNetwork d hd).digraph.Adj 0 1 from
      (by decide : sinkRuleSCAdj 0 1 = true)⟩).cons
    ⟨show (sinkRuleSCNetwork d hd).digraph.Adj 1 0 from
      (by decide : sinkRuleSCAdj 1 0 = true)⟩

/-- Off-route charger closed walk `0 → 2 → 0` of length `2 * d / 3` on `sinkRuleSCNetwork`. -/
def sinkRuleSCChargerCycle (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (sinkRuleSCNetwork d hd).digraph.AdjHom 0 0 :=
  ((ArrowWalk.nil 0).cons
    ⟨show (sinkRuleSCNetwork d hd).digraph.Adj 0 2 from
      (by decide : sinkRuleSCAdj 0 2 = true)⟩).cons
    ⟨show (sinkRuleSCNetwork d hd).digraph.Adj 2 0 from
      (by decide : sinkRuleSCAdj 2 0 = true)⟩

private def sinkRuleSCWalkToZero {d : ℝ} {hd : 0 ≤ d} :
    (u : Fin 3) → ArrowWalk (sinkRuleSCNetwork d hd).digraph.AdjHom u 0
  | ⟨0, _⟩ => ArrowWalk.nil 0
  | ⟨1, _⟩ => (ArrowWalk.nil 1).cons ⟨(by decide : sinkRuleSCAdj 1 0 = true)⟩
  | ⟨2, _⟩ => (ArrowWalk.nil 2).cons ⟨(by decide : sinkRuleSCAdj 2 0 = true)⟩

private def sinkRuleSCWalkFromZero {d : ℝ} {hd : 0 ≤ d} :
    (v : Fin 3) → ArrowWalk (sinkRuleSCNetwork d hd).digraph.AdjHom 0 v
  | ⟨0, _⟩ => ArrowWalk.nil 0
  | ⟨1, _⟩ => (ArrowWalk.nil 0).cons ⟨(by decide : sinkRuleSCAdj 0 1 = true)⟩
  | ⟨2, _⟩ => (ArrowWalk.nil 0).cons ⟨(by decide : sinkRuleSCAdj 0 2 = true)⟩

private lemma arrowWalk_end_mem_vertices {V : Type*} {Q : V → V → Type*} {o : V} :
    ∀ {u : V} (p : ArrowWalk Q o u), u ∈ ArrowWalk.vertices p := by
  intro u p; induction p with | nil => simp | @cons _ _ _ _ _ => simp

private lemma sinkRuleSC_walkLength_lower {d : ℝ} (hd : 0 ≤ d) :
    ∀ {u : Fin 3} (p : ArrowWalk (sinkRuleSCNetwork d hd).digraph.AdjHom 0 u),
      (if (1 : Fin 3) ∈ ArrowWalk.vertices p then (if u = 1 then d / 2 else d) else 0) +
        (if (2 : Fin 3) ∈ ArrowWalk.vertices p then (if u = 2 then d / 3 else 2 * d / 3) else 0) ≤
        (sinkRuleSCNetwork d hd).walkLength p := by
  have hadj : ∀ a b : Fin 3, sinkRuleSCAdj a b = true →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by decide
  intro u p
  induction p with
  | nil => simp
  | @cons t x p e ih =>
    have ht_mem : t ∈ ArrowWalk.vertices p := arrowWalk_end_mem_vertices p
    rw [DigraphNetwork.walkLength_cons, ArrowWalk.vertices_cons, List.concat_eq_append]
    simp only [List.mem_append, List.mem_singleton]
    rcases hadj t x e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have harc : (sinkRuleSCNetwork d hd).arcLen 0 1 = d / 2 := by simp [sinkRuleSCNetwork]
      rw [harc]
      simp only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
        or_false, or_true, ↓reduceIte] at ih ⊢
      by_cases h1 : (1 : Fin 3) ∈ ArrowWalk.vertices p <;>
        simp only [h1, ↓reduceIte] at ih <;> linarith
    · have harc : (sinkRuleSCNetwork d hd).arcLen 1 0 = d / 2 := by simp [sinkRuleSCNetwork]
      rw [harc]
      simp only [ht_mem, true_or, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, or_false] at ih ⊢
      linarith
    · have harc : (sinkRuleSCNetwork d hd).arcLen 0 2 = d / 3 := by simp [sinkRuleSCNetwork]
      rw [harc]
      simp only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
        or_false, or_true, ↓reduceIte] at ih ⊢
      by_cases h2 : (2 : Fin 3) ∈ ArrowWalk.vertices p <;>
        simp only [h2, ↓reduceIte] at ih <;> linarith
    · have harc : (sinkRuleSCNetwork d hd).arcLen 2 0 = d / 3 := by simp [sinkRuleSCNetwork]
      rw [harc]
      simp only [ht_mem, true_or, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
        show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
        show (1 : Fin 3) ≠ 0 by decide, or_false] at ih ⊢
      linarith

/-- On the strongly connected symmetric three-vertex network `sinkRuleSCNetwork` with travel range
`d > 0`, length limit `L = d`, origin `0`, destination `1`, and charger set `S = {2}`: every pair
of vertices is mutually reachable by a directed walk, the candidate OD cycle `0 → 1 → 0` visits
`1` with length `d ≤ L`, no closed walk visiting `1` of length at most `L` is traversable under
`S = {2}`, yet the off-route closed walk `0 → 2 → 0` (length `2 * d / 3 ≤ L`) is
extension-admissible and accepted by `CanExtendSinkPaper` while rejected by `CanExtendSink`. -/
theorem erratum_sink_rule_strongly_connected_counterexample {d : ℝ} (hd : 0 < d) :
    let dnet := sinkRuleSCNetwork d hd.le
    let S : Set (Fin 3) := {2}
    let o : Fin 3 := 0
    let dest : Fin 3 := 1
    let L : ℝ := d
    let c_dest := sinkRuleSCDestCycle d hd.le
    let c_bad := sinkRuleSCChargerCycle d hd.le
    (∀ u v : Fin 3, dnet.digraph.Adj u v ↔ dnet.digraph.Adj v u) ∧
      (∀ u v : Fin 3, dnet.arcLen u v = dnet.arcLen v u) ∧
      (∀ u v : Fin 3, Nonempty (ArrowWalk dnet.digraph.AdjHom u v)) ∧
      dest ∈ c_dest.vertices ∧
      dnet.walkLength c_dest = L ∧
      ¬ (∃ c' : ArrowWalk dnet.digraph.AdjHom o o,
        dest ∈ c'.vertices ∧ dnet.IsCycleTraversable d S c' ∧ dnet.walkLength c' ≤ L) ∧
      0 < c_bad.length ∧
      dest ∉ c_bad.vertices ∧
      dnet.walkLength c_bad = 2 * d / 3 ∧
      WalkExtensionAdmissible dnet S dest d L c_bad ∧
      CanExtendSinkPaper d (walkLabel dnet S dest c_bad) ∧
      ¬ CanExtendSink d (walkLabel dnet S dest c_bad) := by
  classical
  dsimp only
  let dnet := sinkRuleSCNetwork d hd.le
  have hsymm_adj : ∀ u v : Fin 3, dnet.digraph.Adj u v ↔ dnet.digraph.Adj v u := by
    change ∀ u v : Fin 3, sinkRuleSCAdj u v = true ↔ sinkRuleSCAdj v u = true; decide
  have hsymm_len : ∀ u v : Fin 3, dnet.arcLen u v = dnet.arcLen v u := by
    intro u v
    have h01 : ((u == 0 && v == 1) || (u == 1 && v == 0)) =
        ((v == 0 && u == 1) || (v == 1 && u == 0)) := by revert u v; decide
    have h02 : ((u == 0 && v == 2) || (u == 2 && v == 0)) =
        ((v == 0 && u == 2) || (v == 2 && u == 0)) := by revert u v; decide
    dsimp only [dnet, sinkRuleSCNetwork]; rw [h01, h02]
  have hreach : ∀ u v : Fin 3, Nonempty (ArrowWalk dnet.digraph.AdjHom u v) :=
    fun u v ↦ ⟨(sinkRuleSCWalkToZero u).comp (sinkRuleSCWalkFromZero v)⟩
  have hdest_mem : (1 : Fin 3) ∈ (sinkRuleSCDestCycle d hd.le).vertices := by
    change (1 : Fin 3) ∈ [0, 1, 0]; decide
  have ha01 : dnet.arcLen 0 1 = d / 2 := by simp [dnet, sinkRuleSCNetwork]
  have ha10 : dnet.arcLen 1 0 = d / 2 := by simp [dnet, sinkRuleSCNetwork]
  have ha02 : dnet.arcLen 0 2 = d / 3 := by simp [dnet, sinkRuleSCNetwork]
  have ha20 : dnet.arcLen 2 0 = d / 3 := by simp [dnet, sinkRuleSCNetwork]
  have hdest_len : dnet.walkLength (sinkRuleSCDestCycle d hd.le) = d := by
    dsimp only [sinkRuleSCDestCycle]
    rw [DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_cons,
      DigraphNetwork.walkLength_nil, ha01, ha10]; ring
  have hno_trav : ¬ ∃ c' : ArrowWalk dnet.digraph.AdjHom 0 0,
      (1 : Fin 3) ∈ c'.vertices ∧ dnet.IsCycleTraversable d {2} c' ∧ dnet.walkLength c' ≤ d := by
    rintro ⟨c', h1c, htrav, hclen⟩
    obtain ⟨⟨v, hv, hvS⟩, -⟩ := DigraphNetwork.isCycleTraversable_iff.mp htrav
    rcases Set.mem_singleton_iff.mp hvS with rfl
    have hlow := sinkRuleSC_walkLength_lower hd.le c'
    simp only [h1c, hv, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide] at hlow
    linarith
  have hbad_pos : 0 < (sinkRuleSCChargerCycle d hd.le).length := by
    rw [show (sinkRuleSCChargerCycle d hd.le).length = 2 from rfl]; decide
  have hbad_avoid : (1 : Fin 3) ∉ (sinkRuleSCChargerCycle d hd.le).vertices := by
    change (1 : Fin 3) ∉ [0, 2, 0]; decide
  have hbad_len : dnet.walkLength (sinkRuleSCChargerCycle d hd.le) = 2 * d / 3 := by
    dsimp only [sinkRuleSCChargerCycle]
    rw [DigraphNetwork.walkLength_cons, DigraphNetwork.walkLength_cons,
      DigraphNetwork.walkLength_nil, ha02, ha20]; ring
  have h0S : (0 : Fin 3) ∉ ({2} : Set (Fin 3)) := by decide
  have h2S : (2 : Fin 3) ∈ ({2} : Set (Fin 3)) := rfl
  have h2ne1 : (2 : Fin 3) ≠ 1 := by decide
  have h0ne1 : (0 : Fin 3) ≠ 1 := by decide
  let e02 : dnet.digraph.AdjHom 0 2 := ⟨by change sinkRuleSCAdj 0 2 = true; decide⟩
  let e20 : dnet.digraph.AdjHom 2 0 := ⟨by change sinkRuleSCAdj 2 0 = true; decide⟩
  have hcyc : sinkRuleSCChargerCycle d hd.le = ((ArrowWalk.nil 0).cons e02).cons e20 := rfl
  have hl0 : walkLabel dnet {2} 1 (ArrowWalk.nil 0) = ⟨false, false, 0, 0, ⊤⟩ := by
    simp [initCyclicLabel, h0S]
  have hl1 : walkLabel dnet {2} 1 ((ArrowWalk.nil 0).cons e02) =
      ⟨true, false, d / 3, 0, ((d / 3 : ℝ) : WithTop ℝ)⟩ := by
    simp [extendCyclicLabel, hl0, ha02, h2S, h2ne1]
  have hl2 : walkLabel dnet {2} 1 (sinkRuleSCChargerCycle d hd.le) =
      ⟨true, false, d / 3 + d / 3, d / 3, ((d / 3 : ℝ) : WithTop ℝ)⟩ := by
    rw [hcyc, walkLabel_cons, hl1]; simp [extendCyclicLabel, ha20, h0S, h0ne1]
  have hadm : WalkExtensionAdmissible dnet {2} 1 d d (sinkRuleSCChargerCycle d hd.le) := by
    rw [hcyc, walkExtensionAdmissible_cons, walkExtensionAdmissible_cons,
      walkExtensionAdmissible_nil]
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · rw [hl0, canExtendArc_def, ha02]; constructor <;> linarith
    · rw [hl1, canExtendArc_def, ha20]; constructor <;> linarith
  have hpaper : CanExtendSinkPaper d (walkLabel dnet {2} 1 (sinkRuleSCChargerCycle d hd.le)) := by
    rw [hl2, canExtendSinkPaper_def]; dsimp only
    rw [← WithTop.coe_add, WithTop.coe_le_coe]; linarith
  have hnot_sink : ¬ CanExtendSink d (walkLabel dnet {2} 1 (sinkRuleSCChargerCycle d hd.le)) := by
    rw [hl2, canExtendSink_def]; simp
  exact ⟨hsymm_adj, hsymm_len, hreach, hdest_mem, hdest_len, hno_trav, hbad_pos, hbad_avoid,
    hbad_len, hadm, hpaper, hnot_sink⟩

private lemma walkLabel_distFromStart {V : Type*} (dnet : DigraphNetwork V) (S : Set V)
    (dest : V) {o : V} : ∀ {u : V} (p : ArrowWalk dnet.digraph.AdjHom o u),
    (walkLabel dnet S dest p).distFromStart = dnet.walkLength p
  | _, @Quiver.Path.nil _ .(_) _ => by
    classical
    simp [initCyclicLabel]
    split_ifs <;> rfl
  | _, @Quiver.Path.cons _ .(_) _ t x p e => by
    rw [walkLabel_cons, DigraphNetwork.walkLength_cons]
    simp [extendCyclicLabel, walkLabel_distFromStart dnet S dest p]

private lemma walkLabel_visitedDest_iff {V : Type*} (dnet : DigraphNetwork V) (S : Set V)
    (dest : V) {o : V} : ∀ {u : V} (p : ArrowWalk dnet.digraph.AdjHom o u),
    (walkLabel dnet S dest p).visitedDest = true ↔ dest ∈ p.vertices.tail
  | _, @Quiver.Path.nil _ .(_) _ => by
    classical
    simp [initCyclicLabel]
    split_ifs <;> simp
  | _, @Quiver.Path.cons _ .(_) _ t x p e => by
    classical
    rw [walkLabel_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
      List.tail_append_of_ne_nil (@Quiver.Path.vertices_ne_nil V ⟨dnet.digraph.AdjHom⟩ _ _ p)]
    dsimp only [extendCyclicLabel]
    rw [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton,
      walkLabel_visitedDest_iff dnet S dest p, eq_comm]

private lemma mem_vertices_iff_mem_tail_of_closed {V : Type*} {Q : V → V → Type*} {o : V}
    {c : ArrowWalk Q o o} (hc : 0 < c.length) (v : V) :
    v ∈ c.vertices ↔ v ∈ c.vertices.tail := by
  have hne : c.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨Q⟩ o o c
  have hcons : c.vertices = o :: c.vertices.tail := by
    conv_lhs => rw [← List.cons_head_tail hne]
    rw [@Quiver.Path.vertices_head_eq V ⟨Q⟩ o o c hne]
  have htail_ne : c.vertices.tail ≠ [] := by
    intro hnil
    have hlen : c.vertices.length = c.length + 1 :=
      @Quiver.Path.vertices_length V ⟨Q⟩ o o c
    rw [hcons, hnil, List.length_cons, List.length_nil] at hlen
    omega
  have hlast_tail : c.vertices.tail.getLast htail_ne = o := by
    have hlast : c.vertices.getLast hne = o := @Quiver.Path.vertices_getLast V ⟨Q⟩ o o c hne
    have hlc := List.getLast_cons (a := o) htail_ne
    calc c.vertices.tail.getLast htail_ne
        = (o :: c.vertices.tail).getLast (List.cons_ne_nil o c.vertices.tail) := hlc.symm
      _ = c.vertices.getLast hne := by simp only [← hcons]
      _ = o := hlast
  have ho_tail : o ∈ c.vertices.tail := by
    have hmem := List.getLast_mem htail_ne
    rwa [hlast_tail] at hmem
  rw [hcons, List.mem_cons, List.tail_cons]
  exact ⟨fun h ↦ h.elim (fun hr ↦ hr ▸ ho_tail) id, Or.inr⟩

private lemma walkLabel_charged_iff {V : Type*} (dnet : DigraphNetwork V) (S : Set V)
    (dest : V) {o : V} : ∀ {u : V} (p : ArrowWalk dnet.digraph.AdjHom o u),
    (walkLabel dnet S dest p).charged = true ↔ ∃ v ∈ p.vertices, v ∈ S
  | _, @Quiver.Path.nil _ .(_) _ => by
    classical
    simp only [walkLabel_nil, ArrowWalk.vertices_nil, List.mem_singleton, exists_eq_left,
      initCyclicLabel]
    split_ifs with h <;> simp [h]
  | _, @Quiver.Path.cons _ .(_) _ t x p e => by
    classical
    rw [walkLabel_cons, ArrowWalk.vertices_cons, List.concat_eq_append]
    dsimp only [extendCyclicLabel]
    rw [Bool.or_eq_true, decide_eq_true_eq, walkLabel_charged_iff dnet S dest p]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨v, hv, hvS⟩ | hx)
      · exact ⟨v, Or.inl hv, hvS⟩
      · exact ⟨x, Or.inr rfl, hx⟩
    · rintro ⟨v, hv | rfl, hvS⟩
      · exact Or.inl ⟨v, hv, hvS⟩
      · exact Or.inr hvS

private lemma arrowWalk_comp_cons_eq {V : Type*} {Q : V → V → Type*} {o t x : V}
    (p : ArrowWalk Q o t) (e : Q t x) :
    ∀ {w : V} (q : ArrowWalk Q x w),
      (p.cons e).comp q = p.comp (((ArrowWalk.nil t).cons e).comp q)
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ q a =>
    congrArg (fun z ↦ ArrowWalk.cons z a) (arrowWalk_comp_cons_eq p e q)

private lemma prefix_end_eq_cyclicVert {V : Type*} {Q : V → V → Type*} {o u : V}
    {c : ArrowWalk Q o o} {p : ArrowWalk Q o u} {q : ArrowWalk Q u o} (hcpq : c = p.comp q) :
    u = cyclicVert c (ArrowWalk.length p) := by
  have hclen : ArrowWalk.length c = ArrowWalk.length p + ArrowWalk.length q := by
    rw [hcpq]
    exact @Quiver.Path.length_comp V ⟨Q⟩ _ _ p _ q
  have hle : ArrowWalk.length p ≤ ArrowWalk.length c := by omega
  have hbound : ArrowWalk.length p < c.vertices.length := by
    change ArrowWalk.length p < (@Quiver.Path.vertices V ⟨Q⟩ o o c).length
    rw [@Quiver.Path.vertices_length V ⟨Q⟩ o o c]
    exact Nat.lt_succ_of_le hle
  rw [cyclicVert_eq_getElem_of_le c hle hbound]
  have hget : (p.comp q).vertices[ArrowWalk.length p]'(by rw [← hcpq]; exact hbound) = u := by
    have h := @Quiver.Path.vertices_comp_get_length_eq V ⟨Q⟩ o o u p q
    simp [ArrowWalk.vertices]
  subst hcpq
  exact hget.symm

private lemma cyclicSegLen_wrap {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) {s k : ℕ} (hs : s ≤ c.length) :
    cyclicSegLen dnet c s (c.length + k) =
      cyclicSegLen dnet c s c.length + cyclicSegLen dnet c 0 k := by
  rw [cyclicSegLen_def, cyclicSegLen_def, cyclicSegLen_def]
  rw [← Finset.sum_Ico_consecutive (fun r ↦ cyclicStepLen dnet c r) hs (Nat.le_add_right _ _)]
  congr 1
  have hcong := cyclicSegLen_congr_mod dnet c
    (show c.length % c.length = 0 % c.length by simp) k
  simpa [cyclicSegLen_def] using hcong

private lemma cyclicSegLen_mono_right {V : Type*} (dnet : DigraphNetwork V) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) {a b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    cyclicSegLen dnet c a b₁ ≤ cyclicSegLen dnet c a b₂ := by
  rw [cyclicSegLen_def, cyclicSegLen_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hb)
    fun _ _ _ ↦ cyclicStepLen_nonneg dnet c _

private lemma walkLabel_prefix_inv {V : Type*} (dnet : DigraphNetwork V) (S : Set V)
    (dest : V) {o : V} {c : ArrowWalk dnet.digraph.AdjHom o o} (hc : 0 < c.length) :
    ∀ {u : V} (p : ArrowWalk dnet.digraph.AdjHom o u) (q : ArrowWalk dnet.digraph.AdjHom u o),
      c = p.comp q →
      dnet.walkLength p = cyclicSegLen dnet c 0 (ArrowWalk.length p) ∧
      ((walkLabel dnet S dest p).charged = false →
        (∀ k ≤ ArrowWalk.length p, cyclicVert c k ∉ S) ∧
        (walkLabel dnet S dest p).distFromCharger = cyclicSegLen dnet c 0 (ArrowWalk.length p) ∧
        (walkLabel dnet S dest p).chargeAtStart = ⊤) ∧
      ((walkLabel dnet S dest p).charged = true →
        (∃ s₁ ≤ ArrowWalk.length p, cyclicVert c s₁ ∈ S ∧ (∀ t < s₁, cyclicVert c t ∉ S) ∧
          (walkLabel dnet S dest p).chargeAtStart = (cyclicSegLen dnet c 0 s₁ : WithTop ℝ)) ∧
        (∃ s₂ ≤ ArrowWalk.length p, cyclicVert c s₂ ∈ S ∧
          (∀ t, s₂ < t → t ≤ ArrowWalk.length p → cyclicVert c t ∉ S) ∧
          (walkLabel dnet S dest p).distFromCharger =
            cyclicSegLen dnet c s₂ (ArrowWalk.length p)))
  | _, @Quiver.Path.nil _ .(_) _, q, hcpq => by
    classical
    have h0 : cyclicVert c 0 = o := cyclicVert_zero c
    refine ⟨by simp, fun hch ↦ ?_, fun hch ↦ ?_⟩
    · have hoS : o ∉ S := fun hm ↦ by simp [initCyclicLabel, hm] at hch
      refine ⟨fun k hk ↦ ?_, by simp [initCyclicLabel, hoS], by simp [initCyclicLabel, hoS]⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk; rwa [h0]
    · have hoS : o ∈ S := by by_contra hnot; simp [initCyclicLabel, hnot] at hch
      refine ⟨⟨0, le_rfl, by rw [h0]; exact hoS, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim,
        by simp [initCyclicLabel, hoS]⟩, ⟨0, le_rfl, by rw [h0]; exact hoS,
        fun _ ht₁ ht₂ ↦ absurd (lt_of_lt_of_le ht₁ ht₂) (lt_irrefl _),
        by simp [initCyclicLabel, hoS]⟩⟩
  | _, @Quiver.Path.cons _ .(_) _ t x p e, q, hcpq => by
    classical
    have hcpq' : c = ArrowWalk.comp p
        (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil t) e) q) := by
      rw [← arrowWalk_comp_cons_eq]; exact hcpq
    obtain ⟨ih_len, ih_false, ih_true⟩ :=
      walkLabel_prefix_inv dnet S dest hc p
        (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil t) e) q) hcpq'
    have ht : t = cyclicVert c (ArrowWalk.length p) := prefix_end_eq_cyclicVert hcpq'
    have hx : x = cyclicVert c (ArrowWalk.length p + 1) :=
      prefix_end_eq_cyclicVert (p := ArrowWalk.cons p e) hcpq
    have harc : dnet.arcLen t x = cyclicStepLen dnet c (ArrowWalk.length p) := by
      rw [cyclicStepLen_def]; split_ifs; rw [← ht, ← hx]
    have hlen : dnet.walkLength (ArrowWalk.cons p e) =
        cyclicSegLen dnet c 0 (ArrowWalk.length p + 1) := by
      rw [DigraphNetwork.walkLength_cons, ih_len, harc,
        cyclicSegLen_eq_add_succ dnet c (Nat.zero_le _)]
    refine ⟨hlen, fun hch ↦ ?_, fun hch ↦ ?_⟩
    · have hch_p : (walkLabel dnet S dest p).charged = false := by
        rw [walkLabel_cons] at hch; dsimp only [extendCyclicLabel] at hch
        cases h' : (walkLabel dnet S dest p).charged <;> simp_all
      have hxS : x ∉ S := by
        rw [walkLabel_cons] at hch; dsimp only [extendCyclicLabel] at hch
        intro hx_mem; simp [hx_mem] at hch
      obtain ⟨ih_no, ih_dist, ih_cas⟩ := ih_false hch_p
      refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
      · have hk' : k ≤ ArrowWalk.length p + 1 := hk
        rcases Nat.le_succ_iff.mp hk' with hk'' | rfl
        · exact ih_no k hk''
        · rwa [← hx]
      · rw [walkLabel_cons]; dsimp only [extendCyclicLabel]
        simp only [hxS, ↓reduceIte, ih_dist, harc]
        change _ = cyclicSegLen dnet c 0 (ArrowWalk.length p + 1)
        rw [cyclicSegLen_eq_add_succ dnet c (Nat.zero_le _)]
      · rw [walkLabel_cons]; dsimp only [extendCyclicLabel]
        simp only [hxS, and_false, ↓reduceIte, ih_cas]
    · by_cases hxS : x ∈ S
      · refine ⟨?_, ?_⟩
        · cases hch_p : (walkLabel dnet S dest p).charged
          · obtain ⟨ih_no, _, _⟩ := ih_false hch_p
            refine ⟨ArrowWalk.length p + 1, le_rfl, hx ▸ hxS,
              fun k hk ↦ ih_no k (Nat.lt_succ_iff.mp hk), ?_⟩
            rw [walkLabel_cons]; dsimp only [extendCyclicLabel]
            simp only [hch_p, hxS, and_self, ↓reduceIte, walkLabel_distFromStart]
            rw [← DigraphNetwork.walkLength_cons, hlen]
          · obtain ⟨⟨s₁, hs₁_le, hs₁_mem, hs₁_min, hs₁_cas⟩, _⟩ := ih_true hch_p
            refine ⟨s₁, Nat.le_succ_of_le hs₁_le, hs₁_mem, hs₁_min, ?_⟩
            rw [walkLabel_cons]; dsimp only [extendCyclicLabel]
            simp only [hch_p, Bool.true_eq_false, false_and, ↓reduceIte, hs₁_cas]
        · refine ⟨ArrowWalk.length p + 1, le_rfl, hx ▸ hxS, ?_, ?_⟩
          · intro k hk₁ hk₂; have hk₂' : k ≤ ArrowWalk.length p + 1 := hk₂; omega
          · rw [walkLabel_cons]; dsimp only [extendCyclicLabel]
            simp only [hxS, ↓reduceIte]
            change 0 = cyclicSegLen dnet c (ArrowWalk.length p + 1) (ArrowWalk.length p + 1)
            rw [cyclicSegLen_self]
      · have hch_p : (walkLabel dnet S dest p).charged = true := by
          rw [walkLabel_cons] at hch; dsimp only [extendCyclicLabel] at hch
          cases h' : (walkLabel dnet S dest p).charged
          · simp [h', hxS] at hch
          · rfl
        obtain ⟨⟨s₁, hs₁_le, hs₁_mem, hs₁_min, hs₁_cas⟩,
          ⟨s₂, hs₂_le, hs₂_mem, hs₂_max, hs₂_dist⟩⟩ := ih_true hch_p
        refine ⟨⟨s₁, Nat.le_succ_of_le hs₁_le, hs₁_mem, hs₁_min, ?_⟩,
          ⟨s₂, Nat.le_succ_of_le hs₂_le, hs₂_mem, fun k hk₁ hk₂ ↦ ?_, ?_⟩⟩
        · rw [walkLabel_cons]; dsimp only [extendCyclicLabel]
          simp only [hch_p, Bool.true_eq_false, false_and, ↓reduceIte, hs₁_cas]
        · have hk₂' : k ≤ ArrowWalk.length p + 1 := hk₂
          rcases Nat.le_succ_iff.mp hk₂' with hk₂'' | rfl
          · exact hs₂_max k hk₁ hk₂''
          · rwa [← hx]
        · rw [walkLabel_cons]; dsimp only [extendCyclicLabel]
          simp only [hxS, ↓reduceIte, hs₂_dist, harc]
          change _ = cyclicSegLen dnet c s₂ (ArrowWalk.length p + 1)
          rw [cyclicSegLen_eq_add_succ dnet c hs₂_le]

private lemma walkExtensionAdmissible_of_comp {V : Type*} (dnet : DigraphNetwork V) (S : Set V)
    (dest : V) (d L : ℝ) {o u : V} (p : ArrowWalk dnet.digraph.AdjHom o u) :
    ∀ {w : V} (q : ArrowWalk dnet.digraph.AdjHom u w),
      WalkExtensionAdmissible dnet S dest d L (p.comp q) →
      WalkExtensionAdmissible dnet S dest d L p
  | _, @Quiver.Path.nil _ .(_) _, h => h
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e, h =>
    walkExtensionAdmissible_of_comp dnet S dest d L p q
      ((walkExtensionAdmissible_cons dnet S dest d L (p.comp q) e).mp h).1

private lemma b_sub_eq_of_station {V : Type*} (dnet : DigraphNetwork V) {o : V} {d : ℝ}
    {S : Set V} {c : ArrowWalk dnet.digraph.AdjHom o o} {b : ℕ → ℝ}
    (hstep : ∀ n,
      (cyclicVert c n ∈ S ∧ b (n + 1) = d - cyclicStepLen dnet c n) ∨
      (cyclicVert c n ∉ S ∧ b (n + 1) = b n - cyclicStepLen dnet c n))
    {r s : ℕ} (hrs : r ≤ s) (hr_mem : cyclicVert c r ∈ S)
    (hno : ∀ t, r < t → t ≤ s → cyclicVert c t ∉ S) :
    b (s + 1) = d - cyclicSegLen dnet c r (s + 1) := by
  induction s, hrs using Nat.le_induction with
  | base =>
    rcases hstep r with ⟨_, hbr⟩ | ⟨hnot, _⟩
    · rw [hbr, cyclicSegLen_eq_add_succ dnet c le_rfl, cyclicSegLen_self, zero_add]
    · exact absurd hr_mem hnot
  | succ s hrs ih =>
    have hs_no : cyclicVert c (s + 1) ∉ S := hno (s + 1) (by omega) le_rfl
    have ih' := ih fun t ht₁ ht₂ ↦ hno t ht₁ (Nat.le_succ_of_le ht₂)
    rcases hstep (s + 1) with ⟨hmem, _⟩ | ⟨_, hbs⟩
    · exact absurd hmem hs_no
    · rw [hbs, ih']
      conv_rhs => rw [cyclicSegLen_eq_add_succ dnet c (Nat.le_succ_of_le hrs)]
      ring

private lemma b_sub_eq_from_zero {V : Type*} (dnet : DigraphNetwork V) {o : V} {d : ℝ}
    {S : Set V} {c : ArrowWalk dnet.digraph.AdjHom o o} {b : ℕ → ℝ}
    (hstep : ∀ n,
      (cyclicVert c n ∈ S ∧ b (n + 1) = d - cyclicStepLen dnet c n) ∨
      (cyclicVert c n ∉ S ∧ b (n + 1) = b n - cyclicStepLen dnet c n)) :
    ∀ s : ℕ, (∀ t ≤ s, cyclicVert c t ∉ S) →
      b (s + 1) = b 0 - cyclicSegLen dnet c 0 (s + 1) := by
  intro s hno
  induction s with
  | zero =>
    rcases hstep 0 with ⟨hmem, _⟩ | ⟨_, hb0⟩
    · exact absurd hmem (hno 0 le_rfl)
    · rw [hb0, cyclicSegLen_eq_add_succ dnet c le_rfl, cyclicSegLen_self, zero_add]
  | succ s ih =>
    have hs_no : cyclicVert c (s + 1) ∉ S := hno (s + 1) le_rfl
    have ih' := ih fun t ht ↦ hno t (Nat.le_succ_of_le ht)
    rcases hstep (s + 1) with ⟨hmem, _⟩ | ⟨_, hbs⟩
    · exact absurd hmem hs_no
    · rw [hbs, ih']
      conv_rhs => rw [cyclicSegLen_eq_add_succ dnet c (Nat.zero_le _)]
      ring

private lemma exists_comp_cons_of_lt {V : Type*} {Q : V → V → Type*} {o : V}
    (c : ArrowWalk Q o o) {i : ℕ} (hi : i < c.length) :
    ∃ (t w : V) (p : ArrowWalk Q o t) (e : Q t w) (q : ArrowWalk Q w o),
      c = (p.cons e).comp q ∧ p.length = i := by
  obtain ⟨w, q₁, q₂, hcq, hq₁_len⟩ :=
    @Quiver.Path.exists_eq_comp_of_le_length V ⟨Q⟩ o o c (i + 1) (Nat.succ_le_of_lt hi)
  match q₁, hcq, hq₁_len with
  | @Quiver.Path.nil _ .(_) _, _, hlen => simp at hlen
  | @Quiver.Path.cons _ .(_) _ t _ p e, hcq, hlen =>
    exact ⟨t, w, p, e, q₂, hcq, by simpa using hlen⟩

private lemma walkExtensionAdmissible_of_trace {V : Type*} (dnet : DigraphNetwork V)
    (S : Set V) (dest : V) {o : V} {d L : ℝ} {c : ArrowWalk dnet.digraph.AdjHom o o}
    (hc : 0 < c.length) (hlen : dnet.walkLength c ≤ L) {b : ℕ → ℝ}
    (hb_bounds : ∀ n, 0 ≤ b n ∧ b n ≤ d)
    (hb_step : ∀ n,
      (cyclicVert c n ∈ S ∧ b (n + 1) = d - cyclicStepLen dnet c n) ∨
      (cyclicVert c n ∉ S ∧ b (n + 1) = b n - cyclicStepLen dnet c n)) :
    ∀ {u : V} (p : ArrowWalk dnet.digraph.AdjHom o u) (q : ArrowWalk dnet.digraph.AdjHom u o),
      c = p.comp q → WalkExtensionAdmissible dnet S dest d L p
  | _, @Quiver.Path.nil _ .(_) _, _, _ => trivial
  | _, @Quiver.Path.cons _ .(_) _ t x p e, q, hcpq => by
    have hcpq' :
        c = ArrowWalk.comp p (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil t) e) q) := by
      rw [← arrowWalk_comp_cons_eq]
      exact hcpq
    have ih_adm := walkExtensionAdmissible_of_trace dnet S dest hc hlen hb_bounds hb_step p
      (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil t) e) q) hcpq'
    rw [walkExtensionAdmissible_cons]
    refine ⟨ih_adm, ?_⟩
    rw [canExtendArc_def, walkLabel_distFromStart]
    have hlen_pe : dnet.walkLength p + dnet.arcLen t x ≤ L := by
      change dnet.walkLength (ArrowWalk.cons p e) ≤ L
      have hcomp_len : dnet.walkLength c =
          dnet.walkLength (ArrowWalk.cons p e) + dnet.walkLength q := by
        rw [hcpq]
        exact DigraphNetwork.walkLength_comp dnet (ArrowWalk.cons p e) q
      have hq_nn : 0 ≤ dnet.walkLength q := DigraphNetwork.walkLength_nonneg dnet q
      linarith
    refine ⟨hlen_pe, ?_⟩
    have ht : t = cyclicVert c (ArrowWalk.length p) := prefix_end_eq_cyclicVert hcpq'
    have hx : x = cyclicVert c (ArrowWalk.length p + 1) :=
      prefix_end_eq_cyclicVert (p := ArrowWalk.cons p e) hcpq
    have harc : dnet.arcLen t x = cyclicStepLen dnet c (ArrowWalk.length p) := by
      rw [cyclicStepLen_def]
      split_ifs
      rw [← ht, ← hx]
    rw [harc]
    have hpinv := walkLabel_prefix_inv dnet S dest hc p
      (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil t) e) q) hcpq'
    cases hch_p : (walkLabel dnet S dest p).charged
    · obtain ⟨hp_no, hp_dist, _⟩ := hpinv.2.1 hch_p
      have hb_eq := b_sub_eq_from_zero dnet hb_step (ArrowWalk.length p) hp_no
      have hb_nn := (hb_bounds (ArrowWalk.length p + 1)).1
      have hb_le := (hb_bounds 0).2
      rw [hp_dist, ← cyclicSegLen_eq_add_succ dnet c (Nat.zero_le _)]
      linarith
    · obtain ⟨_, ⟨s₂, hs₂_le, hs₂_mem, hs₂_max, hs₂_dist⟩⟩ := hpinv.2.2 hch_p
      have hb_eq := b_sub_eq_of_station dnet hb_step hs₂_le hs₂_mem hs₂_max
      have hb_nn := (hb_bounds (ArrowWalk.length p + 1)).1
      rw [hs₂_dist, ← cyclicSegLen_eq_add_succ dnet c hs₂_le]
      linarith

/-- **Repaired cyclic labeling soundness and completeness**: for `0 ≤ d` and any closed walk `c`
from `o` to `o` of positive length, `WalkExtensionAdmissible dnet S dest d L c ∧
CanExtendSink d (walkLabel dnet S dest c)` holds if and only if `c` is repeatedly traversable,
visits `dest`, and has length at most `L`. -/
theorem walkLabel_admissible_and_canExtendSink_iff {V : Type*} (dnet : DigraphNetwork V)
    (S : Set V) {o dest : V} {d L : ℝ} (hd : 0 ≤ d)
    {c : ArrowWalk dnet.digraph.AdjHom o o} (hc : 0 < c.length) :
    WalkExtensionAdmissible dnet S dest d L c ∧ CanExtendSink d (walkLabel dnet S dest c) ↔
      dnet.IsCycleTraversable d S c ∧ dest ∈ c.vertices ∧ dnet.walkLength c ≤ L := by
  constructor
  · rintro ⟨hadm, hsink⟩
    have hdest : dest ∈ c.vertices := (mem_vertices_iff_mem_tail_of_closed hc dest).mpr
      ((walkLabel_visitedDest_iff dnet S dest c).mp hsink.2.1)
    have hlen : dnet.walkLength c ≤ L := by
      cases c with
      | nil => simp at hc
      | @cons t _ p e =>
        have hcan := ((walkExtensionAdmissible_cons dnet S dest d L p e).mp hadm).2
        rw [canExtendArc_def, walkLabel_distFromStart] at hcan
        simpa [DigraphNetwork.walkLength_cons] using hcan.1
    refine ⟨?_, hdest, hlen⟩
    rw [dnet.isCycleTraversable_iff_forall_cycleCutFamily hd c]
    intro T hT
    rw [mem_cycleCutFamily_iff] at hT
    rcases hT with ⟨hzero, _⟩ | ⟨_, i, rfl⟩
    · omega
    obtain ⟨t, w, p, e, q₂, hcq, hp_len⟩ := exists_comp_cons_of_lt c i.2
    have hadm_pe := walkExtensionAdmissible_of_comp dnet S dest d L (p.cons e) q₂ (hcq ▸ hadm)
    have hcan := ((walkExtensionAdmissible_cons dnet S dest d L p e).mp hadm_pe).2
    have hcp_comp :
        c = ArrowWalk.comp p (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil t) e) q₂) := by
      rw [← arrowWalk_comp_cons_eq]; exact hcq
    have ht : t = cyclicVert c (ArrowWalk.length p) := prefix_end_eq_cyclicVert hcp_comp
    have hw : w = cyclicVert c (ArrowWalk.length p + 1) :=
      prefix_end_eq_cyclicVert (p := ArrowWalk.cons p e) hcq
    have harc : dnet.arcLen t w = cyclicStepLen dnet c i.1 := by
      rw [cyclicStepLen_def]; split_ifs; rw [← hp_len, ← ht, ← hw]
    rw [canExtendArc_def, harc] at hcan
    have hpinv := walkLabel_prefix_inv dnet S dest hc p
      (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil t) e) q₂) hcp_comp
    cases hch_p : (walkLabel dnet S dest p).charged
    · obtain ⟨hp_no, _, _⟩ := hpinv.2.1 hch_p
      have hc_inv := walkLabel_prefix_inv dnet S dest hc c (ArrowWalk.nil o) (by simp)
      obtain ⟨⟨s₁, hs₁_le, hs₁_mem, _, hs₁_cas⟩, ⟨s₂, hs₂_le, hs₂_mem, hs₂_max, hs₂_dist⟩⟩ :=
        hc_inv.2.2 hsink.1
      have hi_lt_s₁ : i.1 + 1 ≤ s₁ := by
        by_contra hlt; exact hp_no s₁ (by rw [hp_len]; omega) hs₁_mem
      have hs₁_le_s₂ : s₁ ≤ s₂ := by
        by_contra hlt; exact hs₂_max s₁ (by omega) hs₁_le hs₁_mem
      have hs₂_lt : s₂ < c.length := by
        rcases lt_or_eq_of_le hs₂_le with hlt | heq
        · exact hlt
        · have h0_mem : cyclicVert c 0 ∈ S := by
            rw [← cyclicVert_add_length c 0, zero_add, ← heq]; exact hs₂_mem
          exact absurd h0_mem (hp_no 0 (Nat.zero_le _))
      have hwrap_le : cyclicSegLen dnet c s₂ c.length + cyclicSegLen dnet c 0 s₁ ≤ d := by
        have hs_le := hsink.2.2
        rwa [hs₂_dist, hs₁_cas, ← WithTop.coe_add, WithTop.coe_le_coe] at hs_le
      have hseg_le : cyclicSegLen dnet c s₂ (c.length + (i.1 + 1)) ≤ d := by
        rw [cyclicSegLen_wrap dnet c hs₂_lt.le]
        have hmono := cyclicSegLen_mono_right dnet c hi_lt_s₁ (a := 0); linarith
      let m : ℕ := c.length + i.1 - s₂
      have hm_lt : m < c.length := by dsimp [m]; omega
      have hidx : c.length + i.1 - m = s₂ := by dsimp [m]; omega
      refine ⟨cyclicVert c s₂, Finset.mem_coe.mpr ?_, hs₂_mem⟩
      rw [mem_cycleCut_iff]
      refine ⟨m, hm_lt, ?_, by rw [hidx]⟩
      rw [hidx, show c.length + i.1 + 1 = c.length + (i.1 + 1) by omega]; exact hseg_le
    · obtain ⟨_, ⟨s₂, hs₂_le, hs₂_mem, _, hs₂_dist⟩⟩ := hpinv.2.2 hch_p
      have hseg_le : cyclicSegLen dnet c s₂ (i.1 + 1) ≤ d := by
        have h2 := hcan.2
        rwa [hs₂_dist, hp_len, ← cyclicSegLen_eq_add_succ dnet c (hp_len ▸ hs₂_le)] at h2
      let m : ℕ := i.1 - s₂
      have hm_lt : m < c.length := by dsimp [m]; omega
      have hidx : c.length + i.1 - m = c.length + s₂ := by dsimp [m]; omega
      have hvert_eq : cyclicVert c (c.length + s₂) = cyclicVert c s₂ := by
        rw [add_comm, cyclicVert_add_length]
      have hseg_eq : cyclicSegLen dnet c (c.length + s₂) (c.length + i.1 + 1) =
          cyclicSegLen dnet c s₂ (i.1 + 1) := by
        have hcong := cyclicSegLen_congr_mod dnet c
          (show (c.length + s₂) % c.length = s₂ % c.length by simp) (i.1 + 1 - s₂)
        rwa [show (c.length + s₂) + (i.1 + 1 - s₂) = c.length + i.1 + 1 by omega,
          show s₂ + (i.1 + 1 - s₂) = i.1 + 1 by omega] at hcong
      refine ⟨cyclicVert c s₂, Finset.mem_coe.mpr ?_, hs₂_mem⟩
      rw [mem_cycleCut_iff]
      exact ⟨m, hm_lt, hidx ▸ hseg_eq ▸ hseg_le, hidx ▸ hvert_eq⟩
  · rintro ⟨htrav, hdest, hlen⟩
    obtain ⟨⟨v₀, hv₀, hv₀S⟩, b, hb_bounds, hb_step⟩ :=
      DigraphNetwork.isCycleTraversable_iff.mp htrav
    have hadm : WalkExtensionAdmissible dnet S dest d L c :=
      walkExtensionAdmissible_of_trace dnet S dest hc hlen hb_bounds hb_step
        c (ArrowWalk.nil o) (by simp)
    refine ⟨hadm, ?_⟩
    rw [canExtendSink_def]
    have hch_c : (walkLabel dnet S dest c).charged = true :=
      (walkLabel_charged_iff dnet S dest c).mpr ⟨v₀, hv₀, hv₀S⟩
    have hvis_c : (walkLabel dnet S dest c).visitedDest = true :=
      (walkLabel_visitedDest_iff dnet S dest c).mpr
        ((mem_vertices_iff_mem_tail_of_closed hc dest).mp hdest)
    refine ⟨hch_c, hvis_c, ?_⟩
    have hc_inv := walkLabel_prefix_inv dnet S dest hc c (ArrowWalk.nil o) (by simp)
    obtain ⟨⟨s₁, hs₁_le, hs₁_mem, hs₁_min, hs₁_cas⟩,
      ⟨s₂, hs₂_le, hs₂_mem, hs₂_max, hs₂_dist⟩⟩ := hc_inv.2.2 hch_c
    rw [hs₂_dist, hs₁_cas, ← WithTop.coe_add, WithTop.coe_le_coe]
    by_cases hoS : o ∈ S
    · have hs₁_eq : s₁ = 0 := by
        by_contra hpos
        exact hs₁_min 0 (Nat.pos_of_ne_zero hpos) (by simpa [cyclicVert_zero] using hoS)
      have hs₂_eq : s₂ = c.length := by
        by_contra hlt
        have hc_mem : cyclicVert c c.length ∈ S := by
          rw [show cyclicVert c c.length = cyclicVert c (0 + c.length) by simp,
            cyclicVert_add_length, cyclicVert_zero]; exact hoS
        exact hs₂_max c.length (lt_of_le_of_ne hs₂_le hlt) le_rfl hc_mem
      rw [hs₁_eq, hs₂_eq, cyclicSegLen_self, cyclicSegLen_self, add_zero]; exact hd
    · have hs₁_pos : 0 < s₁ := by
        by_contra hle; obtain rfl : s₁ = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
        exact hoS (by simpa [cyclicVert_zero] using hs₁_mem)
      have hs₂_lt : s₂ < c.length := by
        rcases lt_or_eq_of_le hs₂_le with hlt | rfl
        · exact hlt
        · have hc_mem : cyclicVert c c.length ∈ S := hs₂_mem
          rw [show cyclicVert c c.length = cyclicVert c (0 + c.length) by simp,
            cyclicVert_add_length, cyclicVert_zero] at hc_mem
          exact absurd hc_mem hoS
      have hno_wrap : ∀ t, s₂ < t → t ≤ c.length + s₁ - 1 → cyclicVert c t ∉ S := by
        intro t ht₁ ht₂
        rcases le_or_gt t c.length with htle | htgt
        · exact hs₂_max t ht₁ htle
        · have hveq : cyclicVert c ((t - c.length) + c.length) =
              cyclicVert c (t - c.length) := cyclicVert_add_length c _
          rw [show (t - c.length) + c.length = t by omega] at hveq
          rw [hveq]; exact hs₁_min (t - c.length) (by omega)
      have hb_eq := b_sub_eq_of_station dnet hb_step (by omega : s₂ ≤ c.length + s₁ - 1)
        hs₂_mem hno_wrap
      rw [show c.length + s₁ - 1 + 1 = c.length + s₁ by omega] at hb_eq
      have hb_nn := (hb_bounds (c.length + s₁)).1
      rw [← cyclicSegLen_wrap dnet c hs₂_lt.le]; linarith

end CyclicLabeling

/-! ### Six-Step Execution Trace of Resource-Extension Labeling -/

section FigLabellingTrace

/-- Complete loopless three-vertex directed graph on `Fin 3`. -/
def figLabellingDigraph : Digraph (Fin 3) where
  Adj u v := u ≠ v

/-- Symmetric three-vertex network (`0` origin, `1` destination, `2` station) with off-diagonal
arc lengths `d / 3`. -/
noncomputable def figLabellingNetwork (d : ℝ) (hd : 0 ≤ d) : DigraphNetwork (Fin 3) where
  digraph := figLabellingDigraph
  arcLen u v := if u = v then 0 else d / 3
  arcLen_nonneg := by
    intro u v
    split_ifs <;> linarith

/-- Shortest-path distance function `D(u, v)` on `figLabellingNetwork`. -/
noncomputable def figLabellingDist (d : ℝ) (u v : Fin 3) : ℝ :=
  if u = v then 0 else d / 3

/-- Three-arc closed walk `0 → 1 → 2 → 0` of length `d` on `figLabellingNetwork`. -/
def figLabellingCycle (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (figLabellingNetwork d hd).digraph.AdjHom 0 0 :=
  (((ArrowWalk.nil 0).cons ⟨(by decide : (0 : Fin 3) ≠ 1)⟩).cons
    ⟨(by decide : (1 : Fin 3) ≠ 2)⟩).cons ⟨(by decide : (2 : Fin 3) ≠ 0)⟩

/-- Six-step execution trace of cyclic resource-extension labeling on `figLabellingNetwork`: exact
label tuples `l₁₀` through `l₅₁`, arc extension admissibility, minimum-score selections across
five expansion steps (breaking ties on `distFromStart` at step 4), sink acceptance of `l₅₀` at
step 6, and cyclic traversability of `0 → 1 → 2 → 0`. -/
theorem figLabelling_trace {d : ℝ} (hd : 0 < d) :
    let dnet := figLabellingNetwork d hd.le
    let dist := figLabellingDist d
    let S : Set (Fin 3) := {2}
    let o : Fin 3 := 0
    let dest : Fin 3 := 1
    let l₁₀ := initCyclicLabel S o
    let l₂₁ := extendCyclicLabel S dest (d / 3) l₁₀ 1
    let l₂₂ := extendCyclicLabel S dest (d / 3) l₁₀ 2
    let l₃₀ := extendCyclicLabel S dest (d / 3) l₂₁ 0
    let l₃₂ := extendCyclicLabel S dest (d / 3) l₂₁ 2
    let l₄₁ := extendCyclicLabel S dest (d / 3) l₃₀ 1
    let l₄₂ := extendCyclicLabel S dest (d / 3) l₃₀ 2
    let l₅₀ := extendCyclicLabel S dest (d / 3) l₃₂ 0
    let l₅₁ := extendCyclicLabel S dest (d / 3) l₃₂ 1
    l₁₀ = ⟨false, false, 0, 0, ⊤⟩ ∧
      l₂₁ = ⟨false, true, d / 3, d / 3, ⊤⟩ ∧
      l₂₂ = ⟨true, false, d / 3, 0, ((d / 3 : ℝ) : WithTop ℝ)⟩ ∧
      l₃₀ = ⟨false, true, 2 * d / 3, 2 * d / 3, ⊤⟩ ∧
      l₃₂ = ⟨true, true, 2 * d / 3, 0, ((2 * d / 3 : ℝ) : WithTop ℝ)⟩ ∧
      l₄₁ = ⟨false, true, d, d, ⊤⟩ ∧
      l₄₂ = ⟨true, true, d, 0, ((d : ℝ) : WithTop ℝ)⟩ ∧
      l₅₀ = ⟨true, true, d, d / 3, ((2 * d / 3 : ℝ) : WithTop ℝ)⟩ ∧
      l₅₁ = l₅₀ ∧
      CanExtendArc d d l₁₀ (d / 3) ∧ CanExtendArc d d l₂₁ (d / 3) ∧
      CanExtendArc d d l₃₀ (d / 3) ∧ CanExtendArc d d l₃₂ (d / 3) ∧
      ¬ CanExtendArc d d l₅₀ (d / 3) ∧
      labelScore dist o dest 0 l₁₀ = 2 * d / 3 ∧
      labelScore dist o dest 1 l₂₁ < labelScore dist o dest 2 l₂₂ ∧
      labelScore dist o dest 0 l₃₀ < labelScore dist o dest 2 l₃₂ ∧
      labelScore dist o dest 2 l₃₂ < labelScore dist o dest 2 l₂₂ ∧
      labelScore dist o dest 2 l₃₂ = d / 3 ∧
      labelScore dist o dest 1 l₄₁ = d / 3 ∧
      labelScore dist o dest 2 l₄₂ = d / 3 ∧
      l₃₂.distFromStart < l₄₁.distFromStart ∧
      l₃₂.distFromStart < l₄₂.distFromStart ∧
      labelScore dist o dest 0 l₅₀ < labelScore dist o dest 1 l₄₁ ∧
      ¬ CanExtendSink d l₁₀ ∧ ¬ CanExtendSink d l₃₀ ∧ CanExtendSink d l₅₀ ∧
      walkLabel dnet S dest (figLabellingCycle d hd.le) = l₅₀ ∧
      WalkExtensionAdmissible dnet S dest d d (figLabellingCycle d hd.le) ∧
      dnet.IsCycleTraversable d S (figLabellingCycle d hd.le) ∧
      dest ∈ (figLabellingCycle d hd.le).vertices ∧
      dnet.walkLength (figLabellingCycle d hd.le) ≤ d := by
  classical
  dsimp only
  let S : Set (Fin 3) := {2}
  let l₁₀ := initCyclicLabel S 0
  let l₂₁ := extendCyclicLabel S 1 (d / 3) l₁₀ 1
  let l₂₂ := extendCyclicLabel S 1 (d / 3) l₁₀ 2
  let l₃₀ := extendCyclicLabel S 1 (d / 3) l₂₁ 0
  let l₃₂ := extendCyclicLabel S 1 (d / 3) l₂₁ 2
  let l₄₁ := extendCyclicLabel S 1 (d / 3) l₃₀ 1
  let l₄₂ := extendCyclicLabel S 1 (d / 3) l₃₀ 2
  let l₅₀ := extendCyclicLabel S 1 (d / 3) l₃₂ 0
  let l₅₁ := extendCyclicLabel S 1 (d / 3) l₃₂ 1
  have h0S : (0 : Fin 3) ∉ S := by decide
  have h1S : (1 : Fin 3) ∉ S := by decide
  have h2S : (2 : Fin 3) ∈ S := rfl
  have h1ne2 : (1 : Fin 3) ≠ 2 := by decide
  have h0ne1 : (0 : Fin 3) ≠ 1 := by decide
  have h2ne1 : (2 : Fin 3) ≠ 1 := by decide
  have h1ne0 : (1 : Fin 3) ≠ 0 := by decide
  have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
  have hl10 : l₁₀ = ⟨false, false, 0, 0, ⊤⟩ := by
    dsimp only [l₁₀]; simp [initCyclicLabel, h0S]
  have hl21 : l₂₁ = ⟨false, true, d / 3, d / 3, ⊤⟩ := by
    dsimp only [l₂₁]; rw [hl10]; simp [extendCyclicLabel, h1S]
  have hl22 : l₂₂ = ⟨true, false, d / 3, 0, ((d / 3 : ℝ) : WithTop ℝ)⟩ := by
    dsimp only [l₂₂]; rw [hl10]; simp [extendCyclicLabel, h2S, h2ne1]
  have hl30 : l₃₀ = ⟨false, true, 2 * d / 3, 2 * d / 3, ⊤⟩ := by
    dsimp only [l₃₀]; rw [hl21]; ext <;> simp [extendCyclicLabel, h0S] <;> ring
  have hl32 : l₃₂ = ⟨true, true, 2 * d / 3, 0, ((2 * d / 3 : ℝ) : WithTop ℝ)⟩ := by
    dsimp only [l₃₂]; rw [hl21]
    simp only [extendCyclicLabel, h2S, Bool.false_or, decide_true, and_self, ↓reduceIte]
    congr 1
    · ring
    · rw [WithTop.coe_eq_coe]; ring
  have hl41 : l₄₁ = ⟨false, true, d, d, ⊤⟩ := by
    dsimp only [l₄₁]; rw [hl30]; ext <;> simp [extendCyclicLabel, h1S] <;> ring
  have hl42 : l₄₂ = ⟨true, true, d, 0, ((d : ℝ) : WithTop ℝ)⟩ := by
    dsimp only [l₄₂]; rw [hl30]
    simp only [extendCyclicLabel, h2S, Bool.false_or, decide_true, and_self, ↓reduceIte]
    congr 1
    · ring
    · rw [WithTop.coe_eq_coe]; ring
  have hl50 : l₅₀ = ⟨true, true, d, d / 3, ((2 * d / 3 : ℝ) : WithTop ℝ)⟩ := by
    dsimp only [l₅₀]; rw [hl32]; ext <;> simp [extendCyclicLabel, h0S]; ring
  have hl51 : l₅₁ = l₅₀ := by
    dsimp only [l₅₁, l₅₀]; rw [hl32]; simp [extendCyclicLabel, h1S, h0S]
  have ha01 : (figLabellingNetwork d hd.le).arcLen 0 1 = d / 3 := by
    simp [figLabellingNetwork, h0ne1]
  have ha12 : (figLabellingNetwork d hd.le).arcLen 1 2 = d / 3 := by
    simp [figLabellingNetwork, h1ne2]
  have ha20 : (figLabellingNetwork d hd.le).arcLen 2 0 = d / 3 := by
    simp [figLabellingNetwork, h2ne0]
  have hcan10 : CanExtendArc d d l₁₀ (d / 3) := by
    rw [hl10, canExtendArc_def]; constructor <;> linarith
  have hcan21 : CanExtendArc d d l₂₁ (d / 3) := by
    rw [hl21, canExtendArc_def]; constructor <;> linarith
  have hcan32 : CanExtendArc d d l₃₂ (d / 3) := by
    rw [hl32, canExtendArc_def]; constructor <;> linarith
  have hcyc_lbl : walkLabel (figLabellingNetwork d hd.le) S 1 (figLabellingCycle d hd.le) =
      l₅₀ := by
    dsimp only [figLabellingCycle, l₅₀, l₃₂, l₂₁, l₁₀]
    rw [walkLabel_cons, walkLabel_cons, walkLabel_cons, walkLabel_nil, ha01, ha12, ha20]
  have hadm : WalkExtensionAdmissible (figLabellingNetwork d hd.le) S 1 d d
      (figLabellingCycle d hd.le) := by
    dsimp only [figLabellingCycle]
    rw [walkExtensionAdmissible_cons, walkExtensionAdmissible_cons, walkExtensionAdmissible_cons,
      walkExtensionAdmissible_nil, ha01, ha12, ha20, walkLabel_cons, walkLabel_cons,
      walkLabel_nil, ha01, ha12]
    exact ⟨⟨⟨trivial, hcan10⟩, hcan21⟩, hcan32⟩
  have hsink50 : CanExtendSink d l₅₀ := by
    rw [hl50, canExtendSink_def]; refine ⟨rfl, rfl, ?_⟩
    dsimp only; rw [← WithTop.coe_add, WithTop.coe_le_coe]; linarith
  have hlen_pos : 0 < (figLabellingCycle d hd.le).length := by dsimp [figLabellingCycle]; decide
  have hequiv := (walkLabel_admissible_and_canExtendSink_iff
    (figLabellingNetwork d hd.le) S hd.le hlen_pos (L := d) (dest := 1)).mp
    ⟨hadm, hcyc_lbl ▸ hsink50⟩
  refine ⟨hl10, hl21, hl22, hl30, hl32, hl41, hl42, hl50, hl51, hcan10, hcan21, ?_, hcan32,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsink50, hcyc_lbl,
    hadm, hequiv.1, hequiv.2.1, hequiv.2.2⟩
  · change CanExtendArc d d l₃₀ (d / 3); rw [hl30, canExtendArc_def]; constructor <;> linarith
  · change ¬ CanExtendArc d d l₅₀ (d / 3); rw [hl50, canExtendArc_def]; rintro ⟨h1, _⟩; linarith
  · change labelScore (figLabellingDist d) 0 1 0 l₁₀ = 2 * d / 3
    rw [hl10]; simp [labelScore_def, figLabellingDist, h0ne1, h1ne0]; ring
  · change labelScore (figLabellingDist d) 0 1 1 l₂₁ < labelScore (figLabellingDist d) 0 1 2 l₂₂
    rw [hl21, hl22]; simp [labelScore_def, figLabellingDist, h1ne0, h2ne1]; linarith
  · change labelScore (figLabellingDist d) 0 1 0 l₃₀ < labelScore (figLabellingDist d) 0 1 2 l₃₂
    rw [hl30, hl32]; simp [labelScore_def, figLabellingDist, h2ne0]; linarith
  · change labelScore (figLabellingDist d) 0 1 2 l₃₂ < labelScore (figLabellingDist d) 0 1 2 l₂₂
    rw [hl32, hl22]; simp [labelScore_def, figLabellingDist, h2ne0, h2ne1, h1ne0]; linarith
  · change labelScore (figLabellingDist d) 0 1 2 l₃₂ = d / 3
    rw [hl32]; simp [labelScore_def, figLabellingDist, h2ne0]
  · change labelScore (figLabellingDist d) 0 1 1 l₄₁ = d / 3
    rw [hl41]; simp [labelScore_def, figLabellingDist, h1ne0]
  · change labelScore (figLabellingDist d) 0 1 2 l₄₂ = d / 3
    rw [hl42]; simp [labelScore_def, figLabellingDist, h2ne0]
  · change l₃₂.distFromStart < l₄₁.distFromStart; rw [hl32, hl41]; dsimp only; linarith
  · change l₃₂.distFromStart < l₄₂.distFromStart; rw [hl32, hl42]; dsimp only; linarith
  · change labelScore (figLabellingDist d) 0 1 0 l₅₀ < labelScore (figLabellingDist d) 0 1 1 l₄₁
    rw [hl50, hl41]; simp [labelScore_def, figLabellingDist, h1ne0]; linarith
  · change ¬ CanExtendSink d l₁₀; rw [canExtendSink_def, hl10]; simp
  · change ¬ CanExtendSink d l₃₀; rw [canExtendSink_def, hl30]; simp

end FigLabellingTrace


end Papers.arxiv_2409_04554
