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
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2405_10074.Defs
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Passenger Route Aggregation and Capacity Hierarchy (`arXiv:2405.10074`, Sections 3.1–3.2)

This module formalizes Sections 3.1 and 3.2 of Schmidt and Schöbel, *Planning and Optimizing
Transit Lines* (`arXiv:2405.10074`):

- **Change-and-Go Network (CGN)**: `CGNVertex`, `CGNArc` (driving, transfer, boarding, and
  alighting arcs), station projection `cgnVertexStation`, drive-arc extraction `cgnDriveArcs`,
  transfer counting `cgnTransferCount`, PTN walk projection `cgnWalkToPTN`, and the PTN projection
  theorem `cgnWalk_projects_to_ptnWalk`.
- **Event-Activity Network (EAN)**: `EANVertex`, `EANWalkArc` (trip-level driving, dwelling/waiting,
  transfer, boarding, and alighting arcs), trip assignment extraction `eanDriveTrips`, and CGN
  projection `eanWalkToCGN`.
- **Capacity Aggregation Hierarchy**: link-based (`IsLinkCapacityFeasible`), line-based
  (`IsLineCapacityFeasible`), and trip-based (`IsTripCapacityFeasible`) capacity feasibility,
  split-routing extensions (`IsSplitLineCapacityFeasible`, `IsSplitTripCapacityFeasible`),
  inactive-line exclusion (`inactive_line_not_used_of_isLineCapacityFeasible`), and the aggregation
  implications (`isLineCapacityFeasible_of_isTripCapacityFeasible`,
  `isLineCapacityFeasible_of_eanWalkToCGN`, `isLinkCapacityFeasible_of_isLineCapacityFeasible`,
  `isLinkCapacityFeasible_of_cgnWalkToPTN`, `isLinkCapacityFeasible_of_eanWalk`).
- **Strict Separation Illustration**: the 3-station, 3-line network (`FigCapacityArc`,
  `figCapacityLinePool`) proving the separation statements across link, direct-line,
  split-line, synchronized-trip, and balanced-trip capacity models.

## Main declarations

- `Papers.arxiv_2405_10074.CGNVertex`, `Papers.arxiv_2405_10074.CGNArc`,
  `Papers.arxiv_2405_10074.cgnVertexStation`, `Papers.arxiv_2405_10074.cgnDriveArcs`,
  `Papers.arxiv_2405_10074.cgnTransferCount`, `Papers.arxiv_2405_10074.cgnWalkToPTN`,
  `Papers.arxiv_2405_10074.cgnWalk_projects_to_ptnWalk`
- `Papers.arxiv_2405_10074.EANVertex`, `Papers.arxiv_2405_10074.EANWalkArc`,
  `Papers.arxiv_2405_10074.eanDriveTrips`, `Papers.arxiv_2405_10074.eanWalkToCGN`
- `Papers.arxiv_2405_10074.IsLinkCapacityFeasible`,
  `Papers.arxiv_2405_10074.IsLineCapacityFeasible`,
  `Papers.arxiv_2405_10074.IsTripCapacityFeasible`,
  `Papers.arxiv_2405_10074.IsMultiPathLineCapacityFeasible`,
  `Papers.arxiv_2405_10074.IsMultiPathTripCapacityFeasible`,
  `Papers.arxiv_2405_10074.inactive_line_not_used_of_isLineCapacityFeasible`,
  `Papers.arxiv_2405_10074.isLineCapacityFeasible_of_isTripCapacityFeasible`,
  `Papers.arxiv_2405_10074.isLineCapacityFeasible_of_eanWalkToCGN`,
  `Papers.arxiv_2405_10074.isLinkCapacityFeasible_of_isLineCapacityFeasible`,
  `Papers.arxiv_2405_10074.isLinkCapacityFeasible_of_cgnWalkToPTN`,
  `Papers.arxiv_2405_10074.isLinkCapacityFeasible_of_eanWalk`
- `Papers.arxiv_2405_10074.figCapacity_link_feasible`,
  `Papers.arxiv_2405_10074.figCapacity_direct_line_infeasible`,
  `Papers.arxiv_2405_10074.figCapacity_no_single_cgnRoute_feasible`,
  `Papers.arxiv_2405_10074.figCapacity_split_line_feasible`,
  `Papers.arxiv_2405_10074.figCapacity_multiPath_line_feasible`,
  `Papers.arxiv_2405_10074.figCapacity_sync_trip_infeasible`,
  `Papers.arxiv_2405_10074.figCapacity_balanced_trip_feasible`,
  `Papers.arxiv_2405_10074.figCapacity_multiPath_balanced_trip_feasible`

## Source correspondence

- `transit.tex` (`\label{sec-aggregation}`,
  equations `\eqref{demandPTN}`, `\eqref{demandCGN}`, `\eqref{demandEAN}`, and Figure
  `\ref{fig-capacity}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_10074

open Finset

universe u v w

/-! ### Change-and-Go Network (CGN) -/

/-- Vertex of the Change-and-Go Network (CGN): either a station-line pair `(v, l)` or a terminal
access vertex `terminal v` representing `(v, 0)` for origin/destination routing. -/
inductive CGNVertex (V : Type u) (L : Type w)
  | lineStop (v : V) (l : L)
  | terminal (v : V)
  deriving DecidableEq

/-- Directed arc of the Change-and-Go Network (CGN) induced by a line pool `pool`. -/
inductive CGNArc {V : Type u} {Arc : V → V → Type v} {L : Type w} (pool : LinePool V Arc L) :
    CGNVertex V L → CGNVertex V L → Type (max u v w)
  | drive {x y : V} (l : L) (e : Arc x y)
      (hmem : (pool.line l).ContainsArc ⟨x, y, e⟩) :
      CGNArc pool (.lineStop x l) (.lineStop y l)
  | transfer (v : V) (l₁ l₂ : L)
      (h₁ : (pool.line l₁).ContainsStation v)
      (h₂ : (pool.line l₂).ContainsStation v) :
      CGNArc pool (.lineStop v l₁) (.lineStop v l₂)
  | board (s : V) (l : L) (h : (pool.line l).ContainsStation s) :
      CGNArc pool (.terminal s) (.lineStop s l)
  | alight (t : V) (l : L) (h : (pool.line l).ContainsStation t) :
      CGNArc pool (.lineStop t l) (.terminal t)

/-- Underlying PTN station of a CGN vertex. -/
def cgnVertexStation {V : Type u} {L : Type w} : CGNVertex V L → V
  | .lineStop v _ => v
  | .terminal v => v

@[simp]
theorem cgnVertexStation_lineStop {V : Type u} {L : Type w} (v : V) (l : L) :
    cgnVertexStation (CGNVertex.lineStop v l) = v :=
  rfl

@[simp]
theorem cgnVertexStation_terminal {V : Type u} {L : Type w} (v : V) :
    cgnVertexStation (CGNVertex.terminal v : CGNVertex V L) = v :=
  rfl

/-- Extracts the `(PTNArc Arc × L)` driving pair from a CGN driving arc, or `none` otherwise. -/
def cgnArcDrive? {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} :
    ∀ {u w : CGNVertex V L}, CGNArc pool u w → Option (PTNArc Arc × L)
  | _, _, .drive l e _ => some (⟨_, _, e⟩, l)
  | _, _, .transfer _ _ _ _ _ => none
  | _, _, .board _ _ _ => none
  | _, _, .alight _ _ _ => none

/-- Sequence of `(PTNArc Arc × L)` driving pairs traversed along a CGN walk. -/
def cgnDriveArcs {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} :
    ∀ {w : CGNVertex V L}, TauCeti.ArrowWalk (CGNArc pool) u w → List (PTNArc Arc × L)
  | _, @Quiver.Path.nil _ .(_) _ => []
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
      match cgnArcDrive? e with
      | some x => cgnDriveArcs p ++ [x]
      | none => cgnDriveArcs p

@[simp]
theorem cgnDriveArcs_nil {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} (u : CGNVertex V L) :
    cgnDriveArcs (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk (CGNArc pool) u u) = [] :=
  rfl

@[simp]
theorem cgnDriveArcs_cons_drive {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} {x y : V} (l : L) (e : Arc x y)
    (hmem : (pool.line l).ContainsArc ⟨x, y, e⟩)
    (p : TauCeti.ArrowWalk (CGNArc pool) u (.lineStop x l)) :
    cgnDriveArcs (p.cons (.drive l e hmem)) = cgnDriveArcs p ++ [(⟨x, y, e⟩, l)] :=
  rfl

@[simp]
theorem cgnDriveArcs_cons_transfer {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} (v : V) (l₁ l₂ : L)
    (h₁ : (pool.line l₁).ContainsStation v) (h₂ : (pool.line l₂).ContainsStation v)
    (p : TauCeti.ArrowWalk (CGNArc pool) u (.lineStop v l₁)) :
    cgnDriveArcs (p.cons (.transfer v l₁ l₂ h₁ h₂)) = cgnDriveArcs p :=
  rfl

@[simp]
theorem cgnDriveArcs_cons_board {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} (s : V) (l : L)
    (h : (pool.line l).ContainsStation s)
    (p : TauCeti.ArrowWalk (CGNArc pool) u (.terminal s)) :
    cgnDriveArcs (p.cons (.board s l h)) = cgnDriveArcs p :=
  rfl

@[simp]
theorem cgnDriveArcs_cons_alight {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} (t : V) (l : L)
    (h : (pool.line l).ContainsStation t)
    (p : TauCeti.ArrowWalk (CGNArc pool) u (.lineStop t l)) :
    cgnDriveArcs (p.cons (.alight t l h)) = cgnDriveArcs p :=
  rfl

@[simp]
theorem cgnDriveArcs_comp {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u w z : CGNVertex V L}
    (p : TauCeti.ArrowWalk (CGNArc pool) u w)
    (q : TauCeti.ArrowWalk (CGNArc pool) w z) :
    cgnDriveArcs (p.comp q) = cgnDriveArcs p ++ cgnDriveArcs q := by
  induction q with
  | nil =>
    have hnil : p.comp (.nil w) = p := rfl
    rw [hnil, cgnDriveArcs_nil, List.append_nil]
  | cons q e ih =>
    have hcomp : p.comp (TauCeti.ArrowWalk.cons q e) =
        TauCeti.ArrowWalk.cons (p.comp q) e := rfl
    rw [hcomp]
    cases e <;> simp [ih, List.append_assoc]

/-- Every `(a, l)` driving pair appearing in `cgnDriveArcs p` belongs to line `l` of `pool`. -/
theorem containsArc_of_mem_cgnDriveArcs {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u w : CGNVertex V L}
    {p : TauCeti.ArrowWalk (CGNArc pool) u w} {a : PTNArc Arc} {l : L}
    (h : (a, l) ∈ cgnDriveArcs p) :
    (pool.line l).ContainsArc a := by
  induction p with
  | nil => simp at h
  | cons p e ih =>
    cases e with
    | drive l' e' hmem =>
      simp only [cgnDriveArcs_cons_drive, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with h | ⟨rfl, rfl⟩
      · exact ih h
      · exact hmem
    | transfer v l₁ l₂ h₁ h₂ =>
      simp only [cgnDriveArcs_cons_transfer] at h
      exact ih h
    | board s l' h' =>
      simp only [cgnDriveArcs_cons_board] at h
      exact ih h
    | alight t l' h' =>
      simp only [cgnDriveArcs_cons_alight] at h
      exact ih h

/-- Every `(a, l)` driving pair appearing in `cgnDriveArcs p` places `l` in `pool.arcLines a`. -/
theorem mem_arcLines_of_mem_cgnDriveArcs {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype L] {pool : LinePool V Arc L} {u w : CGNVertex V L}
    {p : TauCeti.ArrowWalk (CGNArc pool) u w} {a : PTNArc Arc} {l : L}
    (h : (a, l) ∈ cgnDriveArcs p) :
    l ∈ pool.arcLines a :=
  (pool.mem_arcLines_iff a l).mpr (containsArc_of_mem_cgnDriveArcs h)

/-- Returns `true` if a CGN arc is a line-to-line transfer arc, and `false` otherwise. -/
def cgnArcIsTransfer {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} :
    ∀ {u w : CGNVertex V L}, CGNArc pool u w → Bool
  | _, _, .transfer _ _ _ _ _ => true
  | _, _, .drive _ _ _ => false
  | _, _, .board _ _ _ => false
  | _, _, .alight _ _ _ => false

/-- Number of line-to-line transfer arcs traversed along a CGN walk. -/
def cgnTransferCount {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} :
    ∀ {w : CGNVertex V L}, TauCeti.ArrowWalk (CGNArc pool) u w → ℕ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
      if cgnArcIsTransfer e then cgnTransferCount p + 1 else cgnTransferCount p

@[simp]
theorem cgnTransferCount_nil {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} (u : CGNVertex V L) :
    cgnTransferCount (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk (CGNArc pool) u u) = 0 :=
  rfl

@[simp]
theorem cgnTransferCount_cons_transfer {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} (v : V) (l₁ l₂ : L)
    (h₁ : (pool.line l₁).ContainsStation v) (h₂ : (pool.line l₂).ContainsStation v)
    (p : TauCeti.ArrowWalk (CGNArc pool) u (.lineStop v l₁)) :
    cgnTransferCount (p.cons (.transfer v l₁ l₂ h₁ h₂)) = cgnTransferCount p + 1 :=
  rfl

@[simp]
theorem cgnTransferCount_cons_drive {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} {x y : V} (l : L) (e : Arc x y)
    (hmem : (pool.line l).ContainsArc ⟨x, y, e⟩)
    (p : TauCeti.ArrowWalk (CGNArc pool) u (.lineStop x l)) :
    cgnTransferCount (p.cons (.drive l e hmem)) = cgnTransferCount p :=
  rfl

@[simp]
theorem cgnTransferCount_cons_board {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} (s : V) (l : L)
    (h : (pool.line l).ContainsStation s)
    (p : TauCeti.ArrowWalk (CGNArc pool) u (.terminal s)) :
    cgnTransferCount (p.cons (.board s l h)) = cgnTransferCount p :=
  rfl

@[simp]
theorem cgnTransferCount_cons_alight {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} (t : V) (l : L)
    (h : (pool.line l).ContainsStation t)
    (p : TauCeti.ArrowWalk (CGNArc pool) u (.lineStop t l)) :
    cgnTransferCount (p.cons (.alight t l h)) = cgnTransferCount p :=
  rfl

@[simp]
theorem cgnTransferCount_comp {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u w z : CGNVertex V L}
    (p : TauCeti.ArrowWalk (CGNArc pool) u w)
    (q : TauCeti.ArrowWalk (CGNArc pool) w z) :
    cgnTransferCount (p.comp q) = cgnTransferCount p + cgnTransferCount q := by
  induction q with
  | nil =>
    have hnil : p.comp (.nil w) = p := rfl
    rw [hnil, cgnTransferCount_nil, Nat.add_zero]
  | cons q e ih =>
    have hcomp : p.comp (TauCeti.ArrowWalk.cons q e) =
        TauCeti.ArrowWalk.cons (p.comp q) e := rfl
    rw [hcomp]
    cases e <;> simp [ih, Nat.add_assoc]

/-- Appends a single CGN arc onto a projected PTN walk, keeping driving arcs and contracting
boarding, transfer, and alighting arcs. -/
def cgnStepPTN {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {s : V} {u w : CGNVertex V L}
    (q : TauCeti.ArrowWalk Arc s (cgnVertexStation u)) :
    CGNArc pool u w → TauCeti.ArrowWalk Arc s (cgnVertexStation w)
  | .drive _ e _ => q.cons e
  | .transfer _ _ _ _ _ => q
  | .board _ _ _ => q
  | .alight _ _ _ => q

/-- Canonical projection of a CGN walk to a PTN walk obtained by keeping driving arcs and
contracting boarding, transfer, and alighting arcs at their stations. -/
def cgnWalkToPTN {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u : CGNVertex V L} :
    ∀ {w : CGNVertex V L}, TauCeti.ArrowWalk (CGNArc pool) u w →
      TauCeti.ArrowWalk Arc (cgnVertexStation u) (cgnVertexStation w)
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil (cgnVertexStation u)
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => cgnStepPTN (cgnWalkToPTN p) e

private theorem cgnStepPTN_arrows {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {s : V} {u w : CGNVertex V L}
    (q : TauCeti.ArrowWalk Arc s (cgnVertexStation u)) (e : CGNArc pool u w) :
    (cgnStepPTN q e).arrows =
      match cgnArcDrive? e with
      | some (a, _) => q.arrows ++ [a]
      | none => q.arrows := by
  cases e with
  | drive _ e' _ => exact TauCeti.ArrowWalk.arrows_cons q e'
  | transfer _ _ _ _ _ => rfl
  | board _ _ _ => rfl
  | alight _ _ _ => rfl

@[simp]
theorem cgnWalkToPTN_arrows {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u w : CGNVertex V L}
    (p : TauCeti.ArrowWalk (CGNArc pool) u w) :
    (cgnWalkToPTN p).arrows = (cgnDriveArcs p).map Prod.fst := by
  induction p with
  | nil => simp [cgnWalkToPTN, cgnDriveArcs]
  | cons p e ih =>
    rw [cgnWalkToPTN, cgnStepPTN_arrows, cgnDriveArcs]
    cases cgnArcDrive? e <;> simp [ih]

/-- **PTN Projection Theorem**: every CGN walk `p` from `u` to `w` projects to a PTN walk from
`cgnVertexStation u` to `cgnVertexStation w` whose traversed PTN arcs equal
`(cgnDriveArcs p).map Prod.fst`. -/
theorem cgnWalk_projects_to_ptnWalk {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {u w : CGNVertex V L}
    (p : TauCeti.ArrowWalk (CGNArc pool) u w) :
    ∃ q : TauCeti.ArrowWalk Arc (cgnVertexStation u) (cgnVertexStation w),
      q.arrows = (cgnDriveArcs p).map Prod.fst :=
  ⟨cgnWalkToPTN p, cgnWalkToPTN_arrows p⟩

/-! ### Event-Activity Network (EAN) and Trip Assignments -/

/-- Vertex of the Event-Activity Network (EAN): an arrival event, a departure event for a specific
trip `trip : Fin (f l)` of line `l` at station `v`, or an origin/destination terminal node. -/
inductive EANVertex (V : Type u) (L : Type w) (f : L → ℕ)
  | arrival (v : V) (l : L) (trip : Fin (f l))
  | departure (v : V) (l : L) (trip : Fin (f l))
  | terminal (v : V)
  deriving DecidableEq

/-- Directed activity arc of the Event-Activity Network (EAN) induced by `pool` and frequencies
`f : L → ℕ`. -/
inductive EANWalkArc {V : Type u} {Arc : V → V → Type v} {L : Type w}
    (pool : LinePool V Arc L) (f : L → ℕ) :
    EANVertex V L f → EANVertex V L f → Type (max u v w)
  | drive {x y : V} (l : L) (trip : Fin (f l)) (e : Arc x y)
      (hmem : (pool.line l).ContainsArc ⟨x, y, e⟩) :
      EANWalkArc pool f (.departure x l trip) (.arrival y l trip)
  | wait (v : V) (l : L) (trip : Fin (f l))
      (h : (pool.line l).ContainsStation v) :
      EANWalkArc pool f (.arrival v l trip) (.departure v l trip)
  | transfer (v : V) (l₁ : L) (trip₁ : Fin (f l₁)) (l₂ : L) (trip₂ : Fin (f l₂))
      (h₁ : (pool.line l₁).ContainsStation v)
      (h₂ : (pool.line l₂).ContainsStation v) :
      EANWalkArc pool f (.arrival v l₁ trip₁) (.departure v l₂ trip₂)
  | board (s : V) (l : L) (trip : Fin (f l))
      (h : (pool.line l).ContainsStation s) :
      EANWalkArc pool f (.terminal s) (.departure s l trip)
  | alight (t : V) (l : L) (trip : Fin (f l))
      (h : (pool.line l).ContainsStation t) :
      EANWalkArc pool f (.arrival t l trip) (.terminal t)

/-- Extracts the `(PTNArc Arc × (l : L) × Fin (f l))` trip assignment from an EAN driving arc,
or `none` otherwise. -/
def eanArcTrip? {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} :
    ∀ {u w : EANVertex V L f}, EANWalkArc pool f u w →
      Option (PTNArc Arc × (l : L) × Fin (f l))
  | _, _, .drive l trip e _ => some ⟨⟨_, _, e⟩, l, trip⟩
  | _, _, .wait _ _ _ _ => none
  | _, _, .transfer _ _ _ _ _ _ _ => none
  | _, _, .board _ _ _ _ => none
  | _, _, .alight _ _ _ _ => none

/-- Trip-level driving assignments `PTNArc Arc × (l : L) × Fin (f l)` traversed along an
EAN walk. -/
def eanDriveTrips {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} {u : EANVertex V L f} :
    ∀ {w : EANVertex V L f}, TauCeti.ArrowWalk (EANWalkArc pool f) u w →
      List (PTNArc Arc × (l : L) × Fin (f l))
  | _, @Quiver.Path.nil _ .(_) _ => []
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
      match eanArcTrip? e with
      | some x => eanDriveTrips p ++ [x]
      | none => eanDriveTrips p

@[simp]
theorem eanDriveTrips_nil {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} (u : EANVertex V L f) :
    eanDriveTrips (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk (EANWalkArc pool f) u u) = [] :=
  rfl

@[simp]
theorem eanDriveTrips_cons_drive {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} {u : EANVertex V L f} {x y : V} (l : L)
    (trip : Fin (f l)) (e : Arc x y) (hmem : (pool.line l).ContainsArc ⟨x, y, e⟩)
    (p : TauCeti.ArrowWalk (EANWalkArc pool f) u (.departure x l trip)) :
    eanDriveTrips (p.cons (.drive l trip e hmem)) =
      eanDriveTrips p ++ [⟨⟨x, y, e⟩, l, trip⟩] :=
  rfl

@[simp]
theorem eanDriveTrips_cons_wait {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} {u : EANVertex V L f} (v : V) (l : L)
    (trip : Fin (f l)) (h : (pool.line l).ContainsStation v)
    (p : TauCeti.ArrowWalk (EANWalkArc pool f) u (.arrival v l trip)) :
    eanDriveTrips (p.cons (.wait v l trip h)) = eanDriveTrips p :=
  rfl

@[simp]
theorem eanDriveTrips_cons_transfer {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} {u : EANVertex V L f} (v : V) (l₁ : L)
    (trip₁ : Fin (f l₁)) (l₂ : L) (trip₂ : Fin (f l₂))
    (h₁ : (pool.line l₁).ContainsStation v) (h₂ : (pool.line l₂).ContainsStation v)
    (p : TauCeti.ArrowWalk (EANWalkArc pool f) u (.arrival v l₁ trip₁)) :
    eanDriveTrips (p.cons (.transfer v l₁ trip₁ l₂ trip₂ h₁ h₂)) = eanDriveTrips p :=
  rfl

@[simp]
theorem eanDriveTrips_cons_board {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} {u : EANVertex V L f} (s : V) (l : L)
    (trip : Fin (f l)) (h : (pool.line l).ContainsStation s)
    (p : TauCeti.ArrowWalk (EANWalkArc pool f) u (.terminal s)) :
    eanDriveTrips (p.cons (.board s l trip h)) = eanDriveTrips p :=
  rfl

@[simp]
theorem eanDriveTrips_cons_alight {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} {u : EANVertex V L f} (t : V) (l : L)
    (trip : Fin (f l)) (h : (pool.line l).ContainsStation t)
    (p : TauCeti.ArrowWalk (EANWalkArc pool f) u (.arrival t l trip)) :
    eanDriveTrips (p.cons (.alight t l trip h)) = eanDriveTrips p :=
  rfl

/-- Projection of an EAN vertex to its corresponding CGN vertex by forgetting trip indices. -/
def eanVertexToCGN {V : Type u} {L : Type w} {f : L → ℕ} :
    EANVertex V L f → CGNVertex V L
  | .arrival v l _ => .lineStop v l
  | .departure v l _ => .lineStop v l
  | .terminal v => .terminal v

/-- Appends a single EAN activity arc onto a projected CGN walk, forgetting trip indices and
contracting dwell activities. -/
def eanStepCGN {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} {s : CGNVertex V L} {u w : EANVertex V L f}
    (q : TauCeti.ArrowWalk (CGNArc pool) s (eanVertexToCGN u)) :
    EANWalkArc pool f u w → TauCeti.ArrowWalk (CGNArc pool) s (eanVertexToCGN w)
  | .drive l _ e hmem => q.cons (.drive l e hmem)
  | .wait _ _ _ _ => q
  | .transfer v l₁ _ l₂ _ h₁ h₂ => q.cons (.transfer v l₁ l₂ h₁ h₂)
  | .board s' l _ h => q.cons (.board s' l h)
  | .alight t l _ h => q.cons (.alight t l h)

/-- Projection of an EAN walk to a CGN walk by forgetting trip indices and contracting dwell
activities. -/
def eanWalkToCGN {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} {u : EANVertex V L f} :
    ∀ {w : EANVertex V L f}, TauCeti.ArrowWalk (EANWalkArc pool f) u w →
      TauCeti.ArrowWalk (CGNArc pool) (eanVertexToCGN u) (eanVertexToCGN w)
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil (eanVertexToCGN u)
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => eanStepCGN (eanWalkToCGN p) e

private theorem cgnDriveArcs_eanStepCGN {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} {s : CGNVertex V L} {u w : EANVertex V L f}
    (q : TauCeti.ArrowWalk (CGNArc pool) s (eanVertexToCGN u)) (e : EANWalkArc pool f u w) :
    cgnDriveArcs (eanStepCGN q e) =
      match eanArcTrip? e with
      | some ⟨a, l, _⟩ => cgnDriveArcs q ++ [(a, l)]
      | none => cgnDriveArcs q := by
  cases e with
  | drive l _ e' hmem => exact cgnDriveArcs_cons_drive l e' hmem q
  | wait _ _ _ _ => rfl
  | transfer v l₁ _ l₂ _ h₁ h₂ => exact cgnDriveArcs_cons_transfer v l₁ l₂ h₁ h₂ q
  | board s' l _ h => exact cgnDriveArcs_cons_board s' l h q
  | alight t l _ h => exact cgnDriveArcs_cons_alight t l h q

@[simp]
theorem cgnDriveArcs_eanWalkToCGN {V : Type u} {Arc : V → V → Type v} {L : Type w}
    {pool : LinePool V Arc L} {f : L → ℕ} {u w : EANVertex V L f}
    (p : TauCeti.ArrowWalk (EANWalkArc pool f) u w) :
    cgnDriveArcs (eanWalkToCGN p) = (eanDriveTrips p).map fun x ↦ (x.1, x.2.1) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [eanWalkToCGN, cgnDriveArcs_eanStepCGN, eanDriveTrips]
    cases eanArcTrip? e <;> simp [ih]

/-! ### Link-, Line-, and Trip-Based Capacity Aggregation -/

/-- **Link-based capacity feasibility** (`\eqref{demandPTN}`): on every PTN link `a`, the combined
capacity `∑ l ∈ pool.arcLines a, f_l * Q_l` of lines traversing `a` is at least the total demand
`d_a` of active OD pairs routed across `a`. -/
def IsLinkCapacityFeasible {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [Fintype L] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)]
    (pool : LinePool V Arc L) (Q : L → ℝ) (f : L → ℕ) (od : ODMatrix V ℝ)
    (ptnRoute : ∀ s t : V, (s, t) ∈ od.activePairs → TauCeti.ArrowWalk Arc s t) : Prop :=
  ∀ a, ∑ l ∈ pool.arcLines a, (f l : ℝ) * Q l ≥
    ∑ p ∈ od.activePairs.attach,
      if a ∈ (ptnRoute p.1.1 p.1.2 p.2).arrows then od.demand p.1.1 p.1.2 else 0

/-- **Line-based capacity feasibility** (`\eqref{demandCGN}`): for every PTN link `a` and candidate
line `l`, the line capacity `f_l * Q_l` is at least the total demand `d_{a, l}` of active OD pairs
whose CGN route traverses the driving arc `(a, l)`. -/
def IsLineCapacityFeasible {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    (pool : LinePool V Arc L) (Q : L → ℝ) (f : L → ℕ) (od : ODMatrix V ℝ)
    (cgnRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (CGNArc pool) (.terminal s) (.terminal t)) : Prop :=
  ∀ a l, (f l : ℝ) * Q l ≥
    ∑ p ∈ od.activePairs.attach,
      if (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2) then
        od.demand p.1.1 p.1.2
      else 0

/-- **Trip-based capacity feasibility** (`\eqref{demandEAN}`): for every PTN link `a`, line `l`, and
operated trip `trip : Fin (f l)`, the vehicle capacity `Q_l` is at least the total demand
`d_{a, l, trip}` of active OD pairs whose EAN route traverses `⟨a, l, trip⟩`. -/
def IsTripCapacityFeasible {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    (pool : LinePool V Arc L) (Q : L → ℝ) (f : L → ℕ) (od : ODMatrix V ℝ)
    (eanRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (EANWalkArc pool f) (.terminal s) (.terminal t)) : Prop :=
  ∀ (a : PTNArc Arc) (l : L) (trip : Fin (f l)),
    Q l ≥ ∑ p ∈ od.activePairs.attach,
      if ⟨a, l, trip⟩ ∈ eanDriveTrips (eanRoute p.1.1 p.1.2 p.2) then
        od.demand p.1.1 p.1.2
      else 0

/-- Multi-group (split-demand) line-based capacity feasibility: when OD demand is partitioned across
passenger groups `i : κ` taking distinct CGN routes `cgnRoute i`, the total demand on `(a, l)`
across all groups is bounded by `f_l * Q_l`. -/
def IsSplitLineCapacityFeasible {V : Type u} {Arc : V → V → Type v} {L : Type w} {κ : Type*}
    [Fintype V] [Fintype κ] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    (pool : LinePool V Arc L) (Q : L → ℝ) (f : L → ℕ) (subOD : κ → ODMatrix V ℝ)
    (cgnRoute : ∀ i : κ, ∀ s t : V, (s, t) ∈ (subOD i).activePairs →
      TauCeti.ArrowWalk (CGNArc pool) (.terminal s) (.terminal t)) : Prop :=
  ∀ a l, (f l : ℝ) * Q l ≥
    ∑ i : κ, ∑ p ∈ (subOD i).activePairs.attach,
      if (a, l) ∈ cgnDriveArcs (cgnRoute i p.1.1 p.1.2 p.2) then
        (subOD i).demand p.1.1 p.1.2
      else 0

/-- Multi-group (split-demand) trip-based capacity feasibility: when OD demand is partitioned across
passenger groups `i : κ` taking distinct EAN routes `eanRoute i`, the total demand on
`⟨a, l, trip⟩` across all groups is bounded by `Q_l`. -/
def IsSplitTripCapacityFeasible {V : Type u} {Arc : V → V → Type v} {L : Type w} {κ : Type*}
    [Fintype V] [Fintype κ] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    (pool : LinePool V Arc L) (Q : L → ℝ) (f : L → ℕ) (subOD : κ → ODMatrix V ℝ)
    (eanRoute : ∀ i : κ, ∀ s t : V, (s, t) ∈ (subOD i).activePairs →
      TauCeti.ArrowWalk (EANWalkArc pool f) (.terminal s) (.terminal t)) : Prop :=
  ∀ (a : PTNArc Arc) (l : L) (trip : Fin (f l)),
    Q l ≥ ∑ i : κ, ∑ p ∈ (subOD i).activePairs.attach,
      if ⟨a, l, trip⟩ ∈ eanDriveTrips (eanRoute i p.1.1 p.1.2 p.2) then
        (subOD i).demand p.1.1 p.1.2
      else 0

private theorem active_demand_ite_nonneg {V : Type u} [Fintype V]
    (od : ODMatrix V ℝ) (P : Prop) [Decidable P] (p : V × V)
    (hp : p ∈ od.activePairs) :
    0 ≤ if P then od.demand p.1 p.2 else 0 := by
  split_ifs
  · exact le_of_lt ((od.mem_activePairs_iff p.1 p.2).mp hp)
  · exact le_rfl

/-- **Inactive-line exclusion theorem**: under line-based capacity feasibility
(`IsLineCapacityFeasible`), any unselected line `l` (`f l = 0`) cannot carry any active OD pair
along any PTN link `a`. -/
theorem inactive_line_not_used_of_isLineCapacityFeasible
    {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    {pool : LinePool V Arc L} {Q : L → ℝ} {f : L → ℕ} {od : ODMatrix V ℝ}
    {cgnRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (CGNArc pool) (.terminal s) (.terminal t)}
    (hFeas : IsLineCapacityFeasible pool Q f od cgnRoute) {l : L} (hf0 : f l = 0)
    {s t : V} (hst : (s, t) ∈ od.activePairs) (a : PTNArc Arc) :
    (a, l) ∉ cgnDriveArcs (cgnRoute s t hst) := by
  intro hal
  have hbound :
      ∑ p ∈ od.activePairs.attach,
        (if (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2) then
          od.demand p.1.1 p.1.2
        else 0) ≤
      (f l : ℝ) * Q l :=
    hFeas a l
  rw [hf0, Nat.cast_zero, zero_mul] at hbound
  have hsingle :
      (if (a, l) ∈ cgnDriveArcs (cgnRoute s t hst) then od.demand s t else 0) ≤
      ∑ p ∈ od.activePairs.attach,
        (if (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2) then
          od.demand p.1.1 p.1.2
        else 0) :=
    Finset.single_le_sum
      (f := fun p : {x : V × V // x ∈ od.activePairs} ↦
        if (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2) then
          od.demand p.1.1 p.1.2
        else 0)
      (fun p _ ↦ active_demand_ite_nonneg od
        ((a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2)) p.1 p.2)
      (Finset.mem_attach od.activePairs ⟨(s, t), hst⟩)
  simp [hal] at hsingle
  have hpos : 0 < od.demand s t := (od.mem_activePairs_iff s t).mp hst
  linarith

/-- **Trip-to-line capacity aggregation**: if trip-based capacity (`IsTripCapacityFeasible`) holds
and every active OD pair `(s, t)` traversing `(a, l)` in `cgnRoute s t hst` uses at least one trip
`trip : Fin (f l)` of `(a, l)` in `eanRoute s t hst`, then line-based capacity
(`IsLineCapacityFeasible`) holds. -/
theorem isLineCapacityFeasible_of_isTripCapacityFeasible
    {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    {pool : LinePool V Arc L} {Q : L → ℝ} {f : L → ℕ} {od : ODMatrix V ℝ}
    {cgnRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (CGNArc pool) (.terminal s) (.terminal t)}
    {eanRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (EANWalkArc pool f) (.terminal s) (.terminal t)}
    (hTrip : IsTripCapacityFeasible pool Q f od eanRoute)
    (hcov : ∀ s t (hst : (s, t) ∈ od.activePairs) a l,
      (a, l) ∈ cgnDriveArcs (cgnRoute s t hst) →
        ∃ trip : Fin (f l), ⟨a, l, trip⟩ ∈ eanDriveTrips (eanRoute s t hst)) :
    IsLineCapacityFeasible pool Q f od cgnRoute := by
  intro a l
  have hpair : ∀ p ∈ od.activePairs.attach,
      (if (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2) then
        od.demand p.1.1 p.1.2
      else 0) ≤
      ∑ trip : Fin (f l),
        if ⟨a, l, trip⟩ ∈ eanDriveTrips (eanRoute p.1.1 p.1.2 p.2) then
          od.demand p.1.1 p.1.2
        else 0 := by
    intro p _
    split_ifs with hmem
    · obtain ⟨trip₀, htrip₀⟩ := hcov p.1.1 p.1.2 p.2 a l hmem
      have hle := Finset.single_le_sum
        (f := fun trip : Fin (f l) ↦
          if ⟨a, l, trip⟩ ∈ eanDriveTrips (eanRoute p.1.1 p.1.2 p.2) then
            od.demand p.1.1 p.1.2
          else 0)
        (fun trip _ ↦ active_demand_ite_nonneg od
          (⟨a, l, trip⟩ ∈ eanDriveTrips (eanRoute p.1.1 p.1.2 p.2)) p.1 p.2)
        (Finset.mem_univ trip₀)
      simpa [htrip₀] using hle
    · exact Finset.sum_nonneg fun trip _ ↦
        active_demand_ite_nonneg od
          (⟨a, l, trip⟩ ∈ eanDriveTrips (eanRoute p.1.1 p.1.2 p.2)) p.1 p.2
  have hsum :
      ∑ p ∈ od.activePairs.attach,
        (if (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2) then
          od.demand p.1.1 p.1.2
        else 0) ≤
      ∑ trip : Fin (f l), ∑ p ∈ od.activePairs.attach,
        (if ⟨a, l, trip⟩ ∈ eanDriveTrips (eanRoute p.1.1 p.1.2 p.2) then
          od.demand p.1.1 p.1.2
        else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum hpair
  have htrips :
      ∑ trip : Fin (f l), ∑ p ∈ od.activePairs.attach,
        (if ⟨a, l, trip⟩ ∈ eanDriveTrips (eanRoute p.1.1 p.1.2 p.2) then
          od.demand p.1.1 p.1.2
        else 0) ≤
      (f l : ℝ) * Q l := by
    have hconst : (f l : ℝ) * Q l = ∑ _trip : Fin (f l), Q l := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum fun trip _ ↦ hTrip a l trip
  exact le_trans hsum htrips

/-- Corollary of `isLineCapacityFeasible_of_isTripCapacityFeasible` and
`cgnDriveArcs_eanWalkToCGN` when every active OD pair's CGN route is the CGN projection
`eanWalkToCGN` of its EAN route. -/
theorem isLineCapacityFeasible_of_eanWalkToCGN
    {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    {pool : LinePool V Arc L} {Q : L → ℝ} {f : L → ℕ} {od : ODMatrix V ℝ}
    {cgnRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (CGNArc pool) (.terminal s) (.terminal t)}
    {eanRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (EANWalkArc pool f) (.terminal s) (.terminal t)}
    (hTrip : IsTripCapacityFeasible pool Q f od eanRoute)
    (hproj : ∀ s t (hst : (s, t) ∈ od.activePairs),
      cgnRoute s t hst = eanWalkToCGN (eanRoute s t hst)) :
    IsLineCapacityFeasible pool Q f od cgnRoute := by
  refine isLineCapacityFeasible_of_isTripCapacityFeasible hTrip ?_
  intro s t hst a l hal
  have harcs :
      cgnDriveArcs (cgnRoute s t hst) =
        (eanDriveTrips (eanRoute s t hst)).map fun x ↦ (x.1, x.2.1) := by
    rw [hproj s t hst]
    exact cgnDriveArcs_eanWalkToCGN (eanRoute s t hst)
  rw [harcs] at hal
  rcases List.mem_map.mp hal with ⟨⟨a', l', trip⟩, hmem, heq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨trip, hmem⟩

/-- **Line-to-link capacity aggregation**: if line-based capacity (`IsLineCapacityFeasible`) holds,
all vehicle capacities are nonnegative (`∀ l, 0 ≤ Q l`), and every PTN link `a` traversed by an
active OD pair's PTN route is covered by some line `l` in its CGN route, then link-based capacity
(`IsLinkCapacityFeasible`) holds. -/
theorem isLinkCapacityFeasible_of_isLineCapacityFeasible
    {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [Fintype L] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    {pool : LinePool V Arc L} {Q : L → ℝ} {f : L → ℕ} {od : ODMatrix V ℝ}
    {ptnRoute : ∀ s t : V, (s, t) ∈ od.activePairs → TauCeti.ArrowWalk Arc s t}
    {cgnRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (CGNArc pool) (.terminal s) (.terminal t)}
    (hLine : IsLineCapacityFeasible pool Q f od cgnRoute)
    (hQ : ∀ l, 0 ≤ Q l)
    (hcov : ∀ s t (hst : (s, t) ∈ od.activePairs),
      ∀ a ∈ (ptnRoute s t hst).arrows, ∃ l, (a, l) ∈ cgnDriveArcs (cgnRoute s t hst)) :
    IsLinkCapacityFeasible pool Q f od ptnRoute := by
  intro a
  let usedLines : Finset L :=
    (pool.arcLines a).filter fun l ↦
      ∃ p : {x : V × V // x ∈ od.activePairs},
        (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2)
  have hpair : ∀ p ∈ od.activePairs.attach,
      (if a ∈ (ptnRoute p.1.1 p.1.2 p.2).arrows then od.demand p.1.1 p.1.2 else 0) ≤
      ∑ l ∈ usedLines,
        if (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2) then
          od.demand p.1.1 p.1.2
        else 0 := by
    intro p _
    split_ifs with ha
    · obtain ⟨l₀, hl₀⟩ := hcov p.1.1 p.1.2 p.2 a ha
      have hl₀_mem : l₀ ∈ usedLines :=
        Finset.mem_filter.mpr ⟨mem_arcLines_of_mem_cgnDriveArcs hl₀, p, hl₀⟩
      have hle := Finset.single_le_sum
        (f := fun l : L ↦
          if (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2) then
            od.demand p.1.1 p.1.2
          else 0)
        (fun l _ ↦ active_demand_ite_nonneg od
          ((a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2)) p.1 p.2)
        hl₀_mem
      simpa [hl₀] using hle
    · exact Finset.sum_nonneg fun l _ ↦
        active_demand_ite_nonneg od ((a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2)) p.1 p.2
  have hsum :
      ∑ p ∈ od.activePairs.attach,
        (if a ∈ (ptnRoute p.1.1 p.1.2 p.2).arrows then od.demand p.1.1 p.1.2 else 0) ≤
      ∑ l ∈ usedLines, ∑ p ∈ od.activePairs.attach,
        (if (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2) then
          od.demand p.1.1 p.1.2
        else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum hpair
  have hlines :
      ∑ l ∈ usedLines, ∑ p ∈ od.activePairs.attach,
        (if (a, l) ∈ cgnDriveArcs (cgnRoute p.1.1 p.1.2 p.2) then
          od.demand p.1.1 p.1.2
        else 0) ≤
      ∑ l ∈ usedLines, (f l : ℝ) * Q l :=
    Finset.sum_le_sum fun l _ ↦ hLine a l
  have hsub :
      ∑ l ∈ usedLines, (f l : ℝ) * Q l ≤ ∑ l ∈ pool.arcLines a, (f l : ℝ) * Q l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ ↦
      mul_nonneg (Nat.cast_nonneg (f l)) (hQ l)
  exact le_trans hsum (le_trans hlines hsub)

/-- Corollary of `isLinkCapacityFeasible_of_isLineCapacityFeasible` and
`cgnWalk_projects_to_ptnWalk` when every active OD pair's PTN route is the PTN projection
`cgnWalkToPTN` of its CGN route. -/
theorem isLinkCapacityFeasible_of_cgnWalkToPTN
    {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [Fintype L] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    {pool : LinePool V Arc L} {Q : L → ℝ} {f : L → ℕ} {od : ODMatrix V ℝ}
    {ptnRoute : ∀ s t : V, (s, t) ∈ od.activePairs → TauCeti.ArrowWalk Arc s t}
    {cgnRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (CGNArc pool) (.terminal s) (.terminal t)}
    (hLine : IsLineCapacityFeasible pool Q f od cgnRoute)
    (hQ : ∀ l, 0 ≤ Q l)
    (hproj : ∀ s t (hst : (s, t) ∈ od.activePairs),
      ptnRoute s t hst = cgnWalkToPTN (cgnRoute s t hst)) :
    IsLinkCapacityFeasible pool Q f od ptnRoute := by
  refine isLinkCapacityFeasible_of_isLineCapacityFeasible hLine hQ ?_
  intro s t hst a ha
  have harrows : (ptnRoute s t hst).arrows = (cgnDriveArcs (cgnRoute s t hst)).map Prod.fst := by
    rw [hproj s t hst]
    exact cgnWalkToPTN_arrows (cgnRoute s t hst)
  rw [harrows] at ha
  rcases List.mem_map.mp ha with ⟨⟨a', l⟩, hmem, rfl⟩
  exact ⟨l, hmem⟩

/-- Two-step capacity aggregation from EAN trip routes to PTN link routes via CGN projection. -/
theorem isLinkCapacityFeasible_of_eanWalk
    {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [Fintype L] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    {pool : LinePool V Arc L} {Q : L → ℝ} {f : L → ℕ} {od : ODMatrix V ℝ}
    {ptnRoute : ∀ s t : V, (s, t) ∈ od.activePairs → TauCeti.ArrowWalk Arc s t}
    {cgnRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (CGNArc pool) (.terminal s) (.terminal t)}
    {eanRoute : ∀ s t : V, (s, t) ∈ od.activePairs →
      TauCeti.ArrowWalk (EANWalkArc pool f) (.terminal s) (.terminal t)}
    (hTrip : IsTripCapacityFeasible pool Q f od eanRoute)
    (hQ : ∀ l, 0 ≤ Q l)
    (hprojCGN : ∀ s t (hst : (s, t) ∈ od.activePairs),
      cgnRoute s t hst = eanWalkToCGN (eanRoute s t hst))
    (hprojPTN : ∀ s t (hst : (s, t) ∈ od.activePairs),
      ptnRoute s t hst = cgnWalkToPTN (cgnRoute s t hst)) :
    IsLinkCapacityFeasible pool Q f od ptnRoute :=
  isLinkCapacityFeasible_of_cgnWalkToPTN
    (isLineCapacityFeasible_of_eanWalkToCGN hTrip hprojCGN) hQ hprojPTN

/-! ### Strict Separation Illustration (Figure `fig-capacity`) -/

/-- Direct links of the 3-station network in Figure `fig-capacity`: `a₁ = (s₁, s₂)` and
`a₂ = (s₂, s₃)`. -/
inductive FigCapacityArc : Fin 3 → Fin 3 → Type
  | arc01 : FigCapacityArc 0 1
  | arc12 : FigCapacityArc 1 2
  deriving DecidableEq

/-- First link `a₁ = (0, 1)` of Figure `fig-capacity`. -/
def figArc01 : PTNArc FigCapacityArc := ⟨0, 1, .arc01⟩

/-- Second link `a₂ = (1, 2)` of Figure `fig-capacity`. -/
def figArc12 : PTNArc FigCapacityArc := ⟨1, 2, .arc12⟩

/-- Line pool `{l₁, l₂, l₃}` of Figure `fig-capacity`:
- `l₁` (`0 : Fin 3`): `0 → 1`
- `l₂` (`1 : Fin 3`): `1 → 2`
- `l₃` (`2 : Fin 3`): `0 → 1 → 2` -/
def figCapacityLinePool : LinePool (Fin 3) FigCapacityArc (Fin 3) where
  line
    | 0 =>
      { origin := 0
        destination := 1
        walk := (TauCeti.ArrowWalk.nil 0).cons .arc01 }
    | 1 =>
      { origin := 1
        destination := 2
        walk := (TauCeti.ArrowWalk.nil 1).cons .arc12 }
    | 2 =>
      { origin := 0
        destination := 2
        walk := ((TauCeti.ArrowWalk.nil 0).cons .arc01).cons .arc12 }

/-- Line frequencies `f = (1, 2, 1)` for `(l₁, l₂, l₃)` in Figure `fig-capacity`. -/
def figCapacityFreq : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1

/-- Vehicle capacities `Q = (60, 30, 60)` for `(l₁, l₂, l₃)` in Figure `fig-capacity`. -/
def figCapacityCap : Fin 3 → ℝ
  | 0 => 60
  | 1 => 30
  | 2 => 60

/-- OD demand matrix with 120 passengers traveling from `s₁ = 0` to `s₃ = 2`. -/
def figCapacityOD : ODMatrix (Fin 3) ℝ where
  demand
    | 0, 2 => 120
    | _, _ => 0

/-- Split OD demand into two groups of 60 passengers each from `0` to `2`. -/
def figCapacitySplitOD : Fin 2 → ODMatrix (Fin 3) ℝ
  | _ =>
    { demand
        | 0, 2 => 60
        | _, _ => 0 }

/-- Conservation of OD demand across the two 60-passenger groups in `figCapacitySplitOD`. -/
theorem figCapacitySplitOD_sum (s t : Fin 3) :
    (figCapacitySplitOD 0).demand s t + (figCapacitySplitOD 1).demand s t =
      figCapacityOD.demand s t := by
  fin_cases s <;> fin_cases t <;> simp [figCapacitySplitOD, figCapacityOD]
  norm_num

/-- Three-group OD demand partition `(60, 30, 30)` for balanced two-trip routing on `l₂`. -/
def figCapacityBalancedOD : Fin 3 → ODMatrix (Fin 3) ℝ
  | 0 =>
    { demand
        | 0, 2 => 60
        | _, _ => 0 }
  | _ =>
    { demand
        | 0, 2 => 30
        | _, _ => 0 }

/-- Conservation of OD demand across the three groups `(60, 30, 30)` in `figCapacityBalancedOD`. -/
theorem figCapacityBalancedOD_sum (s t : Fin 3) :
    ∑ i : Fin 3, (figCapacityBalancedOD i).demand s t = figCapacityOD.demand s t := by
  fin_cases s <;> fin_cases t <;>
    simp [Fin.sum_univ_three, figCapacityBalancedOD, figCapacityOD]
  norm_num

/-- Active OD pairs of `figCapacityOD` equal the singleton `{(0, 2)}`. -/
theorem figCapacityOD_activePairs_eq :
    figCapacityOD.activePairs = {(0, 2)} := by
  ext ⟨s, t⟩
  rw [ODMatrix.mem_activePairs_iff, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases s <;> fin_cases t <;> simp [figCapacityOD]

/-- Active OD pairs of `figCapacitySplitOD i` equal the singleton `{(0, 2)}`. -/
theorem figCapacitySplitOD_activePairs_eq (i : Fin 2) :
    (figCapacitySplitOD i).activePairs = {(0, 2)} := by
  ext ⟨s, t⟩
  rw [ODMatrix.mem_activePairs_iff, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases s <;> fin_cases t <;> simp [figCapacitySplitOD]

/-- Active OD pairs of `figCapacityBalancedOD i` equal the singleton `{(0, 2)}`. -/
theorem figCapacityBalancedOD_activePairs_eq (i : Fin 3) :
    (figCapacityBalancedOD i).activePairs = {(0, 2)} := by
  ext ⟨s, t⟩
  rw [ODMatrix.mem_activePairs_iff, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases i <;> fin_cases s <;> fin_cases t <;> simp [figCapacityBalancedOD]

private theorem sum_attach_singleton {α : Type*} {β : Type*} [AddCommMonoid β]
    {s : Finset α} {a : α} (hs : s = {a}) (g : {x : α // x ∈ s} → β) :
    ∑ x ∈ s.attach, g x = g ⟨a, hs ▸ Finset.mem_singleton_self a⟩ := by
  subst hs
  let a0 : {x : α // x ∈ ({a} : Finset α)} := ⟨a, Finset.mem_singleton_self a⟩
  exact Finset.sum_eq_single a0
    (fun ⟨x, hx⟩ _ hne ↦ by
      rw [Finset.mem_singleton] at hx
      subst hx
      exact absurd rfl hne)
    (fun h ↦ absurd (Finset.mem_attach ({a} : Finset α) a0) h)

/-- Station-membership witness helper for `figCapacityLinePool`. -/
theorem figLine_containsStation (l : Fin 3) (v : Fin 3)
    (hv : v ∈ (figCapacityLinePool.line l).walk.vertices) :
    (figCapacityLinePool.line l).ContainsStation v :=
  (TransitLine.containsStation_def _ _).mpr hv

/-- Arc-membership witness helper for `figCapacityLinePool`. -/
theorem figLine_containsArc (l : Fin 3) (a : PTNArc FigCapacityArc)
    (ha : a ∈ (figCapacityLinePool.line l).walk.arrows) :
    (figCapacityLinePool.line l).ContainsArc a :=
  (TransitLine.containsArc_def _ _).mpr ha

/-- PTN routing sending the unique active OD pair `(0, 2)` along `0 → 1 → 2`. -/
def figCapacityPTNRoute (s t : Fin 3) (h : (s, t) ∈ figCapacityOD.activePairs) :
    TauCeti.ArrowWalk FigCapacityArc s t := by
  rw [figCapacityOD_activePairs_eq, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact ((TauCeti.ArrowWalk.nil 0).cons .arc01).cons .arc12

/-- Direct CGN walk from `0` to `2` using line `l₃` (`2 : Fin 3`). -/
def figDirectWalk02 :
    TauCeti.ArrowWalk (CGNArc figCapacityLinePool) (.terminal 0) (.terminal 2) :=
  ((((TauCeti.ArrowWalk.nil (.terminal 0)).cons
    (CGNArc.board 0 2 (figLine_containsStation 2 0 (by simp [figCapacityLinePool])))).cons
    (CGNArc.drive 2 .arc01
      (figLine_containsArc 2 figArc01 (by simp [figCapacityLinePool, figArc01])))).cons
    (CGNArc.drive 2 .arc12
      (figLine_containsArc 2 figArc12 (by simp [figCapacityLinePool, figArc12])))).cons
    (CGNArc.alight 2 2 (figLine_containsStation 2 2 (by simp [figCapacityLinePool])))

@[simp]
theorem cgnDriveArcs_figDirectWalk02 :
    cgnDriveArcs figDirectWalk02 = [(figArc01, 2), (figArc12, 2)] :=
  rfl

/-- Transferring CGN walk from `0` to `2` taking `l₁` on `(0, 1)` and `l₂` on `(1, 2)`. -/
def figTransferWalk02 :
    TauCeti.ArrowWalk (CGNArc figCapacityLinePool) (.terminal 0) (.terminal 2) :=
  (((((TauCeti.ArrowWalk.nil (.terminal 0)).cons
    (CGNArc.board 0 0 (figLine_containsStation 0 0 (by simp [figCapacityLinePool])))).cons
    (CGNArc.drive 0 .arc01
      (figLine_containsArc 0 figArc01 (by simp [figCapacityLinePool, figArc01])))).cons
    (CGNArc.transfer 1 0 1
      (figLine_containsStation 0 1 (by simp [figCapacityLinePool]))
      (figLine_containsStation 1 1 (by simp [figCapacityLinePool])))).cons
    (CGNArc.drive 1 .arc12
      (figLine_containsArc 1 figArc12 (by simp [figCapacityLinePool, figArc12])))).cons
    (CGNArc.alight 2 1 (figLine_containsStation 1 2 (by simp [figCapacityLinePool])))

@[simp]
theorem cgnDriveArcs_figTransferWalk02 :
    cgnDriveArcs figTransferWalk02 = [(figArc01, 0), (figArc12, 1)] :=
  rfl

/-- Direct-only CGN routing assigning all passengers of `(0, 2)` to line `l₃`. -/
def figCapacityDirectCGNRoute (s t : Fin 3) (h : (s, t) ∈ figCapacityOD.activePairs) :
    TauCeti.ArrowWalk (CGNArc figCapacityLinePool) (.terminal s) (.terminal t) := by
  rw [figCapacityOD_activePairs_eq, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact figDirectWalk02

/-- Split CGN routing: group `0` takes direct line `l₃`, group `1` takes `l₁ → l₂` transferring
at station `1`. -/
def figCapacitySplitCGNRoute :
    ∀ i : Fin 2, ∀ s t : Fin 3, (s, t) ∈ (figCapacitySplitOD i).activePairs →
      TauCeti.ArrowWalk (CGNArc figCapacityLinePool) (.terminal s) (.terminal t)
  | 0, s, t, h => by
    rw [figCapacitySplitOD_activePairs_eq 0, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact figDirectWalk02
  | 1, s, t, h => by
    rw [figCapacitySplitOD_activePairs_eq 1, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact figTransferWalk02

/-- Direct EAN walk from `0` to `2` on trip `0 : Fin 1` of line `l₃`. -/
def figDirectEANWalk02 :
    TauCeti.ArrowWalk (EANWalkArc figCapacityLinePool figCapacityFreq)
      (.terminal 0) (.terminal 2) :=
  (((((TauCeti.ArrowWalk.nil (.terminal 0)).cons
    (EANWalkArc.board 0 2 ⟨0, by decide⟩
      (figLine_containsStation 2 0 (by simp [figCapacityLinePool])))).cons
    (EANWalkArc.drive 2 ⟨0, by decide⟩ .arc01
      (figLine_containsArc 2 figArc01 (by simp [figCapacityLinePool, figArc01])))).cons
    (EANWalkArc.wait 1 2 ⟨0, by decide⟩
      (figLine_containsStation 2 1 (by simp [figCapacityLinePool])))).cons
    (EANWalkArc.drive 2 ⟨0, by decide⟩ .arc12
      (figLine_containsArc 2 figArc12 (by simp [figCapacityLinePool, figArc12])))).cons
    (EANWalkArc.alight 2 2 ⟨0, by decide⟩
      (figLine_containsStation 2 2 (by simp [figCapacityLinePool])))

@[simp]
theorem eanDriveTrips_figDirectEANWalk02 :
    eanDriveTrips figDirectEANWalk02 =
      [⟨figArc01, 2, ⟨0, by decide⟩⟩, ⟨figArc12, 2, ⟨0, by decide⟩⟩] :=
  rfl

/-- Transferring EAN walk from `0` to `2` boarding trip `trip₂ : Fin 2` of line `l₂` at
station `1`. -/
def figTransferEANWalk02 (trip₂ : Fin (figCapacityFreq 1)) :
    TauCeti.ArrowWalk (EANWalkArc figCapacityLinePool figCapacityFreq)
      (.terminal 0) (.terminal 2) :=
  (((((TauCeti.ArrowWalk.nil (.terminal 0)).cons
    (EANWalkArc.board 0 0 ⟨0, by decide⟩
      (figLine_containsStation 0 0 (by simp [figCapacityLinePool])))).cons
    (EANWalkArc.drive 0 ⟨0, by decide⟩ .arc01
      (figLine_containsArc 0 figArc01 (by simp [figCapacityLinePool, figArc01])))).cons
    (EANWalkArc.transfer 1 0 ⟨0, by decide⟩ 1 trip₂
      (figLine_containsStation 0 1 (by simp [figCapacityLinePool]))
      (figLine_containsStation 1 1 (by simp [figCapacityLinePool])))).cons
    (EANWalkArc.drive 1 trip₂ .arc12
      (figLine_containsArc 1 figArc12 (by simp [figCapacityLinePool, figArc12])))).cons
    (EANWalkArc.alight 2 1 trip₂
      (figLine_containsStation 1 2 (by simp [figCapacityLinePool])))

@[simp]
theorem eanDriveTrips_figTransferEANWalk02 (trip₂ : Fin (figCapacityFreq 1)) :
    eanDriveTrips (figTransferEANWalk02 trip₂) =
      [⟨figArc01, 0, ⟨0, by decide⟩⟩, ⟨figArc12, 1, trip₂⟩] :=
  rfl

/-- Synchronized first-trip EAN routing for transferring passengers: all 60 passengers arriving
on `l₁` board trip `0 : Fin 2` of `l₂`. -/
def figCapacitySyncEANRoute :
    ∀ i : Fin 2, ∀ s t : Fin 3, (s, t) ∈ (figCapacitySplitOD i).activePairs →
      TauCeti.ArrowWalk (EANWalkArc figCapacityLinePool figCapacityFreq) (.terminal s) (.terminal t)
  | 0, s, t, h => by
    rw [figCapacitySplitOD_activePairs_eq 0, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact figDirectEANWalk02
  | 1, s, t, h => by
    rw [figCapacitySplitOD_activePairs_eq 1, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact figTransferEANWalk02 ⟨0, by decide⟩

/-- Balanced two-trip EAN routing: 60 passengers take `l₃` (trip `0`), 30 transfer onto `trip 0`
of `l₂`, and 30 transfer onto `trip 1` of `l₂`. -/
def figCapacityBalancedEANRoute :
    ∀ i : Fin 3, ∀ s t : Fin 3, (s, t) ∈ (figCapacityBalancedOD i).activePairs →
      TauCeti.ArrowWalk (EANWalkArc figCapacityLinePool figCapacityFreq) (.terminal s) (.terminal t)
  | 0, s, t, h => by
    rw [figCapacityBalancedOD_activePairs_eq 0, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact figDirectEANWalk02
  | 1, s, t, h => by
    rw [figCapacityBalancedOD_activePairs_eq 1, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact figTransferEANWalk02 ⟨0, by decide⟩
  | 2, s, t, h => by
    rw [figCapacityBalancedOD_activePairs_eq 2, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact figTransferEANWalk02 ⟨1, by decide⟩

private theorem figArc01_lines_eq :
    figCapacityLinePool.arcLines figArc01 = {0, 2} := by
  ext l
  rw [LinePool.mem_arcLines_iff, TransitLine.containsArc_def]
  fin_cases l <;> simp [figCapacityLinePool, figArc01]

private theorem figArc12_lines_eq :
    figCapacityLinePool.arcLines figArc12 = {1, 2} := by
  ext l
  rw [LinePool.mem_arcLines_iff, TransitLine.containsArc_def]
  fin_cases l <;> simp [figCapacityLinePool, figArc12]

/-- **Figure `fig-capacity`, Claim 1**: Link-based capacity (`IsLinkCapacityFeasible`) holds on
the 3-station network (`120 ≥ 120` on both `a₁` and `a₂`). -/
theorem figCapacity_link_feasible :
    IsLinkCapacityFeasible figCapacityLinePool figCapacityCap figCapacityFreq
      figCapacityOD figCapacityPTNRoute := by
  intro ⟨x, y, e⟩
  cases e
  · change ∑ l ∈ figCapacityLinePool.arcLines figArc01,
        (figCapacityFreq l : ℝ) * figCapacityCap l ≥
      ∑ p ∈ figCapacityOD.activePairs.attach,
        if figArc01 ∈ (figCapacityPTNRoute p.1.1 p.1.2 p.2).arrows then
          figCapacityOD.demand p.1.1 p.1.2
        else 0
    rw [figArc01_lines_eq, sum_attach_singleton figCapacityOD_activePairs_eq]
    simp [figCapacityFreq, figCapacityCap, figCapacityOD, figCapacityPTNRoute, figArc01]
    norm_num
  · change ∑ l ∈ figCapacityLinePool.arcLines figArc12,
        (figCapacityFreq l : ℝ) * figCapacityCap l ≥
      ∑ p ∈ figCapacityOD.activePairs.attach,
        if figArc12 ∈ (figCapacityPTNRoute p.1.1 p.1.2 p.2).arrows then
          figCapacityOD.demand p.1.1 p.1.2
        else 0
    rw [figArc12_lines_eq, sum_attach_singleton figCapacityOD_activePairs_eq]
    simp [figCapacityFreq, figCapacityCap, figCapacityOD, figCapacityPTNRoute, figArc12]
    norm_num

/-- **Figure `fig-capacity`, Claim 2**: Direct-only CGN routing along `l₃` violates line-based
capacity (`¬ IsLineCapacityFeasible`), since `f_{l₃} * Q_{l₃} = 60 < 120`. -/
theorem figCapacity_direct_line_infeasible :
    ¬ IsLineCapacityFeasible figCapacityLinePool figCapacityCap figCapacityFreq
      figCapacityOD figCapacityDirectCGNRoute := by
  intro hFeas
  have hbound := hFeas figArc01 2
  rw [sum_attach_singleton figCapacityOD_activePairs_eq] at hbound
  simp [figCapacityFreq, figCapacityCap, figCapacityOD, figCapacityDirectCGNRoute] at hbound
  norm_num at hbound

/-- Necessity of split routing on Figure `fig-capacity`: no single-path CGN routing `cgnRoute`
can satisfy `IsLineCapacityFeasible` for all 120 passengers from `0` to `2`. -/
theorem figCapacity_no_single_cgnRoute_feasible
    (cgnRoute : ∀ s t : Fin 3, (s, t) ∈ figCapacityOD.activePairs →
      TauCeti.ArrowWalk (CGNArc figCapacityLinePool) (.terminal s) (.terminal t)) :
    ¬ IsLineCapacityFeasible figCapacityLinePool figCapacityCap figCapacityFreq
      figCapacityOD cgnRoute := by
  intro hFeas
  have h02 : (0, 2) ∈ figCapacityOD.activePairs :=
    figCapacityOD_activePairs_eq ▸ Finset.mem_singleton_self (0, 2)
  obtain ⟨u, w, e, hmem, hu, _⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem
      (cgnWalkToPTN (cgnRoute 0 2 h02)) (C := {0}) (by decide) (by decide)
  have harc : (⟨u, w, e⟩ : PTNArc FigCapacityArc) = figArc01 := by
    cases e
    · rfl
    · exact absurd hu (by decide)
  rw [harc, cgnWalkToPTN_arrows] at hmem
  rcases List.mem_map.mp hmem with ⟨⟨a', l⟩, hal, ha_eq⟩
  dsimp only at ha_eq
  subst ha_eq
  have hbound := hFeas figArc01 l
  rw [sum_attach_singleton figCapacityOD_activePairs_eq] at hbound
  have hterm :
      (if (figArc01, l) ∈ cgnDriveArcs (cgnRoute 0 2 h02) then
        figCapacityOD.demand 0 2
      else 0) = figCapacityOD.demand 0 2 := by
    simp [hal]
  rw [hterm] at hbound
  have hcap : (figCapacityFreq l : ℝ) * figCapacityCap l ≤ 60 := by
    fin_cases l
    · simp [figCapacityFreq, figCapacityCap]
    · simp [figCapacityFreq, figCapacityCap]
      norm_num
    · simp [figCapacityFreq, figCapacityCap]
  have hdem : figCapacityOD.demand 0 2 = 120 := by simp [figCapacityOD]
  linarith

/-- **Figure `fig-capacity`, Claim 3 (split multi-group form)**: Splitting the 120 passengers into
60 on `l₃` and 60 on `l₁ → l₂` (transferring at station `1`) satisfies split line-based capacity
(`IsSplitLineCapacityFeasible`). -/
theorem figCapacity_split_line_feasible :
    IsSplitLineCapacityFeasible figCapacityLinePool figCapacityCap figCapacityFreq
      figCapacitySplitOD figCapacitySplitCGNRoute := by
  intro ⟨x, y, e⟩ l
  rw [Fin.sum_univ_two, sum_attach_singleton (figCapacitySplitOD_activePairs_eq 0),
    sum_attach_singleton (figCapacitySplitOD_activePairs_eq 1)]
  cases e <;> fin_cases l
  all_goals
    simp [figCapacityFreq, figCapacityCap, figCapacitySplitOD, figCapacitySplitCGNRoute,
      figArc01, figArc12]
  norm_num

/-- **Figure `fig-capacity`, Claim 3 (single-group `IsLineCapacityFeasible` form)**: Each
60-passenger sub-demand (`figCapacitySplitOD i`) satisfies `IsLineCapacityFeasible` on its
assigned CGN route (`l₃` for `i = 0`, and `l₁ → l₂` transferring at station `1` for `i = 1`). -/
theorem figCapacity_split_group_line_feasible (i : Fin 2) :
    IsLineCapacityFeasible figCapacityLinePool figCapacityCap figCapacityFreq
      (figCapacitySplitOD i) (figCapacitySplitCGNRoute i) := by
  intro ⟨x, y, e⟩ l
  rw [sum_attach_singleton (figCapacitySplitOD_activePairs_eq i)]
  fin_cases i <;> cases e <;> fin_cases l
  all_goals
    simp [figCapacityFreq, figCapacityCap, figCapacitySplitOD, figCapacitySplitCGNRoute,
      figArc01, figArc12]
  norm_num

/-- **Figure `fig-capacity`, Claim 4 (single-group `¬ IsTripCapacityFeasible` form)**: When the
60 transferring passengers arriving on `l₁` all board trip `0 : Fin 2` of `l₂`, trip-based
capacity (`IsTripCapacityFeasible`) fails (`Q_{l₂} = 30 < 60` on `(a₂, l₂, trip 0)`). -/
theorem figCapacity_sync_trip_infeasible :
    ¬ IsTripCapacityFeasible figCapacityLinePool figCapacityCap figCapacityFreq
      (figCapacitySplitOD 1) (figCapacitySyncEANRoute 1) := by
  intro hFeas
  have hbound := hFeas figArc12 1 ⟨0, by decide⟩
  rw [sum_attach_singleton (figCapacitySplitOD_activePairs_eq 1)] at hbound
  simp [figCapacityCap, figCapacitySplitOD, figCapacitySyncEANRoute, figArc12, figArc01] at hbound
  norm_num at hbound

/-- **Figure `fig-capacity`, Claim 4 (split multi-group form)**: Under synchronized first-trip
boarding at station `1`, split trip-based capacity (`IsSplitTripCapacityFeasible`) is violated. -/
theorem figCapacity_split_sync_trip_infeasible :
    ¬ IsSplitTripCapacityFeasible figCapacityLinePool figCapacityCap figCapacityFreq
      figCapacitySplitOD figCapacitySyncEANRoute := by
  intro hFeas
  have hbound := hFeas figArc12 1 ⟨0, by decide⟩
  rw [Fin.sum_univ_two, sum_attach_singleton (figCapacitySplitOD_activePairs_eq 0),
    sum_attach_singleton (figCapacitySplitOD_activePairs_eq 1)] at hbound
  simp [figCapacityCap, figCapacitySplitOD, figCapacitySyncEANRoute, figArc12, figArc01] at hbound
  norm_num at hbound

/-- **Figure `fig-capacity`, Claim 4 (positive balanced-trip witness)**: Splitting the 60
transferring passengers evenly across both trips of `l₂` (30 on `trip 0` and 30 on `trip 1`)
satisfies split trip-based capacity (`IsSplitTripCapacityFeasible`) on every link, line, and
trip. -/
theorem figCapacity_balanced_trip_feasible :
    IsSplitTripCapacityFeasible figCapacityLinePool figCapacityCap figCapacityFreq
      figCapacityBalancedOD figCapacityBalancedEANRoute := by
  intro ⟨x, y, e⟩ l trip
  rw [Fin.sum_univ_three, sum_attach_singleton (figCapacityBalancedOD_activePairs_eq 0),
    sum_attach_singleton (figCapacityBalancedOD_activePairs_eq 1),
    sum_attach_singleton (figCapacityBalancedOD_activePairs_eq 2)]
  cases e <;> fin_cases l <;> fin_cases trip
  all_goals
    simp [figCapacityCap, figCapacityBalancedOD, figCapacityBalancedEANRoute, figArc12, figArc01]
  all_goals norm_num
  simp only [Fin.ext_iff]
  norm_num

/-! ### Multi-Path Capacity Feasibility on a Single OD Matrix -/

/-- Multi-path line-based capacity feasibility on a single OD matrix `od`: each active OD pair
`(s, t)` splits its demand `od.demand s t` across `m` CGN walks `cgnWalk s t i` with nonnegative
weights `weight s t i` summing to `od.demand s t`, and every `(a, l)` load is at most
`f l * Q l`. -/
def IsMultiPathLineCapacityFeasible {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    (pool : LinePool V Arc L) (Q : L → ℝ) (f : L → ℕ) (od : ODMatrix V ℝ) (m : ℕ)
    (cgnWalk : ∀ s t : V, (s, t) ∈ od.activePairs →
      Fin m → TauCeti.ArrowWalk (CGNArc pool) (.terminal s) (.terminal t))
    (weight : ∀ s t : V, (s, t) ∈ od.activePairs → Fin m → ℝ) : Prop :=
  (∀ s t (hst : (s, t) ∈ od.activePairs) i, 0 ≤ weight s t hst i) ∧
    (∀ s t (hst : (s, t) ∈ od.activePairs), ∑ i : Fin m, weight s t hst i = od.demand s t) ∧
    ∀ a l, (f l : ℝ) * Q l ≥
      ∑ p ∈ od.activePairs.attach, ∑ i : Fin m,
        if (a, l) ∈ cgnDriveArcs (cgnWalk p.1.1 p.1.2 p.2 i) then
          weight p.1.1 p.1.2 p.2 i
        else 0

/-- Multi-path trip-based capacity feasibility on a single OD matrix `od`: each active OD pair
`(s, t)` splits its demand `od.demand s t` across `m` EAN walks `eanWalk s t i` with nonnegative
weights `weight s t i` summing to `od.demand s t`, and every `⟨a, l, trip⟩` load is at most
`Q l`. -/
def IsMultiPathTripCapacityFeasible {V : Type u} {Arc : V → V → Type v} {L : Type w}
    [Fintype V] [DecidableEq V] [∀ x y, DecidableEq (Arc x y)] [DecidableEq L]
    (pool : LinePool V Arc L) (Q : L → ℝ) (f : L → ℕ) (od : ODMatrix V ℝ) (m : ℕ)
    (eanWalk : ∀ s t : V, (s, t) ∈ od.activePairs →
      Fin m → TauCeti.ArrowWalk (EANWalkArc pool f) (.terminal s) (.terminal t))
    (weight : ∀ s t : V, (s, t) ∈ od.activePairs → Fin m → ℝ) : Prop :=
  (∀ s t (hst : (s, t) ∈ od.activePairs) i, 0 ≤ weight s t hst i) ∧
    (∀ s t (hst : (s, t) ∈ od.activePairs), ∑ i : Fin m, weight s t hst i = od.demand s t) ∧
    ∀ (a : PTNArc Arc) (l : L) (trip : Fin (f l)),
      Q l ≥ ∑ p ∈ od.activePairs.attach, ∑ i : Fin m,
        if ⟨a, l, trip⟩ ∈ eanDriveTrips (eanWalk p.1.1 p.1.2 p.2 i) then
          weight p.1.1 p.1.2 p.2 i
        else 0

/-- Two-path CGN routing on `figCapacityOD` sending path `0` along direct line `l₃` and path `1`
along `l₁ → l₂` transferring at station `1`. -/
def figMultiCGNWalk (s t : Fin 3) (h : (s, t) ∈ figCapacityOD.activePairs) :
    Fin 2 → TauCeti.ArrowWalk (CGNArc figCapacityLinePool) (.terminal s) (.terminal t) := by
  rw [figCapacityOD_activePairs_eq, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact fun
    | 0 => figDirectWalk02
    | 1 => figTransferWalk02

/-- Even `60 / 60` split weights on `figCapacityOD` (`120` total passengers). -/
def figMultiSplitWeight (_s _t : Fin 3) (_h : (_s, _t) ∈ figCapacityOD.activePairs) :
    Fin 2 → ℝ
  | 0 => 60
  | 1 => 60

/-- On the unsplit `120`-passenger OD matrix `figCapacityOD`, splitting demand `60 / 60` across
`figDirectWalk02` and `figTransferWalk02` satisfies `IsMultiPathLineCapacityFeasible` (whereas
`figCapacity_no_single_cgnRoute_feasible` proves no unsplit CGN routing exists). -/
theorem figCapacity_multiPath_line_feasible :
    IsMultiPathLineCapacityFeasible figCapacityLinePool figCapacityCap figCapacityFreq
      figCapacityOD 2 figMultiCGNWalk figMultiSplitWeight := by
  refine ⟨fun s t h i ↦ ?_, fun s t h ↦ ?_, fun ⟨x, y, e⟩ l ↦ ?_⟩
  · fin_cases i <;> simp [figMultiSplitWeight]
  · rw [figCapacityOD_activePairs_eq, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [Fin.sum_univ_two, figMultiSplitWeight, figCapacityOD]
    norm_num
  · rw [sum_attach_singleton figCapacityOD_activePairs_eq, Fin.sum_univ_two]
    cases e <;> fin_cases l
    all_goals
      simp [figCapacityFreq, figCapacityCap, figMultiCGNWalk, figMultiSplitWeight,
        figArc01, figArc12]
    norm_num

/-- Three-path EAN routing on `figCapacityOD`: direct `l₃` (`0`), transfer onto `trip 0` of `l₂`
(`1`), and transfer onto `trip 1` of `l₂` (`2`). -/
def figMultiEANWalk (s t : Fin 3) (h : (s, t) ∈ figCapacityOD.activePairs) :
    Fin 3 → TauCeti.ArrowWalk
      (EANWalkArc figCapacityLinePool figCapacityFreq) (.terminal s) (.terminal t) := by
  rw [figCapacityOD_activePairs_eq, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact fun
    | 0 => figDirectEANWalk02
    | 1 => figTransferEANWalk02 ⟨0, by decide⟩
    | 2 => figTransferEANWalk02 ⟨1, by decide⟩

/-- Balanced `(60, 30, 30)` weights on `figCapacityOD` (`120` total passengers). -/
def figMultiBalancedWeight (_s _t : Fin 3) (_h : (_s, _t) ∈ figCapacityOD.activePairs) :
    Fin 3 → ℝ
  | 0 => 60
  | 1 => 30
  | 2 => 30

/-- On the unsplit `120`-passenger OD matrix `figCapacityOD`, the balanced `(60, 30, 30)` EAN split
satisfies `IsMultiPathTripCapacityFeasible`. -/
theorem figCapacity_multiPath_balanced_trip_feasible :
    IsMultiPathTripCapacityFeasible figCapacityLinePool figCapacityCap figCapacityFreq
      figCapacityOD 3 figMultiEANWalk figMultiBalancedWeight := by
  refine ⟨fun s t h i ↦ ?_, fun s t h ↦ ?_, fun ⟨x, y, e⟩ l trip ↦ ?_⟩
  · fin_cases i <;> simp [figMultiBalancedWeight]
  · rw [figCapacityOD_activePairs_eq, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [Fin.sum_univ_three, figMultiBalancedWeight, figCapacityOD]
    norm_num
  · rw [sum_attach_singleton figCapacityOD_activePairs_eq, Fin.sum_univ_three]
    cases e <;> fin_cases l <;> fin_cases trip
    all_goals
      simp [figCapacityCap, figMultiEANWalk, figMultiBalancedWeight, figArc12, figArc01]
    all_goals norm_num
    simp only [Fin.ext_iff]
    norm_num

end Papers.arxiv_2405_10074
