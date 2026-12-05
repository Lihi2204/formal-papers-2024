module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_00209.PersistentPred

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_00209.PersistentPredSpec

/-!
# Linear-Space 2D Dominance Maximum Queries

This module implements linear-space 2D dominance maximum queries over `m` weighted points
`(x, y, weight, payload)` in `[0, 2 ^ w) × [0, 2 ^ w)` for queries of the form
`[a, ∞) × (-∞, b]`.

The reduction sorts the points by decreasing weight and sweeps out a Pareto staircase of
horizontal activity intervals `[xLo, xHi]` at each height `y`. For any fixed `a`, active intervals
at `x = a` have strictly distinct `y`-coordinates with weights monotonically increasing in `y`, so
the maximum-weight point in `[a, ∞) × (-∞, b]` is found by a single persistent predecessor query
for `b` at timestamp `a` in `PersistentPred`.

This yields `O(m)` RAM word space and `O((log w) * (log log m))` worst-case query time, which for
`w = O(log n)` and `m = O(n log n)` is `O((log log n)^2) = O(log^ε n)` for every `ε > 0`.

## Main definitions

* `Papers.arxiv_2410_00209.WeightedPoint`: weighted 2D point `(x, y, weight, payload)`.
* `Papers.arxiv_2410_00209.DominanceMax2D`: linear-space 2D dominance maximum index.
* `Papers.arxiv_2410_00209.DominanceMax2D.build`: offline Pareto-staircase construction.
* `Papers.arxiv_2410_00209.DominanceMax2D.query`: `[a, ∞) × (-∞, b]` maximum-weight query.

## Main results

* `Papers.arxiv_2410_00209.DominanceMax2D.wordSpace_build_le`: linear `O(m)` word-space bound.
* `Papers.arxiv_2410_00209.DominanceMax2D.query_time_le`: `O((log w) * (log log m))` time bound.
* `Papers.arxiv_2410_00209.DominanceMax2D.query_build_spec`: exact 2D dominance maximum spec.
* `Papers.arxiv_2410_00209.polyloglog_le_rpow_log`: `(log₂(log₂(n + 2) + 2) + 1)^2 = O(log^ε n)`.
-/

public section

namespace Papers.arxiv_2410_00209

open Cslib.Algorithms.Lean
open PersistentPredAux

/-- A weighted 2D grid point `(x, y)` with weight `weight` and satellite `payload`. -/
@[ext]
structure WeightedPoint (P : Type) where
  /-- First grid coordinate `x`. -/
  x : ℕ
  /-- Second grid coordinate `y`. -/
  y : ℕ
  /-- Point weight to maximize over dominance quadrants. -/
  weight : ℕ
  /-- Satellite payload attached to the point. -/
  payload : P

/-- A Pareto-staircase horizontal activity interval `[xLo, xHi]` at height `y`. -/
@[ext]
structure DomSegment (P : Type) where
  /-- Inclusive left endpoint `xLo` where the segment becomes active. -/
  xLo : ℕ
  /-- Inclusive right endpoint `xHi` of the segment's activity window. -/
  xHi : ℕ
  /-- Height `y` of the horizontal segment. -/
  y : ℕ
  /-- Weight inherited from the originating point. -/
  weight : ℕ
  /-- Payload inherited from the originating point. -/
  payload : P

namespace DominanceMax2D

/-! ## Pareto Staircase Construction -/

/-- Sort weighted points by non-increasing `weight`. -/
@[expose] def sortByWeightDesc {P : Type} (pts : List (WeightedPoint P)) :
    List (WeightedPoint P) :=
  pts.mergeSort (fun p q => decide (q.weight ≤ p.weight))

/-- Earliest `x` not dominated by any earlier point in `seen` with height `≤ y`. -/
@[expose] def leftBound {P : Type} (seen : List (WeightedPoint P)) (y : ℕ) : ℕ :=
  seen.foldl (fun acc r => if r.y ≤ y then max acc (r.x + 1) else acc) 0

/-- Build Pareto-staircase activity intervals from a weight-descending point list. -/
@[expose] def staircaseSegsAux {P : Type} (seen : List (WeightedPoint P)) :
    List (WeightedPoint P) → List (DomSegment P)
  | [] => []
  | p :: rest =>
    let xLo := leftBound seen p.y
    let tail := staircaseSegsAux (p :: seen) rest
    if xLo ≤ p.x then
      { xLo := xLo, xHi := p.x, y := p.y, weight := p.weight, payload := p.payload } :: tail
    else
      tail

/-- Pareto-staircase activity intervals for `pts`. -/
@[expose] def staircaseSegs {P : Type} (pts : List (WeightedPoint P)) : List (DomSegment P) :=
  staircaseSegsAux [] (sortByWeightDesc pts)

/-- Insert/delete event pair for a single staircase segment `[xLo, xHi]`. -/
@[expose] def segEvents {P : Type} (seg : DomSegment P) : List (SweepEvent (ℕ × P)) :=
  [.insert seg.xLo seg.y (seg.weight, seg.payload), .delete (seg.xHi + 1) seg.y]

/-- Total sort key `2 * time + isInsert`, ordering deletes before inserts at equal timestamps. -/
@[expose] def eventSortKey {P : Type} : SweepEvent P → ℕ
  | .delete t _ => 2 * t
  | .insert t _ _ => 2 * t + 1

/-- Sort sweep events by ascending `(time, isInsert)`. -/
@[expose] def sortEvents {P : Type} (evs : List (SweepEvent P)) : List (SweepEvent P) :=
  evs.mergeSort (fun e₁ e₂ => decide (eventSortKey e₁ ≤ eventSortKey e₂))

/-- Sweep event stream constructed from weighted 2D points `pts`. -/
@[expose] def buildEvents {P : Type} (pts : List (WeightedPoint P)) : List (SweepEvent (ℕ × P)) :=
  sortEvents ((staircaseSegs pts).flatMap segEvents)

end DominanceMax2D

/-- Linear-space 2D dominance maximum index over `[0, 2 ^ w) × [0, 2 ^ w)`. -/
structure DominanceMax2D (P : Type) where
  /-- Underlying persistent predecessor structure over Pareto-staircase sweep events. -/
  pp : PersistentPred (ℕ × P)

namespace DominanceMax2D

/-- Build a linear-space 2D dominance maximum index for points with coordinates `< 2 ^ w`. -/
@[expose] noncomputable def build {P : Type} (w : ℕ) (pts : List (WeightedPoint P)) :
    DominanceMax2D P :=
  { pp := PersistentPred.build w (w + 1) (buildEvents pts) }

/-- Query the maximum-weight point in `[a, ∞) × (-∞, b]`, returning `some (weight, payload)`. -/
@[expose] def query {P : Type} (dm : DominanceMax2D P) (a b : ℕ) : TimeM ℕ (Option (ℕ × P)) := do
  match ← dm.pp.pred a b with
  | none => ⟨none, 1⟩
  | some (_, wp) => ⟨some wp, 1⟩

/-- Total RAM word-space charge of `DominanceMax2D P` given payload word-space `pSpace`. -/
@[expose] def wordSpace {P : Type} (pSpace : P → ℕ) (dm : DominanceMax2D P) : ℕ :=
  dm.pp.wordSpace (fun wp => 1 + pSpace wp.2)

/-! ## Pareto Staircase Properties -/

private theorem sortByWeightDesc_perm {P : Type} (pts : List (WeightedPoint P)) :
    (sortByWeightDesc pts).Perm pts :=
  List.mergeSort_perm pts _

private theorem sortByWeightDesc_sorted {P : Type} (pts : List (WeightedPoint P)) :
    ((sortByWeightDesc pts).map WeightedPoint.weight).Pairwise (· ≥ ·) := by
  have hpw := List.pairwise_mergeSort (l := pts)
    (le := fun p q : WeightedPoint P => decide (q.weight ≤ p.weight))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  rw [List.pairwise_map]
  exact hpw.imp fun h => by simpa [ge_iff_le] using h

private theorem foldl_leftBound_spec {P : Type} (seen : List (WeightedPoint P)) (y acc : ℕ) :
    acc ≤ seen.foldl (fun a r => if r.y ≤ y then max a (r.x + 1) else a) acc ∧
    (∀ r ∈ seen, r.y ≤ y → r.x + 1 ≤
      seen.foldl (fun a r => if r.y ≤ y then max a (r.x + 1) else a) acc) ∧
    (∀ bound, acc ≤ bound → (∀ r ∈ seen, r.y ≤ y → r.x < bound) →
      seen.foldl (fun a r => if r.y ≤ y then max a (r.x + 1) else a) acc ≤ bound) := by
  induction seen generalizing acc with
  | nil =>
    refine ⟨le_rfl, fun _ h => by simp at h, fun _ h _ => h⟩
  | cons hd rest ih =>
    simp only [List.foldl_cons]
    set acc' := if hd.y ≤ y then max acc (hd.x + 1) else acc
    obtain ⟨h1, h2, h3⟩ := ih acc'
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans ?_ h1
      dsimp only [acc']; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
    · intro r hr hry
      rcases List.mem_cons.mp hr with rfl | hrest
      · refine le_trans ?_ h1
        simp only [acc', hry, ↓reduceIte]; exact le_max_right _ _
      · exact h2 r hrest hry
    · intro bound hacc hdom
      refine h3 bound ?_ (fun r hr hry => hdom r (List.mem_cons_of_mem _ hr) hry)
      dsimp only [acc']
      split_ifs with hhd
      · exact max_le hacc (hdom hd List.mem_cons_self hhd)
      · exact hacc

private theorem le_leftBound {P : Type} {seen : List (WeightedPoint P)} {y : ℕ}
    {r : WeightedPoint P} (hr : r ∈ seen) (hry : r.y ≤ y) :
    r.x + 1 ≤ leftBound seen y :=
  (foldl_leftBound_spec seen y 0).2.1 r hr hry

private theorem leftBound_le {P : Type} {seen : List (WeightedPoint P)} {y a : ℕ}
    (hdom : ∀ r ∈ seen, r.y ≤ y → r.x < a) : leftBound seen y ≤ a :=
  (foldl_leftBound_spec seen y 0).2.2 a (Nat.zero_le a) hdom

private theorem staircaseSegsAux_len_le {P : Type} (seen rem : List (WeightedPoint P)) :
    (staircaseSegsAux seen rem).length ≤ rem.length := by
  induction rem generalizing seen with
  | nil => simp [staircaseSegsAux]
  | cons p rest ih =>
    unfold staircaseSegsAux
    dsimp only
    split_ifs <;> simp only [List.length_cons]
    · have := ih (p :: seen); omega
    · have := ih (p :: seen); omega

private theorem staircaseSegsAux_payload_sum_le {P : Type} (pSpace : P → ℕ)
    (seen rem : List (WeightedPoint P)) :
    ((staircaseSegsAux seen rem).map fun s => pSpace s.payload).sum ≤
      (rem.map fun p => pSpace p.payload).sum := by
  induction rem generalizing seen with
  | nil => simp [staircaseSegsAux]
  | cons p rest ih =>
    unfold staircaseSegsAux
    dsimp only
    split_ifs
    · simp only [List.map_cons, List.sum_cons]
      have := ih (p :: seen); omega
    · simp only [List.map_cons, List.sum_cons]
      have := ih (p :: seen); omega

private theorem staircaseSegsAux_mem {P : Type} {seen rem : List (WeightedPoint P)}
    {seg : DomSegment P} (hseg : seg ∈ staircaseSegsAux seen rem) :
    seg.xLo ≤ seg.xHi ∧
    (∃ p ∈ rem, p.x = seg.xHi ∧ p.y = seg.y ∧ p.weight = seg.weight ∧ p.payload = seg.payload) ∧
    (∀ r ∈ seen, r.y ≤ seg.y → r.x + 1 ≤ seg.xLo) := by
  induction rem generalizing seen with
  | nil => simp [staircaseSegsAux] at hseg
  | cons p rest ih =>
    unfold staircaseSegsAux at hseg
    dsimp only at hseg
    split_ifs at hseg with hle
    · rcases List.mem_cons.mp hseg with rfl | htail
      · refine ⟨hle, ⟨p, List.mem_cons_self, rfl, rfl, rfl, rfl⟩,
          fun r hr hry => le_leftBound hr hry⟩
      · obtain ⟨h1, ⟨q, hq, h2⟩, h3⟩ := ih htail
        exact ⟨h1, ⟨q, List.mem_cons_of_mem _ hq, h2⟩,
          fun r hr hry => h3 r (List.mem_cons_of_mem _ hr) hry⟩
    · obtain ⟨h1, ⟨q, hq, h2⟩, h3⟩ := ih hseg
      exact ⟨h1, ⟨q, List.mem_cons_of_mem _ hq, h2⟩,
        fun r hr hry => h3 r (List.mem_cons_of_mem _ hr) hry⟩

private theorem staircaseSegsAux_pairwise {P : Type} {seen rem : List (WeightedPoint P)}
    (hdesc : (rem.map WeightedPoint.weight).Pairwise (· ≥ ·)) :
    (staircaseSegsAux seen rem).Pairwise
      (fun s₁ s₂ => (s₁.y ≤ s₂.y → s₁.xHi + 1 ≤ s₂.xLo) ∧ s₂.weight ≤ s₁.weight) := by
  induction rem generalizing seen with
  | nil => simp [staircaseSegsAux]
  | cons p rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hdesc
    unfold staircaseSegsAux
    dsimp only
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨fun s₂ hs₂ => ?_, ih hdesc.2⟩
      obtain ⟨_, ⟨q, hq, _, _, hqw, _⟩, hdom⟩ := staircaseSegsAux_mem hs₂
      refine ⟨fun hy => hdom p List.mem_cons_self hy, ?_⟩
      have hge := hdesc.1 q.weight (List.mem_map_of_mem hq)
      dsimp only
      omega
    · exact ih hdesc.2

private theorem staircaseSegsAux_cover {P : Type} {seen rem : List (WeightedPoint P)}
    (hdesc : (rem.map WeightedPoint.weight).Pairwise (· ≥ ·))
    {p : WeightedPoint P} (hp : p ∈ rem) {a : ℕ} (hax : a ≤ p.x)
    (hseen : ∀ r ∈ seen, r.y ≤ p.y → r.x < a) :
    ∃ seg ∈ staircaseSegsAux seen rem,
      seg.xLo ≤ a ∧ a ≤ seg.xHi ∧ seg.y ≤ p.y ∧ p.weight ≤ seg.weight := by
  induction rem generalizing seen with
  | nil => simp at hp
  | cons q rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hdesc
    by_cases hq : q.y ≤ p.y ∧ a ≤ q.x
    · have hxlo : leftBound seen q.y ≤ a :=
        leftBound_le fun r hr hrq => hseen r hr (le_trans hrq hq.1)
      have hle : leftBound seen q.y ≤ q.x := le_trans hxlo hq.2
      have hpw : p.weight ≤ q.weight := by
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact le_rfl
        · exact hdesc.1 p.weight (List.mem_map_of_mem hrest)
      refine ⟨{ xLo := leftBound seen q.y, xHi := q.x, y := q.y,
                weight := q.weight, payload := q.payload }, ?_, hxlo, hq.2, hq.1, hpw⟩
      simp [staircaseSegsAux, hle]
    · have hp_rest : p ∈ rest := by
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact absurd ⟨le_rfl, hax⟩ hq
        · exact hrest
      have hseen' : ∀ r ∈ q :: seen, r.y ≤ p.y → r.x < a := by
        intro r hr hry
        rcases List.mem_cons.mp hr with rfl | hrest
        · by_contra hge; exact hq ⟨hry, by omega⟩
        · exact hseen r hrest hry
      obtain ⟨seg, hseg, h1, h2, h3, h4⟩ := ih hdesc.2 hp_rest hseen'
      refine ⟨seg, ?_, h1, h2, h3, h4⟩
      unfold staircaseSegsAux
      dsimp only
      split_ifs
      · exact List.mem_cons_of_mem _ hseg
      · exact hseg

/-! ## Disjoint-Interval Sweep Equivalence -/

private theorem eq_of_perm_of_pairwise_lt {α : Type} {f : α → ℕ} {l₁ l₂ : List α}
    (hperm : l₁.Perm l₂) (hle : l₁.Pairwise (fun a b => f a ≤ f b))
    (hlt : l₂.Pairwise (fun a b => f a < f b)) : l₁ = l₂ := by
  induction l₂ generalizing l₁ with
  | nil => exact hperm.symm.nil_eq.symm
  | cons b rest₂ ih =>
    cases l₁ with
    | nil => exact absurd hperm.nil_eq.symm (List.cons_ne_nil _ _)
    | cons a rest₁ =>
      rw [List.pairwise_cons] at hle hlt
      have hab : a = b := by
        have ha_mem : a ∈ b :: rest₂ := hperm.subset List.mem_cons_self
        rcases List.mem_cons.mp ha_mem with rfl | ha_rest
        · rfl
        · have hba : f b < f a := hlt.1 a ha_rest
          have hb_mem : b ∈ a :: rest₁ := hperm.symm.subset List.mem_cons_self
          rcases List.mem_cons.mp hb_mem with rfl | hb_rest
          · omega
          · have hab_le : f a ≤ f b := hle.1 b hb_rest
            omega
      subst hab
      congr 1
      exact ih (hperm.cons_inv) hle.2 hlt.2

private theorem flatMap_segEvents_pairwise_lt {P : Type} {segs : List (DomSegment P)}
    (hvalid : ∀ s ∈ segs, s.xLo ≤ s.xHi)
    (hdisj : segs.Pairwise (fun s₁ s₂ => s₁.xHi + 1 ≤ s₂.xLo)) :
    (segs.flatMap segEvents).Pairwise (fun e₁ e₂ => eventSortKey e₁ < eventSortKey e₂) := by
  induction segs with
  | nil => simp
  | cons s rest ih =>
    rw [List.pairwise_cons] at hdisj
    have hs : s.xLo ≤ s.xHi := hvalid s List.mem_cons_self
    have hrest_lt := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) hdisj.2
    simp only [List.flatMap_cons, segEvents, List.cons_append, List.nil_append,
      List.pairwise_cons]
    refine ⟨?_, ?_, hrest_lt⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he_rest
      · simp only [eventSortKey]; omega
      · rw [List.mem_flatMap] at he_rest
        obtain ⟨s', hs', he'⟩ := he_rest
        have hs'_le := hdisj.1 s' hs'
        have hs'_v := hvalid s' (List.mem_cons_of_mem _ hs')
        simp only [segEvents, List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl <;> (simp only [eventSortKey]; omega)
    · intro e he_rest
      rw [List.mem_flatMap] at he_rest
      obtain ⟨s', hs', he'⟩ := he_rest
      have hs'_le := hdisj.1 s' hs'
      have hs'_v := hvalid s' (List.mem_cons_of_mem _ hs')
      simp only [segEvents, List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl <;> (simp only [eventSortKey]; omega)

private theorem sortEvents_perm {P : Type} (evs : List (SweepEvent P)) :
    (sortEvents evs).Perm evs :=
  List.mergeSort_perm evs _

private theorem sortEvents_pairwise_key {P : Type} (evs : List (SweepEvent P)) :
    (sortEvents evs).Pairwise (fun e₁ e₂ => eventSortKey e₁ ≤ eventSortKey e₂) := by
  have hpw := List.pairwise_mergeSort (l := evs)
    (le := fun e₁ e₂ : SweepEvent P => decide (eventSortKey e₁ ≤ eventSortKey e₂))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  exact hpw.imp fun h => by simpa using h

private theorem sortEvents_pairwise_time {P : Type} (evs : List (SweepEvent P)) :
    ((sortEvents evs).map SweepEvent.time).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  refine (sortEvents_pairwise_key evs).imp fun {e₁ e₂} h => ?_
  cases e₁ <;> cases e₂ <;> (simp only [eventSortKey, SweepEvent.time_insert,
    SweepEvent.time_delete] at h ⊢; omega)

private theorem filter_flatMap_segEvents {P : Type} (segs : List (DomSegment P)) (y : ℕ) :
    (segs.flatMap segEvents).filter (fun e => decide (e.key = y)) =
      (segs.filter fun s => decide (s.y = y)).flatMap segEvents := by
  induction segs with
  | nil => simp
  | cons s rest ih =>
    have hk1 : (SweepEvent.insert s.xLo s.y (s.weight, s.payload)).key = s.y := rfl
    have hk2 : (SweepEvent.delete (s.xHi + 1) s.y : SweepEvent (ℕ × P)).key = s.y := rfl
    rw [List.flatMap_cons, segEvents, List.cons_append, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_cons, List.filter_cons]
    simp only [hk1, hk2]
    by_cases hsy : s.y = y
    · simp only [hsy, decide_true, ↓reduceIte, List.flatMap_cons, segEvents, List.cons_append,
        List.nil_append, ih]
    · simp only [hsy, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

private theorem staircaseSegs_filter_y_disj {P : Type} (pts : List (WeightedPoint P)) (y : ℕ) :
    ((staircaseSegs pts).filter fun s => decide (s.y = y)).Pairwise
      (fun s₁ s₂ => s₁.xHi + 1 ≤ s₂.xLo) := by
  have hpw : ((staircaseSegs pts).filter fun s => decide (s.y = y)).Pairwise
      (fun s₁ s₂ => (s₁.y ≤ s₂.y → s₁.xHi + 1 ≤ s₂.xLo) ∧ s₂.weight ≤ s₁.weight) :=
    (staircaseSegsAux_pairwise (seen := []) (sortByWeightDesc_sorted pts)).filter _
  have hmem_y : ∀ s ∈ (staircaseSegs pts).filter fun s => decide (s.y = y), s.y = y :=
    fun s hs => by simpa using (List.mem_filter.mp hs).2
  generalize (staircaseSegs pts).filter (fun s => decide (s.y = y)) = l at hpw hmem_y ⊢
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw ⊢
    refine ⟨fun b hb => ?_, ih hpw.2 (fun s hs => hmem_y s (List.mem_cons_of_mem _ hs))⟩
    have ha := hmem_y a List.mem_cons_self
    have hb' := hmem_y b (List.mem_cons_of_mem _ hb)
    exact (hpw.1 b hb).1 (by omega)

private theorem buildEvents_filter_key {P : Type} (pts : List (WeightedPoint P)) (y : ℕ) :
    (buildEvents pts).filter (fun e => decide (e.key = y)) =
      ((staircaseSegs pts).filter fun s => decide (s.y = y)).flatMap segEvents := by
  set segs := staircaseSegs pts
  set segs_y := segs.filter fun s => decide (s.y = y)
  have hperm : ((buildEvents pts).filter fun e => decide (e.key = y)).Perm
      (segs_y.flatMap segEvents) := by
    rw [← filter_flatMap_segEvents segs y]
    exact (sortEvents_perm (segs.flatMap segEvents)).filter _
  have hle : ((buildEvents pts).filter fun e => decide (e.key = y)).Pairwise
      (fun e₁ e₂ => eventSortKey e₁ ≤ eventSortKey e₂) :=
    (sortEvents_pairwise_key _).filter _
  have hvalid : ∀ s ∈ segs_y, s.xLo ≤ s.xHi := fun s hs =>
    (staircaseSegsAux_mem (List.mem_filter.mp hs).1).1
  exact eq_of_perm_of_pairwise_lt hperm hle
    (flatMap_segEvents_pairwise_lt hvalid (staircaseSegs_filter_y_disj pts y))

private theorem activePayloadFold_filter_key {P : Type} (y : ℕ) (l : List (SweepEvent P)) :
    activePayloadFold y l = activePayloadFold y (l.filter fun e => decide (e.key = y)) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | insert t k p =>
      have hk1 : (SweepEvent.insert t k p).key = k := rfl
      rw [List.filter_cons, hk1]
      by_cases hk : k = y
      · simp [hk, activePayloadFold]
      · simp [hk, activePayloadFold, ih]
    | delete t k =>
      have hk1 : (SweepEvent.delete t k : SweepEvent P).key = k := rfl
      rw [List.filter_cons, hk1]
      by_cases hk : k = y
      · simp [hk, activePayloadFold]
      · simp [hk, activePayloadFold, ih]

private theorem activePayloadFold_append_seg {P : Type} (y : ℕ) (s : DomSegment P)
    (l : List (SweepEvent (ℕ × P))) (hs : s.y = y) :
    activePayloadFold y (l ++ [.delete (s.xHi + 1) s.y, .insert s.xLo s.y (s.weight, s.payload)]) =
      activePayloadFold y l := by
  induction l with
  | nil => simp [activePayloadFold, hs]
  | cons e rest ih =>
    cases e with
    | insert t k p =>
      simp only [List.cons_append, activePayloadFold]
      split_ifs with hk
      · rfl
      · exact ih
    | delete t k =>
      simp only [List.cons_append, activePayloadFold]
      split_ifs with hk
      · rfl
      · exact ih

private theorem valid_split_flatMap_segEvents {P : Type} {y : ℕ}
    {segs : List (DomSegment P)} (hy : ∀ s ∈ segs, s.y = y)
    {pref suf : List (SweepEvent (ℕ × P))} {e : SweepEvent (ℕ × P)}
    (hsplit : segs.flatMap segEvents = pref ++ e :: suf) :
    (∀ t k p, e = .insert t k p → activePayloadFold y pref.reverse = none) ∧
    (∀ t k, e = .delete t k → (activePayloadFold y pref.reverse).isSome = true) := by
  induction segs generalizing pref with
  | nil =>
    simp only [List.flatMap_nil] at hsplit
    exact absurd hsplit (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
  | cons s rest ih =>
    have hsy : s.y = y := hy s List.mem_cons_self
    have hrest_y : ∀ s' ∈ rest, s'.y = y := fun s' hs' => hy s' (List.mem_cons_of_mem _ hs')
    simp only [List.flatMap_cons, segEvents, List.cons_append, List.nil_append] at hsplit
    cases pref with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hsplit
      rcases hsplit with ⟨rfl, _⟩
      exact ⟨fun _ _ _ _ => rfl, fun _ _ h => by cases h⟩
    | cons p₁ pref₁ =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      rcases hsplit with ⟨rfl, hsplit₁⟩
      cases pref₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hsplit₁
        rcases hsplit₁ with ⟨rfl, _⟩
        exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ => by simp [activePayloadFold, hsy]⟩
      | cons p₂ pref₂ =>
        simp only [List.cons_append, List.cons.injEq] at hsplit₁
        rcases hsplit₁ with ⟨rfl, hsplit₂⟩
        have hih := ih hrest_y hsplit₂
        have hrev : (SweepEvent.insert s.xLo s.y (s.weight, s.payload) ::
            SweepEvent.delete (s.xHi + 1) s.y :: pref₂).reverse =
            pref₂.reverse ++
              [.delete (s.xHi + 1) s.y, .insert s.xLo s.y (s.weight, s.payload)] := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hrev, activePayloadFold_append_seg y s pref₂.reverse hsy]
        exact hih

private theorem buildEvents_valid {P : Type} {w : ℕ} {pts : List (WeightedPoint P)}
    (hbd : ∀ p ∈ pts, p.x < 2 ^ w ∧ p.y < 2 ^ w) :
    ValidEvents w (buildEvents pts) := by
  refine ⟨?_, ?_⟩
  · intro e he
    have he' : e ∈ (staircaseSegs pts).flatMap segEvents :=
      (sortEvents_perm _).subset he
    rw [List.mem_flatMap] at he'
    obtain ⟨seg, hseg, he_seg⟩ := he'
    obtain ⟨_, ⟨p, hp, _, hpy, _, _⟩, _⟩ := staircaseSegsAux_mem hseg
    have hp_pts : p ∈ pts := (sortByWeightDesc_perm pts).subset hp
    simp only [segEvents, List.mem_cons, List.not_mem_nil, or_false] at he_seg
    rcases he_seg with rfl | rfl
    · simpa [← hpy] using (hbd p hp_pts).2
    · simpa [← hpy] using (hbd p hp_pts).2
  · intro s hs
    set evs := buildEvents pts
    set e := evs[s]'hs
    set y := e.key
    have hsplit_all : evs = evs.take s ++ e :: evs.drop (s + 1) := by simp [e]
    have hfilt := congrArg (List.filter fun x => decide (x.key = y)) hsplit_all
    rw [buildEvents_filter_key pts y, List.filter_append, List.filter_cons] at hfilt
    simp only [show decide (e.key = y) = true from by simp [y], ↓reduceIte] at hfilt
    have hseg_y : ∀ seg ∈ (staircaseSegs pts).filter fun s => decide (s.y = y), seg.y = y :=
      fun seg hseg => by simpa using (List.mem_filter.mp hseg).2
    have hvs := valid_split_flatMap_segEvents hseg_y hfilt
    have hpay_eq : activePayloadAt evs s y =
        activePayloadFold y ((evs.take s).filter fun x => decide (x.key = y)).reverse := by
      unfold activePayloadAt
      rw [activePayloadFold_filter_key y (evs.take s).reverse, List.filter_reverse]
    have hisSome := activePayloadAt_isSome_iff (events := evs) (le_of_lt hs) y
    cases he_eq : e with
    | insert t k p =>
      have hk : k = y := by simp [y, he_eq]
      subst hk
      intro hmem
      have h1 := hisSome.mpr hmem
      rw [hpay_eq, hvs.1 t y p he_eq] at h1
      simp at h1
    | delete t k =>
      have hk : k = y := by simp [y, he_eq]
      subst hk
      exact hisSome.mp (by rw [hpay_eq]; exact hvs.2 t y he_eq)

private theorem takeWhile_eq_filter_of_pairwise_time {P : Type} {evs : List (SweepEvent P)}
    (hmono : (evs.map SweepEvent.time).Pairwise (· ≤ ·)) (a : ℕ) :
    evs.takeWhile (fun e => decide (e.time ≤ a)) = evs.filter (fun e => decide (e.time ≤ a)) := by
  induction evs with
  | nil => rfl
  | cons e rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hmono
    by_cases he : e.time ≤ a
    · simp [he, ih hmono.2]
    · simp only [List.takeWhile_cons, List.filter_cons, decide_eq_true_eq, he, ↓reduceIte]
      symm
      rw [List.filter_eq_nil_iff]
      intro x hx
      have := hmono.1 x.time (List.mem_map_of_mem hx)
      simp only [decide_eq_true_eq, not_le]; omega

private theorem activePayloadFold_filter_time_segs {P : Type} {y a : ℕ}
    {segs : List (DomSegment P)}
    (hy : ∀ s ∈ segs, s.y = y)
    (hvalid : ∀ s ∈ segs, s.xLo ≤ s.xHi)
    (hdisj : segs.Pairwise (fun s₁ s₂ => s₁.xHi + 1 ≤ s₂.xLo)) :
    (∀ wp, activePayloadFold y
        (((segs.flatMap segEvents).filter fun e => decide (e.time ≤ a)).reverse) = some wp ↔
      ∃ seg ∈ segs, seg.xLo ≤ a ∧ a ≤ seg.xHi ∧ (seg.weight, seg.payload) = wp) := by
  induction segs with
  | nil => intro wp; simp [activePayloadFold]
  | cons s rest ih =>
    rw [List.pairwise_cons] at hdisj
    have hsy : s.y = y := hy s List.mem_cons_self
    have hs_le : s.xLo ≤ s.xHi := hvalid s List.mem_cons_self
    have hrest_y : ∀ s' ∈ rest, s'.y = y := fun s' hs' => hy s' (List.mem_cons_of_mem _ hs')
    have hrest_v : ∀ s' ∈ rest, s'.xLo ≤ s'.xHi :=
      fun s' hs' => hvalid s' (List.mem_cons_of_mem _ hs')
    have ht1 : (SweepEvent.insert s.xLo s.y (s.weight, s.payload)).time = s.xLo := rfl
    have ht2 : (SweepEvent.delete (s.xHi + 1) s.y : SweepEvent (ℕ × P)).time = s.xHi + 1 := rfl
    rw [List.flatMap_cons, segEvents, List.cons_append, List.cons_append, List.nil_append,
      List.filter_cons, List.filter_cons, ht1, ht2]
    by_cases h1 : s.xLo ≤ a
    · by_cases h2 : s.xHi + 1 ≤ a
      · simp only [decide_eq_true_eq, h1, h2, ↓reduceIte, List.reverse_cons, List.append_assoc]
        have heq_app :
            [SweepEvent.delete (s.xHi + 1) s.y] ++
              [SweepEvent.insert s.xLo s.y (s.weight, s.payload)] =
            [.delete (s.xHi + 1) s.y, .insert s.xLo s.y (s.weight, s.payload)] := rfl
        rw [heq_app, activePayloadFold_append_seg y s _ hsy]
        intro wp
        rw [ih hrest_y hrest_v hdisj.2 wp]
        constructor
        · rintro ⟨seg, hseg, hlo, hhi, hwp⟩
          exact ⟨seg, List.mem_cons_of_mem _ hseg, hlo, hhi, hwp⟩
        · rintro ⟨seg, hseg, hlo, hhi, hwp⟩
          rcases List.mem_cons.mp hseg with rfl | hrest
          · omega
          · exact ⟨seg, hrest, hlo, hhi, hwp⟩
      · have hrest_nil : (rest.flatMap segEvents).filter (fun e => decide (e.time ≤ a)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          rw [List.mem_flatMap] at he
          obtain ⟨s', hs', he'⟩ := he
          have hs'lo := hdisj.1 s' hs'
          have hv' := hrest_v s' hs'
          simp only [segEvents, List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with rfl | rfl
          · have hnot : ¬ s'.xLo ≤ a := by omega
            simp [hnot]
          · have hnot : ¬ s'.xHi + 1 ≤ a := by omega
            simp [hnot]
        simp only [decide_eq_true_eq, h1, h2, ↓reduceIte, hrest_nil, List.reverse_cons,
          List.reverse_nil, List.nil_append, activePayloadFold, hsy]
        intro wp
        constructor
        · intro h
          obtain rfl := Option.some.inj h
          exact ⟨s, List.mem_cons_self, h1, by omega, rfl⟩
        · rintro ⟨seg, hseg, hlo, hhi, hwp⟩
          rcases List.mem_cons.mp hseg with rfl | hrest
          · exact congrArg some hwp
          · have := hdisj.1 seg hrest; omega
    · have h2 : ¬ (s.xHi + 1 ≤ a) := by omega
      have hrest_nil : (rest.flatMap segEvents).filter (fun e => decide (e.time ≤ a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        rw [List.mem_flatMap] at he
        obtain ⟨s', hs', he'⟩ := he
        have hs'lo := hdisj.1 s' hs'
        have hv' := hrest_v s' hs'
        simp only [segEvents, List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · have hnot : ¬ s'.xLo ≤ a := by omega
          simp [hnot]
        · have hnot : ¬ s'.xHi + 1 ≤ a := by omega
          simp [hnot]
      simp only [decide_eq_true_eq, h1, h2, ↓reduceIte, hrest_nil, List.reverse_nil,
        activePayloadFold, reduceCtorEq, false_iff, not_exists, not_and]
      intro wp seg hseg hlo _ _
      rcases List.mem_cons.mp hseg with rfl | hrest
      · omega
      · have := hdisj.1 seg hrest; omega

private theorem activePayloadAt_buildEvents_iff {P : Type} (pts : List (WeightedPoint P))
    (a y : ℕ) (wp : ℕ × P) :
    activePayloadAt (buildEvents pts) (stepAtTime (buildEvents pts) a) y = some wp ↔
      ∃ seg ∈ staircaseSegs pts,
        seg.y = y ∧ seg.xLo ≤ a ∧ a ≤ seg.xHi ∧ (seg.weight, seg.payload) = wp := by
  set evs := buildEvents pts
  set segs := staircaseSegs pts
  set segs_y := segs.filter fun s => decide (s.y = y)
  have hmono : (evs.map SweepEvent.time).Pairwise (· ≤ ·) := sortEvents_pairwise_time _
  have htake : evs.take (stepAtTime evs a) = evs.filter (fun e => decide (e.time ≤ a)) := by
    have htw := takeWhile_eq_filter_of_pairwise_time hmono a
    have hprefix : evs.take (evs.takeWhile fun e => decide (e.time ≤ a)).length =
        evs.takeWhile (fun e => decide (e.time ≤ a)) := by
      clear htw hmono
      induction evs with
      | nil => simp
      | cons e rest ih =>
        by_cases he : e.time ≤ a
        · simp [he, ih]
        · simp [he]
    unfold stepAtTime
    rw [hprefix, htw]
  have hfilt_comm :
      ((evs.take (stepAtTime evs a)).filter fun e => decide (e.key = y)) =
        (segs_y.flatMap segEvents).filter (fun e => decide (e.time ≤ a)) := by
    rw [htake, List.filter_comm, buildEvents_filter_key pts y]
  have hpay_eq : activePayloadAt evs (stepAtTime evs a) y =
      activePayloadFold y
        (((segs_y.flatMap segEvents).filter fun e => decide (e.time ≤ a)).reverse) := by
    unfold activePayloadAt
    rw [activePayloadFold_filter_key y _, List.filter_reverse, hfilt_comm]
  have hy : ∀ s ∈ segs_y, s.y = y := fun s hs => by simpa using (List.mem_filter.mp hs).2
  have hv : ∀ s ∈ segs_y, s.xLo ≤ s.xHi := fun s hs =>
    (staircaseSegsAux_mem (List.mem_filter.mp hs).1).1
  rw [hpay_eq, activePayloadFold_filter_time_segs hy hv (staircaseSegs_filter_y_disj pts y)]
  constructor
  · rintro ⟨seg, hseg, h1, h2, h3⟩
    exact ⟨seg, (List.mem_filter.mp hseg).1, hy seg hseg, h1, h2, h3⟩
  · rintro ⟨seg, hseg, hsy, h1, h2, h3⟩
    exact ⟨seg, List.mem_filter.mpr ⟨hseg, by simp [hsy]⟩, h1, h2, h3⟩

private theorem activeKeysAt_buildEvents_iff {P : Type} (pts : List (WeightedPoint P))
    (a y : ℕ) :
    y ∈ activeKeysAt (buildEvents pts) (stepAtTime (buildEvents pts) a) ↔
      ∃ seg ∈ staircaseSegs pts, seg.y = y ∧ seg.xLo ≤ a ∧ a ≤ seg.xHi := by
  have hstep_le := stepAtTime_le (buildEvents pts) a
  rw [← activePayloadAt_isSome_iff hstep_le y, Option.isSome_iff_exists]
  constructor
  · rintro ⟨wp, hwp⟩
    obtain ⟨seg, hseg, h1, h2, h3, _⟩ := (activePayloadAt_buildEvents_iff pts a y wp).mp hwp
    exact ⟨seg, hseg, h1, h2, h3⟩
  · rintro ⟨seg, hseg, h1, h2, h3⟩
    exact ⟨(seg.weight, seg.payload),
      (activePayloadAt_buildEvents_iff pts a y _).mpr ⟨seg, hseg, h1, h2, h3, rfl⟩⟩

/-! ## Main Space, Time, and Correctness Theorems -/

/-- Linear RAM word-space bound for `DominanceMax2D.build`: `O(m)` words plus payload space. -/
theorem wordSpace_build_le {P : Type} (pSpace : P → ℕ) {w : ℕ} (hw : 1 ≤ w)
    {pts : List (WeightedPoint P)} (hbd : ∀ p ∈ pts, p.x < 2 ^ w ∧ p.y < 2 ^ w) :
    (build w pts).wordSpace pSpace ≤
      421 * pts.length + 65 + (pts.map fun p => pSpace p.payload).sum := by
  have hvalid : ValidEvents w (buildEvents pts) := buildEvents_valid hbd
  have hpp := PersistentPred.wordSpace_build_le (fun wp : ℕ × P => 1 + pSpace wp.2)
    hw (by omega : 1 ≤ w + 1) hvalid
  set segs := staircaseSegs pts
  have hseg_len : segs.length ≤ pts.length := by
    have h1 : segs.length ≤ (sortByWeightDesc pts).length :=
      staircaseSegsAux_len_le [] (sortByWeightDesc pts)
    have h2 : (sortByWeightDesc pts).length = pts.length := (sortByWeightDesc_perm pts).length_eq
    omega
  have hev_len : (buildEvents pts).length = 2 * segs.length := by
    have h1 : (buildEvents pts).length = (segs.flatMap segEvents).length :=
      (sortEvents_perm _).length_eq
    rw [h1]
    clear h1 hseg_len hpp hvalid
    induction segs with
    | nil => simp
    | cons s rest ih => simp [segEvents, ih]; omega
  have hpay_sum :
      ((buildEvents pts).map (eventPayloadSpace fun wp : ℕ × P => 1 + pSpace wp.2)).sum ≤
        pts.length + (pts.map fun p => pSpace p.payload).sum := by
    have hperm : ((buildEvents pts).map
        (eventPayloadSpace fun wp : ℕ × P => 1 + pSpace wp.2)).sum =
        ((segs.flatMap segEvents).map
          (eventPayloadSpace fun wp : ℕ × P => 1 + pSpace wp.2)).sum :=
      ((sortEvents_perm (segs.flatMap segEvents)).map
        (eventPayloadSpace fun wp : ℕ × P => 1 + pSpace wp.2)).sum_eq
    rw [hperm]
    have hflat : ((segs.flatMap segEvents).map
        (eventPayloadSpace fun wp : ℕ × P => 1 + pSpace wp.2)).sum =
        segs.length + (segs.map fun s => pSpace s.payload).sum := by
      clear hperm hev_len hseg_len hpp hvalid
      induction segs with
      | nil => simp
      | cons s rest ih =>
        simp only [List.flatMap_cons, segEvents, List.cons_append, List.nil_append,
          List.map_cons, List.sum_cons, List.length_cons, eventPayloadSpace, ih]
        omega
    rw [hflat]
    have hps1 : (segs.map fun s => pSpace s.payload).sum ≤
        ((sortByWeightDesc pts).map fun p => pSpace p.payload).sum :=
      staircaseSegsAux_payload_sum_le pSpace [] (sortByWeightDesc pts)
    have hps2 : ((sortByWeightDesc pts).map fun p => pSpace p.payload).sum =
        (pts.map fun p => pSpace p.payload).sum :=
      ((sortByWeightDesc_perm pts).map fun p => pSpace p.payload).sum_eq
    omega
  unfold wordSpace build
  dsimp only
  omega

/-- Worst-case query time bound for `DominanceMax2D.query`:
`O((log w) * (log log m))`. -/
theorem query_time_le {P : Type} {w : ℕ} (hw : 1 ≤ w)
    {pts : List (WeightedPoint P)} (hbd : ∀ p ∈ pts, p.x < 2 ^ w ∧ p.y < 2 ^ w) (a b : ℕ) :
    ((build w pts).query a b).time ≤
      260 * (Nat.log 2 (w + 1) + 1) *
        (Nat.log 2 (Nat.log 2 (2 * pts.length + 1) + 2) + 1) + 24 := by
  have hvalid : ValidEvents w (buildEvents pts) := buildEvents_valid hbd
  have hpp := PersistentPred.pred_time_le hw (by omega : 1 ≤ w + 1) hvalid a b
  have hev_le : (buildEvents pts).length ≤ 2 * pts.length := by
    have h1 : (buildEvents pts).length = ((staircaseSegs pts).flatMap segEvents).length :=
      (sortEvents_perm _).length_eq
    have h2 : ∀ l : List (DomSegment P), (l.flatMap segEvents).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ rest ih => simp [segEvents, ih]; omega
    have h3 : (staircaseSegs pts).length ≤ (sortByWeightDesc pts).length :=
      staircaseSegsAux_len_le [] (sortByWeightDesc pts)
    have h4 : (sortByWeightDesc pts).length = pts.length := (sortByWeightDesc_perm pts).length_eq
    rw [h1, h2]; omega
  have hlogE : Nat.log 2 (Nat.log 2 ((buildEvents pts).length + 1) + 2) ≤
      Nat.log 2 (Nat.log 2 (2 * pts.length + 1) + 2) :=
    Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2)
  have hlogT : Nat.log 2 (w + 1 + 1) ≤ Nat.log 2 (w + 1) + 1 := by
    calc Nat.log 2 (w + 1 + 1) ≤ Nat.log 2 ((w + 1) * 2) := Nat.log_mono_right (by omega)
      _ = Nat.log 2 (w + 1) + 1 := Nat.log_mul_base (by omega) (by omega)
  unfold query build
  dsimp only
  simp only [TimeM.time_bind]
  set Lw := Nat.log 2 (w + 1) + 1
  set LE := Nat.log 2 (Nat.log 2 (2 * pts.length + 1) + 2) + 1
  have hLw1 : 1 ≤ Lw := by omega
  have hLE1 : 1 ≤ LE := by omega
  have hmul : 250 * Lw * (Nat.log 2 (Nat.log 2 ((buildEvents pts).length + 1) + 2) + 1) ≤
      250 * Lw * LE :=
    Nat.mul_le_mul_left (250 * Lw) (by omega)
  cases ((PersistentPred.build w (w + 1) (buildEvents pts)).pred a b).ret <;>
    (change _ + 1 ≤ _; nlinarith)

/-- Exact 2D dominance maximum specification for `DominanceMax2D.build`:
querying `(a, b)` returns `some (wt, d)` iff `(wt, d)` is the weight and payload of a
maximum-weight point of `pts` in `[a, ∞) × (-∞, b]`, and `none` iff that quadrant is empty. -/
theorem query_build_spec {P : Type} {w : ℕ} (hw : 1 ≤ w)
    {pts : List (WeightedPoint P)} (hbd : ∀ p ∈ pts, p.x < 2 ^ w ∧ p.y < 2 ^ w) (a b : ℕ) :
    (∀ wt d, ((build w pts).query a b).ret = some (wt, d) →
      (∃ p ∈ pts, a ≤ p.x ∧ p.y ≤ b ∧ p.weight = wt ∧ p.payload = d) ∧
      (∀ q ∈ pts, a ≤ q.x → q.y ≤ b → q.weight ≤ wt)) ∧
    (((build w pts).query a b).ret = none ↔ ∀ q ∈ pts, a ≤ q.x → b < q.y) := by
  have hvalid : ValidEvents w (buildEvents pts) := buildEvents_valid hbd
  have hmono : ((buildEvents pts).map SweepEvent.time).Pairwise (· ≤ ·) :=
    sortEvents_pairwise_time _
  have hbdT : ∀ e ∈ buildEvents pts, e.time < 2 ^ (w + 1) := by
    intro e he
    have he' : e ∈ (staircaseSegs pts).flatMap segEvents := (sortEvents_perm _).subset he
    rw [List.mem_flatMap] at he'
    obtain ⟨seg, hseg, he_seg⟩ := he'
    obtain ⟨hlo, ⟨p, hp, hpx, _, _, _⟩, _⟩ := staircaseSegsAux_mem hseg
    have hpx_lt : p.x < 2 ^ w := (hbd p ((sortByWeightDesc_perm pts).subset hp)).1
    have hpow : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
    simp only [segEvents, List.mem_cons, List.not_mem_nil, or_false] at he_seg
    rcases he_seg with rfl | rfl
    · simp only [SweepEvent.time_insert]; omega
    · simp only [SweepEvent.time_delete]; omega
  obtain ⟨hpp_some, hpp_none⟩ :=
    PersistentPred.pred_build_spec hw (by omega : 1 ≤ w + 1) hvalid hmono hbdT a b
  have hpw_segs : (staircaseSegs pts).Pairwise
      (fun s₁ s₂ => (s₁.y ≤ s₂.y → s₁.xHi + 1 ≤ s₂.xLo) ∧ s₂.weight ≤ s₁.weight) :=
    staircaseSegsAux_pairwise (seen := []) (sortByWeightDesc_sorted pts)
  have hseg_wt_mono : ∀ {s₁ s₂ : DomSegment P}, s₁ ∈ staircaseSegs pts → s₂ ∈ staircaseSegs pts →
      s₁.xLo ≤ a → a ≤ s₁.xHi → s₂.xLo ≤ a → a ≤ s₂.xHi → s₂.y ≤ s₁.y → s₂.weight ≤ s₁.weight := by
    intro s₁ s₂ hs₁ hs₂ h1lo h1hi h2lo h2hi hy21
    obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hs₁
    obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hs₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hrel := List.pairwise_iff_getElem.mp hpw_segs i₁ i₂ hi₁ hi₂ hlt
      rw [hget₁, hget₂] at hrel; exact hrel.2
    · rw [← hget₁, hget₂]
    · have hrel := List.pairwise_iff_getElem.mp hpw_segs i₂ i₁ hi₂ hi₁ hgt
      rw [hget₁, hget₂] at hrel
      have := hrel.1 hy21
      omega
  unfold query build
  dsimp only
  simp only [TimeM.ret_bind]
  cases hres : ((PersistentPred.build w (w + 1) (buildEvents pts)).pred a b).ret with
  | none =>
    have hno_act := hpp_none.mp hres
    have hno_pts : ∀ q ∈ pts, a ≤ q.x → b < q.y := by
      intro q hq haq
      by_contra hle
      have hqy : q.y ≤ b := by omega
      have hq_sort : q ∈ sortByWeightDesc pts := (sortByWeightDesc_perm pts).symm.subset hq
      obtain ⟨seg, hseg, hlo, hhi, hsy, _⟩ :=
        staircaseSegsAux_cover (seen := []) (sortByWeightDesc_sorted pts) hq_sort haq
          (fun _ h => by simp at h)
      have hmem_act : seg.y ∈ activeKeysAt (buildEvents pts) (stepAtTime (buildEvents pts) a) :=
        (activeKeysAt_buildEvents_iff pts a seg.y).mpr ⟨seg, hseg, rfl, hlo, hhi⟩
      have := hno_act seg.y hmem_act
      omega
    refine ⟨fun _ _ h => by simp at h, by simp only [true_iff]; exact hno_pts⟩
  | some ywp =>
    rcases ywp with ⟨y, wt, d⟩
    obtain ⟨hy_act, hy_le, hy_max, hpay⟩ := (hpp_some y (wt, d)).mp hres
    obtain ⟨seg, hseg, hsy, hlo, hhi, hwp⟩ := (activePayloadAt_buildEvents_iff pts a y _).mp hpay
    obtain ⟨hwt_eq, hd_eq⟩ := Prod.mk.inj hwp
    obtain ⟨_, ⟨p, hp_sort, hpx, hpy, hpwt, hpd⟩, _⟩ := staircaseSegsAux_mem hseg
    have hp_pts : p ∈ pts := (sortByWeightDesc_perm pts).subset hp_sort
    have hp_in : a ≤ p.x ∧ p.y ≤ b := ⟨by omega, by omega⟩
    have hmax_all : ∀ q ∈ pts, a ≤ q.x → q.y ≤ b → q.weight ≤ wt := by
      intro q hq haq hqb
      have hq_sort : q ∈ sortByWeightDesc pts := (sortByWeightDesc_perm pts).symm.subset hq
      obtain ⟨seg₂, hseg₂, hlo₂, hhi₂, hsy₂, hwt₂⟩ :=
        staircaseSegsAux_cover (seen := []) (sortByWeightDesc_sorted pts) hq_sort haq
          (fun _ h => by simp at h)
      have hact₂ : seg₂.y ∈ activeKeysAt (buildEvents pts) (stepAtTime (buildEvents pts) a) :=
        (activeKeysAt_buildEvents_iff pts a seg₂.y).mpr ⟨seg₂, hseg₂, rfl, hlo₂, hhi₂⟩
      have hy₂_le : seg₂.y ≤ seg.y := by
        rw [hsy]; exact hy_max seg₂.y hact₂ (le_trans hsy₂ hqb)
      have hwt_seg := hseg_wt_mono hseg hseg₂ hlo hhi hlo₂ hhi₂ hy₂_le
      omega
    refine ⟨fun wt' d' h => ?_, ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨⟨p, hp_pts, hp_in.1, hp_in.2, by omega, hpd.trans hd_eq⟩, hmax_all⟩
    · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
      exact ⟨p, hp_pts, hp_in.1, hp_in.2⟩

end DominanceMax2D

/-! ## Poly-Log-Log vs. `O(log^ε n)` Asymptotic Comparison -/

private theorem nat_log2_le_logb2 {m : ℕ} (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpow : (2 ^ Nat.log 2 m : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog

/-- For every `ε > 0`, `((Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1) ^ 2 : ℝ) = O((log₂ n) ^ ε)`
for all `n ≥ 2`. -/
theorem polyloglog_le_rpow_log {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (((Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 : ℕ) ^ 2 : ℕ) : ℝ) ≤
        C * (Real.logb 2 (n : ℝ)) ^ ε := by
  have hlo := (isLittleO_log_rpow_atTop (half_pos hε)).bound (by norm_num : (0 : ℝ) < 1)
  rw [Filter.eventually_atTop] at hlo
  obtain ⟨M, hM⟩ := hlo
  set X0 : ℝ := max (max M 1) 4
  have hX0_ge4 : 4 ≤ X0 := le_max_right _ _
  have hX0_geM : M ≤ X0 := le_trans (le_max_left _ _) (le_max_left _ _)
  -- Constant for `Real.logb 2 n ≥ X0` (where `x + 3 ≤ 2 * x` and `Real.log 2 ≥ 1/2`).
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hbig : ∀ n : ℕ, 2 ≤ n → X0 ≤ Real.logb 2 (n : ℝ) →
      (((Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 : ℕ) ^ 2 : ℕ) : ℝ) ≤
        (9 * (2 : ℝ) ^ ε) * (Real.logb 2 (n : ℝ)) ^ ε := by
    intro n hn hx0
    set x : ℝ := Real.logb 2 (n : ℝ)
    have hx_ge4 : 4 ≤ x := le_trans hX0_ge4 hx0
    have hx_pos : 0 < x := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (Nat.log 2 (n + 2) : ℝ) ≤ x + 1 := by
      have hle1 : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
        nat_log2_le_logb2 (by omega)
      have hle2 : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : n + 2 ≤ 2 * n := by omega
        exact_mod_cast this
      have hle3 : Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hle2
      have hle4 : Real.logb 2 (2 * (n : ℝ)) = x + 1 := by
        rw [Real.logb_mul (by norm_num) (ne_of_gt hn_pos),
          Real.logb_self_eq_one (by norm_num), add_comm]
      linarith
    have h2 : (Nat.log 2 (Nat.log 2 (n + 2) + 2) : ℝ) ≤ 2 * Real.log (2 * x) := by
      have hle1 : (Nat.log 2 (Nat.log 2 (n + 2) + 2) : ℝ) ≤
          Real.logb 2 ((Nat.log 2 (n + 2) + 2 : ℕ) : ℝ) := nat_log2_le_logb2 (by omega)
      have hle2 : ((Nat.log 2 (n + 2) + 2 : ℕ) : ℝ) ≤ 2 * x := by
        push_cast; linarith
      have hle3 : Real.logb 2 ((Nat.log 2 (n + 2) + 2 : ℕ) : ℝ) ≤ Real.logb 2 (2 * x) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hle2
      have hle4 : Real.logb 2 (2 * x) ≤ 2 * Real.log (2 * x) := by
        rw [Real.logb, div_le_iff₀ hlog2_pos]
        have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
        nlinarith
      linarith
    have h2x_geM : M ≤ 2 * x := by linarith
    have hbound := hM (2 * x) h2x_geM
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.log_nonneg (by linarith)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hbound
    have h1_le_rpow : (1 : ℝ) ≤ (2 * x) ^ (ε / 2) :=
      Real.one_le_rpow (by linarith) (le_of_lt (half_pos hε))
    have hinner : ((Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 : ℕ) : ℝ) ≤ 3 * (2 * x) ^ (ε / 2) := by
      push_cast; linarith
    have hsq : (((Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 : ℕ) ^ 2 : ℕ) : ℝ) ≤
        9 * ((2 * x) ^ (ε / 2)) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ((Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 : ℕ) : ℝ) := by positivity
      push_cast
      nlinarith
    have hrpow_sq : ((2 * x) ^ (ε / 2)) ^ 2 = (2 : ℝ) ^ ε * x ^ ε := by
      rw [← Real.rpow_natCast ((2 * x) ^ (ε / 2)) 2, ← Real.rpow_mul (by linarith)]
      have hhalf : ε / 2 * (2 : ℕ) = ε := by push_cast; ring
      rw [hhalf, Real.mul_rpow (by norm_num) (by linarith)]
    rw [hrpow_sq] at hsq
    linarith
  -- Uniform constant covering both small (`logb 2 n < X0`) and large `n`.
  set N0 : ℕ := Nat.ceil ((2 : ℝ) ^ X0) + 2
  set Csmall : ℝ := (((Nat.log 2 (Nat.log 2 (N0 + 2) + 2) + 1 : ℕ) ^ 2 : ℕ) : ℝ)
  set C : ℝ := max (9 * (2 : ℝ) ^ ε) (Csmall + 1)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun n hn => ?_⟩
  by_cases hge : X0 ≤ Real.logb 2 (n : ℝ)
  · exact le_trans (hbig n hn hge)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by
        have h1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
            Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) this
        linarith) _))
  · have hlt : Real.logb 2 (n : ℝ) < X0 := not_le.mp hge
    have hn_le_N0 : n ≤ N0 := by
      have hn_lt_pow : (n : ℝ) < (2 : ℝ) ^ X0 := by
        have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have heq : (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
        rw [heq]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      have hceil : (n : ℝ) ≤ (Nat.ceil ((2 : ℝ) ^ X0) : ℝ) := le_trans (le_of_lt hn_lt_pow)
        (Nat.le_ceil _)
      have : n ≤ Nat.ceil ((2 : ℝ) ^ X0) := by exact_mod_cast hceil
      omega
    have hlhs_le : (((Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 : ℕ) ^ 2 : ℕ) : ℝ) ≤ Csmall := by
      dsimp only [Csmall]
      exact_mod_cast Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right
          (Nat.log_mono_right (by omega)) 2)) 1) 2
    have hrhs_ge1 : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ ε := by
      have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) this
      exact Real.one_le_rpow hlog_ge1 (le_of_lt hε)
    have hC_ge : Csmall ≤ C := le_trans (by linarith) (le_max_right _ _)
    have hC_pos : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
    nlinarith

end Papers.arxiv_2410_00209
