module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giorgio Abelli, Maximilian Katzmann, Imran Khan, Olaf Maurer, Julius Pätzold, Paweł Pszona, and
Jan-David Salchow, "Joint Order Selection, Allocation, Batching and Picking for Large Scale
Warehouses", arXiv:2401.04563 (staged 2025-06-25), https://arxiv.org/abs/2401.04563. Original
paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2401_04563.Defs

import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distance Greedy Algorithm (DGA) for JOSABPP

Complete Lean 4 formalization of the Distance Greedy Algorithm (Algorithm 1)
from Section 4 of `sections/greedyalgorithm.tex`, together with its
exact operation-counting execution (`dgaDistEvals`, `dgaSteps`), the literal `best_order`
subroutine (`bestOrderLiteral`) used in counterexample comparison, and the proof that the repaired
DGA (`bestOrder` excluding already-selected items `s` via `avail \ s` for orders with duplicate
articles) always terminates and produces a feasible JOSABPP solution (`dga_feasible`).

## Main declarations

- **Sorting relations**: `Papers.arxiv_2401_04563.aisleRackRel`,
  `Papers.arxiv_2401_04563.intPairLexRel`.
- **Picklist construction (`compute_picklists`)**: `Papers.arxiv_2401_04563.chunkByVolume`,
  `Papers.arxiv_2401_04563.computePicklistsAux`, `Papers.arxiv_2401_04563.computePicklists`,
  `Papers.arxiv_2401_04563.computePicklistsSteps`, `Papers.arxiv_2401_04563.computePicklists_spec`.
- **Greedy order and item selection (`best_order`)**: `Papers.arxiv_2401_04563.bestItemForArticle`,
  `Papers.arxiv_2401_04563.allocOrderItems`, `Papers.arxiv_2401_04563.bestOrder`,
  `Papers.arxiv_2401_04563.bestOrder_spec`, `Papers.arxiv_2401_04563.bestItemForArticleLiteral`,
  `Papers.arxiv_2401_04563.allocOrderItemsLiteral`, `Papers.arxiv_2401_04563.bestOrderLiteral`.
- **Distance Greedy Algorithm (`DGA`)**: `Papers.arxiv_2401_04563.dgaInner`,
  `Papers.arxiv_2401_04563.dgaOuter`, `Papers.arxiv_2401_04563.dgaRun`,
  `Papers.arxiv_2401_04563.dga`, `Papers.arxiv_2401_04563.dgaDistEvals`,
  `Papers.arxiv_2401_04563.dgaSteps`, `Papers.arxiv_2401_04563.dga_feasible`.

## Source correspondence

- `sections/greedyalgorithm.tex`, Algorithm 1: `Papers.arxiv_2401_04563.dgaInner`,
  `Papers.arxiv_2401_04563.dgaOuter`, `Papers.arxiv_2401_04563.dgaRun`,
  `Papers.arxiv_2401_04563.dga`.
- `sections/greedyalgorithm.tex` (`best_order`): `Papers.arxiv_2401_04563.bestItemForArticle`,
  `Papers.arxiv_2401_04563.allocOrderItems`, `Papers.arxiv_2401_04563.bestOrder`,
  `Papers.arxiv_2401_04563.bestOrderLiteral`.
- `sections/greedyalgorithm.tex` (`compute_picklists`): `Papers.arxiv_2401_04563.chunkByVolume`,
  `Papers.arxiv_2401_04563.computePicklistsAux`, `Papers.arxiv_2401_04563.computePicklists`.
-/

public section

namespace Papers.arxiv_2401_04563

open scoped BigOperators

/-! ### Deterministic sorting orders for picklists and locations -/

section SortingRelations

variable {Article Zone Order Item : Type*}

/-- Lexicographic sorting relation on `(aisle, rack, item)` used by `compute_picklists`. -/
@[expose] def aisleRackRel (W : Warehouse Article Zone Order Item) [LinearOrder Item]
    (i j : Item) : Prop :=
  W.aisleOf i < W.aisleOf j ∨
    (W.aisleOf i = W.aisleOf j ∧
      (W.rackOf i < W.rackOf j ∨ (W.rackOf i = W.rackOf j ∧ i ≤ j)))

/-- Definitional formula for `aisleRackRel`. -/
theorem aisleRackRel_def (W : Warehouse Article Zone Order Item) [LinearOrder Item]
    (i j : Item) :
    aisleRackRel W i j =
      (W.aisleOf i < W.aisleOf j ∨
        (W.aisleOf i = W.aisleOf j ∧
          (W.rackOf i < W.rackOf j ∨ (W.rackOf i = W.rackOf j ∧ i ≤ j)))) := rfl

/-- Decidability of `aisleRackRel W`. -/
instance instDecidableRelAisleRackRel (W : Warehouse Article Zone Order Item) [LinearOrder Item] :
    DecidableRel (aisleRackRel W) := fun i j ↦ by rw [aisleRackRel_def]; infer_instance

/-- Transitivity of `aisleRackRel W`. -/
instance instIsTransAisleRackRel (W : Warehouse Article Zone Order Item) [LinearOrder Item] :
    IsTrans Item (aisleRackRel W) where
  trans i j k hij hjk := by
    rw [aisleRackRel_def] at hij hjk ⊢
    rcases hij with ha | ⟨ha, hr | ⟨hr, hi⟩⟩ <;> rcases hjk with hb | ⟨hb, hs | ⟨hs, hj⟩⟩
    · exact Or.inl (lt_trans ha hb)
    · exact Or.inl (hb ▸ ha)
    · exact Or.inl (hb ▸ ha)
    · exact Or.inl (ha ▸ hb)
    · exact Or.inr ⟨ha.trans hb, Or.inl (lt_trans hr hs)⟩
    · exact Or.inr ⟨ha.trans hb, Or.inl (hs ▸ hr)⟩
    · exact Or.inl (ha ▸ hb)
    · exact Or.inr ⟨ha.trans hb, Or.inl (hr ▸ hs)⟩
    · exact Or.inr ⟨ha.trans hb, Or.inr ⟨hr.trans hs, le_trans hi hj⟩⟩

/-- Antisymmetry of `aisleRackRel W`. -/
instance instAntisymmAisleRackRel (W : Warehouse Article Zone Order Item) [LinearOrder Item] :
    Std.Antisymm (aisleRackRel W) where
  antisymm i j hij hji := by
    rw [aisleRackRel_def] at hij hji
    rcases hij with ha | ⟨ha, hr | ⟨hr, hi⟩⟩ <;> rcases hji with hb | ⟨hb, hs | ⟨hs, hj⟩⟩ <;>
      first | exact le_antisymm hi hj | omega

/-- Totality of `aisleRackRel W`. -/
instance instTotalAisleRackRel (W : Warehouse Article Zone Order Item) [LinearOrder Item] :
    Std.Total (aisleRackRel W) where
  total i j := by
    rw [aisleRackRel_def, aisleRackRel_def]
    rcases lt_trichotomy (W.aisleOf i) (W.aisleOf j) with ha | ha | ha
    · exact Or.inl (Or.inl ha)
    · rcases lt_trichotomy (W.rackOf i) (W.rackOf j) with hr | hr | hr
      · exact Or.inl (Or.inr ⟨ha, Or.inl hr⟩)
      · rcases le_total i j with hij | hji
        · exact Or.inl (Or.inr ⟨ha, Or.inr ⟨hr, hij⟩⟩)
        · exact Or.inr (Or.inr ⟨ha.symm, Or.inr ⟨hr.symm, hji⟩⟩)
      · exact Or.inr (Or.inr ⟨ha.symm, Or.inl hr⟩)
    · exact Or.inr (Or.inl ha)

/-- Lexicographic linear ordering on coordinate pairs `ℤ × ℤ`. -/
@[expose] def intPairLexRel (p q : ℤ × ℤ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- Definitional formula for `intPairLexRel`. -/
theorem intPairLexRel_def (p q : ℤ × ℤ) :
    intPairLexRel p q = (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) := rfl

/-- Decidability of `intPairLexRel`. -/
instance instDecidableRelIntPairLexRel : DecidableRel intPairLexRel := fun p q ↦ by
  rw [intPairLexRel_def]; infer_instance

/-- Transitivity of `intPairLexRel`. -/
instance instIsTransIntPairLexRel : IsTrans (ℤ × ℤ) intPairLexRel where
  trans p q r hpq hqr := by
    rw [intPairLexRel_def] at hpq hqr ⊢
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with g1 | ⟨g1, g2⟩ <;> omega

/-- Antisymmetry of `intPairLexRel`. -/
instance instAntisymmIntPairLexRel : Std.Antisymm intPairLexRel where
  antisymm p q hpq hqp := by rw [intPairLexRel_def] at hpq hqp; ext <;> omega

/-- Totality of `intPairLexRel`. -/
instance instTotalIntPairLexRel : Std.Total intPairLexRel where
  total p q := by rw [intPairLexRel_def, intPairLexRel_def]; omega

end SortingRelations

/-! ### Greedy picklist clustering (`compute_picklists`) -/

section ComputePicklists

variable {Article Zone Order Item : Type*}

/-- Accumulator pass splitting an aisle-rack-sorted zone list into volume-bounded picklists. -/
@[expose] noncomputable def chunkByVolume (W : Warehouse Article Zone Order Item) (V : ℝ)
    (cur : List Item) (curVol : ℝ) : List Item → List (List Item)
  | [] => if cur.isEmpty then [] else [cur.reverse]
  | i :: rest =>
    let v := W.volVal (W.art i)
    if v + curVol ≤ V then
      chunkByVolume W V (i :: cur) (v + curVol) rest
    else if cur.isEmpty then
      chunkByVolume W V [i] v rest
    else
      cur.reverse :: chunkByVolume W V [i] v rest

@[simp, grind =]
theorem chunkByVolume_nil (W : Warehouse Article Zone Order Item) (V : ℝ) (cur : List Item)
    (curVol : ℝ) :
    chunkByVolume W V cur curVol [] = if cur.isEmpty then [] else [cur.reverse] := rfl

@[simp, grind =]
theorem chunkByVolume_cons (W : Warehouse Article Zone Order Item) (V : ℝ) (cur : List Item)
    (curVol : ℝ) (i : Item) (rest : List Item) :
    chunkByVolume W V cur curVol (i :: rest) =
      let v := W.volVal (W.art i)
      if v + curVol ≤ V then
        chunkByVolume W V (i :: cur) (v + curVol) rest
      else if cur.isEmpty then
        chunkByVolume W V [i] v rest
      else
        cur.reverse :: chunkByVolume W V [i] v rest := rfl

private lemma chunkByVolume_flatten (W : Warehouse Article Zone Order Item) (V : ℝ)
    (cur : List Item) (curVol : ℝ) (xs : List Item) :
    (chunkByVolume W V cur curVol xs).flatten = cur.reverse ++ xs := by
  induction xs generalizing cur curVol with
  | nil =>
    rw [chunkByVolume_nil]
    cases cur with
    | nil => simp
    | cons c cs => simp
  | cons i rest ih =>
    rw [chunkByVolume_cons]
    dsimp only
    split_ifs with h1 h2
    · rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp only [List.isEmpty_iff] at h2
      subst h2
      simpa using ih [i] (W.volVal (W.art i))
    · rw [List.flatten_cons, ih]
      simp

private lemma chunkByVolume_ne_nil (W : Warehouse Article Zone Order Item) (V : ℝ)
    (cur : List Item) (curVol : ℝ) (xs : List Item) :
    ∀ p ∈ chunkByVolume W V cur curVol xs, p ≠ [] := by
  induction xs generalizing cur curVol with
  | nil =>
    rw [chunkByVolume_nil]
    split_ifs with h
    · simp
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [List.isEmpty_iff] at h
      simpa using h
  | cons i rest ih =>
    rw [chunkByVolume_cons]
    dsimp only
    split_ifs with h1 h2
    · exact ih _ _
    · exact ih _ _
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [List.isEmpty_iff] at h2
        simpa using h2
      · exact ih _ _ p hp

private lemma picklistVolSum_reverse (W : Warehouse Article Zone Order Item) (l : List Item) :
    picklistVolSum W l.reverse = picklistVolSum W l := by
  rw [picklistVolSum_def, picklistVolSum_def, List.map_reverse, List.sum_reverse]

private lemma chunkByVolume_vol_le (W : Warehouse Article Zone Order Item) (V : ℝ)
    (cur : List Item) (curVol : ℝ) (xs : List Item)
    (hcur : (cur = [] → curVol = 0) ∧ (cur ≠ [] → curVol = picklistVolSum W cur ∧ curVol ≤ V))
    (hxs : ∀ i ∈ xs, W.volVal (W.art i) ≤ V) :
    ∀ p ∈ chunkByVolume W V cur curVol xs, picklistVolSum W p ≤ V := by
  induction xs generalizing cur curVol with
  | nil =>
    rw [chunkByVolume_nil]
    split_ifs with h
    · simp
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [List.isEmpty_iff] at h
      rw [picklistVolSum_reverse, ← (hcur.2 h).1]
      exact (hcur.2 h).2
  | cons i rest ih =>
    have hi : W.volVal (W.art i) ≤ V := hxs i List.mem_cons_self
    have hrest : ∀ j ∈ rest, W.volVal (W.art j) ≤ V :=
      fun j hj ↦ hxs j (List.mem_cons_of_mem i hj)
    rw [chunkByVolume_cons]
    dsimp only
    split_ifs with h1 h2
    · refine ih (i :: cur) (W.volVal (W.art i) + curVol) ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
        hrest
      cases cur with
      | nil =>
        have hc0 : curVol = 0 := hcur.1 rfl
        rw [hc0, add_zero, picklistVolSum_cons, picklistVolSum_nil, add_zero]
        exact ⟨rfl, hi⟩
      | cons c cs =>
        have hne : c :: cs ≠ [] := by simp
        have hcv : curVol = picklistVolSum W (c :: cs) := (hcur.2 hne).1
        rw [picklistVolSum_cons, ← hcv]
        exact ⟨rfl, h1⟩
    · refine ih [i] (W.volVal (W.art i)) ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩ hrest
      rw [picklistVolSum_cons, picklistVolSum_nil, add_zero]
      exact ⟨rfl, hi⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [List.isEmpty_iff] at h2
        rw [picklistVolSum_reverse, ← (hcur.2 h2).1]
        exact (hcur.2 h2).2
      · refine ih [i] (W.volVal (W.art i)) ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩ hrest p hp
        rw [picklistVolSum_cons, picklistVolSum_nil, add_zero]
        exact ⟨rfl, hi⟩

/-- Helper executing `compute_picklists` across a list of zones. -/
@[expose] noncomputable def computePicklistsAux (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Item] (V : ℝ) (S : Finset Item) :
    List Zone → List (List Item)
  | [] => []
  | z :: zs =>
    let iz := (S.filter (fun i ↦ W.zoneOf i = z)).sort (aisleRackRel W)
    chunkByVolume W V [] 0 iz ++ computePicklistsAux W V S zs

@[simp, grind =]
theorem computePicklistsAux_nil (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Item] (V : ℝ) (S : Finset Item) :
    computePicklistsAux W V S [] = [] := rfl

@[simp, grind =]
theorem computePicklistsAux_cons (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Item] (V : ℝ) (S : Finset Item) (z : Zone)
    (zs : List Zone) :
    computePicklistsAux W V S (z :: zs) =
      chunkByVolume W V [] 0 ((S.filter (fun i ↦ W.zoneOf i = z)).sort (aisleRackRel W)) ++
        computePicklistsAux W V S zs := rfl

/-- Heuristic `compute_picklists(S)` partitioning each zone's aisle-rack-sorted items into
volume-bounded picklists. -/
@[expose] noncomputable def computePicklists (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [LinearOrder Item] (V : ℝ) (S : Finset Item) :
    Finset (List Item) :=
  (computePicklistsAux W V S (Finset.univ.sort (· ≤ ·))).toFinset

/-- Definitional formula for `computePicklists`. -/
theorem computePicklists_def (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [LinearOrder Item] (V : ℝ) (S : Finset Item) :
    computePicklists W V S =
      (computePicklistsAux W V S (Finset.univ.sort (· ≤ ·))).toFinset := rfl

/-- Operation count for sorting a list of length `n` and scanning it once. -/
@[expose] def sortScanCost (n : ℕ) : ℕ :=
  n * (Nat.log 2 (n + 1) + 1) + n + 1

/-- Definitional formula for `sortScanCost`. -/
theorem sortScanCost_def (n : ℕ) : sortScanCost n = n * (Nat.log 2 (n + 1) + 1) + n + 1 := rfl

/-- Step count for `computePicklistsAux` over zone list `zs` (`S.card` filter scan plus
`sortScanCost I_z.card` per zone). -/
@[expose] def computePicklistsStepsAux (W : Warehouse Article Zone Order Item) [DecidableEq Zone]
    (S : Finset Item) : List Zone → ℕ
  | [] => 0
  | z :: zs =>
    let izCard := (S.filter (fun i ↦ W.zoneOf i = z)).card
    S.card + sortScanCost izCard + computePicklistsStepsAux W S zs

@[simp, grind =]
theorem computePicklistsStepsAux_nil (W : Warehouse Article Zone Order Item) [DecidableEq Zone]
    (S : Finset Item) : computePicklistsStepsAux W S [] = 0 := rfl

@[simp, grind =]
theorem computePicklistsStepsAux_cons (W : Warehouse Article Zone Order Item) [DecidableEq Zone]
    (S : Finset Item) (z : Zone) (zs : List Zone) :
    computePicklistsStepsAux W S (z :: zs) =
      S.card + sortScanCost (S.filter (fun i ↦ W.zoneOf i = z)).card +
        computePicklistsStepsAux W S zs := rfl

/-- Operation count of `computePicklists W V S`. -/
@[expose] def computePicklistsSteps (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] (S : Finset Item) : ℕ :=
  computePicklistsStepsAux W S (Finset.univ.sort (· ≤ ·))

/-- Definitional formula for `computePicklistsSteps`. -/
theorem computePicklistsSteps_def (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] (S : Finset Item) :
    computePicklistsSteps W S = computePicklistsStepsAux W S (Finset.univ.sort (· ≤ ·)) := rfl

private lemma list_nodup_of_flatten_nodup {α : Type*} {L : List (List α)}
    (hne : ∀ p ∈ L, p ≠ []) (hflat : L.flatten.Nodup) :
    L.Nodup ∧ ∀ p ∈ L, p.Nodup := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatten_cons, List.nodup_append] at hflat
    have hps := ih (fun q hq ↦ hne q (List.mem_cons_of_mem p hq)) hflat.2.1
    refine ⟨List.nodup_cons.mpr ⟨fun hp ↦ ?_, hps.1⟩, fun q hq ↦ ?_⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p (hne p List.mem_cons_self)
      exact hflat.2.2 x hx x (List.mem_flatten.mpr ⟨p, hp, hx⟩) rfl
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hflat.1
      · exact hps.2 q hq

private lemma pairwise_disjoint_of_flatten_nodup {α : Type*} [DecidableEq α]
    {L : List (List α)} (hflat : L.flatten.Nodup) :
    (L.toFinset : Set (List α)).Pairwise (fun p₁ p₂ ↦ Disjoint p₁.toFinset p₂.toFinset) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatten_cons, List.nodup_append] at hflat
    have hps := ih hflat.2.1
    intro q₁ hq₁ q₂ hq₂ hne
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hq₁ hq₂
    rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with rfl | hq₂
    · exact absurd rfl hne
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hflat.2.2 x (List.mem_toFinset.mp hx₁) x
        (List.mem_flatten.mpr ⟨q₂, hq₂, List.mem_toFinset.mp hx₂⟩) rfl
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hflat.2.2 x (List.mem_toFinset.mp hx₂) x
        (List.mem_flatten.mpr ⟨q₁, hq₁, List.mem_toFinset.mp hx₁⟩) rfl
    · exact hps (List.mem_toFinset.mpr hq₁) (List.mem_toFinset.mpr hq₂) hne

private lemma computePicklistsAux_flatten_nodup (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Item] (V : ℝ) (S : Finset Item) {zs : List Zone}
    (hzs : zs.Nodup) :
    (computePicklistsAux W V S zs).flatten.Nodup ∧
      ∀ i : Item, i ∈ (computePicklistsAux W V S zs).flatten ↔ i ∈ S ∧ W.zoneOf i ∈ zs := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.nodup_cons] at hzs
    have hih := ih hzs.2
    rw [computePicklistsAux_cons, List.flatten_append, chunkByVolume_flatten, List.reverse_nil,
      List.nil_append, List.nodup_append]
    have hsort_nodup : ((S.filter (fun i ↦ W.zoneOf i = z)).sort (aisleRackRel W)).Nodup :=
      Finset.sort_nodup _ _
    refine ⟨⟨hsort_nodup, hih.1, fun x hx y hy hxy ↦ ?_⟩, fun i ↦ ?_⟩
    · subst hxy
      rw [Finset.mem_sort, Finset.mem_filter] at hx
      have hyz := (hih.2 x).mp hy
      exact hzs.1 (hx.2 ▸ hyz.2)
    · rw [List.mem_append, Finset.mem_sort, Finset.mem_filter, hih.2, List.mem_cons]
      constructor
      · rintro (⟨hiS, hiz⟩ | ⟨hiS, hizs⟩)
        · exact ⟨hiS, Or.inl hiz⟩
        · exact ⟨hiS, Or.inr hizs⟩
      · rintro ⟨hiS, rfl | hizs⟩
        · exact Or.inl ⟨hiS, rfl⟩
        · exact Or.inr ⟨hiS, hizs⟩

private lemma computePicklistsAux_ne_nil (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Item] (V : ℝ) (S : Finset Item) (zs : List Zone) :
    ∀ p ∈ computePicklistsAux W V S zs, p ≠ [] := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    intro p hp
    rw [computePicklistsAux_cons, List.mem_append] at hp
    rcases hp with hp | hp
    · exact chunkByVolume_ne_nil W V [] 0 _ p hp
    · exact ih p hp

private lemma computePicklistsAux_sameZone (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Item] (V : ℝ) (S : Finset Item) (zs : List Zone) :
    ∀ p ∈ computePicklistsAux W V S zs, PicklistSameZone W p := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    intro p hp
    rw [computePicklistsAux_cons, List.mem_append] at hp
    rcases hp with hp | hp
    · have hp_ne : p ≠ [] := chunkByVolume_ne_nil W V [] 0 _ p hp
      rw [picklistSameZone_iff_exists_zone hp_ne]
      refine ⟨z, fun i hi ↦ ?_⟩
      have hflat : i ∈ (chunkByVolume W V [] 0
          ((S.filter (fun i ↦ W.zoneOf i = z)).sort (aisleRackRel W))).flatten :=
        List.mem_flatten.mpr ⟨p, hp, hi⟩
      rw [chunkByVolume_flatten, List.reverse_nil, List.nil_append, Finset.mem_sort,
        Finset.mem_filter] at hflat
      exact hflat.2
    · exact ih p hp

private lemma computePicklistsAux_vol_le (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Item] (V : ℝ) (S : Finset Item) (zs : List Zone)
    (hvol : ∀ i ∈ S, W.volVal (W.art i) ≤ V) :
    ∀ p ∈ computePicklistsAux W V S zs, picklistVolSum W p ≤ V := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    intro p hp
    rw [computePicklistsAux_cons, List.mem_append] at hp
    rcases hp with hp | hp
    · refine chunkByVolume_vol_le W V [] 0 _ ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
        (fun i hi ↦ ?_) p hp
      rw [Finset.mem_sort, Finset.mem_filter] at hi
      exact hvol i hi.1
    · exact ih p hp

private lemma sum_map_toFinset_eq_of_nodup {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {L : List α} (hL : L.Nodup) (f : α → β) :
    ∑ x ∈ L.toFinset, f x = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hL
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hL.1),
      List.map_cons, List.sum_cons, ih hL.2]

private lemma list_map_coe_eq_sum_singleton {α β : Type*} (p : List α) (f : α → β) :
    (p.map f : Multiset β) = (p.map (fun i ↦ ({f i} : Multiset β))).sum := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ← ih]
    rfl

private lemma sum_list_multiset_eq_flatten {α β : Type*} (L : List (List α)) (f : α → β) :
    (L.map (fun p ↦ (p.map f : Multiset β))).sum =
      (L.flatten.map (fun i ↦ ({f i} : Multiset β))).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append,
      list_map_coe_eq_sum_singleton, ih]

/-- Correctness of `computePicklists`: nonempty `Nodup` picklists partitioning `S`, each within
a single zone, bounded in volume by `V`, and preserving the multiset of article SKUs. -/
theorem computePicklists_spec (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [LinearOrder Item] {V : ℝ} {S : Finset Item}
    (hvol : ∀ i ∈ S, W.volVal (W.art i) ≤ V) :
    let P := computePicklists W V S
    (∀ p ∈ P, p ≠ [] ∧ p.Nodup) ∧
    (P : Set (List Item)).Pairwise (fun p₁ p₂ ↦ Disjoint p₁.toFinset p₂.toFinset) ∧
    P.biUnion List.toFinset = S ∧
    (∀ p ∈ P, PicklistSameZone W p) ∧
    (∀ p ∈ P, picklistVolSum W p ≤ V) ∧
    ∑ p ∈ P, (p.map W.art : Multiset Article) = ∑ i ∈ S, ({W.art i} : Multiset Article) := by
  classical
  set L := computePicklistsAux W V S (Finset.univ.sort (· ≤ ·))
  have hflat := computePicklistsAux_flatten_nodup W V S (Finset.sort_nodup Finset.univ (· ≤ ·))
  have hne : ∀ p ∈ L, p ≠ [] := computePicklistsAux_ne_nil W V S _
  have hL := list_nodup_of_flatten_nodup hne hflat.1
  have hmem_flat : ∀ i : Item, i ∈ L.flatten ↔ i ∈ S := fun i ↦ by
    rw [hflat.2 i]
    simp [Finset.mem_sort]
  have hP_nodup : ∀ p ∈ L.toFinset, p ≠ [] ∧ p.Nodup := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact ⟨hne p hp, hL.2 p hp⟩
  have hP_disj :
      (L.toFinset : Set (List Item)).Pairwise (fun p₁ p₂ ↦ Disjoint p₁.toFinset p₂.toFinset) :=
    pairwise_disjoint_of_flatten_nodup hflat.1
  have hP_union : L.toFinset.biUnion List.toFinset = S := by
    ext i
    simp only [Finset.mem_biUnion, List.mem_toFinset]
    rw [← hmem_flat i, List.mem_flatten]
  have hP_zone : ∀ p ∈ L.toFinset, PicklistSameZone W p := fun p hp ↦
    computePicklistsAux_sameZone W V S _ p (List.mem_toFinset.mp hp)
  have hP_vol : ∀ p ∈ L.toFinset, picklistVolSum W p ≤ V := fun p hp ↦
    computePicklistsAux_vol_le W V S _ hvol p (List.mem_toFinset.mp hp)
  have hP_multi :
      ∑ p ∈ L.toFinset, (p.map W.art : Multiset Article) =
        ∑ i ∈ S, ({W.art i} : Multiset Article) := by
    rw [sum_map_toFinset_eq_of_nodup hL.1]
    have hperm : L.flatten.toFinset = S := by
      ext i; rw [List.mem_toFinset, hmem_flat]
    rw [← hperm, sum_map_toFinset_eq_of_nodup hflat.1]
    exact sum_list_multiset_eq_flatten L W.art
  exact ⟨hP_nodup, hP_disj, hP_union, hP_zone, hP_vol, hP_multi⟩

end ComputePicklists

/-! ### Greedy order & item selection (`best_order`) -/

section BestOrder

variable {Article Zone Order Item : Type*}

/-- Candidate same-zone target locations `{loc(j) | j ∈ s ∪ S, zone(j) = zone(i)} ∪ {C_{zone(i)}}`
for item `i`, sorted lexicographically. Always nonempty because `W.depot (W.zoneOf i)` belongs
to it. -/
@[expose] def candLocsSameZone (W : Warehouse Article Zone Order Item) [DecidableEq Zone]
    [DecidableEq Item] (S s : Finset Item) (i : Item) : List (ℤ × ℤ) :=
  ((((s ∪ S).filter (fun j ↦ W.zoneOf j = W.zoneOf i)).image W.coords) ∪
    {W.depot (W.zoneOf i)}).sort intPairLexRel

/-- Definitional formula for `candLocsSameZone`. -/
theorem candLocsSameZone_def (W : Warehouse Article Zone Order Item) [DecidableEq Zone]
    [DecidableEq Item] (S s : Finset Item) (i : Item) :
    candLocsSameZone W S s i =
      ((((s ∪ S).filter (fun j ↦ W.zoneOf j = W.zoneOf i)).image W.coords) ∪
        {W.depot (W.zoneOf i)}).sort intPairLexRel := rfl

/-- `candLocsSameZone` is always nonempty since it contains `W.depot (W.zoneOf i)`. -/
theorem candLocsSameZone_ne_nil (W : Warehouse Article Zone Order Item) [DecidableEq Zone]
    [DecidableEq Item] (S s : Finset Item) (i : Item) :
    candLocsSameZone W S s i ≠ [] := by
  intro h
  have hmem : W.depot (W.zoneOf i) ∈ candLocsSameZone W S s i := by
    rw [candLocsSameZone_def, Finset.mem_sort]
    simp
  rw [h] at hmem
  simp at hmem

/-- Upper bound on the number of same-zone candidate target locations for `i`. -/
theorem candLocsSameZone_length_le (W : Warehouse Article Zone Order Item) [DecidableEq Zone]
    [DecidableEq Item] (S s : Finset Item) (i : Item) :
    (candLocsSameZone W S s i).length ≤ (s ∪ S).card + 1 := by
  rw [candLocsSameZone_def W S s i, Finset.length_sort]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (by simp))
  exact Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- Repaired distance-greedy item choice for a single article `a` in `best_order`, returning
`(best?, evalCount)` where `evalCount` is the exact number of `(i, j)` pairs examined. -/
@[expose] noncomputable def bestItemForArticle (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S s avail : Finset Item) (a : Article) :
    Option (ℝ × Item) × ℕ :=
  let candItems := ((avail \ s).filter (fun i ↦ W.art i = a)).sort (· ≤ ·)
  let pairs := candItems.flatMap (fun i ↦ (candLocsSameZone W S s i).map (fun j ↦ (i, j)))
  let best? :=
    (pairs.argmin (fun p ↦ toLex (W.distVal (W.zoneOf p.1) (W.coords p.1) p.2, p.1))).map
      (fun p ↦ (W.distVal (W.zoneOf p.1) (W.coords p.1) p.2, p.1))
  (best?, pairs.length)

/-- Definitional formula for `bestItemForArticle`. -/
theorem bestItemForArticle_def (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S s avail : Finset Item) (a : Article) :
    bestItemForArticle W S s avail a =
      let candItems := ((avail \ s).filter (fun i ↦ W.art i = a)).sort (· ≤ ·)
      let pairs := candItems.flatMap (fun i ↦ (candLocsSameZone W S s i).map (fun j ↦ (i, j)))
      let best? :=
        (pairs.argmin (fun p ↦ toLex (W.distVal (W.zoneOf p.1) (W.coords p.1) p.2, p.1))).map
          (fun p ↦ (W.distVal (W.zoneOf p.1) (W.coords p.1) p.2, p.1))
      (best?, pairs.length) := rfl

/-- Exact evaluation-count formula for `bestItemForArticle`. -/
theorem bestItemForArticle_evalCount (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S s avail : Finset Item) (a : Article) :
    (bestItemForArticle W S s avail a).2 =
      (((avail \ s).filter (fun i ↦ W.art i = a)).sort (· ≤ ·)).foldl
        (fun acc i ↦ acc + (candLocsSameZone W S s i).length) 0 := by
  rw [bestItemForArticle]
  dsimp only
  set cands := ((avail \ s).filter (fun i ↦ W.art i = a)).sort (· ≤ ·)
  have hgen : ∀ (init : ℕ),
      (cands.flatMap (fun i ↦ (candLocsSameZone W S s i).map (fun j ↦ (i, j)))).length + init =
        cands.foldl (fun acc i ↦ acc + (candLocsSameZone W S s i).length) init := by
    induction cands with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      rw [List.flatMap_cons, List.length_append, List.length_map, List.foldl_cons]
      have := ih (init + (candLocsSameZone W S s x).length)
      omega
  simpa using hgen 0

private lemma foldl_add_le {α : Type*} (xs : List α) (f : α → ℕ) (M : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ M) (init : ℕ) :
    xs.foldl (fun acc x ↦ acc + f x) init ≤ init + xs.length * M := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.length_cons]
    have hx : f x ≤ M := hf x List.mem_cons_self
    have hrec := ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)) (init + f x)
    nlinarith

/-- Upper bound on the number of `(i, j)` distance evaluations performed by `bestItemForArticle`. -/
theorem bestItemForArticle_evalCount_le (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S s avail : Finset Item) (a : Article) :
    (bestItemForArticle W S s avail a).2 ≤
      ((avail \ s).filter (fun i ↦ W.art i = a)).card * ((s ∪ S).card + 1) := by
  rw [bestItemForArticle_evalCount]
  have hle := foldl_add_le (((avail \ s).filter (fun i ↦ W.art i = a)).sort (· ≤ ·))
    (fun i ↦ (candLocsSameZone W S s i).length) ((s ∪ S).card + 1)
    (fun i _ ↦ candLocsSameZone_length_le W S s i) 0
  simpa [Finset.length_sort] using hle

/-- `bestItemForArticle` returns `some` whenever `avail \ s` contains an item of article `a`. -/
theorem bestItemForArticle_spec (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    {S s avail : Finset Item} {a : Article}
    (hne : ((avail \ s).filter (fun i ↦ W.art i = a)).Nonempty) :
    ∃ d' i', (bestItemForArticle W S s avail a).1 = some (d', i') ∧
      i' ∈ avail \ s ∧ W.art i' = a ∧ 0 ≤ d' := by
  rw [bestItemForArticle]
  dsimp only
  set cands := ((avail \ s).filter (fun i ↦ W.art i = a)).sort (· ≤ ·)
  set pairs := cands.flatMap (fun i ↦ (candLocsSameZone W S s i).map (fun j ↦ (i, j)))
  have hpairs_ne : pairs ≠ [] := by
    obtain ⟨i₀, hi₀⟩ := hne
    have hc_ne : cands ≠ [] := List.ne_nil_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hi₀)
    rcases List.exists_cons_of_ne_nil hc_ne with ⟨x₀, rest, hx₀⟩
    rcases List.exists_cons_of_ne_nil (candLocsSameZone_ne_nil W S s x₀) with ⟨j₀, js, hj₀⟩
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨x₀, by rw [hx₀]; exact List.mem_cons_self,
      List.mem_map.mpr ⟨j₀, by rw [hj₀]; exact List.mem_cons_self, rfl⟩⟩)
  have harg_ne : pairs.argmin (fun p ↦ toLex (W.distVal (W.zoneOf p.1) (W.coords p.1) p.2, p.1))
      ≠ none := by
    intro h; rw [List.argmin_eq_none] at h; exact hpairs_ne h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp harg_ne
  obtain ⟨i', hi'_cands, hmap⟩ := List.mem_flatMap.mp (List.argmin_mem hp)
  obtain ⟨j', _, hpeq⟩ := List.mem_map.mp hmap
  subst hpeq
  rw [Finset.mem_sort, Finset.mem_filter] at hi'_cands
  exact ⟨W.distVal (W.zoneOf i') (W.coords i') j', i', by simp only [Option.map_some, hp],
    hi'_cands.1, hi'_cands.2, W.distVal_nonneg _ _ _⟩

/-- Sequential item allocation across the sorted article list of an order `o`, returning
`(allocated?, distEvals, scanSteps)`. -/
@[expose] noncomputable def allocOrderItems (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item] (S avail : Finset Item) :
    List Article → Finset Item → ℝ → Option (Finset Item × ℝ) × ℕ × ℕ
  | [], s, d => (some (s, d), 0, 0)
  | a :: as, s, d =>
    let stepRes := bestItemForArticle W S s avail a
    let scan := avail.card + (s ∪ S).card + 1
    match stepRes.1 with
    | none => (none, stepRes.2, scan)
    | some (d', i') =>
      let recRes := allocOrderItems W S avail as (insert i' s) (d + d')
      (recRes.1, stepRes.2 + recRes.2.1, scan + recRes.2.2)

@[simp, grind =]
theorem allocOrderItems_nil (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S avail : Finset Item) (s : Finset Item) (d : ℝ) :
    allocOrderItems W S avail [] s d = (some (s, d), 0, 0) := rfl

@[simp, grind =]
theorem allocOrderItems_cons (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S avail : Finset Item) (a : Article) (as : List Article) (s : Finset Item) (d : ℝ) :
    allocOrderItems W S avail (a :: as) s d =
      let stepRes := bestItemForArticle W S s avail a
      let scan := avail.card + (s ∪ S).card + 1
      match stepRes.1 with
      | none => (none, stepRes.2, scan)
      | some (d', i') =>
        let recRes := allocOrderItems W S avail as (insert i' s) (d + d')
        (recRes.1, stepRes.2 + recRes.2.1, scan + recRes.2.2) := rfl

private lemma mem_sum_singleton_multiset_iff {α β : Type*}
    {s : Finset α} {f : α → β} {b : β} :
    b ∈ ∑ i ∈ s, ({f i} : Multiset β) ↔ ∃ i ∈ s, f i = b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Multiset.mem_add, Multiset.mem_singleton, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨x, Finset.mem_insert_self x s, rfl⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, rfl⟩

private lemma sdiff_insert_eq_erase {α : Type*} [DecidableEq α] {avail s : Finset α} {x : α}
    (hx : x ∈ avail \ s) : avail \ insert x s = (avail \ s).erase x := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or] at hx ⊢
  tauto

/-- Correctness of `allocOrderItems`: if `avail \ s` covers the remaining article multiset `as`,
allocation succeeds with a subset `s' ⊆ avail` realizing exact article multiset equality. -/
theorem allocOrderItems_spec (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    {S avail s : Finset Item} {as : List Article} {d : ℝ} (hs : s ⊆ avail)
    (hcov : (as : Multiset Article) ≤ ∑ i ∈ avail \ s, ({W.art i} : Multiset Article))
    (hd : 0 ≤ d) :
    ∃ s' d', (allocOrderItems W S avail as s d).1 = some (s', d') ∧
      s ⊆ s' ∧ s' ⊆ avail ∧
      (∑ i ∈ s', ({W.art i} : Multiset Article)) =
        (∑ i ∈ s, ({W.art i} : Multiset Article)) + (as : Multiset Article) ∧
      0 ≤ d' := by
  induction as generalizing s d with
  | nil =>
    exact ⟨s, d, rfl, Finset.Subset.refl _, hs, by simp, hd⟩
  | cons a as ih =>
    have ha_mem : a ∈ ∑ i ∈ avail \ s, ({W.art i} : Multiset Article) :=
      Multiset.mem_of_le hcov (by simp)
    obtain ⟨i₀, hi₀, ha_eq⟩ := mem_sum_singleton_multiset_iff.mp ha_mem
    have hne : ((avail \ s).filter (fun i ↦ W.art i = a)).Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, ha_eq⟩⟩
    obtain ⟨d', i', hstep, hi'mem, hi'art, hd'⟩ := bestItemForArticle_spec W (S := S) hne
    have hi'avail : i' ∈ avail := (Finset.mem_sdiff.mp hi'mem).1
    have hi's : i' ∉ s := (Finset.mem_sdiff.mp hi'mem).2
    have hsum_split :
        (∑ i ∈ avail \ s, ({W.art i} : Multiset Article)) =
          ({a} : Multiset Article) +
            ∑ i ∈ avail \ insert i' s, ({W.art i} : Multiset Article) := by
      rw [sdiff_insert_eq_erase hi'mem, ← Finset.add_sum_erase _ _ hi'mem, hi'art]
    have hcov' :
        (as : Multiset Article) ≤
          ∑ i ∈ avail \ insert i' s, ({W.art i} : Multiset Article) := by
      have h1 : ({a} : Multiset Article) + (as : Multiset Article) ≤
          ({a} : Multiset Article) +
            ∑ i ∈ avail \ insert i' s, ({W.art i} : Multiset Article) := by
        simpa [← hsum_split] using hcov
      exact (add_le_add_iff_left ({a} : Multiset Article)).mp h1
    obtain ⟨s', d'', hrec, hsub1, hsub2, hmult, hd''⟩ :=
      ih (Finset.insert_subset_iff.mpr ⟨hi'avail, hs⟩) hcov' (add_nonneg hd hd')
    refine ⟨s', d'', ?_, (Finset.subset_insert i' s).trans hsub1, hsub2, ?_, hd''⟩
    · rw [allocOrderItems]
      dsimp only
      rw [hstep]
      exact hrec
    · rw [hmult, Finset.sum_insert hi's, hi'art]
      have hcons : (({a} : Multiset Article) + (as : Multiset Article)) =
          ((a :: as : List Article) : Multiset Article) := by
        rw [Multiset.singleton_add]; rfl
      rw [← hcons]
      abel

/-- Auxiliary fold over remaining orders for `bestOrder`. -/
@[expose] noncomputable def bestOrderAux (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Item]
    (S avail : Finset Item) : List Order → Option (Order × Finset Item × ℝ) →
    Option (Order × Finset Item) × ℕ × ℕ
  | [], best? => (best?.map fun x ↦ (x.1, x.2.1), 0, 0)
  | o :: os, best? =>
    let alloc := allocOrderItems W S avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0
    let nextBest? := match alloc.1 with
      | none => best?
      | some (s, d) =>
        let ratio := if s.card = 0 then 0 else d / (s.card : ℝ)
        match best? with
        | none => some (o, s, ratio)
        | some (o', s', r') => if ratio < r' then some (o, s, ratio) else some (o', s', r')
    let recRes := bestOrderAux W S avail os nextBest?
    (recRes.1, alloc.2.1 + recRes.2.1, alloc.2.2 + 1 + recRes.2.2)

@[simp, grind =]
theorem bestOrderAux_nil (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Item]
    (S avail : Finset Item) (best? : Option (Order × Finset Item × ℝ)) :
    bestOrderAux W S avail [] best? = (best?.map fun x ↦ (x.1, x.2.1), 0, 0) := rfl

@[simp, grind =]
theorem bestOrderAux_cons (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Item]
    (S avail : Finset Item) (o : Order) (os : List Order)
    (best? : Option (Order × Finset Item × ℝ)) :
    bestOrderAux W S avail (o :: os) best? =
      let alloc := allocOrderItems W S avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0
      let nextBest? := match alloc.1 with
        | none => best?
        | some (s, d) =>
          let ratio := if s.card = 0 then 0 else d / (s.card : ℝ)
          match best? with
          | none => some (o, s, ratio)
          | some (o', s', r') => if ratio < r' then some (o, s, ratio) else some (o', s', r')
      let recRes := bestOrderAux W S avail os nextBest?
      (recRes.1, alloc.2.1 + recRes.2.1, alloc.2.2 + 1 + recRes.2.2) := rfl

private lemma bestOrderAux_spec (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Item]
    {S avail : Finset Item} {os : List Order} {best? : Option (Order × Finset Item × ℝ)}
    (hos : ∀ o ∈ os, W.orderArticles o ≤ ∑ i ∈ avail, ({W.art i} : Multiset Article))
    (hbest : ∀ o s r, best? = some (o, s, r) →
      s ⊆ avail ∧ ∑ i ∈ s, ({W.art i} : Multiset Article) = W.orderArticles o)
    (hne : os ≠ [] ∨ best?.isSome) :
    ∃ optBest sBest, (bestOrderAux W S avail os best?).1 = some (optBest, sBest) ∧
      ((optBest ∈ os) ∨ (∃ r', best? = some (optBest, sBest, r'))) ∧
      sBest ⊆ avail ∧
      ∑ i ∈ sBest, ({W.art i} : Multiset Article) = W.orderArticles optBest := by
  induction os generalizing best? with
  | nil =>
    rcases hne with h | h
    · exact absurd rfl h
    · obtain ⟨⟨oBest, sBest, rBest⟩, hb⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨hs, hmult⟩ := hbest oBest sBest rBest hb
      exact ⟨oBest, sBest, by simp [hb], Or.inr ⟨rBest, hb⟩, hs, hmult⟩
  | cons o os ih =>
    have ho_cov :
        (((W.orderArticles o).sort (· ≤ ·) : List Article) : Multiset Article) ≤
          ∑ i ∈ avail \ ∅, ({W.art i} : Multiset Article) := by
      rw [Finset.sdiff_empty, Multiset.sort_eq]
      exact hos o List.mem_cons_self
    obtain ⟨s, d, halloc, _, hs_avail, hmult_s, _⟩ :=
      allocOrderItems_spec W (Finset.empty_subset avail) ho_cov le_rfl
    rw [Finset.sum_empty, zero_add, Multiset.sort_eq] at hmult_s
    set ratio := if s.card = 0 then 0 else d / (s.card : ℝ)
    let nextBest? : Option (Order × Finset Item × ℝ) := match best? with
      | none => some (o, s, ratio)
      | some (o', s', r') => if ratio < r' then some (o, s, ratio) else some (o', s', r')
    have hnext_isSome : nextBest?.isSome := by
      cases best? <;> simp only [nextBest?, Option.isSome_some]
      split_ifs <;> rfl
    have hnext_inv : ∀ o₁ s₁ r₁, nextBest? = some (o₁, s₁, r₁) →
        s₁ ⊆ avail ∧ ∑ i ∈ s₁, ({W.art i} : Multiset Article) = W.orderArticles o₁ := by
      intro o₁ s₁ r₁ hnb
      cases hb : best? with
      | none =>
        simp only [nextBest?, hb, Option.some.injEq, Prod.mk.injEq] at hnb
        rcases hnb with ⟨rfl, rfl, _⟩; exact ⟨hs_avail, hmult_s⟩
      | some val =>
        rcases val with ⟨o', s', r'⟩; simp only [nextBest?, hb] at hnb
        split_ifs at hnb <;> simp only [Option.some.injEq, Prod.mk.injEq] at hnb
        · rcases hnb with ⟨rfl, rfl, _⟩; exact ⟨hs_avail, hmult_s⟩
        · rcases hnb with ⟨h1, h2, _⟩; subst h1 h2; exact hbest o' s' r' hb
    obtain ⟨oBest, sBest, hrec, hmem, hsBest_avail, hmultBest⟩ :=
      ih (fun x hx ↦ hos x (List.mem_cons_of_mem o hx)) hnext_inv (Or.inr hnext_isSome)
    refine ⟨oBest, sBest, ?_, ?_, hsBest_avail, hmultBest⟩
    · rw [bestOrderAux]; dsimp only; rw [halloc]; exact hrec
    · rcases hmem with hoBest | ⟨rBest, hrBest⟩
      · exact Or.inl (List.mem_cons_of_mem o hoBest)
      · rcases hb : best? with _ | ⟨o', s', r'⟩
        · simp only [nextBest?, hb, Option.some.injEq, Prod.mk.injEq] at hrBest
          rcases hrBest with ⟨rfl, rfl, _⟩; exact Or.inl List.mem_cons_self
        · simp only [nextBest?, hb] at hrBest
          split_ifs at hrBest <;> simp only [Option.some.injEq, Prod.mk.injEq] at hrBest
          · rcases hrBest with ⟨rfl, rfl, _⟩; exact Or.inl List.mem_cons_self
          · rcases hrBest with ⟨h1, h2, _⟩; subst h1 h2; exact Or.inr ⟨r', rfl⟩

/-- Repaired greedy order selection `best_order(O, S, I)`: returns `(bestOrder?, distEvals,
scanSteps)` where `bestOrder?` picks `o ∈ O` and disjoint warehouse items `s ⊆ I`. -/
@[expose] noncomputable def bestOrder (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (O : Finset Order) (S avail : Finset Item) :
    Option (Order × Finset Item) × ℕ × ℕ :=
  bestOrderAux W S avail (O.sort (· ≤ ·)) none

/-- Definitional formula for `bestOrder`. -/
theorem bestOrder_def (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (O : Finset Order) (S avail : Finset Item) :
    bestOrder W O S avail = bestOrderAux W S avail (O.sort (· ≤ ·)) none := rfl

/-- Correctness of `bestOrder`: whenever `O` is nonempty and `avail` covers every order in `O`,
`bestOrder` returns `some (optBest, sBest)` with `optBest ∈ O`, `sBest ⊆ avail`, and exact article
multiset equality. -/
theorem bestOrder_spec (W : Warehouse Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    {O : Finset Order} {S avail : Finset Item} (hO : O.Nonempty)
    (hcov : ∀ o ∈ O, W.orderArticles o ≤ ∑ i ∈ avail, ({W.art i} : Multiset Article)) :
    ∃ optBest sBest, (bestOrder W O S avail).1 = some (optBest, sBest) ∧
      optBest ∈ O ∧ sBest ⊆ avail ∧
      ∑ i ∈ sBest, ({W.art i} : Multiset Article) = W.orderArticles optBest := by
  have hos_ne : O.sort (· ≤ ·) ≠ [] := by
    intro h
    obtain ⟨o₀, ho₀⟩ := hO
    have hm : o₀ ∈ O.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ho₀
    rw [h] at hm
    simp at hm
  obtain ⟨oBest, sBest, hres, hmem, hs_avail, hmult⟩ :=
    bestOrderAux_spec W (best? := none) (fun o ho ↦ hcov o ((Finset.mem_sort (· ≤ ·)).mp ho))
      (fun _ _ _ h ↦ by injection h) (Or.inl hos_ne)
  refine ⟨oBest, sBest, hres, ?_, hs_avail, hmult⟩
  rcases hmem with hoBest | ⟨_, h⟩
  · exact (Finset.mem_sort (· ≤ ·)).mp hoBest
  · injection h

/-! ### Literal `best_order` from Algorithm 1 (for Errata counterexamples) -/

/-- Literal candidate locations `{loc(j) | j ∈ s ∪ S} ∪ C` without zone filtering. -/
@[expose] def candLocsLiteral (W : Warehouse Article Zone Order Item) [Fintype Zone]
    [DecidableEq Zone] [DecidableEq Item] (S s : Finset Item) :
    Finset (WarehouseLocation Zone) :=
  ((s ∪ S).image W.loc) ∪ (Finset.univ.image W.conveyor)

/-- Definitional formula for `candLocsLiteral`. -/
theorem candLocsLiteral_def (W : Warehouse Article Zone Order Item) [Fintype Zone]
    [DecidableEq Zone] [DecidableEq Item] (S s : Finset Item) :
    candLocsLiteral W S s = ((s ∪ S).image W.loc) ∪ (Finset.univ.image W.conveyor) := rfl

/-- Literal item selection for article `a`: filters `avail` without excluding `s`, and queries
`W.walkDist` over all locations in `candLocsLiteral`, scoring cross-zone `none` as `+∞`
(`⊤ : WithTop ℝ`) per Table 1. -/
@[expose] noncomputable def bestItemForArticleLiteral (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S s avail : Finset Item) (a : Article) : Option (Option ℝ × Item) :=
  let candItems := (avail.filter (fun i ↦ W.art i = a)).sort (· ≤ ·)
  let candLocs := (candLocsLiteral W S s).toList
  let pairs := candItems.flatMap (fun i ↦ candLocs.map (fun l ↦ (i, l)))
  let score : Item × WarehouseLocation Zone → WithTop ℝ ×ₗ Item := fun p ↦
    toLex (Option.elim (W.walkDist (W.loc p.1) p.2) ⊤ WithTop.some, p.1)
  (pairs.argmin score).map fun p ↦ (W.walkDist (W.loc p.1) p.2, p.1)

/-- Definitional formula for `bestItemForArticleLiteral`. -/
theorem bestItemForArticleLiteral_def (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S s avail : Finset Item) (a : Article) :
    bestItemForArticleLiteral W S s avail a =
      let candItems := (avail.filter (fun i ↦ W.art i = a)).sort (· ≤ ·)
      let candLocs := (candLocsLiteral W S s).toList
      let pairs := candItems.flatMap (fun i ↦ candLocs.map (fun l ↦ (i, l)))
      let score : Item × WarehouseLocation Zone → WithTop ℝ ×ₗ Item := fun p ↦
        toLex (Option.elim (W.walkDist (W.loc p.1) p.2) ⊤ WithTop.some, p.1)
      (pairs.argmin score).map fun p ↦ (W.walkDist (W.loc p.1) p.2, p.1) := rfl

/-- Literal sequential allocation across an order's article list without excluding `s` or
filtering candidate locations by zone (scoring cross-zone `none` as `⊤ : WithTop ℝ` per
Table 1). -/
@[expose] noncomputable def allocOrderItemsLiteral (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S avail : Finset Item) : List Article → Finset Item → WithTop ℝ →
    Option (Finset Item × WithTop ℝ)
  | [], s, d => some (s, d)
  | a :: as, s, d =>
    match bestItemForArticleLiteral W S s avail a with
    | none => none
    | some (d?, i') =>
      allocOrderItemsLiteral W S avail as (insert i' s) (d + Option.elim d? ⊤ WithTop.some)

@[simp, grind =]
theorem allocOrderItemsLiteral_nil (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S avail : Finset Item) (s : Finset Item) (d : WithTop ℝ) :
    allocOrderItemsLiteral W S avail [] s d = some (s, d) := rfl

@[simp, grind =]
theorem allocOrderItemsLiteral_cons (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [DecidableEq Zone] [DecidableEq Article] [LinearOrder Item]
    (S avail : Finset Item) (a : Article) (as : List Article) (s : Finset Item) (d : WithTop ℝ) :
    allocOrderItemsLiteral W S avail (a :: as) s d =
      match bestItemForArticleLiteral W S s avail a with
      | none => none
      | some (d?, i') =>
        allocOrderItemsLiteral W S avail as (insert i' s)
          (d + Option.elim d? ⊤ WithTop.some) := rfl

/-- Literal greedy order selection over a candidate order set without excluding `s` or filtering
candidate locations by zone. -/
@[expose] noncomputable def bestOrderLiteral (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [DecidableEq Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (O : Finset Order) (S avail : Finset Item) : Option (Order × Finset Item) :=
  let foldStep (acc : Option (Order × Finset Item × WithTop ℝ)) (o : Order) :
      Option (Order × Finset Item × WithTop ℝ) :=
    match allocOrderItemsLiteral W S avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0 with
    | none => acc
    | some (s, d) =>
      let r : WithTop ℝ := if s.card = 0 then 0 else d.map (· / (s.card : ℝ))
      match acc with
      | none => some (o, s, r)
      | some (o', s', r') => if r < r' then some (o, s, r) else some (o', s', r')
  ((O.sort (· ≤ ·)).foldl foldStep none).map fun x ↦ (x.1, x.2.1)

/-- Definitional formula for `bestOrderLiteral`. -/
theorem bestOrderLiteral_def (W : Warehouse Article Zone Order Item)
    [Fintype Zone] [DecidableEq Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (O : Finset Order) (S avail : Finset Item) :
    bestOrderLiteral W O S avail =
      let foldStep (acc : Option (Order × Finset Item × WithTop ℝ)) (o : Order) :
          Option (Order × Finset Item × WithTop ℝ) :=
        match allocOrderItemsLiteral W S avail ((W.orderArticles o).sort (· ≤ ·)) ∅ 0 with
        | none => acc
        | some (s, d) =>
          let r : WithTop ℝ := if s.card = 0 then 0 else d.map (· / (s.card : ℝ))
          match acc with
          | none => some (o, s, r)
          | some (o', s', r') => if r < r' then some (o, s, r) else some (o', s', r')
      ((O.sort (· ≤ ·)).foldl foldStep none).map fun x ↦ (x.1, x.2.1) := rfl

end BestOrder

/-! ### Distance Greedy Algorithm (`DGA`, Algorithm 1) -/

section DGAAlgorithm

variable {Article Zone Order Item : Type*}

/-- Inner batch-filling loop of the distance greedy algorithm, returning
`((O_b, S, O_rem', I_rem'), distEvals, scanSteps)`. -/
noncomputable def dgaInner (J : Josabpp Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (O_rem : Finset Order) (I_rem : Finset Item) (remIG : ℕ)
    (O_b : Finset Order) (S : Finset Item) :
    (Finset Order × Finset Item × Finset Order × Finset Item) × ℕ × ℕ :=
  if O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG then
    let bo := bestOrder J.toWarehouse O_rem S I_rem
    match bo.1 with
    | none => ((O_b, S, O_rem, I_rem), bo.2.1, bo.2.2)
    | some (o, s) =>
      if ho : o ∈ O_rem then
        let recRes := dgaInner J (O_rem.erase o) (I_rem \ s) remIG (insert o O_b) (S ∪ s)
        (recRes.1, bo.2.1 + recRes.2.1, bo.2.2 + 1 + recRes.2.2)
      else
        ((O_b, S, O_rem, I_rem), bo.2.1, bo.2.2)
  else
    ((O_b, S, O_rem, I_rem), 0, 0)
termination_by O_rem.card
decreasing_by exact Finset.card_erase_lt_of_mem ho

/-- Stopping equation for `dgaInner`. -/
theorem dgaInner_of_not (J : Josabpp Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    {O_b : Finset Order} {S : Finset Item}
    (h : ¬ (O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG)) :
    dgaInner J O_rem I_rem remIG O_b S = ((O_b, S, O_rem, I_rem), 0, 0) := by
  have hnot : ¬ (O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG) := h
  conv_lhs => rw [dgaInner]; simp only [hnot, ↓reduceIte]

/-- Step equation for `dgaInner` when `bestOrder` selects `o ∈ O_rem`. -/
theorem dgaInner_step (J : Josabpp Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    {O_b : Finset Order} {S : Finset Item}
    (h : O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG)
    {o : Order} {s : Finset Item} (hbo : (bestOrder J.toWarehouse O_rem S I_rem).1 = some (o, s))
    (ho : o ∈ O_rem) :
    let bo := bestOrder J.toWarehouse O_rem S I_rem
    let recRes := dgaInner J (O_rem.erase o) (I_rem \ s) remIG (insert o O_b) (S ∪ s)
    dgaInner J O_rem I_rem remIG O_b S =
      (recRes.1, bo.2.1 + recRes.2.1, bo.2.2 + 1 + recRes.2.2) := by
  dsimp only
  conv_lhs => rw [dgaInner]; dsimp only
  split_ifs
  rw [hbo]; dsimp only
  split_ifs; rfl

/-- Outer batch-building loop of the distance greedy algorithm, returning
`(B, distEvals, totalSteps)`. -/
noncomputable def dgaOuter (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (O_rem : Finset Order) (I_rem : Finset Item) (remIG : ℕ) :
    List (Batch Order Item) × ℕ × ℕ :=
  if 0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty then
    let inner := dgaInner J O_rem I_rem remIG ∅ ∅
    let O_b := inner.1.1
    let S := inner.1.2.1
    let O_rem' := inner.1.2.2.1
    let I_rem' := inner.1.2.2.2
    let P := computePicklists J.toWarehouse J.picklistVolVal S
    let pSteps := computePicklistsSteps J.toWarehouse S
    if hdec : O_rem'.card < O_rem.card then
      let recRes := dgaOuter J O_rem' I_rem' (remIG - S.card)
      (Batch.mk O_b P :: recRes.1, inner.2.1 + recRes.2.1,
        inner.2.2 + pSteps + 1 + recRes.2.2)
    else
      ([Batch.mk O_b P], inner.2.1, inner.2.2 + pSteps + 1)
  else
    ([], 0, 0)
termination_by O_rem.card

/-- Stopping equation for `dgaOuter`. -/
theorem dgaOuter_of_not (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    (h : ¬ (0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty)) :
    dgaOuter J O_rem I_rem remIG = ([], 0, 0) := by
  have hnot : ¬ (0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty) := h
  conv_lhs => rw [dgaOuter]; simp only [hnot, ↓reduceIte]

/-- Recursive step equation for `dgaOuter` when `inner` strictly shrinks `O_rem`. -/
theorem dgaOuter_step_rec (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    (h : 0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty)
    (hdec : (dgaInner J O_rem I_rem remIG ∅ ∅).1.2.2.1.card < O_rem.card) :
    let inner := dgaInner J O_rem I_rem remIG ∅ ∅
    let recRes := dgaOuter J inner.1.2.2.1 inner.1.2.2.2 (remIG - inner.1.2.1.card)
    dgaOuter J O_rem I_rem remIG =
      (Batch.mk inner.1.1 (computePicklists J.toWarehouse J.picklistVolVal inner.1.2.1) ::
          recRes.1,
        inner.2.1 + recRes.2.1,
        inner.2.2 + computePicklistsSteps J.toWarehouse inner.1.2.1 + 1 + recRes.2.2) := by
  dsimp only
  conv_lhs => rw [dgaOuter]; dsimp only
  split_ifs; rfl

/-- Non-recursive step equation for `dgaOuter` if `O_rem'` does not shrink. -/
theorem dgaOuter_step_stop (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    (h : 0 < J.maxOrdersPerBatch ∧ 0 < remIG ∧ O_rem.Nonempty)
    (hnot : ¬ (dgaInner J O_rem I_rem remIG ∅ ∅).1.2.2.1.card < O_rem.card) :
    let inner := dgaInner J O_rem I_rem remIG ∅ ∅
    dgaOuter J O_rem I_rem remIG =
      ([Batch.mk inner.1.1 (computePicklists J.toWarehouse J.picklistVolVal inner.1.2.1)],
        inner.2.1, inner.2.2 + computePicklistsSteps J.toWarehouse inner.1.2.1 + 1) := by
  dsimp only
  conv_lhs => rw [dgaOuter]; dsimp only
  split_ifs; rfl

/-- Complete instrumented execution of `DGA`, returning `((O, I, B), distEvals, totalSteps)`. -/
@[expose] noncomputable def dgaRun (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item] :
    (Finset Order × Finset Item × List (Batch Order Item)) × ℕ × ℕ :=
  let res := dgaOuter J Finset.univ Finset.univ J.itemGoal
  ((unionBatchOrders res.1, unionBatchItems res.1, res.1), res.2.1, res.2.2)

/-- Definitional formula for `dgaRun`. -/
theorem dgaRun_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item] :
    dgaRun J =
      let res := dgaOuter J Finset.univ Finset.univ J.itemGoal
      ((unionBatchOrders res.1, unionBatchItems res.1, res.1), res.2.1, res.2.2) := rfl

/-- Solution `(O, I, B)` computed by the distance greedy algorithm `DGA`. -/
@[expose] noncomputable def dga (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item] :
    Finset Order × Finset Item × List (Batch Order Item) :=
  (dgaRun J).1

/-- Definitional formula for `dga`. -/
theorem dga_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item] :
    dga J = (dgaRun J).1 := rfl

/-- Total inner-loop `(i, j)` distance evaluations performed by `dga J`. -/
@[expose] noncomputable def dgaDistEvals (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item] : ℕ :=
  (dgaRun J).2.1

/-- Definitional formula for `dgaDistEvals`. -/
theorem dgaDistEvals_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item] :
    dgaDistEvals J = (dgaRun J).2.1 := rfl

/-- Total elementary operations (distance evaluations plus scans/sorts) performed by `dga J`. -/
@[expose] noncomputable def dgaSteps (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item] : ℕ :=
  (dgaRun J).2.1 + (dgaRun J).2.2

/-- Definitional formula for `dgaSteps`. -/
theorem dgaSteps_def (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item] :
    dgaSteps J = (dgaRun J).2.1 + (dgaRun J).2.2 := rfl

/-- Distance evaluation count never exceeds total operation count `dgaSteps`. -/
theorem dgaDistEvals_le_dgaSteps (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item] :
    dgaDistEvals J ≤ dgaSteps J :=
  Nat.le_add_right (dgaRun J).2.1 (dgaRun J).2.2

private lemma dgaInner_invariant (J : Josabpp Article Zone Order Item)
    [DecidableEq Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (hord : J.toWarehouse.HasNonemptyOrders)
    {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ}
    {O_b : Finset Order} {S : Finset Item}
    (hcov : (∑ o ∈ O_rem, J.toWarehouse.orderArticles o) ≤
      ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article))
    (hdisjO : Disjoint O_b O_rem) (hdisjI : Disjoint S I_rem)
    (hmult : ∑ o ∈ O_b, J.toWarehouse.orderArticles o =
      ∑ i ∈ S, ({J.toWarehouse.art i} : Multiset Article))
    (hQ : O_b.card ≤ J.maxOrdersPerBatch) :
    let res := (dgaInner J O_rem I_rem remIG O_b S).1
    let O_b' := res.1
    let S' := res.2.1
    let O_rem' := res.2.2.1
    let I_rem' := res.2.2.2
    O_b' ∪ O_rem' = O_b ∪ O_rem ∧
    Disjoint O_b' O_rem' ∧
    O_b ⊆ O_b' ∧
    O_rem' ⊆ O_rem ∧
    S' ∪ I_rem' = S ∪ I_rem ∧
    Disjoint S' I_rem' ∧
    S ⊆ S' ∧
    I_rem' ⊆ I_rem ∧
    (∑ o ∈ O_rem', J.toWarehouse.orderArticles o) ≤
      ∑ i ∈ I_rem', ({J.toWarehouse.art i} : Multiset Article) ∧
    ∑ o ∈ O_b', J.toWarehouse.orderArticles o =
      ∑ i ∈ S', ({J.toWarehouse.art i} : Multiset Article) ∧
    O_b'.card ≤ J.maxOrdersPerBatch ∧
    (O_b'.card = J.maxOrdersPerBatch ∨ O_rem' = ∅ ∨ remIG ≤ S'.card) ∧
    (O_b.card < J.maxOrdersPerBatch ∧ O_rem.Nonempty ∧ S.card < remIG →
      O_rem'.card < O_rem.card ∧ S.card < S'.card) := by
  induction hn : O_rem.card using Nat.strong_induction_on
      generalizing O_rem I_rem O_b S with
  | ind n ih =>
    subst hn
    rw [dgaInner]
    dsimp only
    split_ifs with hcond
    · have hcov_each : ∀ o ∈ O_rem, J.toWarehouse.orderArticles o ≤
          ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article) := fun o ho ↦
        (Finset.single_le_sum (fun _ _ ↦ Multiset.zero_le _) ho).trans hcov
      obtain ⟨o, s, hbo, ho_mem, hs_sub, hmult_s⟩ :=
        bestOrder_spec J.toWarehouse hcond.2.1 hcov_each
      rw [hbo]
      dsimp only
      split_ifs
      have hcov' :
          (∑ x ∈ O_rem.erase o, J.toWarehouse.orderArticles x) ≤
            ∑ i ∈ I_rem \ s, ({J.toWarehouse.art i} : Multiset Article) := by
        have hL := (Finset.add_sum_erase O_rem (fun x ↦ J.toWarehouse.orderArticles x) ho_mem).symm
        have hR : (∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article)) =
            (∑ i ∈ s, ({J.toWarehouse.art i} : Multiset Article)) +
              ∑ i ∈ I_rem \ s, ({J.toWarehouse.art i} : Multiset Article) := by
          rw [← Finset.sum_sdiff hs_sub, add_comm]
        rw [hL, hR, hmult_s] at hcov
        exact (add_le_add_iff_left _).mp hcov
      have hdisjO' : Disjoint (insert o O_b) (O_rem.erase o) :=
        Finset.disjoint_insert_left.mpr
          ⟨Finset.notMem_erase o O_rem, hdisjO.mono_right (Finset.erase_subset _ _)⟩
      have hdisjI' : Disjoint (S ∪ s) (I_rem \ s) :=
        Finset.disjoint_union_left.mpr ⟨hdisjI.mono_right Finset.sdiff_subset,
          Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (Finset.mem_sdiff.mp hx₂).2 hx₁⟩
      have ho_not_Ob : o ∉ O_b := fun h ↦ (Finset.disjoint_left.mp hdisjO) h ho_mem
      have hS_disj_s : Disjoint S s := Finset.disjoint_of_subset_right hs_sub hdisjI
      have hmult' : ∑ x ∈ insert o O_b, J.toWarehouse.orderArticles x =
          ∑ i ∈ S ∪ s, ({J.toWarehouse.art i} : Multiset Article) := by
        rw [Finset.sum_insert ho_not_Ob, Finset.sum_union hS_disj_s, hmult, hmult_s, add_comm]
      have hQ' : (insert o O_b).card ≤ J.maxOrdersPerBatch := by
        rw [Finset.card_insert_of_notMem ho_not_Ob]; exact hcond.1
      have hcard_lt : (O_rem.erase o).card < O_rem.card := Finset.card_erase_lt_of_mem ho_mem
      have hrec := ih (O_rem.erase o).card hcard_lt hcov' hdisjO' hdisjI' hmult' hQ' rfl
      dsimp only at hrec
      rcases hrec with ⟨hO_u, hO_d, hO_sub1, hO_sub2, hI_u, hI_d, hI_sub1, hI_sub2,
        hcov_rec, hmult_rec, hQ_rec, hstop_rec, _⟩
      have hs_ne : s.Nonempty := by
        by_contra hs_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hs_empty; subst hs_empty
        simp only [Finset.sum_empty] at hmult_s
        exact (hord o) hmult_s.symm
      have hO_eq : insert o O_b ∪ O_rem.erase o = O_b ∪ O_rem := by
        ext x; by_cases hxo : x = o <;> simp [hxo, ho_mem]
      have hI_eq : (S ∪ s) ∪ (I_rem \ s) = S ∪ I_rem := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      refine ⟨hO_u.trans hO_eq, hO_d, (Finset.subset_insert o O_b).trans hO_sub1,
        hO_sub2.trans (Finset.erase_subset o O_rem), hI_u.trans hI_eq, hI_d,
        Finset.subset_union_left.trans hI_sub1, hI_sub2.trans Finset.sdiff_subset,
        hcov_rec, hmult_rec, hQ_rec, hstop_rec, fun _ ↦ ⟨?_, ?_⟩⟩
      · exact lt_of_le_of_lt (Finset.card_le_card hO_sub2) hcard_lt
      · have hS_lt : S.card < (S ∪ s).card := by
          rw [Finset.card_union_of_disjoint hS_disj_s]
          exact Nat.lt_add_of_pos_right hs_ne.card_pos
        exact lt_of_lt_of_le hS_lt (Finset.card_le_card hI_sub1)
    · have hstop : O_b.card = J.maxOrdersPerBatch ∨ O_rem = ∅ ∨ remIG ≤ S.card := by
        by_contra hnot; push Not at hnot
        exact hcond ⟨lt_of_le_of_ne hQ hnot.1, hnot.2.1, hnot.2.2⟩
      exact ⟨rfl, hdisjO, Finset.Subset.refl _, Finset.Subset.refl _, rfl, hdisjI,
        Finset.Subset.refl _, Finset.Subset.refl _, hcov, hmult, hQ, hstop,
        fun h ↦ absurd h hcond⟩

private lemma card_multiset_sum_eq_sum_card {α β : Type*} (s : Finset α) (f : α → Multiset β) :
    (∑ x ∈ s, f x).card = ∑ x ∈ s, (f x).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih => simp [Finset.sum_insert hxs, ih]

private lemma dgaOuter_invariant (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (hord : J.toWarehouse.HasNonemptyOrders)
    (hvol : ∀ a : Article, J.toWarehouse.volVal a ≤ J.picklistVolVal) :
    ∀ (n : ℕ) {O_rem : Finset Order} {I_rem : Finset Item} {remIG : ℕ},
      O_rem.card = n →
      (remIG = 0 ∨ 0 < J.maxOrdersPerBatch) →
      (∑ o ∈ O_rem, J.toWarehouse.orderArticles o) ≤
        ∑ i ∈ I_rem, ({J.toWarehouse.art i} : Multiset Article) →
      let B := (dgaOuter J O_rem I_rem remIG).1
      B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.orders b₂.orders) ∧
      unionBatchOrders B ⊆ O_rem ∧
      unionBatchItems B ⊆ I_rem ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, p ≠ [] ∧ p.Nodup) ∧
      (∀ b ∈ B, (b.picklists : Set (List Item)).Pairwise
        (fun p₁ p₂ ↦ Disjoint p₁.toFinset p₂.toFinset)) ∧
      B.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.items b₂.items) ∧
      (∀ b ∈ B, b.orderMultiset J.toWarehouse = b.picklistMultiset J.toWarehouse) ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, PicklistSameZone J.toWarehouse p) ∧
      (∀ b ∈ B, ∀ p ∈ b.picklists, picklistVolSum J.toWarehouse p ≤ J.picklistVolVal) ∧
      (∀ b ∈ B, b.orders.card ≤ J.maxOrdersPerBatch) ∧
      (remIG ≤ (unionBatchItems B).card ∨ unionBatchOrders B = O_rem) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro O_rem I_rem remIG hcard hQ hcov
    subst hcard
    rw [dgaOuter]
    dsimp only
    split_ifs with hcond hdec
    · have hinner := dgaInner_invariant J hord (remIG := remIG) hcov
        (Finset.disjoint_empty_left O_rem) (Finset.disjoint_empty_left I_rem)
        (by simp) (Nat.zero_le _)
      dsimp only at hinner
      set inner := dgaInner J O_rem I_rem remIG ∅ ∅
      set O_b := inner.1.1
      set S := inner.1.2.1
      set O_rem' := inner.1.2.2.1
      set I_rem' := inner.1.2.2.2
      rcases hinner with ⟨hO_u, hO_d, _, hO_sub, hI_u, hI_d, _, hI_sub,
        hcov', hmult', hQ', _, _⟩
      rw [Finset.empty_union] at hO_u hI_u
      set P := computePicklists J.toWarehouse J.picklistVolVal S
      have hP := computePicklists_spec J.toWarehouse (V := J.picklistVolVal) (S := S)
        (fun i _ ↦ hvol (J.toWarehouse.art i))
      dsimp only at hP
      rcases hP with ⟨hP_ne, hP_disj, hP_union, hP_zone, hP_vol, hP_multi⟩
      have hb_items : (Batch.mk O_b P).items = S := by rw [Batch.items_def]; exact hP_union
      have hb_multi : (Batch.mk O_b P).orderMultiset J.toWarehouse =
          (Batch.mk O_b P).picklistMultiset J.toWarehouse := by
        rw [Batch.orderMultiset_def, Batch.picklistMultiset_def, hmult', ← hP_multi]
      have hrec := ih O_rem'.card hdec (remIG := remIG - S.card) rfl (Or.inr hcond.1) hcov'
      dsimp only at hrec
      set B_rec := (dgaOuter J O_rem' I_rem' (remIG - S.card)).1
      rcases hrec with ⟨hr_pO, hr_subO, hr_subI, hr_ne, hr_pdisj, hr_pI, hr_multi, hr_zone,
        hr_vol, hr_Q, hr_goal⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        exact ⟨fun b' hb' ↦ Finset.disjoint_of_subset_right
          (fun o ho ↦ hr_subO (mem_unionBatchOrders_iff.mpr ⟨b', hb', ho⟩)) hO_d, hr_pO⟩
      · rw [unionBatchOrders_cons, Finset.union_subset_iff]
        exact ⟨fun o ho ↦ hO_u ▸ Finset.mem_union_left _ ho, hr_subO.trans hO_sub⟩
      · rw [unionBatchItems_cons, hb_items, Finset.union_subset_iff]
        exact ⟨fun i hi ↦ hI_u ▸ Finset.mem_union_left _ hi, hr_subI.trans hI_sub⟩
      · intro b hb p hp
        rcases List.mem_cons.mp hb with rfl | hb <;> [exact hP_ne p hp; exact hr_ne b hb p hp]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb <;> [exact hP_disj; exact hr_pdisj b hb]
      · rw [List.pairwise_cons]
        refine ⟨fun b' hb' ↦ ?_, hr_pI⟩
        rw [hb_items]
        exact Finset.disjoint_of_subset_right (fun i hi ↦ hr_subI (mem_unionBatchItems_iff.mpr
          ⟨b', hb', Batch.mem_items_iff.mp hi⟩)) hI_d
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb <;> [exact hb_multi; exact hr_multi b hb]
      · intro b hb p hp
        rcases List.mem_cons.mp hb with rfl | hb <;> [exact hP_zone p hp; exact hr_zone b hb p hp]
      · intro b hb p hp
        rcases List.mem_cons.mp hb with rfl | hb <;> [exact hP_vol p hp; exact hr_vol b hb p hp]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb <;> [exact hQ'; exact hr_Q b hb]
      · rcases hr_goal with hcard_rec | hfull_rec
        · left
          have hdisj_S_rec := Finset.disjoint_of_subset_right hr_subI hI_d
          rw [unionBatchItems_cons, hb_items, Finset.card_union_of_disjoint hdisj_S_rec]; omega
        · right; rw [unionBatchOrders_cons, hfull_rec, hO_u]
    · have hinner := dgaInner_invariant J hord (remIG := remIG) hcov
        (Finset.disjoint_empty_left O_rem) (Finset.disjoint_empty_left I_rem)
        (by simp) (Nat.zero_le _)
      dsimp only at hinner
      exact absurd (hinner.2.2.2.2.2.2.2.2.2.2.2.2
        ⟨hcond.1, hcond.2.2, by simpa using hcond.2.1⟩).1 hdec
    · refine ⟨List.Pairwise.nil, Finset.empty_subset _, Finset.empty_subset _,
        by simp, by simp, List.Pairwise.nil, by simp, by simp, by simp, by simp, ?_⟩
      by_cases hrem : remIG = 0
      · exact Or.inl (by simp [hrem])
      · have hnot_ne : ¬ O_rem.Nonempty :=
          fun h ↦ hcond ⟨hQ.resolve_left hrem, Nat.pos_of_ne_zero hrem, h⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hnot_ne
        exact Or.inr (by simp [hnot_ne])

private lemma sum_batch_orderMultiset_card (W : Warehouse Article Zone Order Item)
    [DecidableEq Order] :
    ∀ {L : List (Batch Order Item)},
      L.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.orders b₂.orders) →
      (L.map (fun b ↦ (b.orderMultiset W).card)).sum =
        (∑ o ∈ unionBatchOrders L, W.orderArticles o).card
  | [], _ => by simp
  | b :: bs, hpL => by
    rw [List.pairwise_cons] at hpL
    have hdisj_u : Disjoint b.orders (unionBatchOrders bs) := by
      rw [Finset.disjoint_left]
      intro o ho₁ ho₂
      obtain ⟨b', hb', ho₂'⟩ := mem_unionBatchOrders_iff.mp ho₂
      exact (Finset.disjoint_left.mp (hpL.1 b' hb')) ho₁ ho₂'
    rw [List.map_cons, List.sum_cons, sum_batch_orderMultiset_card W hpL.2,
      unionBatchOrders_cons, Finset.sum_union hdisj_u, Multiset.card_add,
      Batch.orderMultiset_def, card_multiset_sum_eq_sum_card, card_multiset_sum_eq_sum_card]

/-- **Main soundness theorem for `DGA`**: under the standing inventory guarantee, nonempty orders,
positive batch capacity (when `IG > 0`), single-item volume feasibility, and sufficient total order
volume `IG ≤ ∑ o, |o|`, `dga J` produces a feasible JOSABPP plan. -/
theorem dga_feasible (J : Josabpp Article Zone Order Item)
    [Fintype Zone] [Fintype Order] [Fintype Item]
    [LinearOrder Zone] [LinearOrder Article] [LinearOrder Order] [LinearOrder Item]
    (hQ : J.itemGoal = 0 ∨ 0 < J.maxOrdersPerBatch)
    (hinv : J.toWarehouse.HasSufficientInventory)
    (hord : J.toWarehouse.HasNonemptyOrders)
    (hvol : ∀ a : Article, J.toWarehouse.volVal a ≤ J.picklistVolVal)
    (hgoal : J.itemGoal ≤ (∑ o : Order, J.toWarehouse.orderArticles o).card) :
    let res := dga J
    J.IsFeasiblePlan res.1 res.2.1 res.2.2 := by
  have hcov :
      (∑ o ∈ (Finset.univ : Finset Order), J.toWarehouse.orderArticles o) ≤
        ∑ i ∈ (Finset.univ : Finset Item), ({J.toWarehouse.art i} : Multiset Article) :=
    J.toWarehouse.hasSufficientInventory_iff.mp hinv
  have hinv_outer :=
    dgaOuter_invariant J hord hvol (Finset.univ : Finset Order).card rfl hQ hcov
  dsimp only at hinv_outer
  rcases hinv_outer with ⟨hpO, _, _, hne, hpdisj, hpI, hmulti, hzone, hvol_p, hQ_p, hIG_or_all⟩
  rw [dga_def, dgaRun, Josabpp.isFeasiblePlan_iff]
  refine ⟨hpO, rfl, hne, hpdisj, hpI, rfl, hmulti, hzone, hvol_p, hQ_p, ?_⟩
  rcases hIG_or_all with hIG | hall
  · exact hIG
  · have hfeas_zero : ({J with itemGoal := 0} : Josabpp Article Zone Order Item).IsFeasiblePlan
        (unionBatchOrders (dgaOuter J Finset.univ Finset.univ J.itemGoal).1)
        (unionBatchItems (dgaOuter J Finset.univ Finset.univ J.itemGoal).1)
        (dgaOuter J Finset.univ Finset.univ J.itemGoal).1 := by
      rw [Josabpp.isFeasiblePlan_iff]
      exact ⟨hpO, rfl, hne, hpdisj, hpI, rfl, hmulti, hzone, hvol_p, hQ_p, Nat.zero_le _⟩
    have hcard_I := Josabpp.card_items_eq_sum_picklist_length hfeas_zero
    have hsum_len :
        ((dgaOuter J Finset.univ Finset.univ J.itemGoal).1.map
          (fun b ↦ ∑ p ∈ b.picklists, p.length)).sum =
          (∑ o : Order, J.toWarehouse.orderArticles o).card := by
      set B := (dgaOuter J Finset.univ Finset.univ J.itemGoal).1
      have hcard_mult :
          ∀ b ∈ B, (∑ p ∈ b.picklists, p.length) = (b.orderMultiset J.toWarehouse).card := by
        intro b hb
        rw [hmulti b hb, Batch.picklistMultiset_def, card_multiset_sum_eq_sum_card]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Multiset.coe_card, List.length_map]
      rw [List.map_congr_left hcard_mult, sum_batch_orderMultiset_card J.toWarehouse hpO, hall]
    rw [hcard_I, hsum_len]
    exact hgoal

end DGAAlgorithm

end Papers.arxiv_2401_04563
