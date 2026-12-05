module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Guo, Zhongqiang Ren, Chen Wang,
   "iMTSP: Solving Min-Max Multiple Traveling Salesman Problem with Imperative Learning",
   arXiv:2405.00285, https://arxiv.org/abs/2405.00285. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.TSP.Walk
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Bounds.Defs

import CslibFrontier.Algorithms.Lean.TSP.HeldKarp
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.NodupEquivFin

/-!
# Min-Max MTSP Formulation and Bilevel Decomposition

Formalizes Section 3 (`Problem Formulation`, `main.tex:134-147`) and Section 4.1
(`Reformulation of MTSP`, `main.tex:153-167`) of Guo, Ren, and Wang,
*iMTSP: Solving Min-Max Multiple Traveling Salesman Problem with Imperative Learning*
(`arXiv:2405.00285`).

## Main definitions

* `Papers.arxiv_2405_00285.MTSPInstance`: Euclidean MTSP instance `(X, x_d, M)` with cities in
  `EuclideanSpace ℝ (Fin d)`, a distinguished depot `x_d`, and an agent index type `A`.
* `Papers.arxiv_2405_00285.tourCost`: Euclidean closed-tour length `D(T_j)` via
  `Cslib.Algorithms.Lean.TSP.walkCost` (Equation (2), `main.tex:144`).
* `Papers.arxiv_2405_00285.MTSPSolution`: valid multi-agent tour collection visiting every
  non-depot city exactly once and returning to the depot.
* `Papers.arxiv_2405_00285.makespan`: Min-Max MTSP objective `max_j D(T_j)`
  (Equation (1), `main.tex:140`).
* `Papers.arxiv_2405_00285.optSingleTSPCost`: exact optimal single-agent TSP tour cost on a
  subset of non-depot cities, constructed via `Cslib.Algorithms.Lean.TSP.heldKarp`.
* `Papers.arxiv_2405_00285.bilevelMakespan`: lower-level optimal makespan
  `max_j D(g*(a_j))` induced by a city-to-agent allocation (Equation (3)).

## Main results

* `Papers.arxiv_2405_00285.tourCost_eq_sum_fin`: cyclic summation formula for `D(T_j)` matching
  Equation (2) (`\label{cost}`, `main.tex:144`).
* `Papers.arxiv_2405_00285.isLeast_optSingleTSPCost`: `optSingleTSPCost` attains the exact
  minimum over all valid single-agent tours visiting a given city set.
* `Papers.arxiv_2405_00285.bilevel_reformulation_isLeast_iff`: equivalence between minimizing the
  joint Min-Max MTSP makespan (Equation (1)) and solving the bilevel allocation-plus-TSP
  reformulation (Equation (3)).
* `Papers.arxiv_2405_00285.exists_optimal_mtspSolution`: existence of an optimal Min-Max MTSP
  solution and optimal allocation attaining the common minimum makespan.
* `Papers.arxiv_2405_00285.nonvacuity_mtsp_bilevel`: concrete 2-D Euclidean witness with 4 cities
  and 2 agents.
-/

public section

namespace Papers.arxiv_2405_00285

open Cslib.Algorithms.Lean.TSP

/-- A Euclidean Multiple Traveling Salesman Problem instance `(X, x_d, M)` (`main.tex:137`),
consisting of city coordinates in `ℝ^d` (with `d = 2` for planar MTSP), a distinguished depot
`depot : V`, and an agent index type `A`. -/
@[ext]
structure MTSPInstance (V A : Type*) (d : ℕ) where
  /-- Euclidean coordinates `x_i ∈ ℝ^d` of each city `i : V`. -/
  coords : V → EuclideanSpace ℝ (Fin d)
  /-- Distinguished depot city `x_d ∈ X` from which all agents start and to which they return. -/
  depot : V

/-- Euclidean distance between two cities in an MTSP instance. -/
noncomputable def cityDist {V A : Type*} {d : ℕ} (I : MTSPInstance V A d) (u v : V) : ℝ :=
  ‖I.coords u - I.coords v‖

/-- Euclidean distance between cities is nonnegative. -/
theorem cityDist_nonneg {V A : Type*} {d : ℕ} (I : MTSPInstance V A d) (u v : V) :
    0 ≤ cityDist I u v :=
  norm_nonneg _

/-- Euclidean distance from a city to itself is zero. -/
@[simp]
theorem cityDist_self {V A : Type*} {d : ℕ} (I : MTSPInstance V A d) (u : V) :
    cityDist I u u = 0 := by
  simp [cityDist]

/-- Euclidean distance between cities is symmetric. -/
theorem cityDist_symm {V A : Type*} {d : ℕ} (I : MTSPInstance V A d) (u v : V) :
    cityDist I u v = cityDist I v u :=
  norm_sub_rev (I.coords u) (I.coords v)

/-- Length `D(T_j)` of a closed tour that departs `I.depot`, visits the cities of `L` in order,
and returns to `I.depot`, defined via `Cslib.Algorithms.Lean.TSP.walkCost`
(Equation (2), `main.tex:144`). -/
noncomputable def tourCost {V A : Type*} {d : ℕ} (I : MTSPInstance V A d) (L : List V) : ℝ :=
  walkCost (cityDist I) I.depot L I.depot

/-- An empty route (staying at the depot) has zero tour length. -/
@[simp]
theorem tourCost_nil {V A : Type*} {d : ℕ} (I : MTSPInstance V A d) :
    tourCost I [] = 0 := by
  simp [tourCost, walkCost]

private theorem walkCost_nonneg {α : Type*} {δ : α → α → ℝ} (hδ : ∀ u v, 0 ≤ δ u v) :
    ∀ (a : α) (L : List α) (b : α), 0 ≤ walkCost δ a L b
  | a, [], b => hδ a b
  | a, x :: L, b => add_nonneg (hδ a x) (walkCost_nonneg hδ x L b)

/-- Every closed tour has nonnegative Euclidean length. -/
theorem tourCost_nonneg {V A : Type*} {d : ℕ} (I : MTSPInstance V A d) (L : List V) :
    0 ≤ tourCost I L :=
  walkCost_nonneg (cityDist_nonneg I) I.depot L I.depot

private theorem walkCost_eq_sum_fin {α : Type*} (δ : α → α → ℝ) (a : α) (L : List α) (b : α) :
    walkCost δ a L b =
      ∑ k : Fin (L.length + 1),
        δ ((a :: L).get k) ((L ++ [b]).get (k.cast (by simp))) := by
  induction L generalizing a with
  | nil =>
    simp [walkCost]
  | cons x L ih =>
    simp only [walkCost, ih x, List.length_cons, Fin.sum_univ_succ]
    rfl

/-- The closed-tour vertex sequence `(x_{j,1}, ..., x_{j,k+1})` starting at `I.depot` and
wrapping around modulo `L.length + 1` back to `I.depot`. -/
def tourVertex {V A : Type*} {d : ℕ} (I : MTSPInstance V A d) (L : List V) (k : ℕ) : V :=
  (I.depot :: L).get ⟨k % (L.length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Explicit cyclic Euclidean summation formula for `tourCost`, matching Equation (2)
(`\label{cost}`, `main.tex:144`):
`D(T_j) = ∑_{k=0}^{|L|} ‖x_{j,k+1} - x_{j,k}‖₂` with cyclic wrap-around to the depot. -/
theorem tourCost_eq_sum_fin {V A : Type*} {d : ℕ} (I : MTSPInstance V A d) (L : List V) :
    tourCost I L =
      ∑ k : Fin (L.length + 1),
        ‖I.coords (tourVertex I L (k.1 + 1)) - I.coords (tourVertex I L k.1)‖ := by
  rw [tourCost, walkCost_eq_sum_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cityDist_symm, cityDist]
  have hnext : (L ++ [I.depot]).get (k.cast (by simp)) = tourVertex I L (k.1 + 1) := by
    simp only [tourVertex, List.get_eq_getElem]
    by_cases hk : k.1 + 1 < L.length + 1
    · have hmod : (k.1 + 1) % (L.length + 1) = k.1 + 1 := Nat.mod_eq_of_lt hk
      have hk' : k.1 < L.length := Nat.lt_of_succ_lt_succ hk
      simp [hmod, List.getElem_append_left hk']
    · have hkeq : k.1 = L.length := by omega
      simp [hkeq]
  have hcur : (I.depot :: L).get k = tourVertex I L k.1 := by
    simp only [tourVertex, List.get_eq_getElem, Nat.mod_eq_of_lt k.2]
  rw [hnext, hcur]

/-- A list `L` is a valid single-agent tour visiting the non-depot city set `S` iff `L` has no
duplicate cities and its elements are precisely those of `S`. -/
def IsValidSingleTour {V : Type*} (S : Finset V) (L : List V) : Prop :=
  L.Nodup ∧ ∀ v, v ∈ L ↔ v ∈ S

/-- Characterization of `IsValidSingleTour`. -/
theorem isValidSingleTour_iff {V : Type*} (S : Finset V) (L : List V) :
    IsValidSingleTour S L ↔ L.Nodup ∧ ∀ v, v ∈ L ↔ v ∈ S :=
  Iff.rfl

/-- A valid Min-Max MTSP solution (`main.tex:137`): one route `tours j` per agent `j : A` such
that each route visits distinct non-depot cities and every non-depot city is visited by a unique
agent. -/
@[ext]
structure MTSPSolution {V A : Type*} {d : ℕ} (I : MTSPInstance V A d) where
  /-- Ordered list of non-depot cities visited by agent `j`. -/
  tours : A → List V
  /-- No agent visits the same city twice along its route. -/
  nodup : ∀ j, (tours j).Nodup
  /-- The depot does not appear as an intermediate city (it is the start and end of every tour). -/
  depot_not_mem : ∀ j, I.depot ∉ tours j
  /-- Every non-depot city is visited by a unique agent. -/
  covers_unique : ∀ v, v ≠ I.depot → ∃! j, v ∈ tours j

/-- The Min-Max MTSP makespan objective `max_j D(T_j)` (Equation (1), `main.tex:140`). -/
noncomputable def makespan {V A : Type*} {d : ℕ} [Fintype A] [Nonempty A]
    (I : MTSPInstance V A d) (T : MTSPSolution I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ tourCost I (T.tours j))

/-- Every agent's tour cost is bounded above by the makespan. -/
theorem tourCost_le_makespan {V A : Type*} {d : ℕ} [Fintype A] [Nonempty A]
    (I : MTSPInstance V A d) (T : MTSPSolution I) (j : A) :
    tourCost I (T.tours j) ≤ makespan I T :=
  Finset.le_sup' (fun j ↦ tourCost I (T.tours j)) (Finset.mem_univ j)

/-- Upper-bound characterization of the makespan. -/
theorem makespan_le_iff {V A : Type*} {d : ℕ} [Fintype A] [Nonempty A]
    (I : MTSPInstance V A d) (T : MTSPSolution I) (r : ℝ) :
    makespan I T ≤ r ↔ ∀ j, tourCost I (T.tours j) ≤ r := by
  simp [makespan]

/-- The set of non-depot cities assigned to agent `j` under a city-to-agent allocation
`alloc : V → A` (`main.tex:161, 177`). -/
def assignedCities {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
    (depot : V) (alloc : V → A) (j : A) : Finset V :=
  Finset.univ.filter (fun v ↦ v ≠ depot ∧ alloc v = j)

/-- Membership characterization for `assignedCities`. -/
theorem mem_assignedCities {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
    (depot : V) (alloc : V → A) (j : A) (v : V) :
    v ∈ assignedCities depot alloc j ↔ v ≠ depot ∧ alloc v = j := by
  simp [assignedCities]

/-- The depot never belongs to `assignedCities`. -/
theorem depot_not_mem_assignedCities {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
    (depot : V) (alloc : V → A) (j : A) :
    depot ∉ assignedCities depot alloc j := by
  simp [assignedCities]

/-- The canonical city-to-agent allocation induced by an `MTSPSolution`: each non-depot city is
mapped to the unique agent whose tour visits it (and the depot is mapped arbitrarily). -/
noncomputable def allocationOfSolution {V A : Type*} {d : ℕ} [Nonempty A]
    (I : MTSPInstance V A d) (T : MTSPSolution I) : V → A := fun v ↦ by
  classical
  exact if hv : v = I.depot then Classical.arbitrary A else (T.covers_unique v hv).choose

/-- Each agent's route in an `MTSPSolution` is a valid single-agent tour on the cities assigned
to it by `allocationOfSolution`. -/
theorem isValidSingleTour_of_solution {V A : Type*} {d : ℕ} [Fintype V] [DecidableEq V]
    [DecidableEq A] [Nonempty A] (I : MTSPInstance V A d) (T : MTSPSolution I) (j : A) :
    IsValidSingleTour (assignedCities I.depot (allocationOfSolution I T) j) (T.tours j) := by
  refine ⟨T.nodup j, fun v ↦ ?_⟩
  rw [mem_assignedCities]
  constructor
  · intro hv
    have hne : v ≠ I.depot := fun h ↦ T.depot_not_mem j (h ▸ hv)
    refine ⟨hne, ?_⟩
    have hEq : allocationOfSolution I T v = (T.covers_unique v hne).choose := by
      simp only [allocationOfSolution]
      exact dite_eq_right_of_eq_false (eq_false hne)
    rw [hEq]
    exact ((T.covers_unique v hne).choose_spec.2 j hv).symm
  · rintro ⟨hne, halloc⟩
    have hEq : allocationOfSolution I T v = (T.covers_unique v hne).choose := by
      simp only [allocationOfSolution]
      exact dite_eq_right_of_eq_false (eq_false hne)
    rw [hEq] at halloc
    rw [← halloc]
    exact (T.covers_unique v hne).choose_spec.1

/-- The exact optimal single-agent TSP cost `D(g*(S))` for visiting a finite set of cities `S`
from `I.depot` and returning to `I.depot`, computed via the Bellman–Held–Karp algorithm
`Cslib.Algorithms.Lean.TSP.heldKarp`. -/
noncomputable def optSingleTSPCost {V A : Type*} {d : ℕ}
    (I : MTSPInstance V A d) (S : Finset V) : ℝ :=
  let e : Fin S.card ≃ S := S.equivFin.symm
  let vMap : Fin (S.card + 1) → V := Fin.cases I.depot (fun i ↦ (e i).1)
  heldKarp (fun i j ↦ cityDist I (vMap i) (vMap j))

/-- The Bellman–Held–Karp optimal cost `optSingleTSPCost I S` is the exact minimum tour length
over all valid single-agent tours visiting `S`. -/
theorem isLeast_optSingleTSPCost {V A : Type*} {d : ℕ}
    (I : MTSPInstance V A d) (S : Finset V) :
    IsLeast { c : ℝ | ∃ L : List V, IsValidSingleTour S L ∧ tourCost I L = c }
      (optSingleTSPCost I S) := by
  classical
  let e : Fin S.card ≃ S := S.equivFin.symm
  let vMap : Fin (S.card + 1) → V := Fin.cases I.depot (fun i ↦ (e i).1)
  have hhk := isLeast_heldKarp (fun i j ↦ cityDist I (vMap i) (vMap j))
  have hv0 : vMap 0 = I.depot := rfl
  have hvSucc : ∀ i : Fin S.card, vMap i.succ = (e i).1 := fun _ ↦ rfl
  have hset :
      walkCosts (fun i j ↦ cityDist I (vMap i) (vMap j)) Finset.univ 0 =
        { c : ℝ | ∃ L : List V, IsValidSingleTour S L ∧ tourCost I L = c } := by
    ext c
    simp only [walkCosts, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨L, hnd, hfin, rfl⟩
      refine ⟨L.map (fun i ↦ (e i).1), ?_, ?_⟩
      · refine ⟨hnd.map (fun i j hij ↦ e.injective (Subtype.ext hij)), fun v ↦ ?_⟩
        simp only [List.mem_map]
        constructor
        · rintro ⟨i, _, rfl⟩
          exact (e i).2
        · intro hv
          refine ⟨e.symm ⟨v, hv⟩, ?_, by simp⟩
          exact List.mem_toFinset.1 (hfin ▸ Finset.mem_univ _)
      · rw [tourCost, ← hv0]
        have hmap : L.map (fun i ↦ (e i).1) = (L.map Fin.succ).map vMap := by
          rw [List.map_map]
          rfl
        rw [hmap, walkCost_map]
    · rintro ⟨L, ⟨hnd, hmem⟩, rfl⟩
      have hsub : ∀ v ∈ L, v ∈ S := fun v hv ↦ (hmem v).1 hv
      let L' : List (Fin S.card) := L.attach.map (fun x ↦ e.symm ⟨x.1, hsub x.1 x.2⟩)
      refine ⟨L', ?_, ?_, ?_⟩
      · refine (List.nodup_attach.2 hnd).map ?_
        rintro ⟨a, ha⟩ ⟨b, hb⟩ h
        have := congrArg (fun k ↦ (e k).1) h
        simp only [Equiv.apply_symm_apply] at this
        exact Subtype.ext this
      · ext i
        simp only [Finset.mem_univ, iff_true, List.mem_toFinset, L', List.mem_map,
          List.mem_attach, true_and, Subtype.exists]
        refine ⟨(e i).1, (hmem _).2 (e i).2, ?_⟩
        simp
      · rw [tourCost, ← hv0]
        have hmap : L = (L'.map Fin.succ).map vMap := by
          simp only [L', List.map_map, Function.comp_def, hvSucc, Equiv.apply_symm_apply]
          exact ((List.attach_map_val (f := id) (l := L)).trans (List.map_id L)).symm
        rw [hmap, walkCost_map]
  simpa only [optSingleTSPCost, hset] using hhk

/-- The lower-level optimal makespan `L(alloc) = max_j D(g*(a_j))` in the bilevel reformulation
of Min-Max MTSP (Equation (3), `main.tex:156-163`). -/
noncomputable def bilevelMakespan {V A : Type*} {d : ℕ} [Fintype V] [Fintype A] [Nonempty A]
    [DecidableEq V] [DecidableEq A] (I : MTSPInstance V A d) (alloc : V → A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j ↦ optSingleTSPCost I (assignedCities I.depot alloc j))

/-- Set of achievable makespans over all valid Min-Max MTSP solutions (Equation (1)). -/
def mtspObjectiveSet {V A : Type*} {d : ℕ} [Fintype A] [Nonempty A]
    (I : MTSPInstance V A d) : Set ℝ :=
  { c : ℝ | ∃ T : MTSPSolution I, makespan I T = c }

/-- Set of achievable lower-level optimal makespans over all city-to-agent allocations
(Equation (3)). -/
def bilevelObjectiveSet {V A : Type*} {d : ℕ} [Fintype V] [Fintype A] [Nonempty A]
    [DecidableEq V] [DecidableEq A] (I : MTSPInstance V A d) : Set ℝ :=
  { c : ℝ | ∃ alloc : V → A, bilevelMakespan I alloc = c }

/-- Every allocation lifts to a valid `MTSPSolution` whose makespan equals `bilevelMakespan`. -/
theorem exists_solution_makespan_eq_bilevelMakespan {V A : Type*} {d : ℕ}
    [Fintype V] [Fintype A] [Nonempty A] [DecidableEq V] [DecidableEq A]
    (I : MTSPInstance V A d) (alloc : V → A) :
    ∃ T : MTSPSolution I, makespan I T = bilevelMakespan I alloc := by
  have htour : ∀ j : A, ∃ L : List V,
      IsValidSingleTour (assignedCities I.depot alloc j) L ∧
        tourCost I L = optSingleTSPCost I (assignedCities I.depot alloc j) := fun j ↦
    (isLeast_optSingleTSPCost I (assignedCities I.depot alloc j)).1
  choose tours hvalid hcost using htour
  refine ⟨⟨tours, fun j ↦ (hvalid j).1, ?_, ?_⟩, ?_⟩
  · intro j hmem
    exact depot_not_mem_assignedCities I.depot alloc j (((hvalid j).2 I.depot).1 hmem)
  · intro v hne
    refine ⟨alloc v, ((hvalid (alloc v)).2 v).2 ((mem_assignedCities _ _ _ _).2 ⟨hne, rfl⟩), ?_⟩
    intro j hv
    exact (((mem_assignedCities _ _ _ _).1 (((hvalid j).2 v).1 hv)).2).symm
  · simp only [makespan, bilevelMakespan]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ hcost j

/-- The bilevel lower-level makespan of the allocation induced by any valid `MTSPSolution` is at
most the solution's makespan. -/
theorem bilevelMakespan_allocationOfSolution_le {V A : Type*} {d : ℕ}
    [Fintype V] [Fintype A] [Nonempty A] [DecidableEq V] [DecidableEq A]
    (I : MTSPInstance V A d) (T : MTSPSolution I) :
    bilevelMakespan I (allocationOfSolution I T) ≤ makespan I T := by
  rw [bilevelMakespan, Finset.sup'_le_iff]
  intro j _
  have hle : optSingleTSPCost I (assignedCities I.depot (allocationOfSolution I T) j) ≤
      tourCost I (T.tours j) :=
    (isLeast_optSingleTSPCost I _).2 ⟨T.tours j, isValidSingleTour_of_solution I T j, rfl⟩
  exact hle.trans (tourCost_le_makespan I T j)

/-- **Bilevel Reformulation Equivalence** (Section 4.1, Equations (1) and (3), `main.tex:139-163`):
a real number `v` is the optimal Min-Max MTSP objective value over joint multi-agent tours if and
only if `v` is the optimal value of the bilevel optimization problem minimizing `max_j D(g*(a_j))`
over city-to-agent allocations `a`. -/
theorem bilevel_reformulation_isLeast_iff {V A : Type*} {d : ℕ}
    [Fintype V] [Fintype A] [Nonempty A] [DecidableEq V] [DecidableEq A]
    (I : MTSPInstance V A d) (v : ℝ) :
    IsLeast (mtspObjectiveSet I) v ↔ IsLeast (bilevelObjectiveSet I) v := by
  constructor
  · rintro ⟨⟨T, rfl⟩, hmin⟩
    have hle : bilevelMakespan I (allocationOfSolution I T) ≤ makespan I T :=
      bilevelMakespan_allocationOfSolution_le I T
    obtain ⟨T', hT'⟩ :=
      exists_solution_makespan_eq_bilevelMakespan I (allocationOfSolution I T)
    have hge : makespan I T ≤ bilevelMakespan I (allocationOfSolution I T) := by
      rw [← hT']
      exact hmin ⟨T', rfl⟩
    refine ⟨⟨allocationOfSolution I T, le_antisymm hle hge⟩, ?_⟩
    rintro c ⟨alloc, rfl⟩
    obtain ⟨T'', hT''⟩ := exists_solution_makespan_eq_bilevelMakespan I alloc
    rw [← hT'']
    exact hmin ⟨T'', rfl⟩
  · rintro ⟨⟨alloc, rfl⟩, hmin⟩
    obtain ⟨T, hT⟩ := exists_solution_makespan_eq_bilevelMakespan I alloc
    refine ⟨⟨T, hT⟩, ?_⟩
    rintro c ⟨T', rfl⟩
    exact (hmin ⟨allocationOfSolution I T', rfl⟩).trans
      (bilevelMakespan_allocationOfSolution_le I T')

/-- Existence of an optimal Min-Max MTSP solution and an optimal city-to-agent allocation
attaining the same minimum makespan. -/
theorem exists_optimal_mtspSolution {V A : Type*} {d : ℕ}
    [Fintype V] [Fintype A] [Nonempty A] [DecidableEq V] [DecidableEq A]
    (I : MTSPInstance V A d) :
    ∃ (T : MTSPSolution I) (alloc : V → A),
      IsLeast (mtspObjectiveSet I) (makespan I T) ∧
      IsLeast (bilevelObjectiveSet I) (bilevelMakespan I alloc) ∧
      makespan I T = bilevelMakespan I alloc := by
  have hne : (Finset.univ : Finset (V → A)).Nonempty := Finset.univ_nonempty
  obtain ⟨alloc, _, hmin⟩ := Finset.exists_min_image Finset.univ (bilevelMakespan I) hne
  have hleastB : IsLeast (bilevelObjectiveSet I) (bilevelMakespan I alloc) := by
    refine ⟨⟨alloc, rfl⟩, ?_⟩
    rintro c ⟨alloc', rfl⟩
    exact hmin alloc' (Finset.mem_univ alloc')
  have hleastM : IsLeast (mtspObjectiveSet I) (bilevelMakespan I alloc) :=
    (bilevel_reformulation_isLeast_iff I _).2 hleastB
  obtain ⟨T, hT⟩ := exists_solution_makespan_eq_bilevelMakespan I alloc
  exact ⟨T, alloc, hT ▸ hleastM, hleastB, hT⟩

/-- Non-vacuity witness on a non-degenerate 2-D Euclidean instance with 4 cities (depot at `(0,0)`
and three distinct cities at `(1,0)`, `(0,1)`, `(-1,0)`) and 2 agents (`Fin 2`): exhibits a valid
`MTSPSolution`, computes its positive makespan, and verifies attainment of the common optimum in
`bilevel_reformulation_isLeast_iff`. -/
theorem nonvacuity_mtsp_bilevel :
    ∃ (I : MTSPInstance (Fin 4) (Fin 2) 2) (T : MTSPSolution I) (alloc : Fin 4 → Fin 2),
      0 < makespan I T ∧
      IsLeast (mtspObjectiveSet I) (makespan I T) ∧
      IsLeast (bilevelObjectiveSet I) (bilevelMakespan I alloc) ∧
      makespan I T = bilevelMakespan I alloc := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![
    WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![-1, 0]
  ]
  let I : MTSPInstance (Fin 4) (Fin 2) 2 := ⟨p, 0⟩
  obtain ⟨T, alloc, hM, hB, heq⟩ := exists_optimal_mtspSolution I
  refine ⟨I, T, alloc, ?_, hM, hB, heq⟩
  have hne : (1 : Fin 4) ≠ I.depot := by decide
  obtain ⟨j, hj, _⟩ := T.covers_unique 1 hne
  have hpos : 0 < tourCost I (T.tours j) := by
    cases hL : T.tours j with
    | nil => simp [hL] at hj
    | cons x xs =>
      rw [tourCost, walkCost]
      have h1 : 0 ≤ walkCost (cityDist I) x xs I.depot :=
        walkCost_nonneg (cityDist_nonneg I) x xs I.depot
      have hxne : x ≠ I.depot := fun h ↦ T.depot_not_mem j (hL ▸ h ▸ List.mem_cons_self)
      have h0 : 0 < cityDist I I.depot x := by
        rw [cityDist, norm_pos_iff, sub_ne_zero]
        fin_cases x
        · exact absurd rfl hxne
        · intro heq'
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq'
          simp [I, p] at this
        · intro heq'
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq'
          simp [I, p] at this
        · intro heq'
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq'
          simp [I, p] at this
      linarith
  exact lt_of_lt_of_le hpos (tourCost_le_makespan I T j)

end Papers.arxiv_2405_00285
