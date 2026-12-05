module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Frauke Liers, "Quantum
   Subroutines in Branch-Price-and-Cut for Vehicle Routing", arXiv:2412.15665,
   https://arxiv.org/abs/2412.15665, DOI: https://doi.org/10.1109/TQE.2026.3688001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Capacitated Vehicle Routing Problem (CVRP)

This module formalizes Definition 2.1 (`def:cvrp`, `main.tex:427-449`) and the triangle-inequality
elementary-route shortcutting property (`main.tex:477`) of Friedrich Wagner and Frauke Liers,
*Quantum Subroutines in Branch-Price-and-Cut for Vehicle Routing* (`arXiv:2412.15665`).

## Main definitions

* `CvrpInstance`: a CVRP instance `(V⁰, t, D, K)` on `n` customers (`V = Fin n`, depot `none`,
  `V⁰ = Option (Fin n)`) with metric distance `dist`, positive customer demands `demand`, and
  positive vehicle capacity `capacity` (`def:cvrp`).
* `Route`: a sequence `List (Fin n)` of customers.
* `CvrpInstance.routeLength`: length `c_r = t(0, v₁) + ∑ t(vᵢ, vᵢ₊₁) + t(v_{|r|}, 0)` of a route.
* `CvrpInstance.routeDemand`: aggregate demand of customers along a route.
* `CvrpInstance.IsFeasibleRoute` and `CvrpInstance.IsFeasibleSolution`: capacity-feasible routes
  and covering sets of routes (`def:cvrp`).
* `CvrpInstance.solutionCost`: total route length `∑_{r ∈ R} c_r`.
* `CvrpInstance.feasibleElementaryRoutes`: finite set of nonempty duplicate-free routes with demand
  at most `K`.

## Main results

* `CvrpInstance.routeLength_nonneg`: every route has nonnegative length.
* `CvrpInstance.routeLength_dedup_le`: by the triangle inequality, removing duplicate customer
  visits never increases route length (`main.tex:477`).
* `CvrpInstance.routeDemand_dedup_le`: removing duplicate customer visits never increases demand.
* `CvrpInstance.exists_elementary_solution_le`: every feasible CVRP solution can be refined to a
  feasible solution of nonempty elementary (`Nodup`) routes of no greater total cost.
-/

public section

namespace Papers.arxiv_2412_15665

/-- A route is a finite sequence of customers `(v₁, v₂, …, v_{|r|})` (`def:cvrp`). -/
abbrev Route (n : ℕ) : Type := List (Fin n)

/-- An instance `(V⁰, t, D, K)` of the Capacitated Vehicle Routing Problem (`def:cvrp`,
`main.tex:427-449`), where `Option (Fin n)` models `V⁰ = {0} ∪ V` with `none` representing the
depot `0` and `some i` representing customer `i ∈ V = Fin n`. -/
@[ext]
structure CvrpInstance (n : ℕ) where
  /-- Metric distance function `t : V⁰ × V⁰ → ℝ≥0`. -/
  dist : Option (Fin n) → Option (Fin n) → ℝ
  /-- Distances are nonnegative. -/
  dist_nonneg : ∀ u v, 0 ≤ dist u v
  /-- Distance from any vertex to itself is zero. -/
  dist_self : ∀ u, dist u u = 0
  /-- Distance is symmetric. -/
  dist_symm : ∀ u v, dist u v = dist v u
  /-- Distance satisfies the triangle inequality. -/
  dist_triangle : ∀ u v w, dist u w ≤ dist u v + dist v w
  /-- Distinct vertices have positive distance (metric separation). -/
  eq_of_dist_eq_zero : ∀ u v, dist u v = 0 → u = v
  /-- Positive customer demands `D = {dᵢ | i ∈ V}`. -/
  demand : Fin n → ℝ
  /-- Every customer demand is strictly positive. -/
  demand_pos : ∀ i, 0 < demand i
  /-- Vehicle capacity `K > 0`. -/
  capacity : ℝ
  /-- Vehicle capacity is strictly positive. -/
  capacity_pos : 0 < capacity

namespace CvrpInstance

variable {n : ℕ} (inst : CvrpInstance n)

/-- Auxiliary distance along a nonempty route suffix starting at customer `u` and returning to the
depot `none`. -/
def chainDist (u : Fin n) : List (Fin n) → ℝ
  | [] => inst.dist (some u) none
  | w :: ws => inst.dist (some u) (some w) + chainDist w ws

@[simp]
theorem chainDist_nil (u : Fin n) :
    inst.chainDist u [] = inst.dist (some u) none := by rfl

@[simp]
theorem chainDist_cons (u w : Fin n) (ws : List (Fin n)) :
    inst.chainDist u (w :: ws) = inst.dist (some u) (some w) + inst.chainDist w ws := by rfl

theorem chainDist_nonneg (u : Fin n) (ws : List (Fin n)) :
    0 ≤ inst.chainDist u ws := by
  induction ws generalizing u with
  | nil => exact inst.dist_nonneg (some u) none
  | cons w ws ih =>
    simp only [chainDist_cons]
    exact add_nonneg (inst.dist_nonneg (some u) (some w)) (ih w)

/-- Length `c_r` of a route `r = (v₁, …, v_{|r|})` (`def:cvrp`, `main.tex:445`), defined as `0`
for the empty route and `t(0, v₁) + ∑_{i=1}^{|r|-1} t(vᵢ, vᵢ₊₁) + t(v_{|r|}, 0)` otherwise. -/
def routeLength : Route n → ℝ
  | [] => 0
  | v :: vs => inst.dist none (some v) + inst.chainDist v vs

@[simp]
theorem routeLength_nil : inst.routeLength [] = 0 := by rfl

@[simp]
theorem routeLength_singleton (v : Fin n) :
    inst.routeLength [v] = inst.dist none (some v) + inst.dist (some v) none := by rfl

theorem routeLength_cons (v : Fin n) (vs : List (Fin n)) :
    inst.routeLength (v :: vs) = inst.dist none (some v) + inst.chainDist v vs := by rfl

theorem routeLength_nonneg (r : Route n) : 0 ≤ inst.routeLength r := by
  cases r with
  | nil => simp
  | cons v vs => exact add_nonneg (inst.dist_nonneg none (some v)) (inst.chainDist_nonneg v vs)

/-- Total demand of the customers listed in route `r`. -/
def routeDemand (r : Route n) : ℝ :=
  (r.map inst.demand).sum

@[simp]
theorem routeDemand_nil : inst.routeDemand [] = 0 := by rfl

@[simp]
theorem routeDemand_cons (v : Fin n) (vs : List (Fin n)) :
    inst.routeDemand (v :: vs) = inst.demand v + inst.routeDemand vs := by rfl

theorem routeDemand_nonneg (r : Route n) : 0 ≤ inst.routeDemand r := by
  induction r with
  | nil => simp
  | cons v vs ih =>
    simp only [routeDemand_cons]
    exact add_nonneg (le_of_lt (inst.demand_pos v)) ih

theorem routeDemand_eq_sum_toFinset {r : Route n} (hr : r.Nodup) :
    inst.routeDemand r = ∑ v ∈ r.toFinset, inst.demand v := by
  classical
  induction r with
  | nil => simp
  | cons v vs ih =>
    rw [List.nodup_cons] at hr
    rw [routeDemand_cons, List.toFinset_cons, Finset.sum_insert]
    · rw [ih hr.2]
    · simpa using hr.1

/-- Total demand `D(S) = ∑_{i ∈ S} dᵢ` of a customer subset `S ⊆ V` (`main.tex:541`). -/
def subsetDemand (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, inst.demand i

theorem subsetDemand_eq_sum (S : Finset (Fin n)) :
    inst.subsetDemand S = ∑ i ∈ S, inst.demand i := by rfl

theorem subsetDemand_nonneg (S : Finset (Fin n)) : 0 ≤ inst.subsetDemand S :=
  Finset.sum_nonneg fun i _ ↦ le_of_lt (inst.demand_pos i)

/-- A route is feasible if its aggregate demand does not exceed the vehicle capacity `K`
(`def:cvrp`). -/
def IsFeasibleRoute (r : Route n) : Prop :=
  inst.routeDemand r ≤ inst.capacity

theorem isFeasibleRoute_iff (r : Route n) :
    inst.IsFeasibleRoute r ↔ inst.routeDemand r ≤ inst.capacity := by rfl

/-- A feasible CVRP solution is a finite set `R` of feasible routes such that every customer is
visited by at least one route (`def:cvrp`, `main.tex:436-438`). -/
def IsFeasibleSolution (R : Finset (Route n)) : Prop :=
  (∀ r ∈ R, inst.IsFeasibleRoute r) ∧ ∀ v : Fin n, ∃ r ∈ R, v ∈ r

theorem isFeasibleSolution_iff (R : Finset (Route n)) :
    inst.IsFeasibleSolution R ↔
      (∀ r ∈ R, inst.IsFeasibleRoute r) ∧ ∀ v : Fin n, ∃ r ∈ R, v ∈ r := by rfl

/-- Total cost `∑_{r ∈ R} c_r` of a route collection `R` (`def:cvrp`, `main.tex:441`). -/
def solutionCost (R : Finset (Route n)) : ℝ :=
  ∑ r ∈ R, inst.routeLength r

theorem solutionCost_eq_sum (R : Finset (Route n)) :
    inst.solutionCost R = ∑ r ∈ R, inst.routeLength r := by rfl

theorem solutionCost_nonneg (R : Finset (Route n)) : 0 ≤ inst.solutionCost R :=
  Finset.sum_nonneg fun r _ ↦ inst.routeLength_nonneg r

/-- Triangle-inequality shortcutting on `chainDist`: skipping intermediate vertices in a sublist
never increases travel distance. -/
theorem chainDist_sublist_le {u : Fin n} {xs ys : List (Fin n)} (h : List.Sublist xs ys) :
    inst.chainDist u xs ≤ inst.chainDist u ys := by
  induction h generalizing u with
  | slnil => exact le_rfl
  | cons a hsub ih =>
    rename_i l₁ l₂
    cases l₁ with
    | nil =>
      simp only [chainDist_nil, chainDist_cons]
      have h0 : inst.dist (some a) none ≤ inst.chainDist a l₂ := by
        simpa [chainDist_nil] using ih (u := a)
      linarith [inst.dist_triangle (some u) (some a) none]
    | cons b bs =>
      have htri : inst.dist (some u) (some b) ≤
          inst.dist (some u) (some a) + inst.dist (some a) (some b) :=
        inst.dist_triangle (some u) (some a) (some b)
      have hih := ih (u := a)
      simp only [chainDist_cons] at hih ⊢
      linarith
  | cons_cons a hsub ih =>
    simp only [chainDist_cons]
    linarith [ih (u := a)]

/-- Triangle-inequality shortcutting on `routeLength`: passing to a sublist never increases the
route length (`main.tex:477`). -/
theorem routeLength_sublist_le {xs ys : Route n} (h : List.Sublist xs ys) :
    inst.routeLength xs ≤ inst.routeLength ys := by
  cases h with
  | slnil => exact le_rfl
  | cons a hsub =>
    rename_i l₂
    cases xs with
    | nil => exact inst.routeLength_nonneg (a :: l₂)
    | cons b bs =>
      have hchain := inst.chainDist_sublist_le (u := a) hsub
      simp only [routeLength_cons, chainDist_cons] at hchain ⊢
      linarith [inst.dist_triangle none (some a) (some b)]
  | cons_cons a hsub =>
    simp only [routeLength_cons]
    linarith [inst.chainDist_sublist_le (u := a) hsub]

/-- Removing duplicate visits never increases route length (`main.tex:477`). -/
theorem routeLength_dedup_le [DecidableEq (Fin n)] (r : Route n) :
    inst.routeLength r.dedup ≤ inst.routeLength r :=
  inst.routeLength_sublist_le (List.dedup_sublist r)

/-- Passing to a sublist never increases route demand. -/
theorem routeDemand_sublist_le {xs ys : Route n} (h : List.Sublist xs ys) :
    inst.routeDemand xs ≤ inst.routeDemand ys := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [routeDemand_cons]
    linarith [inst.demand_pos a]
  | cons_cons a _ ih =>
    simp only [routeDemand_cons]
    linarith

/-- Removing duplicate visits never increases route demand. -/
theorem routeDemand_dedup_le [DecidableEq (Fin n)] (r : Route n) :
    inst.routeDemand r.dedup ≤ inst.routeDemand r :=
  inst.routeDemand_sublist_le (List.dedup_sublist r)

/-- Every feasible CVRP solution can be refined to a feasible solution consisting solely of
nonempty elementary (`Nodup`) routes of no greater total cost (`main.tex:477`). -/
theorem exists_elementary_solution_le {R : Finset (Route n)} (hR : inst.IsFeasibleSolution R) :
    ∃ R' : Finset (Route n), inst.IsFeasibleSolution R' ∧
      (∀ r ∈ R', r ≠ [] ∧ r.Nodup) ∧ inst.solutionCost R' ≤ inst.solutionCost R := by
  classical
  let R' : Finset (Route n) := (R.image List.dedup).filter (fun r ↦ r ≠ [])
  refine ⟨R', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_image] at hr
    rcases hr.1 with ⟨r₀, hr₀, rfl⟩
    exact le_trans (inst.routeDemand_dedup_le r₀) (hR.1 r₀ hr₀)
  · intro v
    rcases hR.2 v with ⟨r₀, hr₀, hv⟩
    have hv' : v ∈ r₀.dedup := List.mem_dedup.mpr hv
    refine ⟨r₀.dedup, ?_, hv'⟩
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨r₀, hr₀, rfl⟩, List.ne_nil_of_mem hv'⟩
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_image] at hr
    rcases hr.1 with ⟨r₀, _, rfl⟩
    exact ⟨hr.2, List.nodup_dedup r₀⟩
  · have hsub : R' ⊆ R.image List.dedup := Finset.filter_subset _ _
    have hle1 : inst.solutionCost R' ≤ inst.solutionCost (R.image List.dedup) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ inst.routeLength_nonneg r
    have hle2 : inst.solutionCost (R.image List.dedup) ≤ ∑ r ∈ R, inst.routeLength r.dedup :=
      Finset.sum_image_le_of_nonneg fun r _ ↦ inst.routeLength_nonneg r
    have hle3 : ∑ r ∈ R, inst.routeLength r.dedup ≤ inst.solutionCost R :=
      Finset.sum_le_sum fun r _ ↦ inst.routeLength_dedup_le r
    linarith

/-- All lists of distinct elements in `Fin n` of length at most `k`. -/
def nodupListsUpTo (n : ℕ) : ℕ → Finset (Route n)
  | 0 => {[]}
  | k + 1 =>
    by
      classical
      let prev := nodupListsUpTo n k
      exact prev ∪ prev.biUnion fun r ↦
        (Finset.univ.filter fun v : Fin n ↦ v ∉ r).image fun v ↦ v :: r

theorem mem_nodupListsUpTo {n k : ℕ} {r : Route n} :
    r ∈ nodupListsUpTo n k ↔ r.Nodup ∧ r.length ≤ k := by
  classical
  induction k generalizing r with
  | zero =>
    simp only [nodupListsUpTo, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨List.nodup_nil, rfl⟩
    · exact fun h ↦ h.2
  | succ k ih =>
    simp only [nodupListsUpTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨r', hr', v, hv, rfl⟩)
      · have h' := ih.mp h
        exact ⟨h'.1, Nat.le_succ_of_le h'.2⟩
      · have h' := ih.mp hr'
        exact ⟨List.nodup_cons.mpr ⟨hv, h'.1⟩, Nat.succ_le_succ h'.2⟩
    · rintro ⟨hnodup, hlen⟩
      cases r with
      | nil =>
        exact Or.inl (ih.mpr ⟨List.nodup_nil, Nat.zero_le k⟩)
      | cons v vs =>
        rw [List.nodup_cons] at hnodup
        rw [List.length_cons] at hlen
        exact Or.inr ⟨vs, ih.mpr ⟨hnodup.2, Nat.le_of_succ_le_succ hlen⟩, v, hnodup.1, rfl⟩

/-- The finite set of all nonempty elementary (`Nodup`) feasible routes of a CVRP instance. -/
noncomputable def feasibleElementaryRoutes : Finset (Route n) := by
  classical
  exact (nodupListsUpTo n n).filter fun r ↦ r ≠ [] ∧ inst.IsFeasibleRoute r

theorem mem_feasibleElementaryRoutes {r : Route n} :
    r ∈ inst.feasibleElementaryRoutes ↔ r ≠ [] ∧ r.Nodup ∧ inst.IsFeasibleRoute r := by
  classical
  simp only [feasibleElementaryRoutes, Finset.mem_filter, mem_nodupListsUpTo]
  constructor
  · rintro ⟨⟨hnodup, _⟩, hne, hfeas⟩
    exact ⟨hne, hnodup, hfeas⟩
  · rintro ⟨hne, hnodup, hfeas⟩
    have hlen : r.length ≤ n := by
      have hcard : r.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hnodup, Fintype.card_fin] at hcard
      exact hcard
    exact ⟨⟨hnodup, hlen⟩, hne, hfeas⟩

/-- Every single-customer route `[v]` is in `feasibleElementaryRoutes` provided `d_v ≤ K`. -/
theorem singleton_mem_feasibleElementaryRoutes {v : Fin n} (hv : inst.demand v ≤ inst.capacity) :
    [v] ∈ inst.feasibleElementaryRoutes := by
  rw [mem_feasibleElementaryRoutes]
  refine ⟨List.cons_ne_nil v [], List.nodup_singleton v, ?_⟩
  simpa [IsFeasibleRoute, routeDemand] using hv

/-- Reduced cost `c̄_r = c_r - ∑_{v ∈ r} π_v` of a route `r` given dual prices `π : Fin n → ℝ`
(`eq:pricing`, `main.tex:511`). -/
def routeReducedCost (π : Fin n → ℝ) (r : Route n) : ℝ :=
  inst.routeLength r - ∑ v ∈ r.toFinset, π v

theorem routeReducedCost_eq (π : Fin n → ℝ) (r : Route n) :
    inst.routeReducedCost π r = inst.routeLength r - ∑ v ∈ r.toFinset, π v := by rfl

/-- Maximum distance `max_{u,v ∈ V⁰} t(u, v)` between any two vertices in `V⁰`. -/
noncomputable def maxDist : ℝ := by
  classical
  exact (Finset.univ.image fun p : Option (Fin n) × Option (Fin n) ↦ inst.dist p.1 p.2).max'
    (Finset.univ_nonempty.image _)

theorem dist_le_maxDist (u v : Option (Fin n)) : inst.dist u v ≤ inst.maxDist := by
  classical
  unfold maxDist
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun p : Option (Fin n) × Option (Fin n) ↦ inst.dist p.1 p.2)
      (Finset.mem_univ (u, v)))

theorem maxDist_nonneg : 0 ≤ inst.maxDist :=
  le_trans (inst.dist_nonneg none none) (inst.dist_le_maxDist none none)

theorem maxDist_le {B : ℝ} (h : ∀ u v : Option (Fin n), inst.dist u v ≤ B) :
    inst.maxDist ≤ B := by
  classical
  unfold maxDist
  rw [Finset.max'_le_iff]
  rintro y hy
  rcases Finset.mem_image.mp hy with ⟨⟨u, v⟩, _, rfl⟩
  exact h u v

end CvrpInstance

end Papers.arxiv_2412_15665
