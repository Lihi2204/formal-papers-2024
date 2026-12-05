module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhakim Abdellaoui, Loubna Benabbou,
   Issmail El Hallaoui, "Towards a connection between the capacitated vehicle routing problem
   and the constrained centroid-based clustering", arXiv:2403.14013,
   https://arxiv.org/abs/2403.14013. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2403_14013.Formulations

/-!
# Route Arc Indicators for CVRP Flow–Set-Partitioning Equivalence

Constructs the binary arc-incidence indicator `routeArcIndicator` for a valid CVRP route and
proves the exact travel-cost identity, in-degree and out-degree conservation, subtour-elimination
inequality, and total-demand identity required to bridge the vehicle-flow and set-partitioning
formulations from Section 3.2 of *Towards a connection between the capacitated vehicle routing
problem and the constrained centroid-based clustering* (`arXiv:2403.14013v1`, 2024-03-20).

## Main declarations

- `Papers.arxiv_2403_14013.routeArcIndicator`
- `Papers.arxiv_2403_14013.routeArcIndicator_binary`
- `Papers.arxiv_2403_14013.routeCost_eq_sum_arcIndicator`
- `Papers.arxiv_2403_14013.sum_routeArcIndicator_in`
- `Papers.arxiv_2403_14013.sum_routeArcIndicator_out`
- `Papers.arxiv_2403_14013.routeArcIndicator_subtour_bound`
- `Papers.arxiv_2403_14013.sum_demand_routeArcIndicator`

## Source correspondence

- `paper.tex`:
  - Section 3.2, Eqs. (1)–(7) and (8)–(11):
    arc-indicator bridge between route sequences and directed vehicle-flow variables.
-/

public section

open Finset Function

namespace Papers.arxiv_2403_14013

section RouteArcIndicators

variable {n : ℕ}

private lemma zip_tail_nodup_inner (u : Fin (n + 1)) (ys : List (Fin (n + 1)))
    (huys : (u :: ys).Nodup) (h0 : (0 : Fin (n + 1)) ∉ u :: ys) :
    ((u :: (ys ++ [0])).zip (ys ++ [0])).Nodup := by
  induction ys generalizing u with
  | nil => simp
  | cons v vs ih =>
    have hvs_nd : (v :: vs).Nodup := (List.nodup_cons.1 huys).2
    have hu_not : u ∉ v :: vs := (List.nodup_cons.1 huys).1
    have h0v : (0 : Fin (n + 1)) ∉ v :: vs := fun hh ↦ h0 (List.mem_cons_of_mem u hh)
    have hu0 : u ≠ 0 := fun hh ↦ h0 (hh ▸ List.mem_cons_self)
    have hz : ((u :: ((v :: vs) ++ [0])).zip ((v :: vs) ++ [0])) =
        (u, v) :: ((v :: (vs ++ [0])).zip (vs ++ [0])) := by simp [List.cons_append]
    rw [hz, List.nodup_cons]
    refine ⟨?_, ih v hvs_nd h0v⟩
    intro hmem
    have h1 := (List.of_mem_zip hmem).1
    rw [List.mem_cons] at h1
    rcases h1 with rfl | h1_tail
    · exact hu_not List.mem_cons_self
    · rw [List.mem_append, List.mem_singleton] at h1_tail
      rcases h1_tail with h1_vs | h1_0
      · exact hu_not (List.mem_cons_of_mem v h1_vs)
      · exact hu0 h1_0

private lemma zip_tail_nodup_of_nodup_zero_notMem (l : List (Fin (n + 1)))
    (hlnd : l.Nodup) (hl0 : (0 : Fin (n + 1)) ∉ l) :
    ((0 :: (l ++ [0])).zip (l ++ [0])).Nodup := by
  cases l with
  | nil => simp
  | cons x xs =>
    have hx_not_xs : x ∉ xs := (List.nodup_cons.1 hlnd).1
    have hx0 : x ≠ 0 := fun hx ↦ hl0 (hx ▸ List.mem_cons_self)
    have hz : ((0 :: ((x :: xs) ++ [0])).zip ((x :: xs) ++ [0])) =
        (0, x) :: ((x :: (xs ++ [0])).zip (xs ++ [0])) := by simp [List.cons_append]
    rw [hz, List.nodup_cons]
    refine ⟨?_, zip_tail_nodup_inner x xs hlnd hl0⟩
    intro hmem
    have h2 := (List.of_mem_zip hmem).2
    rw [List.mem_append, List.mem_singleton] at h2
    rcases h2 with h_xs | h_zero
    · exact hx_not_xs h_xs
    · exact hx0 h_zero

private lemma zip_tail_all_ne (l : List (Fin (n + 1)))
    (hlnd : l.Nodup) (hl0 : (0 : Fin (n + 1)) ∉ l) (hlne : l ≠ []) :
    ∀ p ∈ (0 :: (l ++ [0])).zip (l ++ [0]), p.1 ≠ p.2 := by
  have hinner : ∀ (u : Fin (n + 1)) (ys : List (Fin (n + 1))),
      (u :: ys).Nodup → (0 : Fin (n + 1)) ∉ (u :: ys) →
      ∀ q ∈ (u :: (ys ++ [0])).zip (ys ++ [0]), q.1 ≠ q.2 := by
    intro u ys huys h0u q hq
    induction ys generalizing u with
    | nil =>
      simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton] at hq
      subst hq
      intro heq
      change u = 0 at heq
      exact h0u (heq ▸ List.mem_cons_self)
    | cons v vs ih =>
      have hvs_nd : (v :: vs).Nodup := (List.nodup_cons.1 huys).2
      have hu_not : u ∉ v :: vs := (List.nodup_cons.1 huys).1
      have h0v : (0 : Fin (n + 1)) ∉ v :: vs := fun hh ↦ h0u (List.mem_cons_of_mem u hh)
      have hz : ((u :: ((v :: vs) ++ [0])).zip ((v :: vs) ++ [0])) =
          (u, v) :: ((v :: (vs ++ [0])).zip (vs ++ [0])) := by simp [List.cons_append]
      rw [hz, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · intro heq
        change u = v at heq
        exact hu_not (heq ▸ List.mem_cons_self)
      · exact ih v hvs_nd h0v hq'
  intro p hp
  cases l with
  | nil => exact absurd rfl hlne
  | cons x xs =>
    have hx0 : x ≠ 0 := fun hx ↦ hl0 (hx ▸ List.mem_cons_self)
    have hz : ((0 :: ((x :: xs) ++ [0])).zip ((x :: xs) ++ [0])) =
        (0, x) :: ((x :: (xs ++ [0])).zip (xs ++ [0])) := by simp [List.cons_append]
    rw [hz, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hx0.symm
    · exact hinner x xs hlnd hl0 p hp'

private lemma walkListCost_eq_sum_zip (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (a : Fin (n + 1)) (l : List (Fin (n + 1))) :
    walkListCost coords (a :: l) =
      (((a :: l).zip l).map (fun p : Fin (n + 1) × Fin (n + 1) ↦
        dist (coords p.1) (coords p.2))).sum := by
  induction l generalizing a with
  | nil => simp
  | cons b rest ih =>
    simp only [walkListCost_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [ih b]

private lemma route_arcList_nodup (r : Route n) (hr : r.IsValid) :
    (r.toFullWalk.zip r.toFullWalk.tail).Nodup := by
  rw [Route.isValid_iff] at hr
  have hmap : (r.customers.map Fin.succ).Nodup := hr.2.map (Fin.succ_injective _)
  have h0 : (0 : Fin (n + 1)) ∉ r.customers.map Fin.succ := by
    simp only [List.mem_map, not_exists, not_and]
    intro y _ hy; exact Fin.succ_ne_zero y hy
  rw [Route.toFullWalk_def]
  exact zip_tail_nodup_of_nodup_zero_notMem (r.customers.map Fin.succ) hmap h0

private lemma route_arcList_all_ne (r : Route n) (hr : r.IsValid) :
    ∀ p ∈ r.toFullWalk.zip r.toFullWalk.tail, p.1 ≠ p.2 := by
  rw [Route.isValid_iff] at hr
  have hmap : (r.customers.map Fin.succ).Nodup := hr.2.map (Fin.succ_injective _)
  have h0 : (0 : Fin (n + 1)) ∉ r.customers.map Fin.succ := by
    simp only [List.mem_map, not_exists, not_and]
    intro y _ hy; exact Fin.succ_ne_zero y hy
  have hlne : r.customers.map Fin.succ ≠ [] := fun h ↦ hr.1 (List.map_eq_nil_iff.mp h)
  rw [Route.toFullWalk_def]
  exact zip_tail_all_ne (r.customers.map Fin.succ) hmap h0 hlne

/-- Arc indicator equal to `1` if directed arc `(i, j)` is traversed by route `r`, and `0`
otherwise. -/
def routeArcIndicator (r : Route n) (i j : Fin (n + 1)) : ℝ :=
  if (i, j) ∈ r.toFullWalk.zip r.toFullWalk.tail then 1 else 0

lemma routeArcIndicator_def (r : Route n) (i j : Fin (n + 1)) :
    routeArcIndicator r i j = if (i, j) ∈ r.toFullWalk.zip r.toFullWalk.tail then 1 else 0 := by
  unfold routeArcIndicator; exact Eq.refl _

@[simp, grind =]
lemma routeArcIndicator_of_mem {r : Route n} {i j : Fin (n + 1)}
    (h : (i, j) ∈ r.toFullWalk.zip r.toFullWalk.tail) :
    routeArcIndicator r i j = 1 := by simp [routeArcIndicator, h]

@[simp, grind =]
lemma routeArcIndicator_of_notMem {r : Route n} {i j : Fin (n + 1)}
    (h : (i, j) ∉ r.toFullWalk.zip r.toFullWalk.tail) :
    routeArcIndicator r i j = 0 := by simp [routeArcIndicator, h]

/-- Every route arc indicator takes values in `{0, 1}`. -/
lemma routeArcIndicator_binary (r : Route n) (i j : Fin (n + 1)) :
    routeArcIndicator r i j = 0 ∨ routeArcIndicator r i j = 1 := by
  by_cases h : (i, j) ∈ r.toFullWalk.zip r.toFullWalk.tail
  · right; exact routeArcIndicator_of_mem h
  · left; exact routeArcIndicator_of_notMem h

/-- Travel cost of any valid route equals the sum of Euclidean arc distances weighted by
`routeArcIndicator`. -/
theorem routeCost_eq_sum_arcIndicator (inst : CVRPInstance n) (r : Route n)
    (hr : r.IsValid) :
    routeCost inst r =
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
        dist (inst.coords i) (inst.coords j) * routeArcIndicator r i j := by
  classical
  let arcs := r.toFullWalk.zip r.toFullWalk.tail
  have hnd : arcs.Nodup := route_arcList_nodup r hr
  have hne : ∀ p ∈ arcs, p.1 ≠ p.2 := route_arcList_all_ne r hr
  rw [routeCost_def, Route.toFullWalk_def, walkListCost_eq_sum_zip]
  have harcs_eq : ((0 :: (r.customers.map Fin.succ ++ [0])).zip
      (r.customers.map Fin.succ ++ [0])) = arcs := by
    simp [arcs, Route.toFullWalk_def]
  rw [harcs_eq, ← List.sum_toFinset _ hnd]
  have hsub : arcs.toFinset ⊆
      (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p ↦ p.1 ≠ p.2) := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne p hp⟩
  have hsum_filt : ∑ p ∈ arcs.toFinset, dist (inst.coords p.1) (inst.coords p.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p ↦ p.1 ≠ p.2),
        dist (inst.coords p.1) (inst.coords p.2) * (if p ∈ arcs then 1 else 0) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [List.mem_toFinset] at hp
      simp [hp]
    · intro p _ hpnot
      rw [List.mem_toFinset] at hpnot
      simp [hpnot]
  rw [hsum_filt]
  have hfilt_univ :
      (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p ↦ p.1 ≠ p.2) =
        (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≠ p.2) := by
    ext p; simp
  rw [hfilt_univ, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · by_cases harc : (i, j) ∈ arcs <;> simp [hij, routeArcIndicator, arcs, harc]

private lemma in_count_arcList (u : Fin (n + 1)) (l : List (Fin (n + 1)))
    (hlnd : l.Nodup) (hl0 : (0 : Fin (n + 1)) ∉ l) :
    ((0 :: (l ++ [0])).zip (l ++ [0])).countP (fun p ↦ p.2 == u) =
      if u = 0 ∨ u ∈ l then 1 else 0 := by
  have haux : ∀ (a : Fin (n + 1)) (ys : List (Fin (n + 1))),
      ys.Nodup → (0 : Fin (n + 1)) ∉ ys →
      ((a :: (ys ++ [0])).zip (ys ++ [0])).countP (fun p ↦ p.2 == u) =
        if u = 0 ∨ u ∈ ys then 1 else 0 := by
    intro a ys hys h0ys
    induction ys generalizing a with
    | nil =>
      simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.countP_cons, List.countP_nil, List.not_mem_nil, or_false]
      by_cases h : u = 0
      · subst h; simp
      · have hb : ((0 : Fin (n + 1)) == u) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hb]
    | cons v vs ih =>
      have hvs_nd : vs.Nodup := (List.nodup_cons.1 hys).2
      have hv_not_vs : v ∉ vs := (List.nodup_cons.1 hys).1
      have h0vs : (0 : Fin (n + 1)) ∉ vs := fun hh ↦ h0ys (List.mem_cons_of_mem v hh)
      have hv0 : v ≠ 0 := fun hh ↦ h0ys (hh ▸ List.mem_cons_self)
      have hz : ((a :: ((v :: vs) ++ [0])).zip ((v :: vs) ++ [0])) =
          (a, v) :: ((v :: (vs ++ [0])).zip (vs ++ [0])) := by simp [List.cons_append]
      rw [hz, List.countP_cons, ih v hvs_nd h0vs]
      by_cases huv : v = u
      · subst huv
        have hnot : ¬(v = 0 ∨ v ∈ vs) := by push Not; exact ⟨hv0, hv_not_vs⟩
        simp [hnot]
      · have hne_beq : (v == u) = false := beq_false_of_ne huv
        simp [hne_beq, Ne.symm huv]
  exact haux 0 l hlnd hl0

private lemma out_count_arcList (u : Fin (n + 1)) (l : List (Fin (n + 1)))
    (hlnd : l.Nodup) (hl0 : (0 : Fin (n + 1)) ∉ l) (hlne : l ≠ []) :
    ((0 :: (l ++ [0])).zip (l ++ [0])).countP (fun p ↦ p.1 == u) =
      if u = 0 ∨ u ∈ l then 1 else 0 := by
  have haux : ∀ (a : Fin (n + 1)) (ys : List (Fin (n + 1))),
      (a :: ys).Nodup →
      ((a :: (ys ++ [0])).zip (ys ++ [0])).countP (fun p ↦ p.1 == u) =
        if u = a ∨ u ∈ ys then 1 else 0 := by
    intro a ys hays
    induction ys generalizing a with
    | nil =>
      simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.countP_cons, List.countP_nil, List.not_mem_nil, or_false]
      by_cases h : u = a
      · subst h; simp
      · have hb : (a == u) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hb]
    | cons v vs ih =>
      have hvs_nd : (v :: vs).Nodup := (List.nodup_cons.1 hays).2
      have ha_not : a ∉ v :: vs := (List.nodup_cons.1 hays).1
      have hz : ((a :: ((v :: vs) ++ [0])).zip ((v :: vs) ++ [0])) =
          (a, v) :: ((v :: (vs ++ [0])).zip (vs ++ [0])) := by simp [List.cons_append]
      rw [hz, List.countP_cons, ih v hvs_nd]
      by_cases hua : a = u
      · subst hua
        simp only [List.mem_cons] at ha_not
        have hnot : ¬(a = v ∨ a ∈ vs) := by
          push Not; exact ⟨fun h ↦ ha_not (Or.inl h), fun h ↦ ha_not (Or.inr h)⟩
        simp [hnot]
      · have hne_beq : (a == u) = false := beq_false_of_ne hua
        simp [hne_beq, Ne.symm hua]
  cases l with
  | nil => exact (hlne rfl).elim
  | cons x xs =>
    have hxs_nd : (x :: xs).Nodup := hlnd
    have h0x : (0 : Fin (n + 1)) ∉ x :: xs := hl0
    have hz : ((0 :: ((x :: xs) ++ [0])).zip ((x :: xs) ++ [0])) =
        (0, x) :: ((x :: (xs ++ [0])).zip (xs ++ [0])) := by simp [List.cons_append]
    rw [hz, List.countP_cons, haux x xs hxs_nd]
    by_cases hu0 : u = 0
    · subst hu0
      simp only [List.mem_cons] at h0x
      have hnot : ¬((0 : Fin (n + 1)) = x ∨ (0 : Fin (n + 1)) ∈ xs) := by
        push Not; exact ⟨fun h ↦ h0x (Or.inl h), fun h ↦ h0x (Or.inr h)⟩
      simp [hnot]
    · have hne_beq : ((0 : Fin (n + 1)) == u) = false := beq_false_of_ne (Ne.symm hu0)
      simp [hne_beq, hu0]

/-- In-degree of node `u` under `routeArcIndicator r`: `1` if `u` is the depot or a visited
customer of `r`, and `0` otherwise. -/
theorem sum_routeArcIndicator_in (r : Route n) (hr : r.IsValid) (u : Fin (n + 1)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ u), routeArcIndicator r i u =
      if u = 0 ∨ (∃ j : Fin n, j.succ = u ∧ j ∈ r.customers) then 1 else 0 := by
  classical
  have hr' := (Route.isValid_iff r).mp hr
  let arcs := r.toFullWalk.zip r.toFullWalk.tail
  have hnd : arcs.Nodup := route_arcList_nodup r hr
  have hne : ∀ p ∈ arcs, p.1 ≠ p.2 := route_arcList_all_ne r hr
  have hmap_nd : (r.customers.map Fin.succ).Nodup := hr'.2.map (Fin.succ_injective _)
  have h0 : (0 : Fin (n + 1)) ∉ r.customers.map Fin.succ := by
    simp only [List.mem_map, not_exists, not_and]
    intro y _ hy; exact Fin.succ_ne_zero y hy
  have hcount := in_count_arcList u (r.customers.map Fin.succ) hmap_nd h0
  have hcount_eq : (arcs.countP (fun p ↦ p.2 == u) : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ u), routeArcIndicator r i u := by
    have hfilt : (arcs.filter (fun p ↦ p.2 == u)).Nodup := hnd.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hfilt,
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have hfinset : (arcs.filter (fun p ↦ p.2 == u)).toFinset =
        (Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ u ∧ (i, u) ∈ arcs)).map
          ⟨fun i ↦ (i, u), fun a b h ↦ by injection h⟩ := by
      ext ⟨a, b⟩
      simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hab, rfl⟩
        exact ⟨a, ⟨hne (a, b) hab, hab⟩, rfl⟩
      · rintro ⟨a', ⟨_, ha'⟩, h⟩
        injection h with h1 h2
        subst h1; subst h2
        exact ⟨ha', rfl⟩
    rw [hfinset, Finset.sum_map]
    simp only [Finset.sum_filter, routeArcIndicator]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiu : i = u
    · simp [hiu]
    · by_cases hiua : (i, u) ∈ arcs <;> simp [hiu, arcs, hiua]
  rw [← hcount_eq]
  have harcs_eq : arcs = (0 :: (r.customers.map Fin.succ ++ [0])).zip
      (r.customers.map Fin.succ ++ [0]) := by
    simp [arcs, Route.toFullWalk_def]
  have hcount' : (arcs.countP (fun p ↦ p.2 == u) : ℝ) =
      if u = 0 ∨ u ∈ r.customers.map Fin.succ then 1 else 0 := by
    rw [harcs_eq, hcount]
    split_ifs <;> simp
  rw [hcount']
  by_cases h : u = 0 ∨ ∃ j : Fin n, j.succ = u ∧ j ∈ r.customers
  · have h' : u = 0 ∨ u ∈ r.customers.map Fin.succ := by
      rcases h with rfl | ⟨j, rfl, hj⟩
      · exact Or.inl rfl
      · exact Or.inr (List.mem_map.mpr ⟨j, hj, rfl⟩)
    simp only [ite_eq_left h', ite_eq_left h]
  · have h' : ¬(u = 0 ∨ u ∈ r.customers.map Fin.succ) := by
      rintro (rfl | hu)
      · exact h (Or.inl rfl)
      · rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
        exact h (Or.inr ⟨j, rfl, hj⟩)
    simp only [ite_eq_right h', ite_eq_right h]

/-- Out-degree of node `u` under `routeArcIndicator r`: `1` if `u` is the depot or a visited
customer of `r`, and `0` otherwise. -/
theorem sum_routeArcIndicator_out (r : Route n) (hr : r.IsValid) (u : Fin (n + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≠ u), routeArcIndicator r u j =
      if u = 0 ∨ (∃ j : Fin n, j.succ = u ∧ j ∈ r.customers) then 1 else 0 := by
  classical
  have hr' := (Route.isValid_iff r).mp hr
  let arcs := r.toFullWalk.zip r.toFullWalk.tail
  have hnd : arcs.Nodup := route_arcList_nodup r hr
  have hne : ∀ p ∈ arcs, p.1 ≠ p.2 := route_arcList_all_ne r hr
  have hmap_nd : (r.customers.map Fin.succ).Nodup := hr'.2.map (Fin.succ_injective _)
  have h0 : (0 : Fin (n + 1)) ∉ r.customers.map Fin.succ := by
    simp only [List.mem_map, not_exists, not_and]
    intro y _ hy; exact Fin.succ_ne_zero y hy
  have hlne : r.customers.map Fin.succ ≠ [] := fun h ↦ hr'.1 (List.map_eq_nil_iff.mp h)
  have hcount := out_count_arcList u (r.customers.map Fin.succ) hmap_nd h0 hlne
  have hcount_eq : (arcs.countP (fun p ↦ p.1 == u) : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≠ u), routeArcIndicator r u j := by
    have hfilt : (arcs.filter (fun p ↦ p.1 == u)).Nodup := hnd.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hfilt,
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have hfinset : (arcs.filter (fun p ↦ p.1 == u)).toFinset =
        (Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≠ u ∧ (u, j) ∈ arcs)).map
          ⟨fun j ↦ (u, j), fun a b h ↦ by injection h⟩ := by
      ext ⟨a, b⟩
      simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hab, rfl⟩
        exact ⟨b, ⟨(hne (a, b) hab).symm, hab⟩, rfl⟩
      · rintro ⟨b', ⟨_, hb'⟩, h⟩
        injection h with h1 h2
        subst h1; subst h2
        exact ⟨hb', rfl⟩
    rw [hfinset, Finset.sum_map]
    simp only [Finset.sum_filter, routeArcIndicator]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hju : j = u
    · simp [hju]
    · by_cases huja : (u, j) ∈ arcs <;> simp [hju, arcs, huja]
  rw [← hcount_eq]
  have harcs_eq : arcs = (0 :: (r.customers.map Fin.succ ++ [0])).zip
      (r.customers.map Fin.succ ++ [0]) := by
    simp [arcs, Route.toFullWalk_def]
  have hcount' : (arcs.countP (fun p ↦ p.1 == u) : ℝ) =
      if u = 0 ∨ u ∈ r.customers.map Fin.succ then 1 else 0 := by
    rw [harcs_eq, hcount]
    split_ifs <;> simp
  rw [hcount']
  by_cases h : u = 0 ∨ ∃ j : Fin n, j.succ = u ∧ j ∈ r.customers
  · have h' : u = 0 ∨ u ∈ r.customers.map Fin.succ := by
      rcases h with rfl | ⟨j, rfl, hj⟩
      · exact Or.inl rfl
      · exact Or.inr (List.mem_map.mpr ⟨j, hj, rfl⟩)
    simp only [ite_eq_left h', ite_eq_left h]
  · have h' : ¬(u = 0 ∨ u ∈ r.customers.map Fin.succ) := by
      rintro (rfl | hu)
      · exact h (Or.inl rfl)
      · rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
        exact h (Or.inr ⟨j, rfl, hj⟩)
    simp only [ite_eq_right h', ite_eq_right h]

private lemma countP_pairs_le {α : Type*} (P : α → Bool) (a : α) (ys : List α) :
    ((a :: ys).zip ys).countP (fun p ↦ P p.1 && P p.2) ≤ ys.countP P := by
  induction ys generalizing a with
  | nil => simp
  | cons b bs ih =>
    simp only [List.zip_cons_cons, List.countP_cons]
    have h := ih b
    cases ha : P a <;> cases hb : P b <;> simp only [ha, hb, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at * <;> omega

private lemma countP_pairs_le_sub_one {α : Type*} (P : α → Bool) (a : α) (ys : List α)
    (ha : P a = false) (hpos : 0 < ys.countP P) :
    ((a :: ys).zip ys).countP (fun p ↦ P p.1 && P p.2) ≤ ys.countP P - 1 := by
  induction ys generalizing a with
  | nil => simp at hpos
  | cons b bs ih =>
    simp only [List.zip_cons_cons, List.countP_cons, ha, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero]
    by_cases hb : P b = true
    · simp only [hb, ↓reduceIte, Nat.add_sub_cancel]
      exact countP_pairs_le P b bs
    · have hbf : P b = false := Bool.eq_false_iff.mpr hb
      have hpos' : 0 < bs.countP P := by simpa [List.countP_cons, hbf] using hpos
      simpa [List.countP_cons, hbf] using ih b hbf hpos'

/-- Subtour-elimination bound for a single valid route `r` restricted to customer subset `S`. -/
theorem routeArcIndicator_subtour_bound (r : Route n) (hr : r.IsValid)
    (S : Finset (Fin n)) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i ≠ j), routeArcIndicator r i.succ j.succ ≤
      ((S ∩ r.customers.toFinset).card : ℝ) -
        if (S ∩ r.customers.toFinset).Nonempty then 1 else 0 := by
  classical
  have hr' := (Route.isValid_iff r).mp hr
  let arcs := r.toFullWalk.zip r.toFullWalk.tail
  have hnd : arcs.Nodup := route_arcList_nodup r hr
  have hne : ∀ p ∈ arcs, p.1 ≠ p.2 := route_arcList_all_ne r hr
  let P : Fin (n + 1) → Bool := fun u ↦ decide (∃ i ∈ S, i.succ = u)
  have hsum_eq_countP :
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i ≠ j), routeArcIndicator r i.succ j.succ =
        (arcs.countP (fun p ↦ P p.1 && P p.2) : ℝ) := by
    have hfilt : (arcs.filter (fun p ↦ P p.1 && P p.2)).Nodup := hnd.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hfilt,
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have hbij : (arcs.filter (fun p ↦ P p.1 && P p.2)).toFinset =
        ((S ×ˢ S).filter (fun ij ↦ ij.1 ≠ ij.2 ∧ (ij.1.succ, ij.2.succ) ∈ arcs)).map
          ⟨fun ij ↦ (ij.1.succ, ij.2.succ), fun a b h ↦ by
            injection h with h1 h2
            exact Prod.ext (Fin.succ_injective _ h1) (Fin.succ_injective _ h2)⟩ := by
      ext ⟨u, v⟩
      simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_map, Finset.mem_filter, Finset.mem_product, P]
      constructor
      · rintro ⟨huv, ⟨i, hiS, rfl⟩, ⟨j, hjS, rfl⟩⟩
        refine ⟨(i, j), ⟨⟨hiS, hjS⟩, ?_, huv⟩, rfl⟩
        intro hij
        exact hne (i.succ, j.succ) huv (congrArg Fin.succ hij)
      · rintro ⟨⟨i, j⟩, ⟨⟨hiS, hjS⟩, _, hij⟩, h⟩
        injection h with hu hv
        subst hu; subst hv
        exact ⟨hij, ⟨i, hiS, rfl⟩, ⟨j, hjS, rfl⟩⟩
    rw [hbij, Finset.sum_map]
    simp only [Finset.sum_filter, Finset.sum_product, routeArcIndicator]
    refine Finset.sum_congr rfl fun i hiS ↦ ?_
    refine Finset.sum_congr rfl fun j hjS ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · by_cases harc : (i.succ, j.succ) ∈ arcs <;> simp [hij, harc, arcs]
  rw [hsum_eq_countP]
  have hP0 : P 0 = false := by simp [P, Fin.succ_ne_zero]
  have hcount_ys : (r.customers.map Fin.succ ++ [0]).countP P =
      (S ∩ r.customers.toFinset).card := by
    rw [List.countP_append, List.countP_cons, List.countP_nil, hP0]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [List.countP_eq_length_filter]
    have hmap_nd : (r.customers.map Fin.succ).Nodup := hr'.2.map (Fin.succ_injective _)
    rw [← List.toFinset_card_of_nodup (hmap_nd.filter _)]
    have hset : ((r.customers.map Fin.succ).filter P).toFinset =
        (S ∩ r.customers.toFinset).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext u
      simp only [List.mem_toFinset, List.mem_filter, List.mem_map, decide_eq_true_eq,
        Finset.mem_map, Finset.mem_inter, Function.Embedding.coeFn_mk, P]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, ⟨i, hiS, hij⟩⟩
        have hji : i = j := Fin.succ_injective _ hij
        subst hji
        exact ⟨i, ⟨hiS, hj⟩, rfl⟩
      · rintro ⟨i, ⟨hiS, hj⟩, rfl⟩
        exact ⟨⟨i, hj, rfl⟩, ⟨i, hiS, rfl⟩⟩
    rw [hset, Finset.card_map]
  have harcs_eq : arcs = (0 :: (r.customers.map Fin.succ ++ [0])).zip
      (r.customers.map Fin.succ ++ [0]) := by
    simp [arcs, Route.toFullWalk_def]
  have hcount_le := countP_pairs_le P 0 (r.customers.map Fin.succ ++ [0])
  by_cases hneT : (S ∩ r.customers.toFinset).Nonempty
  · simp only [hneT, ↓reduceIte]
    have hpos : 0 < (r.customers.map Fin.succ ++ [0]).countP P := by
      rw [hcount_ys]
      exact Finset.card_pos.mpr hneT
    have hle := countP_pairs_le_sub_one P 0 (r.customers.map Fin.succ ++ [0]) hP0 hpos
    rw [hcount_ys] at hle
    have h1 : 1 ≤ (S ∩ r.customers.toFinset).card := Finset.card_pos.mpr hneT
    have hleR : ((arcs.countP (fun p ↦ P p.1 && P p.2) : ℕ) : ℝ) ≤
        ((S ∩ r.customers.toFinset).card - 1 : ℕ) := by
      rw [harcs_eq]
      exact_mod_cast hle
    rwa [Nat.cast_sub h1, Nat.cast_one] at hleR
  · simp only [hneT, ↓reduceIte, sub_zero]
    rw [Finset.not_nonempty_iff_eq_empty] at hneT
    have h0card : (S ∩ r.customers.toFinset).card = 0 := by rw [hneT, Finset.card_empty]
    rw [hcount_ys, h0card] at hcount_le
    have hzero : arcs.countP (fun p ↦ P p.1 && P p.2) = 0 := by
      rw [harcs_eq]; omega
    simp [hzero]

/-- Demand weighted by incoming arcs of a valid route `r` equals `routeDemand inst r` whenever
the depot demand is zero. -/
theorem sum_demand_routeArcIndicator (inst : CVRPInstance n) (h0 : inst.demand 0 = 0)
    (r : Route n) (hr : r.IsValid) :
    ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j),
      inst.demand j * routeArcIndicator r i j = routeDemand inst r := by
  have hr' := (Route.isValid_iff r).mp hr
  simp only [← Finset.mul_sum]
  have hin := sum_routeArcIndicator_in r hr
  simp_rw [hin]
  rw [Fin.sum_univ_succ, h0, zero_mul, zero_add, routeDemand_def]
  have hsucc : ∀ k : Fin n,
      (if k.succ = 0 ∨ (∃ m : Fin n, m.succ = k.succ ∧ m ∈ r.customers) then (1 : ℝ) else 0) =
        if k ∈ r.customers then 1 else 0 := by
    intro k
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      rcases h1 with h0' | ⟨m, hm, hmr⟩
      · exact Fin.succ_ne_zero k h0'
      · exact h2 (Fin.succ_injective _ hm ▸ hmr)
    · exfalso; exact h1 (Or.inr ⟨k, rfl, h2⟩)
    · rfl
  simp_rw [hsucc]
  have hsum_finset :
      ∑ k : Fin n, inst.demand k.succ * (if k ∈ r.customers then (1 : ℝ) else 0) =
        ∑ k ∈ r.customers.toFinset, inst.demand k.succ := by
    have hite : ∀ k : Fin n,
        inst.demand k.succ * (if k ∈ r.customers then (1 : ℝ) else 0) =
          if k ∈ r.customers.toFinset then inst.demand k.succ else 0 := by
      intro k
      by_cases hk : k ∈ r.customers <;> simp [hk]
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum_finset, ← List.sum_toFinset _ hr'.2]

end RouteArcIndicators

end Papers.arxiv_2403_14013
