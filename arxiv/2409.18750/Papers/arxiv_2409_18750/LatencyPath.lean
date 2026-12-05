module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.Defs
import Mathlib.Tactic.Linarith

/-!
# Temporal Forests, Temporal Paths, Earliest Arrival, Latest Departure, and Lemma 1

This module formalizes temporal forests (both latency-free from Section 2 and with nonnegative
latencies from Section 4), temporal paths over `RootedForest.toSimpleGraph`, earliest arrival
(`EA`, `latEA`), latest departure (`LD`, `latLD`), temporal reachability, negated temporal
forests (`-F`), path-splitting identities, Lemma 1, LCA
reachability, and the upward-LD binary-search characterization.

## Main definitions

* `LatencyTemporalForest`, `LatencyTemporalPath`, `latEA`, `latLD`, `LatencyTemporalReachable`,
  `negLatencyForest`: general temporal forests with nonnegative edge latencies `(ℓ, α)` (`ℓ ≤ α`).
* `TemporalForest`, `TemporalPath`, `EA`, `LD`, `TemporalReachable`, `negForest`,
  `TemporalForest.toLatency`: latency-free temporal forests and their canonical zero-latency
  embedding.
* `latEdgeNext`, `walkLatEA`: single-edge earliest arrival and walk-based earliest-arrival fold.

## Main results

* `latEA_eq_walkLatEA`, `latEA_split`, `latLD_split`, `EA_split`, `LD_split`: exact walk-fold and
  path-splitting identities (`main.tex:161-162`).
* `lat_lemma_LD_eq_minusEA`, `lemma_LD_eq_minusEA` (`\label{lemma:LD_eq_minusLA}`,
  `main.tex:165-167`): `LD_F(u, v, t) = -EA_{-F}(v, u, -t)`.
* `latTemporalReachable_iff_lca`, `temporalReachable_iff_lca`: exact LCA reachability criterion
  with infinite-endpoint guards, plus `not_unguarded_reachability_lca` witnessing the unguarded
  `t_d = -∞` boundary case in `main.tex:469`.
* `latLD_upward_eq_max_EA_le`, `LD_upward_eq_max_EA_le`: monotone characterization of upward `LD`
  by binary search over first-edge departure labels (`main.tex:460`).
-/

public section

namespace Papers.arxiv_2409_18750

/-! ### Temporal Forests with Nonnegative Latencies -/

/-- A finite rooted temporal forest with nonnegative latencies: each edge `e_v = (v, p(v))`
carries a finite set of `(departure, arrival)` pairs `(ℓ, α)` with `ℓ ≤ α`. -/
@[ext]
structure LatencyTemporalForest (V : Type*) [DecidableEq V] where
  /-- Underlying rooted forest. -/
  forest : RootedForest V
  /-- Finite set of `(departure, arrival)` labels on edge `e_v = (v, p(v))`. -/
  labels : V → Finset (ℤ × ℤ)
  /-- Roots and inactive vertices carry no parent-edge labels. -/
  labels_empty_of_root : ∀ v, forest.parent v = none → labels v = ∅
  /-- Every label `(ℓ, α)` has nonnegative latency `α - ℓ ≥ 0`, i.e. `ℓ ≤ α`. -/
  labels_valid : ∀ v p, p ∈ labels v → p.1 ≤ p.2

namespace LatencyTemporalForest

variable {V : Type*} [DecidableEq V]

/-- Total number of labels `M = ∑_{e ∈ E(F)} |λ(e)|` across the forest. -/
def totalLabels (F : LatencyTemporalForest V) : ℕ :=
  F.forest.verts.sum (fun v => (F.labels v).card)

theorem totalLabels_eq (F : LatencyTemporalForest V) :
    F.totalLabels = F.forest.verts.sum (fun v => (F.labels v).card) := by
  unfold totalLabels; rfl

/-- Maximum number of labels `L = max_{e ∈ E(F)} |λ(e)|` on any single edge. -/
def maxEdgeLabels (F : LatencyTemporalForest V) : ℕ :=
  F.forest.verts.sup (fun v => (F.labels v).card)

theorem maxEdgeLabels_eq (F : LatencyTemporalForest V) :
    F.maxEdgeLabels = F.forest.verts.sup (fun v => (F.labels v).card) := by
  unfold maxEdgeLabels; rfl

/-- Undirected edge label set on `{u, v}`: `labels u` if `p(u) = v`, `labels v` if `p(v) = u`,
and `∅` otherwise. -/
def edgeLabels (F : LatencyTemporalForest V) (u v : V) : Finset (ℤ × ℤ) :=
  if F.forest.parent u = some v then F.labels u
  else if F.forest.parent v = some u then F.labels v
  else ∅

theorem edgeLabels_of_parent (F : LatencyTemporalForest V) {u v : V}
    (h : F.forest.parent u = some v) : F.edgeLabels u v = F.labels u := by
  unfold edgeLabels
  simp [h]

theorem edgeLabels_of_not_parent (F : LatencyTemporalForest V) {u v : V}
    (h₁ : F.forest.parent u ≠ some v) (h₂ : F.forest.parent v ≠ some u) :
    F.edgeLabels u v = ∅ := by
  unfold edgeLabels
  simp [h₁, h₂]

theorem edgeLabels_symm (F : LatencyTemporalForest V) (u v : V) :
    F.edgeLabels u v = F.edgeLabels v u := by
  unfold edgeLabels
  by_cases huv : F.forest.parent u = some v
  · have hvu : F.forest.parent v ≠ some u := by
      intro h
      have h1 := F.forest.depth_lt_of_parent_some huv
      have h2 := F.forest.depth_lt_of_parent_some h
      omega
    simp [huv, hvu]
  · by_cases hvu : F.forest.parent v = some u <;> simp [huv, hvu]

theorem edgeLabels_valid (F : LatencyTemporalForest V) {u v : V} {p : ℤ × ℤ}
    (hp : p ∈ F.edgeLabels u v) : p.1 ≤ p.2 := by
  unfold edgeLabels at hp
  split_ifs at hp with h1 h2
  · exact F.labels_valid u p hp
  · exact F.labels_valid v p hp
  · simp at hp

/-- Negated latency temporal forest `-F`: each label `(ℓ, α)` becomes `(-α, -ℓ)`. -/
@[expose] def neg (F : LatencyTemporalForest V) : LatencyTemporalForest V where
  forest := F.forest
  labels v := (F.labels v).image (fun p => (-p.2, -p.1))
  labels_empty_of_root v hv := by simp [F.labels_empty_of_root v hv]
  labels_valid v p hp := by
    rw [Finset.mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have := F.labels_valid v q hq
    omega

@[simp] theorem neg_forest (F : LatencyTemporalForest V) : F.neg.forest = F.forest := rfl

@[simp] theorem neg_labels (F : LatencyTemporalForest V) (v : V) :
    F.neg.labels v = (F.labels v).image (fun p => (-p.2, -p.1)) := rfl

theorem neg_neg (F : LatencyTemporalForest V) : F.neg.neg = F := by
  ext v p
  · rfl
  · rfl
  · simp only [neg, Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      simpa using hr
    · intro hp
      exact ⟨(-p.2, -p.1), ⟨p, hp, rfl⟩, by simp⟩

theorem edgeLabels_neg (F : LatencyTemporalForest V) (u v : V) :
    F.neg.edgeLabels u v = (F.edgeLabels u v).image (fun p => (-p.2, -p.1)) := by
  unfold edgeLabels neg
  split_ifs <;> simp

/-- All arrival times occurring anywhere in `F`. -/
def allArrivals (F : LatencyTemporalForest V) : Finset ℤ :=
  F.forest.verts.biUnion (fun v => (F.labels v).image Prod.snd)

/-- All departure times occurring anywhere in `F`. -/
def allDepartures (F : LatencyTemporalForest V) : Finset ℤ :=
  F.forest.verts.biUnion (fun v => (F.labels v).image Prod.fst)

theorem mem_allArrivals_of_mem_edgeLabels (F : LatencyTemporalForest V) {u v : V} {p : ℤ × ℤ}
    (hp : p ∈ F.edgeLabels u v) : p.2 ∈ F.allArrivals := by
  unfold allArrivals
  rw [Finset.mem_biUnion]
  unfold edgeLabels at hp
  split_ifs at hp with h1 h2
  · exact ⟨u, F.forest.mem_of_parent_some h1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  · exact ⟨v, F.forest.mem_of_parent_some h2, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  · simp at hp

theorem mem_allDepartures_of_mem_edgeLabels (F : LatencyTemporalForest V) {u v : V} {p : ℤ × ℤ}
    (hp : p ∈ F.edgeLabels u v) : p.1 ∈ F.allDepartures := by
  unfold allDepartures
  rw [Finset.mem_biUnion]
  unfold edgeLabels at hp
  split_ifs at hp with h1 h2
  · exact ⟨u, F.forest.mem_of_parent_some h1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  · exact ⟨v, F.forest.mem_of_parent_some h2, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  · simp at hp

/-- Valid step-label sequence `(ℓ_1, α_1), ..., (ℓ_k, α_k)` along a walk `w` in
`F.forest.toSimpleGraph`: each `(ℓ_i, α_i)` belongs to edge `i` and `α_i ≤ ℓ_{i+1}`. -/
inductive ValidSteps (F : LatencyTemporalForest V) :
    ∀ {a b : V}, F.forest.toSimpleGraph.Walk a b → List (ℤ × ℤ) → Prop
  | nil {a : V} : ValidSteps F SimpleGraph.Walk.nil []
  | cons {a b c : V} (hadj : F.forest.toSimpleGraph.Adj a b)
      (rest : F.forest.toSimpleGraph.Walk b c) (p : ℤ × ℤ) (ps : List (ℤ × ℤ))
      (hp : p ∈ F.edgeLabels a b) (hrest : ValidSteps F rest ps)
      (hchain : ∀ q, ps.head? = some q → p.2 ≤ q.1) :
      ValidSteps F (SimpleGraph.Walk.cons hadj rest) (p :: ps)

theorem ValidSteps.eq_nil_of_nil {F : LatencyTemporalForest V} {a : V} {ps : List (ℤ × ℤ)}
    (h : ValidSteps F (SimpleGraph.Walk.nil (u := a)) ps) : ps = [] := by
  cases h; rfl

theorem ValidSteps.exists_of_cons {F : LatencyTemporalForest V} {a b c : V}
    {hadj : F.forest.toSimpleGraph.Adj a b} {rest : F.forest.toSimpleGraph.Walk b c}
    {ps : List (ℤ × ℤ)} (h : ValidSteps F (SimpleGraph.Walk.cons hadj rest) ps) :
    ∃ p ps', ps = p :: ps' ∧ p ∈ F.edgeLabels a b ∧ ValidSteps F rest ps' ∧
      ∀ q, ps'.head? = some q → p.2 ≤ q.1 := by
  cases h with
  | cons _ _ p ps' hp hrest hchain => exact ⟨p, ps', rfl, hp, hrest, hchain⟩

theorem ValidSteps.length_eq {F : LatencyTemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ps : List (ℤ × ℤ)} (h : ValidSteps F w ps) :
    ps.length = w.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ ih => simp [ih]

theorem ValidSteps.nonempty_of_ne {F : LatencyTemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ps : List (ℤ × ℤ)} (h : ValidSteps F w ps)
    (hne : a ≠ b) : ps ≠ [] := by
  cases h with
  | nil => exact (hne rfl).elim
  | cons => exact List.cons_ne_nil _ _

theorem ValidSteps.head_le_last {F : LatencyTemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ps : List (ℤ × ℤ)} (h : ValidSteps F w ps)
    (hne : ps ≠ []) : (ps.head hne).1 ≤ (ps.getLast hne).2 := by
  induction h with
  | nil => exact (hne rfl).elim
  | cons hadj rest p ps hp hrest hchain ih =>
    cases ps with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton]
      exact F.edgeLabels_valid hp
    | cons q qs =>
      have h1 : p.1 ≤ p.2 := F.edgeLabels_valid hp
      have h2 : p.2 ≤ q.1 := hchain q rfl
      have h3 : q.1 ≤ ((q :: qs).getLast (List.cons_ne_nil q qs)).2 := ih (List.cons_ne_nil q qs)
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil q qs)]
      omega

theorem ValidSteps.mem_allDepartures_head {F : LatencyTemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ps : List (ℤ × ℤ)} (h : ValidSteps F w ps)
    (hne : ps ≠ []) : (ps.head hne).1 ∈ F.allDepartures := by
  cases h with
  | nil => exact (hne rfl).elim
  | cons _ _ _ _ hp _ _ => exact F.mem_allDepartures_of_mem_edgeLabels hp

theorem ValidSteps.mem_allArrivals_last {F : LatencyTemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ps : List (ℤ × ℤ)} (h : ValidSteps F w ps)
    (hne : ps ≠ []) : (ps.getLast hne).2 ∈ F.allArrivals := by
  induction h with
  | nil => exact (hne rfl).elim
  | cons _ _ p ps hp _ _ ih =>
    cases ps with
    | nil =>
      simp only [List.getLast_singleton]
      exact F.mem_allArrivals_of_mem_edgeLabels hp
    | cons q qs =>
      rw [List.getLast_cons (List.cons_ne_nil q qs)]
      exact ih (List.cons_ne_nil q qs)

theorem ValidSteps.append {F : LatencyTemporalForest V} {a b c : V}
    {w₁ : F.forest.toSimpleGraph.Walk a b} {w₂ : F.forest.toSimpleGraph.Walk b c}
    {ps₁ ps₂ : List (ℤ × ℤ)} (h₁ : ValidSteps F w₁ ps₁) (h₂ : ValidSteps F w₂ ps₂)
    (hjoin : ∀ (hne₁ : ps₁ ≠ []) (q : ℤ × ℤ), ps₂.head? = some q → (ps₁.getLast hne₁).2 ≤ q.1) :
    ValidSteps F (w₁.append w₂) (ps₁ ++ ps₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hadj rest p ps hp hrest hchain ih =>
    refine ValidSteps.cons hadj (rest.append w₂) p (ps ++ ps₂) hp
      (ih h₂ (fun hne q hq => by
        have hlast := hjoin (List.cons_ne_nil p ps) q hq
        rwa [List.getLast_cons hne] at hlast)) ?_
    intro q hq
    cases ps with
    | nil =>
      simp only [List.nil_append] at hq
      have hlast := hjoin (List.cons_ne_nil p []) q hq
      simpa using hlast
    | cons r rs =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hq
      subst hq
      exact hchain r rfl

theorem ValidSteps.split_append {F : LatencyTemporalForest V} {a b c : V}
    {w₁ : F.forest.toSimpleGraph.Walk a b} {w₂ : F.forest.toSimpleGraph.Walk b c}
    {ps : List (ℤ × ℤ)} (h : ValidSteps F (w₁.append w₂) ps) :
    ∃ ps₁ ps₂, ps = ps₁ ++ ps₂ ∧ ValidSteps F w₁ ps₁ ∧ ValidSteps F w₂ ps₂ ∧
      ∀ (hne₁ : ps₁ ≠ []) (q : ℤ × ℤ), ps₂.head? = some q → (ps₁.getLast hne₁).2 ≤ q.1 := by
  induction w₁ generalizing ps with
  | @nil u => exact ⟨[], ps, rfl, ValidSteps.nil (a := u), h, fun hne => (hne rfl).elim⟩
  | @cons u v w hadj rest ih =>
    cases h with
    | cons _ _ p ps' hp hrest hchain =>
      obtain ⟨ps₁, ps₂, rfl, h₁, h₂, hjoin⟩ := ih hrest
      refine ⟨p :: ps₁, ps₂, rfl, ValidSteps.cons hadj rest p ps₁ hp h₁ ?_, h₂, ?_⟩
      · intro q hq
        apply hchain q
        cases ps₁ with
        | nil => cases hq
        | cons r rs => simpa using hq
      · intro _ q hq
        cases ps₁ with
        | nil =>
          simp only [List.getLast_singleton]
          exact hchain q (by simpa using hq)
        | cons r rs =>
          rw [List.getLast_cons (List.cons_ne_nil r rs)]
          exact hjoin (List.cons_ne_nil r rs) q hq

theorem ValidSteps.reverse {F : LatencyTemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ps : List (ℤ × ℤ)} (h : ValidSteps F w ps) :
    ValidSteps F.neg w.reverse (ps.reverse.map (fun p => (-p.2, -p.1))) := by
  induction h with
  | @nil u => exact ValidSteps.nil (a := u)
  | @cons u v w hadj rest p ps hp hrest hchain ih =>
    rw [SimpleGraph.Walk.reverse_cons, List.reverse_cons, List.map_append, List.map_singleton]
    have hp_neg : (-p.2, -p.1) ∈ F.neg.edgeLabels v u := by
      rw [F.edgeLabels_neg, F.edgeLabels_symm]
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hsingle : ValidSteps F.neg (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
        [(-p.2, -p.1)] :=
      ValidSteps.cons (F := F.neg) hadj.symm SimpleGraph.Walk.nil (-p.2, -p.1) [] hp_neg
        (ValidSteps.nil (F := F.neg) (a := u)) (fun _ hq => by cases hq)
    refine ValidSteps.append ih hsingle ?_
    intro hne q hq
    simp only [List.head?_cons, Option.some.injEq] at hq
    subst hq
    cases ps with
    | nil => simp at hne
    | cons r rs =>
      have hlast :
          ((r :: rs).reverse.map (fun x => (-x.2, -x.1))).getLast hne = (-r.2, -r.1) := by
        simp
      rw [hlast]
      have := hchain r rfl
      omega

end LatencyTemporalForest

/-- A temporal path from `u` to `v` (`u ≠ v`) in a `LatencyTemporalForest F`. -/
structure LatencyTemporalPath {V : Type*} [DecidableEq V] (F : LatencyTemporalForest V)
    (u v : V) where
  /-- Underlying walk in `F.forest.toSimpleGraph`. -/
  walk : F.forest.toSimpleGraph.Walk u v
  /-- The underlying walk is a simple path. -/
  isPath : walk.IsPath
  /-- Distinct endpoints (`u ≠ v`, matching `main.tex:126, 496`). -/
  ne : u ≠ v
  /-- Selected `(departure, arrival)` labels along the path. -/
  steps : List (ℤ × ℤ)
  /-- Step validity and time-respecting monotonicity (`α_i ≤ ℓ_{i+1}`). -/
  valid : F.ValidSteps walk steps

namespace LatencyTemporalPath

variable {V : Type*} [DecidableEq V] {F : LatencyTemporalForest V} {u v : V}

theorem steps_ne_nil (π : LatencyTemporalPath F u v) : π.steps ≠ [] :=
  π.valid.nonempty_of_ne π.ne

/-- Departure time `ℓ_1` of a latency temporal path. -/
def departure (π : LatencyTemporalPath F u v) : ℤ := (π.steps.head π.steps_ne_nil).1

/-- Arrival time `α_k` of a latency temporal path. -/
def arrival (π : LatencyTemporalPath F u v) : ℤ := (π.steps.getLast π.steps_ne_nil).2

theorem departure_eq_head (π : LatencyTemporalPath F u v) :
    π.departure = (π.steps.head π.steps_ne_nil).1 := by
  unfold departure; rfl

theorem arrival_eq_getLast (π : LatencyTemporalPath F u v) :
    π.arrival = (π.steps.getLast π.steps_ne_nil).2 := by
  unfold arrival; rfl

theorem departure_le_arrival (π : LatencyTemporalPath F u v) : π.departure ≤ π.arrival :=
  π.valid.head_le_last π.steps_ne_nil

theorem departure_mem (π : LatencyTemporalPath F u v) : π.departure ∈ F.allDepartures :=
  π.valid.mem_allDepartures_head π.steps_ne_nil

theorem arrival_mem (π : LatencyTemporalPath F u v) : π.arrival ∈ F.allArrivals :=
  π.valid.mem_allArrivals_last π.steps_ne_nil

/-- Reverse a temporal path from `u` to `v` in `F` to obtain one from `v` to `u` in `-F`. -/
def reverse (π : LatencyTemporalPath F u v) : LatencyTemporalPath F.neg v u where
  walk := π.walk.reverse
  isPath := π.isPath.reverse
  ne := π.ne.symm
  steps := π.steps.reverse.map (fun p => (-p.2, -p.1))
  valid := π.valid.reverse

@[simp] theorem reverse_departure (π : LatencyTemporalPath F u v) :
    π.reverse.departure = -π.arrival := by
  unfold departure arrival reverse
  simp [List.head_reverse]

@[simp] theorem reverse_arrival (π : LatencyTemporalPath F u v) :
    π.reverse.arrival = -π.departure := by
  unfold departure arrival reverse
  simp [List.getLast_reverse]

/-- Transport a `LatencyTemporalPath` along an equality of latency temporal forests. -/
def cast {F₁ F₂ : LatencyTemporalForest V} (h : F₁ = F₂) (π : LatencyTemporalPath F₁ u v) :
    LatencyTemporalPath F₂ u v :=
  h ▸ π

@[simp] theorem cast_departure {F₁ F₂ : LatencyTemporalForest V} (h : F₁ = F₂)
    (π : LatencyTemporalPath F₁ u v) : (π.cast h).departure = π.departure := by
  subst h; rfl

@[simp] theorem cast_arrival {F₁ F₂ : LatencyTemporalForest V} (h : F₁ = F₂)
    (π : LatencyTemporalPath F₁ u v) : (π.cast h).arrival = π.arrival := by
  subst h; rfl

end LatencyTemporalPath

/-! ### Path-Based Earliest Arrival, Latest Departure, and Reachability (With Latencies) -/

section LatencyQueries

variable {V : Type*} [DecidableEq V]

/-- Earliest arrival time `EA(u, v, t)` in a `LatencyTemporalForest F`, defined directly as the
minimum arrival time over all temporal paths `π` from `u` to `v` with `departure π ≥ t` (with
`EA(u, u, t) = t` and `EA(u, v, t) = +∞` when no such path exists). -/
noncomputable def latEA (F : LatencyTemporalForest V) (u v : V) (t : ExtInt) : ExtInt := by
  classical
  exact if u = v then t
    else
      match (F.allArrivals.filter (fun a =>
        ∃ π : LatencyTemporalPath F u v, t ≤ ofInt π.departure ∧ π.arrival = a)).min with
      | ⊤ => ⊤
      | (a : ℤ) => ofInt a

/-- Latest departure time `LD(u, v, t)` in a `LatencyTemporalForest F`, defined directly as the
maximum departure time over all temporal paths `π` from `u` to `v` with `arrival π ≤ t` (with
`LD(u, u, t) = t` and `LD(u, v, t) = -∞` when no such path exists). -/
noncomputable def latLD (F : LatencyTemporalForest V) (u v : V) (t : ExtInt) : ExtInt := by
  classical
  exact if u = v then t
    else
      match (F.allDepartures.filter (fun d =>
        ∃ π : LatencyTemporalPath F u v, ofInt π.arrival ≤ t ∧ π.departure = d)).max with
      | ⊥ => ⊥
      | (d : ℤ) => ofInt d

/-- Temporal reachability in a `LatencyTemporalForest F`: existence of a temporal path from `u`
to `v` departing at `≥ t_d` and arriving at `≤ t_a` (for `u ≠ v`; and `t_d ≤ t_a` for `u = v`). -/
def LatencyTemporalReachable (F : LatencyTemporalForest V) (u v : V) (t_d t_a : ExtInt) : Prop :=
  if u = v then t_d ≤ t_a
  else ∃ π : LatencyTemporalPath F u v, t_d ≤ ofInt π.departure ∧ ofInt π.arrival ≤ t_a

theorem latencyTemporalReachable_iff (F : LatencyTemporalForest V) (u v : V) (t_d t_a : ExtInt) :
    LatencyTemporalReachable F u v t_d t_a ↔
      if u = v then t_d ≤ t_a
      else ∃ π : LatencyTemporalPath F u v, t_d ≤ ofInt π.departure ∧ ofInt π.arrival ≤ t_a :=
  Iff.rfl

@[simp] theorem latEA_self (F : LatencyTemporalForest V) (u : V) (t : ExtInt) :
    latEA F u u t = t := by
  unfold latEA; simp

@[simp] theorem latLD_self (F : LatencyTemporalForest V) (u : V) (t : ExtInt) :
    latLD F u u t = t := by
  unfold latLD; simp

theorem latEA_ne_bot_of_ne (F : LatencyTemporalForest V) {u v : V} (hne : u ≠ v) (t : ExtInt) :
    latEA F u v t ≠ ⊥ := by
  classical
  unfold latEA
  simp only [hne, ↓reduceIte]
  split <;> simp

theorem latLD_ne_top_of_ne (F : LatencyTemporalForest V) {u v : V} (hne : u ≠ v) (t : ExtInt) :
    latLD F u v t ≠ ⊤ := by
  classical
  unfold latLD
  simp only [hne, ↓reduceIte]
  split <;> simp

theorem latEA_eq_top_iff (F : LatencyTemporalForest V) {u v : V} (hne : u ≠ v) (t : ExtInt) :
    latEA F u v t = ⊤ ↔ ∀ π : LatencyTemporalPath F u v, ofInt π.departure < t := by
  classical
  unfold latEA
  simp only [hne, ↓reduceIte]
  cases h : (F.allArrivals.filter (fun a =>
      ∃ π : LatencyTemporalPath F u v, t ≤ ofInt π.departure ∧ π.arrival = a)).min with
  | top =>
    simp only [true_iff]
    rw [Finset.min_eq_top, Finset.filter_eq_empty_iff] at h
    intro π
    exact lt_of_not_ge fun hdep => h π.arrival_mem ⟨π, hdep, rfl⟩
  | coe a =>
    simp only [ofInt_ne_top, false_iff, not_forall, not_lt]
    have ha := Finset.mem_of_min h
    rw [Finset.mem_filter] at ha
    rcases ha.2 with ⟨π, hdep, _⟩
    exact ⟨π, hdep⟩

theorem latEA_eq_ofInt_iff (F : LatencyTemporalForest V) {u v : V} (hne : u ≠ v) (t : ExtInt)
    (a : ℤ) :
    latEA F u v t = ofInt a ↔
      (∃ π : LatencyTemporalPath F u v, t ≤ ofInt π.departure ∧ π.arrival = a) ∧
        ∀ π : LatencyTemporalPath F u v, t ≤ ofInt π.departure → a ≤ π.arrival := by
  classical
  unfold latEA
  simp only [hne, ↓reduceIte]
  cases h : (F.allArrivals.filter (fun x =>
      ∃ π : LatencyTemporalPath F u v, t ≤ ofInt π.departure ∧ π.arrival = x)).min with
  | top =>
    simp only [top_ne_ofInt, false_iff]
    rw [Finset.min_eq_top, Finset.filter_eq_empty_iff] at h
    rintro ⟨⟨π, hdep, rfl⟩, _⟩
    exact h π.arrival_mem ⟨π, hdep, rfl⟩
  | coe b =>
    simp only [ofInt_inj]
    have hb := Finset.mem_of_min h
    rw [Finset.mem_filter] at hb
    constructor
    · rintro rfl
      refine ⟨hb.2, fun π hdep => ?_⟩
      exact Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨π.arrival_mem, π, hdep, rfl⟩) h
    · rintro ⟨⟨π, hdep, rfl⟩, hmin⟩
      rcases hb.2 with ⟨πb, hdepb, rfl⟩
      exact le_antisymm
        (Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨π.arrival_mem, π, hdep, rfl⟩) h)
        (hmin πb hdepb)

theorem latLD_eq_bot_iff (F : LatencyTemporalForest V) {u v : V} (hne : u ≠ v) (t : ExtInt) :
    latLD F u v t = ⊥ ↔ ∀ π : LatencyTemporalPath F u v, t < ofInt π.arrival := by
  classical
  unfold latLD
  simp only [hne, ↓reduceIte]
  cases h : (F.allDepartures.filter (fun d =>
      ∃ π : LatencyTemporalPath F u v, ofInt π.arrival ≤ t ∧ π.departure = d)).max with
  | bot =>
    simp only [true_iff]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at h
    intro π
    exact lt_of_not_ge fun harr => h π.departure_mem ⟨π, harr, rfl⟩
  | coe d =>
    simp only [ofInt_ne_bot, false_iff, not_forall, not_lt]
    have hd := Finset.mem_of_max h
    rw [Finset.mem_filter] at hd
    rcases hd.2 with ⟨π, harr, _⟩
    exact ⟨π, harr⟩

theorem latLD_eq_ofInt_iff (F : LatencyTemporalForest V) {u v : V} (hne : u ≠ v) (t : ExtInt)
    (d : ℤ) :
    latLD F u v t = ofInt d ↔
      (∃ π : LatencyTemporalPath F u v, ofInt π.arrival ≤ t ∧ π.departure = d) ∧
        ∀ π : LatencyTemporalPath F u v, ofInt π.arrival ≤ t → π.departure ≤ d := by
  classical
  unfold latLD
  simp only [hne, ↓reduceIte]
  cases h : (F.allDepartures.filter (fun x =>
      ∃ π : LatencyTemporalPath F u v, ofInt π.arrival ≤ t ∧ π.departure = x)).max with
  | bot =>
    simp only [bot_ne_ofInt, false_iff]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at h
    rintro ⟨⟨π, harr, rfl⟩, _⟩
    exact h π.departure_mem ⟨π, harr, rfl⟩
  | coe b =>
    simp only [ofInt_inj]
    have hb := Finset.mem_of_max h
    rw [Finset.mem_filter] at hb
    constructor
    · rintro rfl
      refine ⟨hb.2, fun π harr => ?_⟩
      exact Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨π.departure_mem, π, harr, rfl⟩) h
    · rintro ⟨⟨π, harr, rfl⟩, hmax⟩
      rcases hb.2 with ⟨πb, harrb, rfl⟩
      exact le_antisymm (hmax πb harrb)
        (Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨π.departure_mem, π, harr, rfl⟩) h)

theorem latEA_top (F : LatencyTemporalForest V) (u v : V) : latEA F u v ⊤ = ⊤ := by
  by_cases huv : u = v
  · subst huv; simp
  · exact (latEA_eq_top_iff F huv ⊤).mpr fun π => ofInt_lt_top π.departure

theorem latLD_bot (F : LatencyTemporalForest V) (u v : V) : latLD F u v ⊥ = ⊥ := by
  by_cases huv : u = v
  · subst huv; simp
  · exact (latLD_eq_bot_iff F huv ⊥).mpr fun π => bot_lt_ofInt π.arrival

theorem latEA_mono_time (F : LatencyTemporalForest V) (u v : V) : Monotone (latEA F u v) := by
  intro t₁ t₂ hle
  by_cases huv : u = v
  · subst huv; simpa using hle
  · cases h₂ : latEA F u v t₂ using extInt_cases with
    | hbot => exact (latEA_ne_bot_of_ne F huv t₂ h₂).elim
    | htop => exact le_top
    | hfin a =>
      rw [latEA_eq_ofInt_iff F huv t₂ a] at h₂
      rcases h₂.1 with ⟨π, hdep, rfl⟩
      cases h₁ : latEA F u v t₁ using extInt_cases with
      | hbot => exact bot_le
      | htop =>
        rw [latEA_eq_top_iff F huv t₁] at h₁
        exact (not_lt_of_ge (hle.trans hdep) (h₁ π)).elim
      | hfin b =>
        rw [latEA_eq_ofInt_iff F huv t₁ b] at h₁
        exact ofInt_le_ofInt.mpr (h₁.2 π (hle.trans hdep))

theorem latEA_le_of_path (F : LatencyTemporalForest V) {u v : V} (π : LatencyTemporalPath F u v)
    {t : ExtInt} (hdep : t ≤ ofInt π.departure) : latEA F u v t ≤ ofInt π.arrival := by
  cases h : latEA F u v t using extInt_cases with
  | hbot => exact bot_le
  | htop =>
    rw [latEA_eq_top_iff F π.ne t] at h
    exact (not_lt_of_ge hdep (h π)).elim
  | hfin a =>
    rw [latEA_eq_ofInt_iff F π.ne t a] at h
    exact ofInt_le_ofInt.mpr (h.2 π hdep)

theorem le_latEA_of_ne (F : LatencyTemporalForest V) {u v : V} (hne : u ≠ v) (t : ExtInt) :
    t ≤ latEA F u v t := by
  cases h : latEA F u v t using extInt_cases with
  | hbot => exact (latEA_ne_bot_of_ne F hne t h).elim
  | htop => exact le_top
  | hfin a =>
    rw [latEA_eq_ofInt_iff F hne t a] at h
    rcases h.1 with ⟨π, hdep, rfl⟩
    exact hdep.trans (ofInt_le_ofInt.mpr π.departure_le_arrival)

theorem latLD_le_of_ne (F : LatencyTemporalForest V) {u v : V} (hne : u ≠ v) (t : ExtInt) :
    latLD F u v t ≤ t := by
  cases h : latLD F u v t using extInt_cases with
  | hbot => exact bot_le
  | htop => exact (latLD_ne_top_of_ne F hne t h).elim
  | hfin d =>
    rw [latLD_eq_ofInt_iff F hne t d] at h
    rcases h.1 with ⟨π, harr, rfl⟩
    exact (ofInt_le_ofInt.mpr π.departure_le_arrival).trans harr

theorem latEA_of_rootOf_ne (F : LatencyTemporalForest V) {u v : V}
    (h : F.forest.rootOf u ≠ F.forest.rootOf v) (t : ExtInt) : latEA F u v t = ⊤ := by
  have hne : u ≠ v := fun heq => h (by rw [heq])
  exact (latEA_eq_top_iff F hne t).mpr fun π =>
    (h (F.forest.reachable_iff_rootOf_eq.mp ⟨π.walk⟩)).elim

/-- **Lemma 1 (with latencies)**: `LD_F(u, v, t) = -EA_{-F}(v, u, -t)` for every latency
temporal forest `F`, all vertices `u, v`, and all `t ∈ ℤ ∪ {-∞, +∞}`. -/
theorem lat_lemma_LD_eq_minusEA (F : LatencyTemporalForest V) (u v : V) (t : ExtInt) :
    latLD F u v t = negExtInt (latEA F.neg v u (negExtInt t)) := by
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    cases h : latEA F.neg v u (negExtInt t) using extInt_cases with
    | hbot => exact (latEA_ne_bot_of_ne F.neg hvu (negExtInt t) h).elim
    | htop =>
      rw [negExtInt_top, latLD_eq_bot_iff F huv t]
      rw [latEA_eq_top_iff F.neg hvu (negExtInt t)] at h
      intro π
      have hlt := h π.reverse
      rw [LatencyTemporalPath.reverse_departure] at hlt
      have hle : ¬ ofInt π.arrival ≤ t := by
        intro hle
        have h1 : negExtInt t ≤ ofInt (-π.arrival) := by
          simpa using negExtInt_antitone hle
        exact not_lt_of_ge h1 hlt
      exact lt_of_not_ge hle
    | hfin a =>
      rw [negExtInt_ofInt, latLD_eq_ofInt_iff F huv t (-a)]
      rw [latEA_eq_ofInt_iff F.neg hvu (negExtInt t) a] at h
      constructor
      · rcases h.1 with ⟨π', hdep', harr'⟩
        let π : LatencyTemporalPath F u v := π'.reverse.cast F.neg_neg
        have hdep_eq : π.departure = -π'.arrival := by
          simp [π]
        have harr_eq : π.arrival = -π'.departure := by
          simp [π]
        refine ⟨π, ?_, by omega⟩
        have h1 := negExtInt_antitone hdep'
        rw [negExtInt_negExtInt, negExtInt_ofInt] at h1
        simpa [harr_eq] using h1
      · intro π harr
        have hdep' : negExtInt t ≤ ofInt π.reverse.departure := by
          rw [LatencyTemporalPath.reverse_departure]
          simpa using negExtInt_antitone harr
        have hle := h.2 π.reverse hdep'
        rw [LatencyTemporalPath.reverse_arrival] at hle
        omega

theorem latLD_mono_time (F : LatencyTemporalForest V) (u v : V) : Monotone (latLD F u v) := by
  intro t₁ t₂ hle
  rw [lat_lemma_LD_eq_minusEA, lat_lemma_LD_eq_minusEA]
  exact negExtInt_antitone (latEA_mono_time F.neg v u (negExtInt_antitone hle))

/-! ### Walk-Fold Characterization and Path-Splitting Identities -/

/-- Minimum arrival time across a single edge `{u, v}` departing at `≥ t` (`⊤` if impossible). -/
noncomputable def latEdgeNext (F : LatencyTemporalForest V) (u v : V) (t : ExtInt) : ExtInt := by
  classical
  exact match ((F.edgeLabels u v).filter (fun p => t ≤ ofInt p.1) |>.image Prod.snd).min with
    | ⊤ => ⊤
    | (a : ℤ) => ofInt a

theorem latEdgeNext_top (F : LatencyTemporalForest V) (u v : V) : latEdgeNext F u v ⊤ = ⊤ := by
  classical
  unfold latEdgeNext
  have hemp : (F.edgeLabels u v).filter (fun p => (⊤ : ExtInt) ≤ ofInt p.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _
    exact not_le_of_gt (ofInt_lt_top p.1)
  rw [hemp]
  simp

theorem latEdgeNext_ne_bot (F : LatencyTemporalForest V) (u v : V) (t : ExtInt) :
    latEdgeNext F u v t ≠ ⊥ := by
  classical
  unfold latEdgeNext
  split <;> simp

theorem latEdgeNext_eq_top_iff (F : LatencyTemporalForest V) {u v : V} {t : ExtInt} :
    latEdgeNext F u v t = ⊤ ↔ ∀ p ∈ F.edgeLabels u v, ofInt p.1 < t := by
  classical
  unfold latEdgeNext
  cases h : (((F.edgeLabels u v).filter (fun p => t ≤ ofInt p.1)).image Prod.snd).min with
  | top =>
    simp only [true_iff]
    rw [Finset.min_eq_top, Finset.image_eq_empty, Finset.filter_eq_empty_iff] at h
    intro p hp
    exact lt_of_not_ge (h hp)
  | coe a =>
    simp only [ofInt_ne_top, false_iff, not_forall, not_lt]
    have ha := Finset.mem_of_min h
    rw [Finset.mem_image] at ha
    rcases ha with ⟨p, hp, _⟩
    rw [Finset.mem_filter] at hp
    exact ⟨p, hp.1, hp.2⟩

theorem latEdgeNext_eq_ofInt_iff (F : LatencyTemporalForest V) {u v : V} {t : ExtInt} {a : ℤ} :
    latEdgeNext F u v t = ofInt a ↔
      (∃ p ∈ F.edgeLabels u v, t ≤ ofInt p.1 ∧ p.2 = a) ∧
        ∀ p ∈ F.edgeLabels u v, t ≤ ofInt p.1 → a ≤ p.2 := by
  classical
  unfold latEdgeNext
  cases h : (((F.edgeLabels u v).filter (fun p => t ≤ ofInt p.1)).image Prod.snd).min with
  | top =>
    simp only [top_ne_ofInt, false_iff]
    rw [Finset.min_eq_top, Finset.image_eq_empty, Finset.filter_eq_empty_iff] at h
    rintro ⟨⟨p, hp, hdep, _⟩, _⟩
    exact h hp hdep
  | coe b =>
    simp only [ofInt_inj]
    have hb := Finset.mem_of_min h
    rw [Finset.mem_image] at hb
    rcases hb with ⟨pb, hpb, rfl⟩
    rw [Finset.mem_filter] at hpb
    constructor
    · rintro rfl
      refine ⟨⟨pb, hpb.1, hpb.2, rfl⟩, fun p hp hdep => ?_⟩
      exact Finset.min_le_of_eq
        (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hdep⟩, rfl⟩) h
    · rintro ⟨⟨p, hp, hdep, rfl⟩, hmin⟩
      exact le_antisymm
        (Finset.min_le_of_eq
          (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hdep⟩, rfl⟩) h)
        (hmin pb hpb.1 hpb.2)

theorem latEdgeNext_mono (F : LatencyTemporalForest V) (u v : V) :
    Monotone (latEdgeNext F u v) := by
  intro t₁ t₂ hle
  cases h₂ : latEdgeNext F u v t₂ using extInt_cases with
  | hbot => exact (latEdgeNext_ne_bot F u v t₂ h₂).elim
  | htop => exact le_top
  | hfin a =>
    rw [latEdgeNext_eq_ofInt_iff] at h₂
    rcases h₂.1 with ⟨p, hp, hdep, rfl⟩
    cases h₁ : latEdgeNext F u v t₁ using extInt_cases with
    | hbot => exact bot_le
    | htop =>
      rw [latEdgeNext_eq_top_iff] at h₁
      exact (not_lt_of_ge (hle.trans hdep) (h₁ p hp)).elim
    | hfin b =>
      rw [latEdgeNext_eq_ofInt_iff] at h₁
      exact ofInt_le_ofInt.mpr (h₁.2 p hp (hle.trans hdep))

/-- Fold `latEdgeNext` sequentially along a walk `w` in `F.forest.toSimpleGraph`. -/
noncomputable def walkLatEA (F : LatencyTemporalForest V) :
    ∀ {a b : V}, F.forest.toSimpleGraph.Walk a b → ExtInt → ExtInt
  | _, _, SimpleGraph.Walk.nil, t => t
  | a, _, SimpleGraph.Walk.cons (v := b) _ rest, t => walkLatEA F rest (latEdgeNext F a b t)

theorem walkLatEA_append (F : LatencyTemporalForest V) {a b c : V}
    (w₁ : F.forest.toSimpleGraph.Walk a b) (w₂ : F.forest.toSimpleGraph.Walk b c) (t : ExtInt) :
    walkLatEA F (w₁.append w₂) t = walkLatEA F w₂ (walkLatEA F w₁ t) := by
  induction w₁ generalizing t with
  | nil => rfl
  | cons hadj rest ih => exact ih w₂ (latEdgeNext F _ _ t)

theorem walkLatEA_mono (F : LatencyTemporalForest V) {a b : V}
    (w : F.forest.toSimpleGraph.Walk a b) : Monotone (walkLatEA F w) := by
  induction w with
  | nil => exact monotone_id
  | cons hadj rest ih => exact fun _ _ h => ih (latEdgeNext_mono F _ _ h)

theorem walkLatEA_top (F : LatencyTemporalForest V) {a b : V}
    (w : F.forest.toSimpleGraph.Walk a b) : walkLatEA F w ⊤ = ⊤ := by
  induction w with
  | nil => rfl
  | cons hadj rest ih => simp [walkLatEA, latEdgeNext_top, ih]

private theorem walkLatEA_le_of_validSteps (F : LatencyTemporalForest V) {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ps : List (ℤ × ℤ)} (h : F.ValidSteps w ps)
    {t : ExtInt} (hne : ps ≠ []) (hdep : t ≤ ofInt (ps.head hne).1) :
    walkLatEA F w t ≤ ofInt (ps.getLast hne).2 := by
  induction h generalizing t with
  | nil => exact (hne rfl).elim
  | @cons a b c hadj rest p ps hp hrest hchain ih =>
    have hstep : latEdgeNext F a b t ≤ ofInt p.2 := by
      cases hn : latEdgeNext F a b t using extInt_cases with
      | hbot => exact bot_le
      | htop =>
        rw [latEdgeNext_eq_top_iff] at hn
        exact (not_lt_of_ge hdep (hn p hp)).elim
      | hfin x =>
        rw [latEdgeNext_eq_ofInt_iff] at hn
        exact ofInt_le_ofInt.mpr (hn.2 p hp hdep)
    cases ps with
    | nil =>
      cases hrest
      simpa [walkLatEA] using hstep
    | cons q qs =>
      simp only [List.getLast_cons (List.cons_ne_nil q qs)]
      have hq : latEdgeNext F a b t ≤ ofInt q.1 :=
        hstep.trans (ofInt_le_ofInt.mpr (hchain q rfl))
      exact ih (List.cons_ne_nil q qs) hq

private theorem exists_validSteps_of_walkLatEA_eq_ofInt (F : LatencyTemporalForest V) {a b : V}
    (w : F.forest.toSimpleGraph.Walk a b) (hlen : 0 < w.length) (t : ExtInt) (z : ℤ)
    (heq : walkLatEA F w t = ofInt z) :
    ∃ ps, F.ValidSteps w ps ∧ ∃ hne : ps ≠ [],
      t ≤ ofInt (ps.head hne).1 ∧ (ps.getLast hne).2 = z := by
  induction w generalizing t with
  | nil => simp at hlen
  | @cons a b c hadj rest ih =>
    simp only [walkLatEA] at heq
    cases hn : latEdgeNext F a b t using extInt_cases with
    | hbot => exact (latEdgeNext_ne_bot F a b t hn).elim
    | htop =>
      rw [hn, walkLatEA_top] at heq
      exact (top_ne_ofInt z heq).elim
    | hfin a₁ =>
      rw [hn] at heq
      rw [latEdgeNext_eq_ofInt_iff] at hn
      rcases hn.1 with ⟨p, hp, hdep, rfl⟩
      cases rest with
      | nil =>
        simp only [walkLatEA, ofInt_inj] at heq
        subst heq
        exact ⟨[p], LatencyTemporalForest.ValidSteps.cons hadj SimpleGraph.Walk.nil p [] hp
          (LatencyTemporalForest.ValidSteps.nil (a := b)) (fun _ h => by cases h),
          List.cons_ne_nil p [], hdep, rfl⟩
      | @cons b d c hadj₂ rest₂ =>
        obtain ⟨ps', hvalid', hne', hdep', hlast'⟩ :=
          ih (by simp) (ofInt p.2) heq
        refine ⟨p :: ps',
          LatencyTemporalForest.ValidSteps.cons hadj (SimpleGraph.Walk.cons hadj₂ rest₂)
            p ps' hp hvalid' ?_,
          List.cons_ne_nil p ps', hdep, ?_⟩
        · intro q hq
          cases ps' with
          | nil => exact (hne' rfl).elim
          | cons q' qs' =>
            simp only [List.head?_cons, Option.some.injEq] at hq
            subst hq
            exact ofInt_le_ofInt.mp hdep'
        · rw [List.getLast_cons hne']
          exact hlast'

private theorem walkLatEA_ne_bot_of_pos (F : LatencyTemporalForest V) {a b : V}
    (w : F.forest.toSimpleGraph.Walk a b) (hlen : 0 < w.length) (t : ExtInt) :
    walkLatEA F w t ≠ ⊥ := by
  induction w generalizing t with
  | nil => simp at hlen
  | @cons a b c hadj rest ih =>
    cases rest with
    | nil => exact latEdgeNext_ne_bot F a b t
    | cons hadj₂ rest₂ => exact ih (by simp) (latEdgeNext F a b t)

/-- `latEA F u v t` coincides with folding `latEdgeNext` along `F.forest.pathBetween hr`. -/
theorem latEA_eq_walkLatEA (F : LatencyTemporalForest V) {u v : V}
    (hr : F.forest.rootOf u = F.forest.rootOf v) (t : ExtInt) :
    latEA F u v t = walkLatEA F (F.forest.pathBetween hr) t := by
  by_cases huv : u = v
  · subst huv
    rw [latEA_self, F.forest.pathBetween_self]
    rfl
  · have hpos : 0 < (F.forest.pathBetween hr).length := by
      cases hpw : F.forest.pathBetween hr with
      | nil => exact (huv rfl).elim
      | cons _ _ => simp
    cases hw : walkLatEA F (F.forest.pathBetween hr) t using extInt_cases with
    | hbot => exact (walkLatEA_ne_bot_of_pos F _ hpos t hw).elim
    | htop =>
      rw [latEA_eq_top_iff F huv t]
      intro π
      by_contra hge
      have hdep : t ≤ ofInt π.departure := le_of_not_gt hge
      have hwalk : π.walk = F.forest.pathBetween hr :=
        F.forest.pathBetween_eq_of_isPath hr π.isPath
      have hval : F.ValidSteps (F.forest.pathBetween hr) π.steps := hwalk ▸ π.valid
      have hle := walkLatEA_le_of_validSteps F hval π.steps_ne_nil hdep
      rw [hw] at hle
      exact not_le_of_gt (ofInt_lt_top _) hle
    | hfin z =>
      rw [latEA_eq_ofInt_iff F huv t z]
      obtain ⟨ps, hvalid, hne, hdep, hlast⟩ :=
        exists_validSteps_of_walkLatEA_eq_ofInt F _ hpos t z hw
      refine ⟨⟨⟨F.forest.pathBetween hr, F.forest.pathBetween_isPath hr, huv, ps, hvalid⟩,
        hdep, hlast⟩, fun π hdepπ => ?_⟩
      have hwalk : π.walk = F.forest.pathBetween hr :=
        F.forest.pathBetween_eq_of_isPath hr π.isPath
      have hval : F.ValidSteps (F.forest.pathBetween hr) π.steps := hwalk ▸ π.valid
      have hle := walkLatEA_le_of_validSteps F hval π.steps_ne_nil hdepπ
      rw [hw] at hle
      exact ofInt_le_ofInt.mp hle

/-- Single upward edge step: `latEA F u p t = latEdgeNext F u p t` when `p(u) = p`. -/
theorem latEA_step_parent (F : LatencyTemporalForest V) {u p : V}
    (hp : F.forest.parent u = some p) (t : ExtInt) :
    latEA F u p t = latEdgeNext F u p t := by
  have hr : F.forest.rootOf u = F.forest.rootOf p := F.forest.rootOf_of_parent_some hp
  rw [latEA_eq_walkLatEA F hr t]
  have hsingle : F.forest.pathBetween hr =
      SimpleGraph.Walk.cons (F.forest.toSimpleGraph_adj_iff.mpr (Or.inl hp))
        SimpleGraph.Walk.nil := by
    symm
    refine F.forest.pathBetween_eq_of_isPath hr ?_
    exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (by simp [F.forest.parent_ne_self hp])
  rw [hsingle]; rfl

/-- Path-splitting identity for `latEA` (`main.tex:161-162`): if `w` lies on the unique path
between `u` and `v`, then `latEA F u v t = latEA F w v (latEA F u w t)`. -/
theorem latEA_split (F : LatencyTemporalForest V) {u v w : V}
    (hr : F.forest.rootOf u = F.forest.rootOf v) (hw : w ∈ (F.forest.pathBetween hr).support)
    (t : ExtInt) :
    latEA F u v t = latEA F w v (latEA F u w t) := by
  have hr₁ : F.forest.rootOf u = F.forest.rootOf w :=
    F.forest.reachable_iff_rootOf_eq.mp ⟨(F.forest.pathBetween hr).takeUntil w hw⟩
  have hr₂ : F.forest.rootOf w = F.forest.rootOf v :=
    F.forest.reachable_iff_rootOf_eq.mp ⟨(F.forest.pathBetween hr).dropUntil w hw⟩
  rw [latEA_eq_walkLatEA F hr t, latEA_eq_walkLatEA F hr₁ t, latEA_eq_walkLatEA F hr₂,
    ← walkLatEA_append, F.forest.pathBetween_append_of_mem_support hr hw]

/-- Path-splitting identity for `latLD` (`main.tex:161-162`): if `w` lies on the unique path
between `u` and `v`, then `latLD F u v t = latLD F u w (latLD F w v t)`. -/
theorem latLD_split (F : LatencyTemporalForest V) {u v w : V}
    (hr : F.forest.rootOf u = F.forest.rootOf v) (hw : w ∈ (F.forest.pathBetween hr).support)
    (t : ExtInt) :
    latLD F u v t = latLD F u w (latLD F w v t) := by
  have hw_rev : w ∈ (F.neg.forest.pathBetween hr.symm).support := by
    change w ∈ (F.forest.pathBetween hr.symm).support
    rw [← F.forest.pathBetween_reverse hr, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact hw
  rw [lat_lemma_LD_eq_minusEA, lat_lemma_LD_eq_minusEA, lat_lemma_LD_eq_minusEA,
    negExtInt_negExtInt, latEA_split F.neg hr.symm hw_rev (negExtInt t)]

/-- Splitting `latEA` at an ancestor `w` along an upward path `u → w → v`. -/
theorem latEA_split_ancestor (F : LatencyTemporalForest V) {u w v : V}
    (huw : F.forest.IsAncestor w u) (hwv : F.forest.IsAncestor v w) (t : ExtInt) :
    latEA F u v t = latEA F w v (latEA F u w t) := by
  have huv : F.forest.IsAncestor v u := F.forest.isAncestor_trans hwv huw
  have hr : F.forest.rootOf u = F.forest.rootOf v := (F.forest.rootOf_eq_of_isAncestor huv).symm
  refine latEA_split F hr ?_ t
  rw [F.forest.pathBetween_eq_walkUp huv, F.forest.mem_support_walkUp_iff]
  exact ⟨huw, hwv⟩

/-- Exact reachability characterization via `latEA` (for `u ≠ v`). -/
theorem latTemporalReachable_iff_latEA_le (F : LatencyTemporalForest V) {u v : V}
    (hne : u ≠ v) (t_d t_a : ExtInt) :
    LatencyTemporalReachable F u v t_d t_a ↔ latEA F u v t_d ≤ t_a ∧ latEA F u v t_d ≠ ⊤ := by
  unfold LatencyTemporalReachable
  simp only [hne, ↓reduceIte]
  constructor
  · rintro ⟨π, hdep, harr⟩
    have hle : latEA F u v t_d ≤ ofInt π.arrival := latEA_le_of_path F π hdep
    refine ⟨hle.trans harr, ?_⟩
    intro htop
    rw [htop] at hle
    exact not_le_of_gt (ofInt_lt_top π.arrival) hle
  · rintro ⟨hle, hntop⟩
    cases h : latEA F u v t_d using extInt_cases with
    | hbot => exact (latEA_ne_bot_of_ne F hne t_d h).elim
    | htop => exact (hntop h).elim
    | hfin a =>
      have hle' : ofInt a ≤ t_a := h ▸ hle
      rw [latEA_eq_ofInt_iff F hne t_d a] at h
      rcases h.1 with ⟨π, hdep, rfl⟩
      exact ⟨π, hdep, hle'⟩

/-- Exact reachability characterization via `latLD` (for `u ≠ v`). -/
theorem latTemporalReachable_iff_le_latLD (F : LatencyTemporalForest V) {u v : V}
    (hne : u ≠ v) (t_d t_a : ExtInt) :
    LatencyTemporalReachable F u v t_d t_a ↔ t_d ≤ latLD F u v t_a ∧ latLD F u v t_a ≠ ⊥ := by
  unfold LatencyTemporalReachable
  simp only [hne, ↓reduceIte]
  constructor
  · rintro ⟨π, hdep, harr⟩
    cases h : latLD F u v t_a using extInt_cases with
    | hbot =>
      rw [latLD_eq_bot_iff F hne t_a] at h
      exact (not_lt_of_ge harr (h π)).elim
    | htop => exact (latLD_ne_top_of_ne F hne t_a h).elim
    | hfin d =>
      rw [latLD_eq_ofInt_iff F hne t_a d] at h
      exact ⟨hdep.trans (ofInt_le_ofInt.mpr (h.2 π harr)), ofInt_ne_bot d⟩
  · rintro ⟨hle, hnbot⟩
    cases h : latLD F u v t_a using extInt_cases with
    | hbot => exact (hnbot h).elim
    | htop => exact (latLD_ne_top_of_ne F hne t_a h).elim
    | hfin d =>
      have hle' : t_d ≤ ofInt d := h ▸ hle
      rw [latLD_eq_ofInt_iff F hne t_a d] at h
      rcases h.1 with ⟨π, harr, rfl⟩
      exact ⟨π, hle', harr⟩

/-- Exact LCA reachability characterization for `LatencyTemporalForest` (for `u ≠ v`,
`main.tex:469` with the infinite-endpoint guards `EA ≠ +∞` and `LD ≠ -∞`). -/
theorem latTemporalReachable_iff_lca (F : LatencyTemporalForest V) {u v : V}
    (hne : u ≠ v) (t_d t_a : ExtInt) :
    LatencyTemporalReachable F u v t_d t_a ↔
      ∃ w, F.forest.lca u v = some w ∧
        latEA F u w t_d ≤ latLD F w v t_a ∧
        latEA F u w t_d ≠ ⊤ ∧ latLD F w v t_a ≠ ⊥ := by
  constructor
  · intro hreach
    have hreach' := hreach
    unfold LatencyTemporalReachable at hreach'
    simp only [hne, ↓reduceIte] at hreach'
    rcases hreach' with ⟨π, hdep, harr⟩
    have hr : F.forest.rootOf u = F.forest.rootOf v :=
      F.forest.reachable_iff_rootOf_eq.mp ⟨π.walk⟩
    cases hl : F.forest.lca u v with
    | none => exact ((F.forest.lca_eq_none_iff.mp hl) hr).elim
    | some w =>
      refine ⟨w, rfl, ?_⟩
      by_cases huw : u = w
      · subst huw
        rw [latEA_self]
        obtain ⟨hle, hnbot⟩ := (latTemporalReachable_iff_le_latLD F hne t_d t_a).mp hreach
        refine ⟨hle, ?_, hnbot⟩
        intro htop; subst htop
        have hlt := latLD_ne_top_of_ne F hne t_a
        exact hlt (top_unique hle)
      · by_cases hwv : w = v
        · subst hwv
          rw [latLD_self]
          obtain ⟨hle, hntop⟩ := (latTemporalReachable_iff_latEA_le F hne t_d t_a).mp hreach
          refine ⟨hle, hntop, ?_⟩
          intro hbot; subst hbot
          have hnb := latEA_ne_bot_of_ne F hne t_d
          exact hnb (bot_unique hle)
        · have hw_mem : w ∈ (F.forest.pathBetween hr).support :=
            F.forest.lca_mem_pathBetween_support hl hr
          have hwalk : π.walk = F.forest.pathBetween hr :=
            F.forest.pathBetween_eq_of_isPath hr π.isPath
          have hval : F.ValidSteps (F.forest.pathBetween hr) π.steps := hwalk ▸ π.valid
          rw [← F.forest.pathBetween_append_of_mem_support hr hw_mem] at hval
          obtain ⟨ps₁, ps₂, hcat, hv₁, hv₂, hjoin⟩ := hval.split_append
          have hne₁ : ps₁ ≠ [] := hv₁.nonempty_of_ne huw
          have hne₂ : ps₂ ≠ [] := hv₂.nonempty_of_ne hwv
          let π₁ : LatencyTemporalPath F u w :=
            ⟨_, F.forest.pathBetween_isPath _, huw, ps₁, hv₁⟩
          let π₂ : LatencyTemporalPath F w v :=
            ⟨_, F.forest.pathBetween_isPath _, hwv, ps₂, hv₂⟩
          have hdep₁ : t_d ≤ ofInt π₁.departure := by
            have : π.departure = π₁.departure := by
              unfold LatencyTemporalPath.departure
              simp [π₁, hcat, List.head_append_of_ne_nil hne₁]
            rwa [← this]
          have harr₂ : ofInt π₂.arrival ≤ t_a := by
            have : π.arrival = π₂.arrival := by
              unfold LatencyTemporalPath.arrival
              simp [π₂, hcat, List.getLast_append_of_ne_nil _ hne₂]
            rwa [← this]
          have hmid : π₁.arrival ≤ π₂.departure := by
            have hhd : ps₂.head? = some (ps₂.head hne₂) := List.head?_eq_some_head hne₂
            exact hjoin hne₁ (ps₂.head hne₂) hhd
          have hEA : latEA F u w t_d ≤ ofInt π₁.arrival := latEA_le_of_path F π₁ hdep₁
          have hLD : ofInt π₂.departure ≤ latLD F w v t_a := by
            have hr₂ : LatencyTemporalReachable F w v (ofInt π₂.departure) t_a := by
              unfold LatencyTemporalReachable; simp only [hwv, ↓reduceIte]
              exact ⟨π₂, le_rfl, harr₂⟩
            exact ((latTemporalReachable_iff_le_latLD F hwv _ _).mp hr₂).1
          exact (exists_ofInt_between_iff.mp
            ⟨π₁.arrival, hEA, (ofInt_le_ofInt.mpr hmid).trans hLD⟩)
  · rintro ⟨w, hl, hle, hntop, hnbot⟩
    have hr : F.forest.rootOf u = F.forest.rootOf v := by
      by_contra hne_r
      have hnone := F.forest.lca_eq_none_iff.mpr hne_r
      rw [hl] at hnone
      cases hnone
    by_cases huw : u = w
    · subst huw
      rw [latEA_self] at hle
      exact (latTemporalReachable_iff_le_latLD F hne t_d t_a).mpr ⟨hle, hnbot⟩
    · by_cases hwv : w = v
      · subst hwv
        rw [latLD_self] at hle
        exact (latTemporalReachable_iff_latEA_le F hne t_d t_a).mpr ⟨hle, hntop⟩
      · obtain ⟨m, hm₁, hm₂⟩ := exists_ofInt_between_iff.mpr ⟨hle, hntop, hnbot⟩
        have h1 : LatencyTemporalReachable F u w t_d (ofInt m) :=
          (latTemporalReachable_iff_latEA_le F huw t_d (ofInt m)).mpr ⟨hm₁, hntop⟩
        have h2 : LatencyTemporalReachable F w v (ofInt m) t_a :=
          (latTemporalReachable_iff_le_latLD F hwv (ofInt m) t_a).mpr ⟨hm₂, hnbot⟩
        unfold LatencyTemporalReachable at h1 h2 ⊢
        simp only [huw, hwv, hne, ↓reduceIte] at h1 h2 ⊢
        rcases h1 with ⟨π₁, hdep₁, harr₁⟩
        rcases h2 with ⟨π₂, hdep₂, harr₂⟩
        have hw_mem : w ∈ (F.forest.pathBetween hr).support :=
          F.forest.lca_mem_pathBetween_support hl hr
        have hv₁ : F.ValidSteps
            (F.forest.pathBetween (F.forest.reachable_iff_rootOf_eq.mp
              ⟨(F.forest.pathBetween hr).takeUntil w hw_mem⟩)) π₁.steps :=
          (F.forest.pathBetween_eq_of_isPath _ π₁.isPath) ▸ π₁.valid
        have hv₂ : F.ValidSteps
            (F.forest.pathBetween (F.forest.reachable_iff_rootOf_eq.mp
              ⟨(F.forest.pathBetween hr).dropUntil w hw_mem⟩)) π₂.steps :=
          (F.forest.pathBetween_eq_of_isPath _ π₂.isPath) ▸ π₂.valid
        have hv_app := hv₁.append hv₂ (fun hne₁ q hq => by
          have hqeq : q = π₂.steps.head π₂.steps_ne_nil := by
            rw [List.head?_eq_some_head π₂.steps_ne_nil] at hq
            exact (Option.some.inj hq).symm
          subst hqeq
          exact ofInt_le_ofInt.mp (harr₁.trans hdep₂))
        rw [F.forest.pathBetween_append_of_mem_support hr hw_mem] at hv_app
        let π : LatencyTemporalPath F u v :=
          ⟨F.forest.pathBetween hr, F.forest.pathBetween_isPath hr, hne,
            π₁.steps ++ π₂.steps, hv_app⟩
        refine ⟨π, ?_, ?_⟩
        · have : π.departure = π₁.departure := by
            unfold LatencyTemporalPath.departure
            simp [π, List.head_append_of_ne_nil π₁.steps_ne_nil]
          rwa [this]
        · have : π.arrival = π₂.arrival := by
            unfold LatencyTemporalPath.arrival
            simp [π, List.getLast_append_of_ne_nil _ π₂.steps_ne_nil]
          rwa [this]

/-- Monotone binary-search characterization of upward `latLD(u, v, t)` (`main.tex:460`):
when `v` is a proper ancestor of `u`, `latLD F u v t` is the maximum departure time `ℓ` of a
label `(ℓ, α) ∈ F.labels u` such that `latEA F u v (ofInt ℓ) ≤ t ∧ latEA F u v (ofInt ℓ) ≠ ⊤`
(or `⊥` if none exists). -/
theorem latLD_upward_eq_max_EA_le (F : LatencyTemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) :
    latLD F u v t =
      match (((F.labels u).image Prod.fst).filter (fun ℓ =>
          latEA F u v (ofInt ℓ) ≤ t ∧ latEA F u v (ofInt ℓ) ≠ ⊤)).max with
      | ⊥ => ⊥
      | (ℓ : ℤ) => ofInt ℓ := by
  classical
  obtain ⟨hanc_a, hanc_ne⟩ := F.forest.isProperAncestor_iff.mp hanc
  have hne : u ≠ v := Ne.symm hanc_ne
  obtain ⟨p, hp, _⟩ := F.forest.parent_some_of_isProperAncestor hanc
  have hdep_mem : ∀ π : LatencyTemporalPath F u v, π.departure ∈ (F.labels u).image Prod.fst := by
    intro π
    have hr : F.forest.rootOf u = F.forest.rootOf v :=
      (F.forest.rootOf_eq_of_isAncestor hanc_a).symm
    have hwalk : π.walk = F.forest.walkUp hanc_a := by
      rw [F.forest.pathBetween_eq_of_isPath hr π.isPath, F.forest.pathBetween_eq_walkUp hanc_a]
    have hval : F.ValidSteps (F.forest.walkUp hanc_a) π.steps := hwalk ▸ π.valid
    rw [F.forest.walkUp_of_ne hanc_a hne hp] at hval
    generalize hsteps : π.steps = s at hval
    cases hval with
    | cons _ _ q qs hq _ _ =>
      rw [F.edgeLabels_of_parent hp] at hq
      have hdep_q : π.departure = q.1 := by
        unfold LatencyTemporalPath.departure
        simp [hsteps]
      rw [hdep_q]
      exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
  cases hm : (((F.labels u).image Prod.fst).filter (fun ℓ =>
      latEA F u v (ofInt ℓ) ≤ t ∧ latEA F u v (ofInt ℓ) ≠ ⊤)).max with
  | bot =>
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at hm
    rw [latLD_eq_bot_iff F hne t]
    intro π
    by_contra hge
    have harr : ofInt π.arrival ≤ t := le_of_not_gt hge
    have hle_arr : latEA F u v (ofInt π.departure) ≤ ofInt π.arrival :=
      latEA_le_of_path F π le_rfl
    have hntop : latEA F u v (ofInt π.departure) ≠ ⊤ := by
      intro htop; rw [htop] at hle_arr
      exact not_le_of_gt (ofInt_lt_top π.arrival) hle_arr
    exact hm (hdep_mem π) ⟨hle_arr.trans harr, hntop⟩
  | coe d =>
    have hd := Finset.mem_of_max hm
    rw [Finset.mem_filter] at hd
    rw [latLD_eq_ofInt_iff F hne t d]
    constructor
    · cases hEA : latEA F u v (ofInt d) using extInt_cases with
      | hbot => exact (latEA_ne_bot_of_ne F hne (ofInt d) hEA).elim
      | htop => exact (hd.2.2 hEA).elim
      | hfin a =>
        have hEA_le : ofInt a ≤ t := hEA ▸ hd.2.1
        rw [latEA_eq_ofInt_iff F hne (ofInt d) a] at hEA
        rcases hEA.1 with ⟨π, hdep, rfl⟩
        have hle_d : π.departure ≤ d := by
          refine Finset.le_max_of_eq ?_ hm
          rw [Finset.mem_filter]
          have hπle : latEA F u v (ofInt π.departure) ≤ ofInt π.arrival :=
            latEA_le_of_path F π le_rfl
          refine ⟨hdep_mem π, hπle.trans hEA_le, ?_⟩
          intro htop; rw [htop] at hπle
          exact not_le_of_gt (ofInt_lt_top π.arrival) hπle
        have hge_d : d ≤ π.departure := ofInt_le_ofInt.mp hdep
        exact ⟨π, hEA_le, le_antisymm hle_d hge_d⟩
    · intro π harr
      refine Finset.le_max_of_eq ?_ hm
      rw [Finset.mem_filter]
      have hπle : latEA F u v (ofInt π.departure) ≤ ofInt π.arrival :=
        latEA_le_of_path F π le_rfl
      refine ⟨hdep_mem π, hπle.trans harr, ?_⟩
      intro htop; rw [htop] at hπle
      exact not_le_of_gt (ofInt_lt_top π.arrival) hπle

end LatencyQueries


end Papers.arxiv_2409_18750
