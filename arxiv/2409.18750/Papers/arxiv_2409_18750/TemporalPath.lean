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

public import Papers.arxiv_2409_18750.LatencyPath

/-!
# Latency-Free Temporal Forests, Paths, Queries, and Lemma 1

This module formalizes the latency-free temporal forest model of Section 2 of
*Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`), bridges it to
`LatencyTemporalForest` via the zero-latency embedding `TemporalForest.toLatency`, and establishes
Lemma 1, path-splitting identities, LCA reachability (with the
concrete `not_unguarded_reachability_lca` witness for `main.tex:469`), and the upward-LD binary
search characterization.
-/

public section

namespace Papers.arxiv_2409_18750

/-! ### Latency-Free Temporal Forests (Section 2) and Canonical Embedding -/

/-- A finite rooted latency-free temporal forest (`main.tex:125`): each edge `e_v = (v, p(v))`
is associated with a finite set `labels v ⊆ ℤ` of activation timestamps. -/
@[ext]
structure TemporalForest (V : Type*) [DecidableEq V] where
  /-- Underlying rooted forest. -/
  forest : RootedForest V
  /-- Finite set of integer time labels on edge `e_v = (v, p(v))`. -/
  labels : V → Finset ℤ
  /-- Roots and inactive vertices carry no parent-edge labels. -/
  labels_empty_of_root : ∀ v, forest.parent v = none → labels v = ∅

namespace TemporalForest

variable {V : Type*} [DecidableEq V]

/-- Total number of labels `M = ∑_{e ∈ E(F)} |λ(e)|`. -/
def totalLabels (F : TemporalForest V) : ℕ :=
  F.forest.verts.sum (fun v => (F.labels v).card)

theorem totalLabels_eq (F : TemporalForest V) :
    F.totalLabels = F.forest.verts.sum (fun v => (F.labels v).card) := by
  unfold totalLabels; rfl

/-- Maximum number of labels `L = max_{e ∈ E(F)} |λ(e)|` on any single edge. -/
def maxEdgeLabels (F : TemporalForest V) : ℕ :=
  F.forest.verts.sup (fun v => (F.labels v).card)

theorem maxEdgeLabels_eq (F : TemporalForest V) :
    F.maxEdgeLabels = F.forest.verts.sup (fun v => (F.labels v).card) := by
  unfold maxEdgeLabels; rfl

/-- Undirected edge label set on `{u, v}`. -/
def edgeLabels (F : TemporalForest V) (u v : V) : Finset ℤ :=
  if F.forest.parent u = some v then F.labels u
  else if F.forest.parent v = some u then F.labels v
  else ∅

theorem edgeLabels_of_parent (F : TemporalForest V) {u v : V}
    (h : F.forest.parent u = some v) : F.edgeLabels u v = F.labels u := by
  unfold edgeLabels; simp [h]

theorem edgeLabels_symm (F : TemporalForest V) (u v : V) :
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

/-- All labels occurring anywhere in `F`. -/
def allLabels (F : TemporalForest V) : Finset ℤ :=
  F.forest.verts.biUnion F.labels

/-- Negated temporal forest `-F` (`main.tex:164`): each label `ℓ` is replaced by `-ℓ`. -/
@[expose] def neg (F : TemporalForest V) : TemporalForest V where
  forest := F.forest
  labels v := (F.labels v).image (fun ℓ => -ℓ)
  labels_empty_of_root v hv := by simp [F.labels_empty_of_root v hv]

@[simp] theorem neg_forest (F : TemporalForest V) : F.neg.forest = F.forest := rfl

@[simp] theorem neg_labels (F : TemporalForest V) (v : V) :
    F.neg.labels v = (F.labels v).image (fun ℓ => -ℓ) := rfl

/-- Canonical zero-latency embedding of a `TemporalForest` into `LatencyTemporalForest`,
mapping each label `ℓ` to `(ℓ, ℓ)` (`main.tex:493`, footnote 6). -/
@[expose] def toLatency (F : TemporalForest V) : LatencyTemporalForest V where
  forest := F.forest
  labels v := (F.labels v).image (fun ℓ => (ℓ, ℓ))
  labels_empty_of_root v hv := by simp [F.labels_empty_of_root v hv]
  labels_valid v p hp := by
    rw [Finset.mem_image] at hp
    rcases hp with ⟨ℓ, _, rfl⟩
    exact le_rfl

theorem toLatency_neg (F : TemporalForest V) : F.neg.toLatency = F.toLatency.neg := by
  ext v p
  · rfl
  · rfl
  · simp only [toLatency, neg_labels, LatencyTemporalForest.neg_labels, Finset.mem_image]
    constructor
    · rintro ⟨ℓ, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨(k, k), ⟨k, hk, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨-k, ⟨k, hk, rfl⟩, rfl⟩

theorem toLatency_edgeLabels (F : TemporalForest V) (u v : V) :
    F.toLatency.edgeLabels u v = (F.edgeLabels u v).image (fun ℓ => (ℓ, ℓ)) := by
  unfold edgeLabels
  by_cases huv : F.forest.parent u = some v
  · simp only [huv, ↓reduceIte, F.toLatency.edgeLabels_of_parent huv]; rfl
  · by_cases hvu : F.forest.parent v = some u
    · simp only [huv, hvu, ↓reduceIte]
      rw [F.toLatency.edgeLabels_symm, F.toLatency.edgeLabels_of_parent hvu]; rfl
    · simp only [huv, hvu, ↓reduceIte, F.toLatency.edgeLabels_of_not_parent huv hvu,
        Finset.image_empty]

theorem toLatency_latEdgeNext (F : TemporalForest V) (u v : V) (t : ExtInt) :
    latEdgeNext F.toLatency u v t = extSucc (F.edgeLabels u v) t := by
  cases h : extSucc (F.edgeLabels u v) t using extInt_cases with
  | hbot => exact (extSucc_ne_bot _ t h).elim
  | htop =>
    rw [extSucc_eq_top_iff] at h
    rw [latEdgeNext_eq_top_iff]
    intro p hp
    rw [F.toLatency_edgeLabels, Finset.mem_image] at hp
    rcases hp with ⟨ℓ, hℓ, rfl⟩
    exact h ℓ hℓ
  | hfin a =>
    rw [extSucc_eq_ofInt_iff] at h
    rw [latEdgeNext_eq_ofInt_iff]
    refine ⟨⟨(a, a), ?_, h.2.1, rfl⟩, fun p hp hdep => ?_⟩
    · rw [F.toLatency_edgeLabels]
      exact Finset.mem_image.mpr ⟨a, h.1, rfl⟩
    · rw [F.toLatency_edgeLabels, Finset.mem_image] at hp
      rcases hp with ⟨ℓ, hℓ, rfl⟩
      exact h.2.2 ℓ hℓ hdep

/-- Valid non-decreasing timestamp sequence `ℓ_1 ≤ ... ≤ ℓ_k` along a walk `w` in `F`. -/
inductive ValidTimes (F : TemporalForest V) :
    ∀ {a b : V}, F.forest.toSimpleGraph.Walk a b → List ℤ → Prop
  | nil {a : V} : ValidTimes F SimpleGraph.Walk.nil []
  | cons {a b c : V} (hadj : F.forest.toSimpleGraph.Adj a b)
      (rest : F.forest.toSimpleGraph.Walk b c) (ℓ : ℤ) (ls : List ℤ)
      (hℓ : ℓ ∈ F.edgeLabels a b) (hrest : ValidTimes F rest ls)
      (hchain : ∀ ℓ', ls.head? = some ℓ' → ℓ ≤ ℓ') :
      ValidTimes F (SimpleGraph.Walk.cons hadj rest) (ℓ :: ls)

theorem ValidTimes.nonempty_of_ne {F : TemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ls : List ℤ} (h : ValidTimes F w ls) (hne : a ≠ b) :
    ls ≠ [] := by
  cases h with
  | nil => exact (hne rfl).elim
  | cons => exact List.cons_ne_nil _ _

theorem ValidTimes.mem_allLabels_head {F : TemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ls : List ℤ} (h : ValidTimes F w ls) (hne : ls ≠ []) :
    ls.head hne ∈ F.allLabels := by
  cases h with
  | nil => exact (hne rfl).elim
  | cons _ _ ℓ _ hℓ _ _ =>
    unfold allLabels
    rw [Finset.mem_biUnion]
    unfold edgeLabels at hℓ
    split_ifs at hℓ with h1 h2
    · exact ⟨_, F.forest.mem_of_parent_some h1, hℓ⟩
    · exact ⟨_, F.forest.mem_of_parent_some h2, hℓ⟩
    · simp at hℓ

theorem ValidTimes.mem_allLabels_last {F : TemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ls : List ℤ} (h : ValidTimes F w ls) (hne : ls ≠ []) :
    ls.getLast hne ∈ F.allLabels := by
  induction h with
  | nil => exact (hne rfl).elim
  | cons _ _ ℓ ls hℓ _ _ ih =>
    cases ls with
    | nil =>
      simp only [List.getLast_singleton]
      unfold allLabels
      rw [Finset.mem_biUnion]
      unfold edgeLabels at hℓ
      split_ifs at hℓ with h1 h2
      · exact ⟨_, F.forest.mem_of_parent_some h1, hℓ⟩
      · exact ⟨_, F.forest.mem_of_parent_some h2, hℓ⟩
      · simp at hℓ
    | cons ℓ' ls' =>
      rw [List.getLast_cons (List.cons_ne_nil ℓ' ls')]
      exact ih (List.cons_ne_nil ℓ' ls')

theorem ValidTimes.toLatency {F : TemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ls : List ℤ} (h : ValidTimes F w ls) :
    F.toLatency.ValidSteps w (ls.map (fun ℓ => (ℓ, ℓ))) := by
  induction h with
  | @nil u => exact LatencyTemporalForest.ValidSteps.nil (F := F.toLatency) (a := u)
  | @cons u v c hadj rest ℓ ls hℓ hrest hchain ih =>
    refine LatencyTemporalForest.ValidSteps.cons (F := F.toLatency) hadj rest (ℓ, ℓ)
      (ls.map (fun x => (x, x)))
      (by rw [F.toLatency_edgeLabels]; exact Finset.mem_image.mpr ⟨ℓ, hℓ, rfl⟩) ih ?_
    intro q hq
    cases ls with
    | nil => cases hq
    | cons ℓ' ls' =>
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hq
      subst hq
      exact hchain ℓ' rfl

theorem validTimes_of_toLatency {F : TemporalForest V} {a b : V}
    {w : F.forest.toSimpleGraph.Walk a b} {ps : List (ℤ × ℤ)}
    (h : F.toLatency.ValidSteps w ps) :
    F.ValidTimes w (ps.map Prod.fst) ∧ ∀ p ∈ ps, p.2 = p.1 := by
  induction w generalizing ps with
  | @nil u =>
    have hnil := h.eq_nil_of_nil
    subst hnil
    exact ⟨ValidTimes.nil (a := u), fun _ hp => by cases hp⟩
  | @cons u v c hadj rest ih =>
    obtain ⟨p, ps', rfl, hp, hrest, hchain⟩ := h.exists_of_cons
    rw [F.toLatency_edgeLabels, Finset.mem_image] at hp
    rcases hp with ⟨ℓ, hℓ, rfl⟩
    obtain ⟨hvt, heq⟩ := ih hrest
    refine ⟨ValidTimes.cons hadj rest ℓ (ps'.map Prod.fst) hℓ hvt ?_, ?_⟩
    · intro ℓ' hℓ'
      cases ps' with
      | nil => cases hℓ'
      | cons q qs =>
        simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hℓ'
        subst hℓ'
        exact hchain q rfl
    · intro q hq
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · rfl
      · exact heq q hq'

end TemporalForest

/-- A latency-free temporal path from `u` to `v` (`u ≠ v`, `main.tex:126`). -/
structure TemporalPath {V : Type*} [DecidableEq V] (F : TemporalForest V) (u v : V) where
  /-- Underlying simple path in `F.forest.toSimpleGraph`. -/
  walk : F.forest.toSimpleGraph.Walk u v
  /-- Simple-path witness. -/
  isPath : walk.IsPath
  /-- Distinct endpoints (`u ≠ v`). -/
  ne : u ≠ v
  /-- Non-decreasing edge timestamps `ℓ_1 ≤ ... ≤ ℓ_k`. -/
  times : List ℤ
  /-- Edge-membership and monotonicity witness. -/
  valid : F.ValidTimes walk times

namespace TemporalPath

variable {V : Type*} [DecidableEq V] {F : TemporalForest V} {u v : V}

theorem times_ne_nil (π : TemporalPath F u v) : π.times ≠ [] :=
  π.valid.nonempty_of_ne π.ne

/-- Departure time `departure(π) = ℓ_1` (`main.tex:127`). -/
def departure (π : TemporalPath F u v) : ℤ := π.times.head π.times_ne_nil

/-- Arrival time `arrival(π) = ℓ_k` (`main.tex:127`). -/
def arrival (π : TemporalPath F u v) : ℤ := π.times.getLast π.times_ne_nil

theorem departure_eq_head (π : TemporalPath F u v) :
    π.departure = π.times.head π.times_ne_nil := by unfold departure; rfl

theorem arrival_eq_getLast (π : TemporalPath F u v) :
    π.arrival = π.times.getLast π.times_ne_nil := by unfold arrival; rfl

theorem departure_mem (π : TemporalPath F u v) : π.departure ∈ F.allLabels :=
  π.valid.mem_allLabels_head π.times_ne_nil

theorem arrival_mem (π : TemporalPath F u v) : π.arrival ∈ F.allLabels :=
  π.valid.mem_allLabels_last π.times_ne_nil

/-- Embed a `TemporalPath F u v` into `LatencyTemporalPath F.toLatency u v`. -/
def toLatency (π : TemporalPath F u v) : LatencyTemporalPath F.toLatency u v where
  walk := π.walk
  isPath := π.isPath
  ne := π.ne
  steps := π.times.map (fun ℓ => (ℓ, ℓ))
  valid := π.valid.toLatency

@[simp] theorem toLatency_departure (π : TemporalPath F u v) :
    π.toLatency.departure = π.departure := by
  rw [LatencyTemporalPath.departure_eq_head]
  unfold departure toLatency
  simp [List.head_map]

@[simp] theorem toLatency_arrival (π : TemporalPath F u v) :
    π.toLatency.arrival = π.arrival := by
  rw [LatencyTemporalPath.arrival_eq_getLast]
  unfold arrival toLatency
  simp [List.getLast_map]

/-- Project a `LatencyTemporalPath F.toLatency u v` back to `TemporalPath F u v`. -/
def ofLatency (π : LatencyTemporalPath F.toLatency u v) : TemporalPath F u v where
  walk := π.walk
  isPath := π.isPath
  ne := π.ne
  times := π.steps.map Prod.fst
  valid := (TemporalForest.validTimes_of_toLatency π.valid).1

@[simp] theorem ofLatency_departure (π : LatencyTemporalPath F.toLatency u v) :
    (ofLatency π).departure = π.departure := by
  rw [LatencyTemporalPath.departure_eq_head]
  unfold departure ofLatency
  simp [List.head_map]

@[simp] theorem ofLatency_arrival (π : LatencyTemporalPath F.toLatency u v) :
    (ofLatency π).arrival = π.arrival := by
  rw [LatencyTemporalPath.arrival_eq_getLast]
  unfold arrival ofLatency
  have heq := (TemporalForest.validTimes_of_toLatency π.valid).2
    (π.steps.getLast π.steps_ne_nil) (List.getLast_mem π.steps_ne_nil)
  dsimp only
  rw [List.getLast_map, heq]

end TemporalPath

/-! ### Path-Based Queries on Latency-Free Temporal Forests (Section 2) -/

section LatencyFreeQueries

variable {V : Type*} [DecidableEq V]

/-- Earliest arrival time `EA(u, v, t)` in a latency-free `TemporalForest F` (`main.tex:130`). -/
noncomputable def EA (F : TemporalForest V) (u v : V) (t : ExtInt) : ExtInt := by
  classical
  exact if u = v then t
    else
      match (F.allLabels.filter (fun a =>
        ∃ π : TemporalPath F u v, t ≤ ofInt π.departure ∧ π.arrival = a)).min with
      | ⊤ => ⊤
      | (a : ℤ) => ofInt a

/-- Latest departure time `LD(u, v, t)` in a latency-free `TemporalForest F` (`main.tex:132`). -/
noncomputable def LD (F : TemporalForest V) (u v : V) (t : ExtInt) : ExtInt := by
  classical
  exact if u = v then t
    else
      match (F.allLabels.filter (fun d =>
        ∃ π : TemporalPath F u v, ofInt π.arrival ≤ t ∧ π.departure = d)).max with
      | ⊥ => ⊥
      | (d : ℤ) => ofInt d

/-- Temporal reachability in a latency-free `TemporalForest F` (`main.tex:141-142`). -/
def TemporalReachable (F : TemporalForest V) (u v : V) (t_d t_a : ExtInt) : Prop :=
  if u = v then t_d ≤ t_a
  else ∃ π : TemporalPath F u v, t_d ≤ ofInt π.departure ∧ ofInt π.arrival ≤ t_a

theorem EA_eq_latEA_toLatency (F : TemporalForest V) (u v : V) (t : ExtInt) :
    EA F u v t = latEA F.toLatency u v t := by
  classical
  by_cases huv : u = v
  · subst huv; simp [EA]
  · unfold EA
    simp only [huv, ↓reduceIte]
    cases h : (F.allLabels.filter (fun a =>
        ∃ π : TemporalPath F u v, t ≤ ofInt π.departure ∧ π.arrival = a)).min with
    | top =>
      rw [Finset.min_eq_top, Finset.filter_eq_empty_iff] at h
      symm
      rw [latEA_eq_top_iff F.toLatency huv t]
      intro π
      by_contra hge
      exact h (TemporalPath.ofLatency π).arrival_mem
        ⟨TemporalPath.ofLatency π, by simpa using le_of_not_gt hge, rfl⟩
    | coe a =>
      have ha := Finset.mem_of_min h
      rw [Finset.mem_filter] at ha
      symm
      rw [latEA_eq_ofInt_iff F.toLatency huv t a]
      refine ⟨?_, fun π hdep => ?_⟩
      · rcases ha.2 with ⟨π, hdep, rfl⟩
        exact ⟨π.toLatency, by simpa using hdep, by simp⟩
      · have hle := Finset.min_le_of_eq (Finset.mem_filter.mpr
          ⟨(TemporalPath.ofLatency π).arrival_mem, TemporalPath.ofLatency π,
            by simpa using hdep, rfl⟩) h
        simpa using hle

theorem LD_eq_latLD_toLatency (F : TemporalForest V) (u v : V) (t : ExtInt) :
    LD F u v t = latLD F.toLatency u v t := by
  classical
  by_cases huv : u = v
  · subst huv; simp [LD]
  · unfold LD
    simp only [huv, ↓reduceIte]
    cases h : (F.allLabels.filter (fun d =>
        ∃ π : TemporalPath F u v, ofInt π.arrival ≤ t ∧ π.departure = d)).max with
    | bot =>
      rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at h
      symm
      rw [latLD_eq_bot_iff F.toLatency huv t]
      intro π
      by_contra hge
      exact h (TemporalPath.ofLatency π).departure_mem
        ⟨TemporalPath.ofLatency π, by simpa using le_of_not_gt hge, rfl⟩
    | coe d =>
      have hd := Finset.mem_of_max h
      rw [Finset.mem_filter] at hd
      symm
      rw [latLD_eq_ofInt_iff F.toLatency huv t d]
      refine ⟨?_, fun π harr => ?_⟩
      · rcases hd.2 with ⟨π, harr, rfl⟩
        exact ⟨π.toLatency, by simpa using harr, by simp⟩
      · have hle := Finset.le_max_of_eq (Finset.mem_filter.mpr
          ⟨(TemporalPath.ofLatency π).departure_mem, TemporalPath.ofLatency π,
            by simpa using harr, rfl⟩) h
        simpa using hle

theorem temporalReachable_iff_toLatency (F : TemporalForest V) (u v : V) (t_d t_a : ExtInt) :
    TemporalReachable F u v t_d t_a ↔ LatencyTemporalReachable F.toLatency u v t_d t_a := by
  unfold TemporalReachable
  rw [latencyTemporalReachable_iff]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    constructor
    · rintro ⟨π, hdep, harr⟩
      exact ⟨π.toLatency, by simpa using hdep, by simpa using harr⟩
    · rintro ⟨π, hdep, harr⟩
      exact ⟨TemporalPath.ofLatency π, by simpa using hdep, by simpa using harr⟩

@[simp] theorem EA_self (F : TemporalForest V) (u : V) (t : ExtInt) : EA F u u t = t := by
  rw [EA_eq_latEA_toLatency, latEA_self]

@[simp] theorem LD_self (F : TemporalForest V) (u : V) (t : ExtInt) : LD F u u t = t := by
  rw [LD_eq_latLD_toLatency, latLD_self]

@[simp] theorem EA_top (F : TemporalForest V) (u v : V) : EA F u v ⊤ = ⊤ := by
  rw [EA_eq_latEA_toLatency, latEA_top]

@[simp] theorem LD_bot (F : TemporalForest V) (u v : V) : LD F u v ⊥ = ⊥ := by
  rw [LD_eq_latLD_toLatency, latLD_bot]

theorem EA_mono_time (F : TemporalForest V) (u v : V) : Monotone (EA F u v) := by
  intro t₁ t₂ hle
  rw [EA_eq_latEA_toLatency, EA_eq_latEA_toLatency]
  exact latEA_mono_time F.toLatency u v hle

theorem LD_mono_time (F : TemporalForest V) (u v : V) : Monotone (LD F u v) := by
  intro t₁ t₂ hle
  rw [LD_eq_latLD_toLatency, LD_eq_latLD_toLatency]
  exact latLD_mono_time F.toLatency u v hle

theorem EA_step_parent (F : TemporalForest V) {u p : V} (hp : F.forest.parent u = some p)
    (t : ExtInt) : EA F u p t = extSucc (F.labels u) t := by
  rw [EA_eq_latEA_toLatency, latEA_step_parent F.toLatency hp t, F.toLatency_latEdgeNext,
    F.edgeLabels_of_parent hp]

/-- Path-splitting identity for `EA` (`main.tex:161-162`). -/
theorem EA_split (F : TemporalForest V) {u v w : V}
    (hr : F.forest.rootOf u = F.forest.rootOf v) (hw : w ∈ (F.forest.pathBetween hr).support)
    (t : ExtInt) : EA F u v t = EA F w v (EA F u w t) := by
  simp only [EA_eq_latEA_toLatency]
  exact latEA_split F.toLatency hr hw t

/-- Path-splitting identity for `LD` (`main.tex:161-162`). -/
theorem LD_split (F : TemporalForest V) {u v w : V}
    (hr : F.forest.rootOf u = F.forest.rootOf v) (hw : w ∈ (F.forest.pathBetween hr).support)
    (t : ExtInt) : LD F u v t = LD F u w (LD F w v t) := by
  simp only [LD_eq_latLD_toLatency]
  exact latLD_split F.toLatency hr hw t

/-- Splitting `EA` along an ancestor chain `u → w → v`. -/
theorem EA_split_ancestor (F : TemporalForest V) {u w v : V}
    (huw : F.forest.IsAncestor w u) (hwv : F.forest.IsAncestor v w) (t : ExtInt) :
    EA F u v t = EA F w v (EA F u w t) := by
  simp only [EA_eq_latEA_toLatency]
  exact latEA_split_ancestor F.toLatency huw hwv t

/-- **Lemma 1 (`\label{lemma:LD_eq_minusLA}`, `main.tex:165-167`)**:
The value of `LD(u, v, t)` in `F` coincides with `-EA(v, u, -t)` in `-F`. -/
theorem lemma_LD_eq_minusEA (F : TemporalForest V) (u v : V) (t : ExtInt) :
    LD F u v t = negExtInt (EA F.neg v u (negExtInt t)) := by
  rw [LD_eq_latLD_toLatency, EA_eq_latEA_toLatency, F.toLatency_neg]
  exact lat_lemma_LD_eq_minusEA F.toLatency u v t

/-- Exact LCA reachability criterion for latency-free `TemporalForest` (`main.tex:469`, guarded
against the `t_d = -∞, w = u` and `t_a = +∞, w = v` infinite-endpoint edge cases). -/
theorem temporalReachable_iff_lca (F : TemporalForest V) {u v : V} (hne : u ≠ v)
    (t_d t_a : ExtInt) :
    TemporalReachable F u v t_d t_a ↔
      ∃ w, F.forest.lca u v = some w ∧
        EA F u w t_d ≤ LD F w v t_a ∧ EA F u w t_d ≠ ⊤ ∧ LD F w v t_a ≠ ⊥ := by
  rw [temporalReachable_iff_toLatency, latTemporalReachable_iff_lca F.toLatency hne t_d t_a]
  simp only [EA_eq_latEA_toLatency, LD_eq_latLD_toLatency]
  rfl

/-- Concrete witness showing that the unguarded LCA inequality `EA(u, w, t_d) ≤ LD(w, v, t_a)`
in `main.tex:469` does not suffice at `t_d = -∞` when `w = lca(u, v) = u`: on a 2-vertex tree
with root `0`, child `1`, and edge label `{5}`, `EA(0, 0, -∞) = -∞ ≤ -∞ = LD(0, 1, 0)` holds
even though no temporal path from `0` to `1` arrives at or before `0`. -/
theorem not_unguarded_reachability_lca :
    ∃ (F : TemporalForest (Fin 2)) (u v w : Fin 2) (t_d t_a : ExtInt),
      u ∈ F.forest.verts ∧ v ∈ F.forest.verts ∧ u ≠ v ∧ t_d ≤ t_a ∧
      F.forest.lca u v = some w ∧
      EA F u w t_d ≤ LD F w v t_a ∧
      ¬ TemporalReachable F u v t_d t_a := by
  let rf : RootedForest (Fin 2) :=
    { verts := Finset.univ
      parent := fun x => if x = 1 then some 0 else none
      parent_of_notMem := fun x hx => (hx (Finset.mem_univ x)).elim
      parent_mem := fun _ => Finset.mem_univ _
      acyclic := by
        refine InvImage.wf (fun x : Fin 2 => x.val) Nat.lt_wfRel.wf |>.mono ?_
        intro p x h
        by_cases hx : x = 1
        · subst hx
          simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          change (0 : ℕ) < 1
          omega
        · simp [hx] at h }
  let F : TemporalForest (Fin 2) :=
    { forest := rf
      labels := fun x => if x = 1 then {5} else ∅
      labels_empty_of_root := fun x hx => by
        by_cases h1 : x = 1
        · subst h1; simp [rf] at hx
        · simp [h1] }
  refine ⟨F, 0, 1, 0, ⊥, ofInt 0, Finset.mem_univ 0, Finset.mem_univ 1, by decide, bot_le,
    ?_, ?_, ?_⟩
  · refine F.forest.lca_eq_some_iff.mpr ⟨F.forest.isAncestor_refl 0, ?_, fun z hz _ => hz⟩
    exact F.forest.isAncestor_of_parent_some (show rf.parent 1 = some 0 by decide)
  · rw [EA_self]; exact bot_le
  · rw [temporalReachable_iff_lca F (by decide)]
    rintro ⟨w, hl, _, _, hnbot⟩
    have hw : w = 0 := by
      have hl0 : F.forest.lca 0 1 = some 0 :=
        F.forest.lca_eq_some_iff.mpr ⟨F.forest.isAncestor_refl 0,
          F.forest.isAncestor_of_parent_some (show rf.parent 1 = some 0 by decide),
          fun z hz _ => hz⟩
      exact Option.some.inj (hl.symm.trans hl0)
    subst hw
    apply hnbot
    rw [LD_eq_latLD_toLatency, latLD_eq_bot_iff F.toLatency (by decide)]
    intro π
    have h01 : F.forest.rootOf 0 = F.forest.rootOf 1 :=
      (F.forest.rootOf_of_parent_some (show rf.parent 1 = some 0 by decide)).symm
    have hwalk : π.walk = F.forest.pathBetween h01 :=
      F.forest.pathBetween_eq_of_isPath h01 π.isPath
    have hp10 : rf.parent 1 = some 0 := by decide
    have hpb : F.forest.pathBetween h01 =
        SimpleGraph.Walk.cons (F.forest.toSimpleGraph_adj_iff.mpr (Or.inr hp10))
          SimpleGraph.Walk.nil := by
      symm
      exact F.forest.pathBetween_eq_of_isPath h01
        (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp))
    have hval : F.toLatency.ValidSteps
        (SimpleGraph.Walk.cons (F.forest.toSimpleGraph_adj_iff.mpr (Or.inr hp10))
          SimpleGraph.Walk.nil) π.steps := (hwalk.trans hpb) ▸ π.valid
    generalize hsteps : π.steps = s at hval
    cases hval with
    | cons _ _ p ps hp hrest _ =>
      cases hrest
      have hpe : p ∈ (F.labels 1).image (fun ℓ => (ℓ, ℓ)) := by
        rw [F.toLatency_edgeLabels, F.edgeLabels_symm, F.edgeLabels_of_parent hp10] at hp
        exact hp
      have hp5 : p = (5, 5) := by simpa [F] using hpe
      have harr : π.arrival = 5 := by
        rw [LatencyTemporalPath.arrival_eq_getLast]
        simp [hsteps, hp5]
      rw [harr]
      exact ofInt_lt_ofInt.mpr (by omega)

/-- Monotone binary-search characterization of upward `LD(u, v, t)` (`main.tex:460`):
when `v` is a proper ancestor of `u`, `LD F u v t` is the largest label `ℓ ∈ F.labels u` such
that `EA F u v (ofInt ℓ) ≤ t ∧ EA F u v (ofInt ℓ) ≠ ⊤` (or `⊥` if none exists). -/
theorem LD_upward_eq_max_EA_le (F : TemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) :
    LD F u v t =
      match ((F.labels u).filter (fun ℓ =>
          EA F u v (ofInt ℓ) ≤ t ∧ EA F u v (ofInt ℓ) ≠ ⊤)).max with
      | ⊥ => ⊥
      | (ℓ : ℤ) => ofInt ℓ := by
  classical
  rw [LD_eq_latLD_toLatency, latLD_upward_eq_max_EA_le F.toLatency hanc t]
  have himg : (F.toLatency.labels u).image Prod.fst = F.labels u := by
    ext ℓ; simp [TemporalForest.toLatency]
  have hset :
      @Finset.filter ℤ (fun ℓ => latEA F.toLatency u v (ofInt ℓ) ≤ t ∧
        latEA F.toLatency u v (ofInt ℓ) ≠ ⊤) _ ((F.toLatency.labels u).image Prod.fst) =
      @Finset.filter ℤ (fun ℓ => EA F u v (ofInt ℓ) ≤ t ∧ EA F u v (ofInt ℓ) ≠ ⊤) _
        (F.labels u) := by
    ext ℓ
    simp only [Finset.mem_filter, himg, EA_eq_latEA_toLatency]
  congr 1
  exact congrArg Finset.max hset

end LatencyFreeQueries

end Papers.arxiv_2409_18750


