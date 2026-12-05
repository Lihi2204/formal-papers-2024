module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.PursuitGame
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2409_16279.Defs

/-!
# Shortest-Path Guarding, 5-Cop Windows, and Multi-Round Sync Combinators

Formalisation of the shortest-path retraction, five-cop guarding window, crossing-guarding
observations and corollaries, multi-round synchronization combinator, and pin-subgraph cop-number
reduction for Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, and Karthik Murali,
*On 1-Planar Graphs with Bounded Cop-Number* (`arXiv:2409.16279`), proved under standard Lean
axioms on canonical `SimpleGraph`, `SimpleGraph.dist`, `Digraph.CopCapturesFrom`, and
`SimpleGraph.fastCopNumber` carriers.

## Main declarations

- Shortest paths and Aigner–Fromme retraction:
  `IsShortestPath`, `exists_isShortestPath`, `retractIdx`, `retractVert`,
  `isShortestPath_dist_getVert`, `retractIdx_getVert`, `retractVert_getVert`,
  `retractIdx_adj_step`, `retractVert_step_legal`, `obs_dist_retract_le_dist`,
  `obs_graph_dist_retract_le_dist`.
- Five-cop path guard window:
  `windowIdx`, `pathWindowPos`, `pathWindowPos_primary`, `pathWindowPos_step_legal`,
  `mem_range_pathWindowPos_of_dist_le_two`, `primary_captures_of_mem_support`.
- Guarding predicates, crossing observations, and five-cop guarding lemmas:
  `CapturesImmediately`, `robberReachable_one_iff`, `copCapturesFrom_of_capturesImmediately`,
  `obs_guarding_crossing_point`, `obs_guarding_crossing_point_capture`,
  `lemma_five_cops_guard_path_vertex`, `lemma_five_cops_guard_path_crossing`,
  `lemma_five_cops_guard_path_next_invariant`, `cor_five_cops_guard_xCrossingFree_path`,
  `cor_stationary_cops_on_shortest_path`, `cor_five_cops_guard_path_with_endpoints`.
- Multi-round synchronization and pin-subgraph reduction:
  `CopTarget`, `CopTarget.desiredPos`, `CopTarget.IsSynced`, `CopTarget.ValidOnStep`,
  `CopTarget.ValidOn`, `copCapturesFrom_sync_team_step`, `copCapturesFrom_sync_team`,
  `fastCopNumber_le_add_of_pin_subgraph`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16279

open Function Relation Set SimpleGraph

/-! ### 1. Shortest Paths and Aigner–Fromme Retraction -/

section ShortestPathRetraction

variable {V : Type*}

/-- A walk `p : H.Walk u v` is a **shortest path** in `H` if it is a simple path whose length is
minimal among all walks in `H` from `u` to `v`. -/
def IsShortestPath (H : SimpleGraph V) {u v : V} (p : H.Walk u v) : Prop :=
  p.IsPath ∧ ∀ (q : H.Walk u v), p.length ≤ q.length

theorem isShortestPath_def (H : SimpleGraph V) {u v : V} (p : H.Walk u v) :
    IsShortestPath H p = (p.IsPath ∧ ∀ (q : H.Walk u v), p.length ≤ q.length) := rfl

@[simp, grind =]
theorem isShortestPath_iff {H : SimpleGraph V} {u v : V} {p : H.Walk u v} :
    IsShortestPath H p ↔ p.IsPath ∧ ∀ (q : H.Walk u v), p.length ≤ q.length := Iff.rfl

/-- Every shortest path has length equal to the graph distance between its endpoints. -/
theorem IsShortestPath.length_eq_dist {H : SimpleGraph V} {u v : V} {p : H.Walk u v}
    (hp : IsShortestPath H p) : p.length = H.dist u v := by
  refine le_antisymm ?_ (H.dist_le p)
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact hq ▸ hp.2 q

/-- A walk is a shortest path if and only if its length equals the graph distance between its
endpoints. -/
theorem isShortestPath_iff_length_eq_dist {H : SimpleGraph V} {u v : V} {p : H.Walk u v} :
    IsShortestPath H p ↔ p.length = H.dist u v :=
  ⟨IsShortestPath.length_eq_dist,
    fun h ↦ ⟨p.isPath_of_length_eq_dist h, fun q ↦ h ▸ H.dist_le q⟩⟩

/-- Every pair of reachable vertices in a simple graph is joined by a shortest path. -/
theorem exists_isShortestPath {H : SimpleGraph V} {u v : V} (h : H.Reachable u v) :
    ∃ p : H.Walk u v, IsShortestPath H p := by
  obtain ⟨p, hpath, hlen⟩ := h.exists_path_of_dist
  exact ⟨p, hpath, fun q ↦ hlen.symm ▸ H.dist_le q⟩

/-- The Aigner–Fromme retraction index of a vertex `r` onto a walk `p : H.Walk u v`, clamped at
`p.length`. -/
noncomputable def retractIdx {u v : V} (H : SimpleGraph V) (p : H.Walk u v) (r : V) : ℕ :=
  min p.length (H.dist u r)

theorem retractIdx_def {u v : V} (H : SimpleGraph V) (p : H.Walk u v) (r : V) :
    retractIdx H p r = min p.length (H.dist u r) := rfl

/-- The retraction index never exceeds the length of `p`. -/
theorem retractIdx_le_length {u v : V} (H : SimpleGraph V) (p : H.Walk u v) (r : V) :
    retractIdx H p r ≤ p.length :=
  Nat.min_le_left _ _

/-- The Aigner–Fromme retraction vertex of `r` onto a walk `p : H.Walk u v`. -/
noncomputable def retractVert {u v : V} (H : SimpleGraph V) (p : H.Walk u v) (r : V) : V :=
  p.getVert (retractIdx H p r)

theorem retractVert_def {u v : V} (H : SimpleGraph V) (p : H.Walk u v) (r : V) :
    retractVert H p r = p.getVert (retractIdx H p r) := rfl

/-- The retraction vertex of any vertex always lies on the support of `p`. -/
theorem retractVert_mem_support {u v : V} (H : SimpleGraph V) (p : H.Walk u v) (r : V) :
    retractVert H p r ∈ p.support :=
  p.getVert_mem_support _

/-- Along a shortest path `p : H.Walk u v`, the `i`-th vertex lies at exact distance `i` from `u`
for every `i ≤ p.length`. -/
theorem isShortestPath_dist_getVert {H : SimpleGraph V} {u v : V} {p : H.Walk u v}
    (hp : IsShortestPath H p) {i : ℕ} (hi : i ≤ p.length) :
    H.dist u (p.getVert i) = i := by
  have hle : H.dist u (p.getVert i) ≤ i := by
    have htake : (p.take i).length = i := by
      rw [Walk.take_length, inf_eq_left.mpr hi]
    exact (H.dist_le (p.take i)).trans_eq htake
  refine le_antisymm hle ?_
  obtain ⟨q, hq⟩ := (p.take i).reachable.exists_walk_length_eq_dist
  have hcomp : p.length ≤ (q.append (p.drop i)).length := hp.2 (q.append (p.drop i))
  rw [Walk.length_append, Walk.drop_length, hq] at hcomp
  omega

/-- Retracting the `i`-th vertex of a shortest path recovers the index `i`. -/
theorem retractIdx_getVert {H : SimpleGraph V} {u v : V} {p : H.Walk u v}
    (hp : IsShortestPath H p) {i : ℕ} (hi : i ≤ p.length) :
    retractIdx H p (p.getVert i) = i := by
  rw [retractIdx_def, isShortestPath_dist_getVert hp hi, Nat.min_eq_right hi]

/-- Retraction onto a shortest path fixes every vertex of the path. -/
theorem retractVert_getVert {H : SimpleGraph V} {u v : V} {p : H.Walk u v}
    (hp : IsShortestPath H p) {i : ℕ} (hi : i ≤ p.length) :
    retractVert H p (p.getVert i) = p.getVert i := by
  rw [retractVert_def, retractIdx_getVert hp hi]

/-- Adjacent vertices in the same connected component as `u` have retraction indices differing by
at most `1`. -/
theorem retractIdx_adj_step {H : SimpleGraph V} {u v : V} {p : H.Walk u v} {r₁ r₂ : V}
    (hreach : H.Reachable u r₁) (hadj : H.Adj r₁ r₂) :
    retractIdx H p r₁ ≤ retractIdx H p r₂ + 1 ∧ retractIdx H p r₂ ≤ retractIdx H p r₁ + 1 := by
  have h1 : H.dist u r₂ ≤ H.dist u r₁ + 1 := by
    simpa [H.dist_eq_one_iff_adj.mpr hadj] using hreach.dist_triangle_left r₂
  have h2 : H.dist u r₁ ≤ H.dist u r₂ + 1 := by
    have hreach₂ : H.Reachable u r₂ := hreach.trans hadj.reachable
    simpa [H.dist_eq_one_iff_adj.mpr hadj.symm] using hreach₂.dist_triangle_left r₁
  simp only [retractIdx_def]
  omega

private lemma getVert_step_legal {H : SimpleGraph V} {u v : V} (p : H.Walk u v) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (hstep : i ≤ j + 1 ∧ j ≤ i + 1) :
    p.getVert j = p.getVert i ∨ H.Adj (p.getVert i) (p.getVert j) := by
  by_cases heq : j = i
  · exact .inl (heq ▸ rfl)
  · by_cases hlt : i < j
    · have hj_eq : j = i + 1 := by omega
      subst hj_eq
      exact .inr (p.adj_getVert_succ (by omega))
    · have hi_eq : i = j + 1 := by omega
      subst hi_eq
      exact .inr (p.adj_getVert_succ (by omega)).symm

/-- Adjacent vertices in the same connected component as `u` retract to equal or adjacent vertices
along `p`. -/
theorem retractVert_step_legal {H : SimpleGraph V} {u v : V} {p : H.Walk u v} {r₁ r₂ : V}
    (hreach : H.Reachable u r₁) (hadj : H.Adj r₁ r₂) :
    retractVert H p r₂ = retractVert H p r₁ ∨
      H.Adj (retractVert H p r₁) (retractVert H p r₂) :=
  getVert_step_legal p (retractIdx_le_length H p r₁) (retractIdx_le_length H p r₂)
    (retractIdx_adj_step hreach hadj)

/-- Index-level Aigner–Fromme contraction bound: the index distance between `retractIdx H p r`
and `i` never exceeds `H.dist r (p.getVert i)`. -/
theorem obs_dist_retract_le_dist {H : SimpleGraph V} {u v : V} {p : H.Walk u v}
    (hp : IsShortestPath H p) {r : V} (hr : H.Reachable u r) {i : ℕ} (hi : i ≤ p.length) :
    Int.natAbs ((retractIdx H p r : ℤ) - (i : ℤ)) ≤ H.dist r (p.getVert i) := by
  have hdi : H.dist u (p.getVert i) = i := isShortestPath_dist_getVert hp hi
  have htri₁ : i ≤ H.dist u r + H.dist r (p.getVert i) := calc
    i = H.dist u (p.getVert i) := hdi.symm
    _ ≤ H.dist u r + H.dist r (p.getVert i) := hr.dist_triangle_left (p.getVert i)
  have htri₂ : H.dist u r ≤ i + H.dist r (p.getVert i) := calc
    H.dist u r ≤ H.dist u (p.getVert i) + H.dist (p.getVert i) r :=
      (p.take i).reachable.dist_triangle_left r
    _ = i + H.dist r (p.getVert i) := by rw [hdi, H.dist_comm]
  simp only [retractIdx_def]
  omega

private lemma dist_getVert_add_le {H : SimpleGraph V} {u v : V} (p : H.Walk u v) {a k : ℕ}
    (h : a + k ≤ p.length) : H.dist (p.getVert a) (p.getVert (a + k)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadj : H.Adj (p.getVert (a + k)) (p.getVert (a + k + 1)) := p.adj_getVert_succ (by omega)
    calc H.dist (p.getVert a) (p.getVert (a + (k + 1)))
        = H.dist (p.getVert a) (p.getVert (a + k + 1)) := by rw [Nat.add_assoc]
      _ ≤ H.dist (p.getVert a) (p.getVert (a + k)) +
            H.dist (p.getVert (a + k)) (p.getVert (a + k + 1)) :=
          hadj.reachable.dist_triangle_right _
      _ ≤ k + 1 := by
          rw [H.dist_eq_one_iff_adj.mpr hadj]
          exact Nat.add_le_add_right (ih (by omega)) 1

private lemma dist_getVert_le_natAbs {H : SimpleGraph V} {u v : V} (p : H.Walk u v) {a b : ℕ}
    (ha : a ≤ p.length) (hb : b ≤ p.length) :
    H.dist (p.getVert a) (p.getVert b) ≤ Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  rcases le_total a b with hab | hba
  · have hsum : a + (b - a) = b := Nat.add_sub_of_le hab
    have hle := dist_getVert_add_le p (a := a) (k := b - a) (by omega)
    rw [hsum] at hle
    exact hle.trans (by omega)
  · have hsum : b + (a - b) = a := Nat.add_sub_of_le hba
    have hle := dist_getVert_add_le p (a := b) (k := a - b) (by omega)
    rw [hsum, H.dist_comm] at hle
    exact hle.trans (by omega)

/-- Graph-distance Aigner–Fromme contraction bound: the distance from the retracted vertex
`retractVert H p r` to any vertex `p.getVert i` on a shortest path `p` never exceeds the
distance from `r` to `p.getVert i`. -/
theorem obs_graph_dist_retract_le_dist {H : SimpleGraph V} {u v : V} {p : H.Walk u v}
    (hp : IsShortestPath H p) {r : V} (hr : H.Reachable u r) {i : ℕ} (hi : i ≤ p.length) :
    H.dist (retractVert H p r) (p.getVert i) ≤ H.dist r (p.getVert i) :=
  (dist_getVert_le_natAbs p (retractIdx_le_length H p r) hi).trans
    (obs_dist_retract_le_dist hp hr hi)

end ShortestPathRetraction

/-! ### 2. Five-Cop Path Guard Window -/

section PathWindow

variable {V : Type*}

/-- Clamped path index for the `j`-th cop of a five-cop window centered at index `t` along a path
of length `len`, covering offsets `-2, -1, 0, +1, +2` clamped to `[0, len]`. -/
def windowIdx (len t : ℕ) (j : Fin 5) : ℕ :=
  match j.val with
  | 0 => min len (t - 2)
  | 1 => min len (t - 1)
  | 2 => min len t
  | 3 => min len (t + 1)
  | _ => min len (t + 2)

@[simp] theorem windowIdx_zero (len t : ℕ) :
    windowIdx len t 0 = min len (t - 2) := rfl
@[simp] theorem windowIdx_one (len t : ℕ) :
    windowIdx len t 1 = min len (t - 1) := rfl
@[simp] theorem windowIdx_two (len t : ℕ) :
    windowIdx len t 2 = min len t := rfl
@[simp] theorem windowIdx_three (len t : ℕ) :
    windowIdx len t 3 = min len (t + 1) := rfl
@[simp] theorem windowIdx_four (len t : ℕ) :
    windowIdx len t 4 = min len (t + 2) := rfl

/-- Every window index is bounded above by the path length. -/
theorem windowIdx_le (len t : ℕ) (j : Fin 5) : windowIdx len t j ≤ len := by
  fin_cases j <;> simp [windowIdx]

/-- Changing the window center by at most `1` changes every cop's window index by at most `1`. -/
theorem windowIdx_step (len : ℕ) {t₁ t₂ : ℕ} (hstep : t₁ ≤ t₂ + 1 ∧ t₂ ≤ t₁ + 1) (j : Fin 5) :
    windowIdx len t₁ j ≤ windowIdx len t₂ j + 1 ∧
      windowIdx len t₂ j ≤ windowIdx len t₁ j + 1 := by
  fin_cases j <;> simp only [windowIdx] <;> omega

/-- Vertex positions of the five cops forming the guard window centered at index `t` on `p`. -/
def pathWindowPos {H : SimpleGraph V} {u v : V} (p : H.Walk u v) (t : ℕ) (j : Fin 5) : V :=
  p.getVert (windowIdx p.length t j)

theorem pathWindowPos_def {H : SimpleGraph V} {u v : V} (p : H.Walk u v) (t : ℕ) (j : Fin 5) :
    pathWindowPos p t j = p.getVert (windowIdx p.length t j) := rfl

/-- Every cop in the five-cop guard window occupies a vertex on `p`. -/
theorem pathWindowPos_mem_support {H : SimpleGraph V} {u v : V} (p : H.Walk u v) (t : ℕ)
    (j : Fin 5) : pathWindowPos p t j ∈ p.support :=
  p.getVert_mem_support _

/-- The central cop (index `2`) of the five-cop window sits at `p.getVert t` whenever
`t ≤ p.length`. -/
theorem pathWindowPos_primary {H : SimpleGraph V} {u v : V} (p : H.Walk u v) {t : ℕ}
    (ht : t ≤ p.length) :
    pathWindowPos p t ⟨2, by decide⟩ = p.getVert t := by
  change p.getVert (min p.length t) = p.getVert t
  rw [Nat.min_eq_right ht]

/-- Shifting the window center by at most `1` induces a legal single-step move in `H` for every
cop in the five-cop window. -/
theorem pathWindowPos_step_legal {H : SimpleGraph V} {u v : V} (p : H.Walk u v) {t₁ t₂ : ℕ}
    (hstep : t₁ ≤ t₂ + 1 ∧ t₂ ≤ t₁ + 1) (j : Fin 5) :
    pathWindowPos p t₂ j = pathWindowPos p t₁ j ∨
      H.Adj (pathWindowPos p t₁ j) (pathWindowPos p t₂ j) :=
  getVert_step_legal p (windowIdx_le p.length t₁ j) (windowIdx_le p.length t₂ j)
    (windowIdx_step p.length hstep j)

/-- Every vertex of a shortest path `p` within distance `2` of a reachable vertex `r` is occupied
by one of the five cops in the window centered at `retractIdx H p r`. -/
theorem mem_range_pathWindowPos_of_dist_le_two {H : SimpleGraph V} {u v : V} {p : H.Walk u v}
    (hp : IsShortestPath H p) {r : V} (hr : H.Reachable u r) {i : ℕ} (hi : i ≤ p.length)
    (hd : H.dist r (p.getVert i) ≤ 2) :
    p.getVert i ∈ Set.range (pathWindowPos p (retractIdx H p r)) := by
  have habs : Int.natAbs ((retractIdx H p r : ℤ) - (i : ℤ)) ≤ 2 :=
    (obs_dist_retract_le_dist hp hr hi).trans hd
  set t := retractIdx H p r
  have hcases : i + 2 = t ∨ i + 1 = t ∨ i = t ∨ i = t + 1 ∨ i = t + 2 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · refine ⟨0, ?_⟩
    simp only [pathWindowPos, windowIdx_zero]
    congr 1; omega
  · refine ⟨1, ?_⟩
    simp only [pathWindowPos, windowIdx_one]
    congr 1; omega
  · refine ⟨2, ?_⟩
    simp only [pathWindowPos, windowIdx_two]
    congr 1; omega
  · refine ⟨3, ?_⟩
    simp only [pathWindowPos, windowIdx_three]
    congr 1; omega
  · refine ⟨4, ?_⟩
    simp only [pathWindowPos, windowIdx_four]
    congr 1; omega

/-- If the robber moves from `r₁` to `r₂` in at most one step in `H` and lands on a shortest path
`p`, then the primary cop at `retractVert H p r₁` is already at or adjacent to `r₂`. -/
theorem primary_captures_of_mem_support {H : SimpleGraph V} {u v : V} {p : H.Walk u v}
    (hp : IsShortestPath H p) {r₁ r₂ : V} (hr₁ : H.Reachable u r₁)
    (hstep : r₂ = r₁ ∨ H.Adj r₁ r₂) (hr₂ : r₂ ∈ p.support) :
    r₂ = retractVert H p r₁ ∨ H.Adj (retractVert H p r₁) r₂ := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hr₂
  have hfix : retractVert H p (p.getVert i) = p.getVert i := retractVert_getVert hp hi
  rcases hstep with heq | hadj
  · exact .inl (heq ▸ hfix.symm)
  · simpa only [hfix] using retractVert_step_legal (p := p) hr₁ hadj

end PathWindow

/-! ### 3. Guarding Predicates, Crossing Observations, and Five-Cop Guarding Lemmas -/

section GuardingLemmas

variable {V : Type*}

/-- A cop configuration `c : Fin k → V` **captures immediately** at `r` in `G` if some cop is
already at `r` or adjacent to `r` in `G`. -/
def CapturesImmediately (G : SimpleGraph V) {k : ℕ} (c : Fin k → V) (r : V) : Prop :=
  ∃ i : Fin k, r = c i ∨ G.Adj (c i) r

theorem capturesImmediately_def (G : SimpleGraph V) {k : ℕ} (c : Fin k → V) (r : V) :
    CapturesImmediately G c r = ∃ i : Fin k, r = c i ∨ G.Adj (c i) r := rfl

@[simp, grind =]
theorem capturesImmediately_iff {G : SimpleGraph V} {k : ℕ} {c : Fin k → V} {r : V} :
    CapturesImmediately G c r ↔ ∃ i : Fin k, r = c i ∨ G.Adj (c i) r := Iff.rfl

/-- Immediate capture is monotone with respect to spanning subgraph inclusion. -/
theorem CapturesImmediately.mono {H G : SimpleGraph V} (hle : H ≤ G) {k : ℕ} {c : Fin k → V}
    {r : V} (h : CapturesImmediately H c r) : CapturesImmediately G c r :=
  let ⟨i, hi⟩ := h; ⟨i, hi.imp id fun hadj ↦ hle hadj⟩

/-- If a cop already occupies the robber's vertex `r`, then capture is immediate. -/
theorem CapturesImmediately.of_mem_range {G : SimpleGraph V} {k : ℕ} {c : Fin k → V} {r : V}
    (hr : r ∈ Set.range c) : CapturesImmediately G c r :=
  let ⟨i, hi⟩ := hr; ⟨i, .inl hi.symm⟩

/-- Explicit characterization of speed-`1` robber reachability on `G.toDigraph`. -/
theorem robberReachable_one_iff {G : SimpleGraph V} {X : Set V} {r r' : V} :
    G.toDigraph.RobberReachable 1 X r r' ↔ r ∉ X ∧ r' ∉ X ∧ (r' = r ∨ G.Adj r r') := by
  constructor
  · rintro ⟨n, hn, hw⟩
    refine ⟨hw.left_notMem, hw.right_notMem, ?_⟩
    have hn1 : n ≤ 1 := by exact_mod_cast hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
    · exact .inl (Digraph.avoidWalk_zero_iff.mp hw).1.symm
    · cases hw with
      | step _ hadj hw0 =>
        have heq := (Digraph.avoidWalk_zero_iff.mp hw0).1
        exact .inr (heq ▸ hadj)
  · rintro ⟨hr, hr', hstep⟩
    rcases hstep with rfl | hadj
    · exact ⟨0, by simp, .refl hr⟩
    · exact ⟨1, le_rfl, .step hr hadj (.refl hr')⟩

/-- If `CapturesImmediately G c r` holds, the cops win in one round in the speed-`1` pursuit game
on `G.toDigraph`. -/
theorem copCapturesFrom_of_capturesImmediately {G : SimpleGraph V} {k : ℕ} {c : Fin k → V}
    {r : V} (h : CapturesImmediately G c r) :
    G.toDigraph.CopCapturesFrom 1 c r := by
  classical
  obtain ⟨i, hi⟩ := h
  let c' : Fin k → V := Function.update c i r
  have hmove : G.toDigraph.IsLegalCopMove c c' := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simpa [c'] using hi
    · exact .inl (Function.update_of_ne hji r c)
  exact Digraph.CopCapturesFrom.of_copMove_capture hmove ⟨i, Function.update_self i r c⟩

/-- If two consecutive endpoints `a, b` of a crossing quadruple `q` satisfy a guarding predicate
`P_guard`, then at least one endpoint of every opposite pair `(x, y)` of `q` satisfies
`P_guard`. -/
theorem obs_guarding_crossing_point {q : CrossingQuad V} {a b x y : V}
    (hcons : q.IsConsecutive a b) (hopp : q.IsOpposite x y) {P_guard : V → Prop}
    (ha : P_guard a) (hb : P_guard b) : P_guard x ∨ P_guard y := by
  rcases q.mem_pair_of_isConsecutive_of_isOpposite hcons hopp with (rfl | rfl) | (rfl | rfl)
  · exact .inl ha
  · exact .inl hb
  · exact .inr ha
  · exact .inr hb

/-- Cop-capture form of crossing-point guarding: if `a, b` are consecutive endpoints of `q`, the
robber moves between opposite endpoints `r_prev` and `r` starting outside `{a, b}`, and landing on
`a` or `b` yields immediate capture, then `c` immediately captures `r`. -/
theorem obs_guarding_crossing_point_capture {G : SimpleGraph V} {k : ℕ} {c : Fin k → V}
    {q : CrossingQuad V} {a b r_prev r : V}
    (hcons : q.IsConsecutive a b) (hopp : q.IsOpposite r_prev r)
    (ha_prev : r_prev ≠ a) (hb_prev : r_prev ≠ b)
    (ha_cap : r = a → CapturesImmediately G c r)
    (hb_cap : r = b → CapturesImmediately G c r) :
    CapturesImmediately G c r := by
  rcases q.mem_pair_of_isConsecutive_of_isOpposite hcons hopp with (h1 | h2) | (h3 | h4)
  · exact (ha_prev h1).elim
  · exact (hb_prev h2).elim
  · exact ha_cap h3
  · exact hb_cap h4

/-- Vertex-guarding half of the five-cop shortest-path lemma: when the robber steps in `H` from
`r_prev` onto a vertex `r` of a shortest path `p`, the central primary cop in the five-cop window
centered at `retractIdx H p r_prev` immediately captures `r`. -/
theorem lemma_five_cops_guard_path_vertex {H G : SimpleGraph V} (hle : H ≤ G) {u v : V}
    {p : H.Walk u v} (hp : IsShortestPath H p) {r_prev r : V} (hr_prev : H.Reachable u r_prev)
    {c : Fin 5 → V} (hc : c = pathWindowPos p (retractIdx H p r_prev))
    (hstep : r = r_prev ∨ H.Adj r_prev r) (hr : r ∈ p.support) :
    r = c ⟨2, by decide⟩ ∨ G.Adj (c ⟨2, by decide⟩) r := by
  have hprim : c ⟨2, by decide⟩ = retractVert H p r_prev := by
    rw [hc, pathWindowPos_primary p (retractIdx_le_length H p r_prev), retractVert_def]
  rw [hprim]
  exact (primary_captures_of_mem_support hp hr_prev hstep hr).imp id fun hadj ↦ hle hadj

private lemma mem_endpoints_of_distinct_opposite {q : CrossingQuad V} {a b x y z w : V}
    (hopp₁ : q.IsOpposite a b) (hopp₂ : q.IsOpposite x y) (hne : s(x, y) ≠ s(a, b))
    (hcons : q.IsConsecutive z w) :
    ((z = x ∨ z = y) ∧ (w = a ∨ w = b)) ∨ ((w = x ∨ w = y) ∧ (z = a ∨ z = b)) := by
  rcases hopp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hopp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact (hne rfl).elim
    | exact (hne Sym2.eq_swap).elim
    | (rcases hcons with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> tauto)

/-- Crossing-guarding half of the five-cop shortest-path lemma: if the robber traverses an edge
`H.Adj r_prev r` crossing an edge `s(a, b)` of a shortest path `p` at a crossing quadruple `q`
that has a consecutive edge in `H`, while `r_prev` was not adjacent in `H` to `p`, then the
five-cop window centered at `retractIdx H p r_prev` immediately captures `r`. -/
theorem lemma_five_cops_guard_path_crossing {H G : SimpleGraph V} (hle : H ≤ G) {u v : V}
    {p : H.Walk u v} (hp : IsShortestPath H p) {r_prev r : V} (hr_prev : H.Reachable u r_prev)
    {c : Fin 5 → V} (hc : c = pathWindowPos p (retractIdx H p r_prev))
    (hno_adj : ∀ z ∈ p.support, ¬ H.Adj r_prev z)
    (hadj_r : H.Adj r_prev r) {q : CrossingQuad V} {a b : V}
    (hab : s(a, b) ∈ p.edges) (hopp_p : q.IsOpposite a b) (hopp_r : q.IsOpposite r_prev r)
    (hnotx : ∃ x y : V, q.IsConsecutive x y ∧ H.Adj x y) :
    CapturesImmediately G c r := by
  have ha_mem : a ∈ p.support := Walk.fst_mem_support_of_mem_edges p hab
  have hb_mem : b ∈ p.support := Walk.snd_mem_support_of_mem_edges p hab
  by_cases heq_edge : s(r_prev, r) = s(a, b)
  · have hr_mem : r ∈ p.support := by
      rcases Sym2.eq_iff.mp heq_edge with ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [hb_mem, ha_mem]
    exact ⟨⟨2, by decide⟩,
      lemma_five_cops_guard_path_vertex hle hp hr_prev hc (.inr hadj_r) hr_mem⟩
  · obtain ⟨x, y, hcons, hxy⟩ := hnotx
    have hsplit := mem_endpoints_of_distinct_opposite hopp_p hopp_r heq_edge hcons
    have hex_adj : ∃ z ∈ p.support, H.Adj r z := by
      rcases hsplit with ⟨hx | hx, hy | hy⟩ | ⟨hy | hy, hx | hx⟩
      · exact (hno_adj a ha_mem (hx ▸ hy ▸ hxy)).elim
      · exact (hno_adj b hb_mem (hx ▸ hy ▸ hxy)).elim
      · exact ⟨a, ha_mem, hx ▸ hy ▸ hxy⟩
      · exact ⟨b, hb_mem, hx ▸ hy ▸ hxy⟩
      · exact (hno_adj a ha_mem (hy ▸ hx ▸ hxy.symm)).elim
      · exact (hno_adj b hb_mem (hy ▸ hx ▸ hxy.symm)).elim
      · exact ⟨a, ha_mem, hy ▸ hx ▸ hxy.symm⟩
      · exact ⟨b, hb_mem, hy ▸ hx ▸ hxy.symm⟩
    obtain ⟨z, hz_mem, hrz⟩ := hex_adj
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz_mem
    have hdist : H.dist r_prev (p.getVert i) ≤ 2 := by
      have htri := hadj_r.reachable.dist_triangle_left (p.getVert i)
      rw [H.dist_eq_one_iff_adj.mpr hadj_r, H.dist_eq_one_iff_adj.mpr hrz] at htri
      exact htri
    obtain ⟨j, hj⟩ := mem_range_pathWindowPos_of_dist_le_two hp hr_prev hi hdist
    refine ⟨j, .inr ?_⟩
    rw [hc, hj]
    exact hle hrz.symm

/-- Round-to-round invariant preservation for the five-cop window: if the robber moves in `H` from
`r_prev` to `r` without being immediately captured by the five-cop window centered at
`retractIdx H p r_prev`, then `r` lies outside `p.support` and has no `H`-neighbour on
`p.support`. -/
theorem lemma_five_cops_guard_path_next_invariant {H G : SimpleGraph V} (hle : H ≤ G) {u v : V}
    {p : H.Walk u v} (hp : IsShortestPath H p) {r_prev r : V} (hr_prev : H.Reachable u r_prev)
    {c : Fin 5 → V} (hc : c = pathWindowPos p (retractIdx H p r_prev))
    (hstep : r = r_prev ∨ H.Adj r_prev r) (hnocap : ¬ CapturesImmediately G c r) :
    r ∉ p.support ∧ ∀ z ∈ p.support, ¬ H.Adj r z := by
  refine ⟨fun hr_mem ↦ hnocap ⟨⟨2, by decide⟩,
    lemma_five_cops_guard_path_vertex hle hp hr_prev hc hstep hr_mem⟩, fun z hz_mem hrz ↦ ?_⟩
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz_mem
  have hdist : H.dist r_prev (p.getVert i) ≤ 2 := by
    rcases hstep with rfl | hadj_r
    · rw [H.dist_eq_one_iff_adj.mpr hrz]; omega
    · have htri := hadj_r.reachable.dist_triangle_left (p.getVert i)
      rw [H.dist_eq_one_iff_adj.mpr hadj_r, H.dist_eq_one_iff_adj.mpr hrz] at htri
      exact htri
  obtain ⟨j, hj⟩ := mem_range_pathWindowPos_of_dist_le_two hp hr_prev hi hdist
  exact hnocap ⟨j, .inr (by rw [hc, hj]; exact hle hrz.symm)⟩

/-- Five-cop guarding of a shortest path whose crossings in `H` all have consecutive edges in `H`:
any robber move landing on `p` or crossing an edge of `p` yields immediate capture. -/
theorem cor_five_cops_guard_xCrossingFree_path {H G : SimpleGraph V} (hle : H ≤ G) {u v : V}
    {p : H.Walk u v} (hp : IsShortestPath H p) {r_prev r : V} (hr_prev : H.Reachable u r_prev)
    {c : Fin 5 → V} (hc : c = pathWindowPos p (retractIdx H p r_prev))
    (hno_adj : ∀ z ∈ p.support, ¬ H.Adj r_prev z)
    (hstep : r = r_prev ∨ H.Adj r_prev r)
    (hno_x : ∀ (q : CrossingQuad V) (a b : V),
      s(a, b) ∈ p.edges → q.IsOpposite a b → q.IsOpposite r_prev r →
      HasConsecutiveEdge H q.edgePair)
    (hmeet : r ∈ p.support ∨
      ∃ (q : CrossingQuad V) (a b : V),
        s(a, b) ∈ p.edges ∧ q.IsOpposite a b ∧ q.IsOpposite r_prev r) :
    CapturesImmediately G c r := by
  rcases hmeet with hr_mem | ⟨q, a, b, hab, hopp_p, hopp_r⟩
  · exact ⟨⟨2, by decide⟩, lemma_five_cops_guard_path_vertex hle hp hr_prev hc hstep hr_mem⟩
  · have hadj_r : H.Adj r_prev r := hstep.resolve_left hopp_r.ne.symm
    have hnotx := (q.hasConsecutiveEdge_iff H).mp (hno_x q a b hab hopp_p hopp_r)
    exact lemma_five_cops_guard_path_crossing hle hp hr_prev hc hno_adj hadj_r hab hopp_p hopp_r
      hnotx

/-- Guarding a shortest path with `5 + k` cops when each crossing on `p` lacking a consecutive edge
in `H` has one of the `k` stationary cops stationed on an endpoint consecutive to the path
edge. -/
theorem cor_stationary_cops_on_shortest_path {H G : SimpleGraph V} (hle : H ≤ G) {u v : V}
    {p : H.Walk u v} (hp : IsShortestPath H p) {r_prev r : V} (hr_prev : H.Reachable u r_prev)
    {k : ℕ} {c : Fin (5 + k) → V}
    (hwin5 : ∀ j : Fin 5, c (Fin.castAdd k j) = pathWindowPos p (retractIdx H p r_prev) j)
    (hno_adj : ∀ z ∈ p.support, ¬ H.Adj r_prev z)
    (hstep : r = r_prev ∨ H.Adj r_prev r)
    (hstat : ∀ (q : CrossingQuad V) (a b : V),
      s(a, b) ∈ p.edges → q.IsOpposite a b → q.IsOpposite r_prev r →
      ¬ HasConsecutiveEdge H q.edgePair →
      ∃ m : Fin k, q.IsConsecutive a (c (Fin.natAdd 5 m)))
    (hmeet : r ∈ p.support ∨
      ∃ (q : CrossingQuad V) (a b : V),
        s(a, b) ∈ p.edges ∧ q.IsOpposite a b ∧ q.IsOpposite r_prev r) :
    CapturesImmediately G c r := by
  let c5 : Fin 5 → V := pathWindowPos p (retractIdx H p r_prev)
  have hlift : CapturesImmediately G c5 r → CapturesImmediately G c r := fun ⟨j, hj⟩ ↦
    ⟨Fin.castAdd k j, by simpa only [hwin5 j] using hj⟩
  rcases hmeet with hr_mem | ⟨q, a, b, hab, hopp_p, hopp_r⟩
  · exact hlift ⟨⟨2, by decide⟩,
      lemma_five_cops_guard_path_vertex hle hp hr_prev rfl hstep hr_mem⟩
  · have hadj_r : H.Adj r_prev r := hstep.resolve_left hopp_r.ne.symm
    by_cases hcons : HasConsecutiveEdge H q.edgePair
    · exact hlift (lemma_five_cops_guard_path_crossing hle hp hr_prev rfl hno_adj hadj_r
        hab hopp_p hopp_r ((q.hasConsecutiveEdge_iff H).mp hcons))
    · obtain ⟨m, hm_cons⟩ := hstat q a b hab hopp_p hopp_r hcons
      have ha_mem : a ∈ p.support := Walk.fst_mem_support_of_mem_edges p hab
      have hb_mem : b ∈ p.support := Walk.snd_mem_support_of_mem_edges p hab
      rcases q.mem_pair_of_isConsecutive_of_isOpposite hm_cons hopp_r with
        (h1 | h2) | (h3 | h4)
      · have hr_eq_b : r = b := by
          have := q.ne_u₁_v₁; have := q.ne_u₁_u₂; have := q.ne_u₁_v₂
          have := q.ne_v₁_u₂; have := q.ne_v₁_v₂; have := q.ne_u₂_v₂
          subst h1
          rcases hopp_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hopp_r with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> grind
        exact hlift ⟨⟨2, by decide⟩,
          lemma_five_cops_guard_path_vertex hle hp hr_prev rfl hstep (hr_eq_b ▸ hb_mem)⟩
      · exact ⟨Fin.natAdd 5 m, .inr (h2 ▸ hle hadj_r)⟩
      · exact hlift ⟨⟨2, by decide⟩,
          lemma_five_cops_guard_path_vertex hle hp hr_prev rfl hstep (h3 ▸ ha_mem)⟩
      · exact ⟨Fin.natAdd 5 m, .inl h4⟩

/-- Five-cop guarding of a shortest `(u, v)`-path when every crossing on `p` either has a
consecutive edge in `H` or has the two endpoints `u, v` as consecutive endpoints. -/
theorem cor_five_cops_guard_path_with_endpoints {H G : SimpleGraph V} (hle : H ≤ G) {u v : V}
    {p : H.Walk u v} (hp : IsShortestPath H p) {r_prev r : V} (hr_prev : H.Reachable u r_prev)
    {c : Fin 5 → V} (hc : c = pathWindowPos p (retractIdx H p r_prev))
    (hnot_mem : r_prev ∉ p.support)
    (hno_adj : ∀ z ∈ p.support, ¬ H.Adj r_prev z)
    (hstep : r = r_prev ∨ H.Adj r_prev r)
    (hcross : ∀ (q : CrossingQuad V) (a b : V),
      s(a, b) ∈ p.edges → q.IsOpposite a b → q.IsOpposite r_prev r →
      HasConsecutiveEdge H q.edgePair ∨ q.IsConsecutive u v)
    (hmeet : r ∈ p.support ∨
      ∃ (q : CrossingQuad V) (a b : V),
        s(a, b) ∈ p.edges ∧ q.IsOpposite a b ∧ q.IsOpposite r_prev r) :
    CapturesImmediately G c r := by
  rcases hmeet with hr_mem | ⟨q, a, b, hab, hopp_p, hopp_r⟩
  · exact ⟨⟨2, by decide⟩, lemma_five_cops_guard_path_vertex hle hp hr_prev hc hstep hr_mem⟩
  · have hadj_r : H.Adj r_prev r := hstep.resolve_left hopp_r.ne.symm
    rcases hcross q a b hab hopp_p hopp_r with hcons_edge | hcons_uv
    · exact lemma_five_cops_guard_path_crossing hle hp hr_prev hc hno_adj hadj_r hab hopp_p
        hopp_r ((q.hasConsecutiveEdge_iff H).mp hcons_edge)
    · exact obs_guarding_crossing_point_capture hcons_uv hopp_r
        (fun h ↦ hnot_mem (h ▸ p.start_mem_support))
        (fun h ↦ hnot_mem (h ▸ p.end_mem_support))
        (fun h ↦ ⟨⟨2, by decide⟩, lemma_five_cops_guard_path_vertex hle hp hr_prev hc hstep
          (h ▸ p.start_mem_support)⟩)
        (fun h ↦ ⟨⟨2, by decide⟩, lemma_five_cops_guard_path_vertex hle hp hr_prev hc hstep
          (h ▸ p.end_mem_support)⟩)

end GuardingLemmas

/-! ### 4. Multi-Round Guard-Transition and Pin-Subgraph Combinators -/

section SyncAndPinCombinators

variable {V : Type*}

/-- Assignment target for a free cop during a multi-round synchronization phase in `G`:
either unconstrained (`free`), stationed at a fixed vertex (`stationary`), tracking a shortest path
as a primary cop (`primaryOnPath`), or occupying a specific slot in a five-cop window
(`windowOnPath`). -/
inductive CopTarget (G : SimpleGraph V) where
  | free
  | stationary (x : V)
  | primaryOnPath (H : SimpleGraph V) (hle : H ≤ G) {u v : V} (p : H.Walk u v)
      (hp : IsShortestPath H p)
  | windowOnPath (H : SimpleGraph V) (hle : H ≤ G) {u v : V} (p : H.Walk u v)
      (hp : IsShortestPath H p) (slot : Fin 5)

namespace CopTarget

/-- Desired target vertex for a cop with target `T` given robber position `r`. -/
noncomputable def desiredPos {G : SimpleGraph V} : CopTarget G → V → V
  | .free, r => r
  | .stationary x, _ => x
  | .primaryOnPath H _ p _, r => retractVert H p r
  | .windowOnPath H _ p _ slot, r => pathWindowPos p (retractIdx H p r) slot

@[simp] theorem desiredPos_free {G : SimpleGraph V} (r : V) :
    (CopTarget.free (G := G)).desiredPos r = r := rfl
@[simp] theorem desiredPos_stationary {G : SimpleGraph V} (x r : V) :
    (CopTarget.stationary (G := G) x).desiredPos r = x := rfl
@[simp] theorem desiredPos_primaryOnPath {G H : SimpleGraph V} (hle : H ≤ G) {u v : V}
    (p : H.Walk u v) (hp : IsShortestPath H p) (r : V) :
    (CopTarget.primaryOnPath H hle p hp).desiredPos r = retractVert H p r := rfl
@[simp] theorem desiredPos_windowOnPath {G H : SimpleGraph V} (hle : H ≤ G) {u v : V}
    (p : H.Walk u v) (hp : IsShortestPath H p) (slot : Fin 5) (r : V) :
    (CopTarget.windowOnPath H hle p hp slot).desiredPos r =
      pathWindowPos p (retractIdx H p r) slot := rfl

/-- Predicate expressing that a cop at `pos` is synchronized with target `T` relative to robber
position `r`. -/
def IsSynced {G : SimpleGraph V} : CopTarget G → V → V → Prop
  | .free, _, _ => True
  | .stationary x, pos, _ => pos = x
  | .primaryOnPath H _ p _, pos, r => pos = retractVert H p r
  | .windowOnPath H _ p _ slot, pos, r => pos = pathWindowPos p (retractIdx H p r) slot

@[simp] theorem isSynced_free {G : SimpleGraph V} (pos r : V) :
    (CopTarget.free (G := G)).IsSynced pos r := trivial
@[simp] theorem isSynced_stationary {G : SimpleGraph V} (x pos r : V) :
    (CopTarget.stationary (G := G) x).IsSynced pos r ↔ pos = x := Iff.rfl
@[simp] theorem isSynced_primaryOnPath {G H : SimpleGraph V} (hle : H ≤ G) {u v : V}
    (p : H.Walk u v) (hp : IsShortestPath H p) (pos r : V) :
    (CopTarget.primaryOnPath H hle p hp).IsSynced pos r ↔ pos = retractVert H p r := Iff.rfl
@[simp] theorem isSynced_windowOnPath {G H : SimpleGraph V} (hle : H ≤ G) {u v : V}
    (p : H.Walk u v) (hp : IsShortestPath H p) (slot : Fin 5) (pos r : V) :
    (CopTarget.windowOnPath H hle p hp slot).IsSynced pos r ↔
      pos = pathWindowPos p (retractIdx H p r) slot := Iff.rfl

/-- Compatibility of a cop target `T` with a robber confinement region `R` and uncaptured robber
step relation `Step`: every `r ∈ R` is reachable in the target's subgraph `H` from the path's
start vertex `u`, and every `Step`-transition inside `R` is an edge of `H`. -/
def ValidOnStep {G : SimpleGraph V} : CopTarget G → Set V → (V → V → Prop) → Prop
  | .free, _, _ => True
  | .stationary _, _, _ => True
  | @CopTarget.primaryOnPath _ _ H _ u _ _ _, R, Step =>
      (∀ r ∈ R, H.Reachable u r) ∧ ∀ r₁ ∈ R, ∀ r₂ ∈ R, Step r₁ r₂ → H.Adj r₁ r₂
  | @CopTarget.windowOnPath _ _ H _ u _ _ _ _, R, Step =>
      (∀ r ∈ R, H.Reachable u r) ∧ ∀ r₁ ∈ R, ∀ r₂ ∈ R, Step r₁ r₂ → H.Adj r₁ r₂

/-- Compatibility of a cop target `T` with a robber confinement region `R` under all `G`-edges
within `R`. -/
def ValidOn {G : SimpleGraph V} (T : CopTarget G) (R : Set V) : Prop :=
  T.ValidOnStep R G.Adj

theorem validOn_def {G : SimpleGraph V} (T : CopTarget G) (R : Set V) :
    T.ValidOn R = T.ValidOnStep R G.Adj := rfl

@[simp] theorem validOnStep_free {G : SimpleGraph V} (R : Set V) (Step : V → V → Prop) :
    (CopTarget.free (G := G)).ValidOnStep R Step := trivial
@[simp] theorem validOnStep_stationary {G : SimpleGraph V} (x : V) (R : Set V)
    (Step : V → V → Prop) :
    (CopTarget.stationary (G := G) x).ValidOnStep R Step := trivial
@[simp] theorem validOnStep_primaryOnPath {G H : SimpleGraph V} (hle : H ≤ G) {u v : V}
    (p : H.Walk u v) (hp : IsShortestPath H p) (R : Set V) (Step : V → V → Prop) :
    (CopTarget.primaryOnPath H hle p hp).ValidOnStep R Step ↔
      (∀ r ∈ R, H.Reachable u r) ∧ ∀ r₁ ∈ R, ∀ r₂ ∈ R, Step r₁ r₂ → H.Adj r₁ r₂ := Iff.rfl
@[simp] theorem validOnStep_windowOnPath {G H : SimpleGraph V} (hle : H ≤ G) {u v : V}
    (p : H.Walk u v) (hp : IsShortestPath H p) (slot : Fin 5) (R : Set V)
    (Step : V → V → Prop) :
    (CopTarget.windowOnPath H hle p hp slot).ValidOnStep R Step ↔
      (∀ r ∈ R, H.Reachable u r) ∧ ∀ r₁ ∈ R, ∀ r₂ ∈ R, Step r₁ r₂ → H.Adj r₁ r₂ := Iff.rfl

@[simp] theorem validOn_free {G : SimpleGraph V} (R : Set V) :
    (CopTarget.free (G := G)).ValidOn R := trivial
@[simp] theorem validOn_stationary {G : SimpleGraph V} (x : V) (R : Set V) :
    (CopTarget.stationary (G := G) x).ValidOn R := trivial
@[simp] theorem validOn_primaryOnPath {G H : SimpleGraph V} (hle : H ≤ G) {u v : V}
    (p : H.Walk u v) (hp : IsShortestPath H p) (R : Set V) :
    (CopTarget.primaryOnPath H hle p hp).ValidOn R ↔
      (∀ r ∈ R, H.Reachable u r) ∧ ∀ r₁ ∈ R, ∀ r₂ ∈ R, G.Adj r₁ r₂ → H.Adj r₁ r₂ := Iff.rfl
@[simp] theorem validOn_windowOnPath {G H : SimpleGraph V} (hle : H ≤ G) {u v : V}
    (p : H.Walk u v) (hp : IsShortestPath H p) (slot : Fin 5) (R : Set V) :
    (CopTarget.windowOnPath H hle p hp slot).ValidOn R ↔
      (∀ r ∈ R, H.Reachable u r) ∧ ∀ r₁ ∈ R, ∀ r₂ ∈ R, G.Adj r₁ r₂ → H.Adj r₁ r₂ := Iff.rfl

private def pathLen {G : SimpleGraph V} : CopTarget G → ℕ
  | .free => 0
  | .stationary _ => 0
  | .primaryOnPath _ _ p _ => p.length
  | .windowOnPath _ _ p _ _ => p.length

private noncomputable def targetIdx {G : SimpleGraph V} : CopTarget G → V → ℕ
  | .free, _ => 0
  | .stationary _, _ => 0
  | .primaryOnPath H _ p _, r => retractIdx H p r
  | .windowOnPath H _ p _ _, r => retractIdx H p r

private def posAtIdx {G : SimpleGraph V} : CopTarget G → ℕ → V → V
  | .free, _, fallback => fallback
  | .stationary x, _, _ => x
  | .primaryOnPath _ _ p _, idx, _ => p.getVert idx
  | .windowOnPath _ _ p _ slot, idx, _ => pathWindowPos p idx slot

private def AtIdx {G : SimpleGraph V} : CopTarget G → V → ℕ → Prop
  | .free, _, idx => idx = 0
  | .stationary x, pos, idx => idx = 0 ∧ pos = x
  | .primaryOnPath _ _ p _, pos, idx => idx ≤ p.length ∧ pos = p.getVert idx
  | .windowOnPath _ _ p _ slot, pos, idx => idx ≤ p.length ∧ pos = pathWindowPos p idx slot

private lemma targetIdx_le_pathLen {G : SimpleGraph V} (T : CopTarget G) (r : V) :
    T.targetIdx r ≤ T.pathLen := by
  cases T with
  | free | stationary _ => exact le_rfl
  | primaryOnPath H _ p _ => exact retractIdx_le_length H p r
  | windowOnPath H _ p _ _ => exact retractIdx_le_length H p r

private lemma isSynced_of_atIdx_targetIdx {G : SimpleGraph V} {T : CopTarget G} {pos r : V}
    (h : T.AtIdx pos (T.targetIdx r)) : T.IsSynced pos r := by
  cases T with
  | free => trivial
  | stationary _ => exact h.2
  | primaryOnPath _ _ _ _ => exact h.2
  | windowOnPath _ _ _ _ _ => exact h.2

private lemma atIdx_posAtIdx {G : SimpleGraph V} (T : CopTarget G) {idx : ℕ}
    (hidx : idx ≤ T.pathLen) (fallback : V) :
    T.AtIdx (T.posAtIdx idx fallback) idx := by
  cases T with
  | free => exact Nat.le_zero.mp hidx
  | stationary _ => exact ⟨Nat.le_zero.mp hidx, rfl⟩
  | primaryOnPath _ _ _ _ => exact ⟨hidx, rfl⟩
  | windowOnPath _ _ _ _ _ => exact ⟨hidx, rfl⟩

private lemma posAtIdx_step_legal {G : SimpleGraph V} {T : CopTarget G} {pos : V} {idx idx' : ℕ}
    (hat : T.AtIdx pos idx) (hidx' : idx' ≤ T.pathLen)
    (hstep : idx ≤ idx' + 1 ∧ idx' ≤ idx + 1) :
    T.posAtIdx idx' pos = pos ∨ G.Adj pos (T.posAtIdx idx' pos) := by
  cases T with
  | free => exact .inl rfl
  | stationary _ => exact .inl hat.2.symm
  | primaryOnPath _ hle p _ =>
    rw [hat.2]
    exact (getVert_step_legal p hat.1 hidx' hstep).imp id fun h ↦ hle h
  | windowOnPath _ hle p _ slot =>
    rw [hat.2]
    exact (pathWindowPos_step_legal p hstep slot).imp id fun h ↦ hle h

private lemma targetIdx_step {G : SimpleGraph V} {T : CopTarget G} {R : Set V}
    {Step : V → V → Prop} (hval : T.ValidOnStep R Step) {r₁ r₂ : V} (hr₁ : r₁ ∈ R)
    (hr₂ : r₂ ∈ R) (hstep : r₂ = r₁ ∨ Step r₁ r₂) :
    T.targetIdx r₁ ≤ T.targetIdx r₂ + 1 ∧ T.targetIdx r₂ ≤ T.targetIdx r₁ + 1 := by
  rcases hstep with rfl | hst
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · cases T with
    | free | stationary _ => exact ⟨Nat.le_succ _, Nat.le_succ _⟩
    | primaryOnPath H _ p _ =>
      exact retractIdx_adj_step (p := p) (hval.1 r₁ hr₁) (hval.2 r₁ hr₁ r₂ hr₂ hst)
    | windowOnPath H _ p _ _ =>
      exact retractIdx_adj_step (p := p) (hval.1 r₁ hr₁) (hval.2 r₁ hr₁ r₂ hr₂ hst)

private lemma isSynced_step_legal {G : SimpleGraph V} {T : CopTarget G} {R : Set V}
    {Step : V → V → Prop} (hval : T.ValidOnStep R Step) {pos r₁ r₂ : V}
    (hsync : T.IsSynced pos r₁) (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hstep : r₂ = r₁ ∨ Step r₁ r₂) :
    T.posAtIdx (T.targetIdx r₂) pos = pos ∨ G.Adj pos (T.posAtIdx (T.targetIdx r₂) pos) := by
  have hat : T.AtIdx pos (T.targetIdx r₁) := by
    cases T with
    | free => rfl
    | stationary _ => exact ⟨rfl, hsync⟩
    | primaryOnPath H _ p _ => exact ⟨retractIdx_le_length H p r₁, hsync⟩
    | windowOnPath H _ p _ _ => exact ⟨retractIdx_le_length H p r₁, hsync⟩
  exact posAtIdx_step_legal hat (targetIdx_le_pathLen T r₂)
    (targetIdx_step hval hr₁ hr₂ hstep)

private lemma posAtIdx_zero_eq_of_ne_free {G : SimpleGraph V} {T : CopTarget G}
    (h : T ≠ .free) (a b : V) : T.posAtIdx 0 a = T.posAtIdx 0 b := by
  cases T with
  | free => exact (h rfl).elim
  | stationary _ | primaryOnPath _ _ _ _ | windowOnPath _ _ _ _ _ => rfl

end CopTarget

private def stepToward (idx goal : ℕ) : ℕ :=
  if idx < goal then idx + 1 else if goal < idx then idx - 1 else idx

private lemma stepToward_step (idx goal : ℕ) :
    idx ≤ stepToward idx goal + 1 ∧ stepToward idx goal ≤ idx + 1 := by
  simp only [stepToward]
  split_ifs <;> omega

private lemma stepToward_le_max (idx goal bound : ℕ) (hidx : idx ≤ bound) (hgoal : goal ≤ bound) :
    stepToward idx goal ≤ bound := by
  simp only [stepToward]
  split_ifs <;> omega

private lemma stepToward_eq_of_close {idx goal : ℕ} (h : idx ≤ goal + 1 ∧ goal ≤ idx + 1) :
    stepToward idx goal = goal := by
  simp only [stepToward]
  split_ifs <;> omega

private lemma reflTransGen_toDigraph_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (u v : V) : ReflTransGen G.toDigraph.Adj u v := by
  obtain ⟨p⟩ := hconn u v
  induction p with
  | nil => exact .refl
  | cons hadj _ ih => exact .head hadj ih

/-- General multi-round team synchronization combinator with an explicit uncaptured robber step
relation `Step`: while an active cop team `Act` maintains an invariant `Inv` confining uncaptured
robber positions to `R` and uncaptured transitions to `Step`, all free cops `i ∉ Act` walk to
their assigned `CopTarget` starting positions, synchronize along their target shortest paths, and
complete one bootstrap round establishing the clean 1-step-delayed guarding invariants on
`r_prev'`. -/
theorem copCapturesFrom_sync_team_step {G : SimpleGraph V} (hconn : G.Connected)
    {k : ℕ} (Act : Set (Fin k)) (R : Set V) (Step : V → V → Prop)
    (Inv : (Fin k → V) → V → Prop)
    (hInv_step : ∀ (c : Fin k → V) (r : V), Inv c r →
      CapturesImmediately G c r ∨
        (r ∈ R ∧ ∃ c_act : Fin k → V,
          (∀ i ∈ Act, c_act i = c i ∨ G.Adj (c i) (c_act i)) ∧
          ∀ (c' : Fin k → V), G.toDigraph.IsLegalCopMove c c' →
            (∀ i ∈ Act, c' i = c_act i) →
            ∀ r' : V, G.toDigraph.RobberReachable 1 (Set.range c') r r' →
              CapturesImmediately G c' r' ∨ (Inv c' r' ∧ (r' = r ∨ Step r r'))))
    (target : Fin k → CopTarget G)
    (hvalid : ∀ i ∉ Act, (target i).ValidOnStep R Step)
    {c₀ : Fin k → V} {r₀ : V} (hInv₀ : Inv c₀ r₀)
    (hwin : ∀ (c' : Fin k → V) (r_prev' r' : V),
      Inv c' r' → r_prev' ∈ R →
      (r' = r_prev' ∨ Step r_prev' r') →
      (r' = r_prev' ∨ G.Adj r_prev' r') →
      r' ∉ Set.range c' →
      (∀ i ∉ Act, (target i).IsSynced (c' i) r_prev') →
      (∀ (H : SimpleGraph V) (hle : H ≤ G) {u v : V} (p : H.Walk u v) (hp : IsShortestPath H p),
        (∀ slot : Fin 5, ∃ i ∉ Act, target i = .windowOnPath H hle p hp slot) →
        r_prev' ∉ p.support ∧ ∀ z ∈ p.support, ¬ H.Adj r_prev' z) →
      (∀ (H : SimpleGraph V) (hle : H ≤ G) {u v : V} (p : H.Walk u v) (hp : IsShortestPath H p),
        (∃ i ∉ Act, target i = .primaryOnPath H hle p hp) →
        r_prev' ∉ p.support) →
      (∀ x : V, (∃ i ∉ Act, target i = .stationary x) →
        r_prev' ≠ x ∧ ¬ G.Adj x r_prev') →
      G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  classical
  -- Phase 3 (Bootstrap round): from all `i ∉ Act` synced to `r_prev ∈ R`, execute 1 round.
  have hbootstrap : ∀ (c : Fin k → V) (r_prev r : V),
      Inv c r → r_prev ∈ R → (r = r_prev ∨ Step r_prev r) →
      (∀ i ∉ Act, (target i).IsSynced (c i) r_prev) →
      G.toDigraph.CopCapturesFrom 1 c r := by
    intro c r_prev r hInv hr_prev_R hstep_prev hsync
    by_cases hcap : CapturesImmediately G c r
    · exact copCapturesFrom_of_capturesImmediately hcap
    · obtain ⟨hrR, c_act, hc_act_legal, hnext_inv⟩ := (hInv_step c r hInv).resolve_left hcap
      have hwin_boot : ∀ (H : SimpleGraph V) (hle : H ≤ G) {u v : V} (p : H.Walk u v)
          (hp : IsShortestPath H p),
          (∀ slot : Fin 5, ∃ i ∉ Act, target i = .windowOnPath H hle p hp slot) →
          r ∉ p.support ∧ ∀ z ∈ p.support, ¬ H.Adj r z := by
        intro H hle u v p hp hslots
        obtain ⟨i0, hi0_not, hi0_eq⟩ := hslots ⟨0, by decide⟩
        have hval0 : (CopTarget.windowOnPath H hle p hp ⟨0, by decide⟩).ValidOnStep R Step :=
          hi0_eq ▸ hvalid i0 hi0_not
        have hr_prev_reach : H.Reachable u r_prev := hval0.1 r_prev hr_prev_R
        have hstep_H : r = r_prev ∨ H.Adj r_prev r :=
          hstep_prev.imp id fun hst ↦ hval0.2 r_prev hr_prev_R r hrR hst
        have hnocap5 : ¬ CapturesImmediately G (pathWindowPos p (retractIdx H p r_prev)) r := by
          rintro ⟨slot, hslot⟩
          obtain ⟨i, hi_not, hi_eq⟩ := hslots slot
          have hci : c i = pathWindowPos p (retractIdx H p r_prev) slot := by
            have hs := hsync i hi_not
            rwa [hi_eq, CopTarget.isSynced_windowOnPath] at hs
          exact hcap ⟨i, hci.symm ▸ hslot⟩
        exact lemma_five_cops_guard_path_next_invariant hle hp hr_prev_reach rfl hstep_H hnocap5
      have hprim_boot : ∀ (H : SimpleGraph V) (hle : H ≤ G) {u v : V} (p : H.Walk u v)
          (hp : IsShortestPath H p),
          (∃ i ∉ Act, target i = .primaryOnPath H hle p hp) → r ∉ p.support := by
        rintro H hle u v p hp ⟨i, hi_not, hi_eq⟩ hr_mem
        have hvali : (CopTarget.primaryOnPath H hle p hp).ValidOnStep R Step :=
          hi_eq ▸ hvalid i hi_not
        have hci : c i = retractVert H p r_prev := by
          have hs := hsync i hi_not
          rwa [hi_eq, CopTarget.isSynced_primaryOnPath] at hs
        have hstep_H : r = r_prev ∨ H.Adj r_prev r :=
          hstep_prev.imp id fun hst ↦ hvali.2 r_prev hr_prev_R r hrR hst
        have hcap_prim := primary_captures_of_mem_support hp (hvali.1 r_prev hr_prev_R) hstep_H
          hr_mem
        exact hcap ⟨i, hci.symm ▸ hcap_prim.imp id fun hadj ↦ hle hadj⟩
      have hstat_boot : ∀ x : V, (∃ i ∉ Act, target i = .stationary x) →
          r ≠ x ∧ ¬ G.Adj x r := by
        rintro x ⟨i, hi_not, hi_eq⟩
        have hci : c i = x := by
          have hs := hsync i hi_not
          rwa [hi_eq, CopTarget.isSynced_stationary] at hs
        exact ⟨fun heq ↦ hcap ⟨i, .inl (hci ▸ heq)⟩, fun hadj ↦ hcap ⟨i, .inr (hci ▸ hadj)⟩⟩
      let c' : Fin k → V := fun i ↦
        if i ∈ Act then c_act i else (target i).posAtIdx ((target i).targetIdx r) (c i)
      have hmove : G.toDigraph.IsLegalCopMove c c' := fun i ↦ by
        by_cases hi : i ∈ Act
        · simp only [c', hi, ↓reduceIte]
          exact hc_act_legal i hi
        · simp only [c', hi, ↓reduceIte]
          exact CopTarget.isSynced_step_legal (hvalid i hi) (hsync i hi) hr_prev_R hrR hstep_prev
      refine .step c' hmove fun r' hr' ↦ ?_
      have hsync' : ∀ i ∉ Act, (target i).IsSynced (c' i) r := fun i hi ↦ by
        simp only [c', hi, ↓reduceIte]
        exact CopTarget.isSynced_of_atIdx_targetIdx
          (CopTarget.atIdx_posAtIdx (target i) (CopTarget.targetIdx_le_pathLen (target i) r) (c i))
      rcases hnext_inv c' hmove (fun i hi ↦ by simp only [c', hi, ↓reduceIte]) r' hr' with
        hcap' | ⟨hInv', hstep'⟩
      · exact copCapturesFrom_of_capturesImmediately hcap'
      · obtain ⟨-, hr'_not, hstep_G⟩ := robberReachable_one_iff.mp hr'
        exact hwin c' r r' hInv' hrR hstep' hstep_G hr'_not hsync' hwin_boot hprim_boot hstat_boot
  -- Phase 2 (Index catch-up): advance path targets from `idx = 0` until all `i ∉ Act` are synced.
  let M : ℕ := Finset.univ.sup (fun i : Fin k ↦ (target i).pathLen) + 1
  have hcatchup : ∀ (rem m : ℕ), m + rem = M →
      ∀ (c : Fin k → V) (r : V) (idx : Fin k → ℕ),
        Inv c r →
        (∀ i ∉ Act, (target i).AtIdx (c i) (idx i)) →
        (m = 0 ∧ ∀ i ∉ Act, idx i = 0) ∨
        (∃ r_prev ∈ R, (r = r_prev ∨ Step r_prev r) ∧
          ∀ i ∉ Act,
            ((target i).IsSynced (c i) r_prev ∧ idx i = (target i).targetIdx r_prev) ∨
            (m ≤ idx i ∧ (r ∈ R → idx i ≤ (target i).targetIdx r))) →
        G.toDigraph.CopCapturesFrom 1 c r := by
    intro rem
    induction rem with
    | zero =>
      intro m hm c r idx hInv hat hmode
      have hmM : m = M := by omega
      rcases hmode with ⟨hm0, _⟩ | ⟨r_prev, hr_prev_R, hstep_prev, hsync_or⟩
      · omega
      · by_cases hcap : CapturesImmediately G c r
        · exact copCapturesFrom_of_capturesImmediately hcap
        · obtain ⟨hrR, -⟩ := (hInv_step c r hInv).resolve_left hcap
          refine hbootstrap c r_prev r hInv hr_prev_R hstep_prev fun i hi ↦ ?_
          rcases hsync_or i hi with ⟨hs, _⟩ | ⟨hge, hle_t⟩
          · exact hs
          · have hle_M : (target i).pathLen < M :=
              Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin k ↦ (target j).pathLen)
                (Finset.mem_univ i))
            have hle_len := CopTarget.targetIdx_le_pathLen (target i) r
            have := hle_t hrR
            omega
    | succ rem ih =>
      intro m hm c r idx hInv hat hmode
      by_cases hcap : CapturesImmediately G c r
      · exact copCapturesFrom_of_capturesImmediately hcap
      · obtain ⟨hrR, c_act, hc_act_legal, hnext_inv⟩ := (hInv_step c r hInv).resolve_left hcap
        let idx' : Fin k → ℕ := fun i ↦ stepToward (idx i) ((target i).targetIdx r)
        let c' : Fin k → V := fun i ↦
          if i ∈ Act then c_act i else (target i).posAtIdx (idx' i) (c i)
        have hidx'_le : ∀ i ∉ Act, idx' i ≤ (target i).pathLen := fun i hi ↦ by
          have hle_i : idx i ≤ (target i).pathLen := by
            have := hat i hi
            cases hti : target i with
            | free => rw [hti] at this; simp [CopTarget.AtIdx, CopTarget.pathLen] at this ⊢; omega
            | stationary _ =>
              rw [hti] at this; simp [CopTarget.AtIdx, CopTarget.pathLen] at this ⊢; omega
            | primaryOnPath _ _ _ _ => rw [hti] at this; exact this.1
            | windowOnPath _ _ _ _ _ => rw [hti] at this; exact this.1
          exact stepToward_le_max _ _ _ hle_i (CopTarget.targetIdx_le_pathLen (target i) r)
        have hmove : G.toDigraph.IsLegalCopMove c c' := fun i ↦ by
          by_cases hi : i ∈ Act
          · simp only [c', hi, ↓reduceIte]
            exact hc_act_legal i hi
          · simp only [c', hi, ↓reduceIte]
            exact CopTarget.posAtIdx_step_legal (hat i hi) (hidx'_le i hi) (stepToward_step _ _)
        refine .step c' hmove fun r' hr' ↦ ?_
        rcases hnext_inv c' hmove (fun i hi ↦ by simp only [c', hi, ↓reduceIte]) r' hr' with
          hcap' | ⟨hInv', hstep'⟩
        · exact copCapturesFrom_of_capturesImmediately hcap'
        · have hat' : ∀ i ∉ Act, (target i).AtIdx (c' i) (idx' i) := fun i hi ↦ by
            simp only [c', hi, ↓reduceIte]
            exact CopTarget.atIdx_posAtIdx (target i) (hidx'_le i hi) (c i)
          refine ih (m + 1) (by omega) c' r' idx' hInv' hat' (.inr ⟨r, hrR, hstep', fun i hi ↦ ?_⟩)
          by_cases hreach_t : idx' i = (target i).targetIdx r
          · refine .inl ⟨?_, hreach_t⟩
            have := hat' i hi
            rw [hreach_t] at this
            exact CopTarget.isSynced_of_atIdx_targetIdx this
          · refine .inr ?_
            have hclimb : m ≤ idx i ∧ idx i < (target i).targetIdx r := by
              rcases hmode with ⟨rfl, hzero⟩ | ⟨r_prev, hr_prev_R, hstep_prev, hsync_or⟩
              · have h0 := hzero i hi
                refine ⟨by omega, ?_⟩
                by_contra hnotlt
                have hgt : (target i).targetIdx r = 0 := by omega
                exact hreach_t (by simp [idx', stepToward, h0, hgt])
              · rcases hsync_or i hi with ⟨_, hidx_eq⟩ | ⟨hge, hle_t⟩
                · have hclose := CopTarget.targetIdx_step (hvalid i hi) hr_prev_R hrR hstep_prev
                  rw [← hidx_eq] at hclose
                  exact (hreach_t (stepToward_eq_of_close hclose)).elim
                · have hle_tr := hle_t hrR
                  refine ⟨hge, ?_⟩
                  by_contra hnotlt
                  have heq : idx i = (target i).targetIdx r := by omega
                  exact hreach_t (by simp [idx', stepToward, heq])
            have hidx'_eq : idx' i = idx i + 1 := by
              simp only [idx', stepToward, hclimb.2, ↓reduceIte]
            refine ⟨by omega, fun hr'R ↦ ?_⟩
            have hstep_t := CopTarget.targetIdx_step (hvalid i hi) hrR hr'R hstep'
            omega
  -- Phase 1 (Walking phase): walk every `i ∉ Act` along a path in connected `G` to `posAtIdx 0`.
  have hwalk_all : ∃ N : ℕ, ∀ i ∉ Act,
      ∃ n ≤ N, G.toDigraph.AvoidWalk ∅ n (c₀ i) ((target i).posAtIdx 0 (c₀ i)) := by
    have hex : ∀ i : Fin k,
        ∃ n : ℕ, G.toDigraph.AvoidWalk ∅ n (c₀ i) ((target i).posAtIdx 0 (c₀ i)) := fun i ↦
      Digraph.exists_avoidWalk_empty_iff_reflTransGen.mpr
        (reflTransGen_toDigraph_of_connected hconn _ _)
    choose d hd using hex
    exact ⟨Finset.univ.sup d, fun i _ ↦
      ⟨d i, Finset.le_sup (f := d) (Finset.mem_univ i), hd i⟩⟩
  obtain ⟨N, hN⟩ := hwalk_all
  suffices ∀ (rem : ℕ) (c : Fin k → V) (r : V),
      Inv c r →
      (∀ i ∉ Act, ∃ n ≤ rem, G.toDigraph.AvoidWalk ∅ n (c i) ((target i).posAtIdx 0 (c i))) →
      G.toDigraph.CopCapturesFrom 1 c r from this N c₀ r₀ hInv₀ hN
  intro rem
  induction rem with
  | zero =>
    intro c r hInv hrem
    have hat0 : ∀ i ∉ Act, (target i).AtIdx (c i) 0 := fun i hi ↦ by
      obtain ⟨n, hn, hw⟩ := hrem i hi
      obtain rfl : n = 0 := Nat.le_zero.mp hn
      have heq := (Digraph.avoidWalk_zero_iff.mp hw).1
      rw [heq]
      exact CopTarget.atIdx_posAtIdx (target i) (Nat.zero_le _) (c i)
    exact hcatchup M 0 (Nat.zero_add M) c r (fun _ ↦ 0) hInv hat0 (.inl ⟨rfl, fun _ _ ↦ rfl⟩)
  | succ rem ih =>
    intro c r hInv hrem
    by_cases hcap : CapturesImmediately G c r
    · exact copCapturesFrom_of_capturesImmediately hcap
    · obtain ⟨_, c_act, hc_act_legal, hnext_inv⟩ := (hInv_step c r hInv).resolve_left hcap
      have hstep_free : ∀ i : Fin k, i ∉ Act →
          ∃ v : V, (v = c i ∨ G.Adj (c i) v) ∧
            ∃ n ≤ rem, G.toDigraph.AvoidWalk ∅ n v ((target i).posAtIdx 0 v) := by
        intro i hi
        by_cases hfree : target i = .free
        · refine ⟨c i, .inl rfl, 0, Nat.zero_le rem, ?_⟩
          rw [hfree]
          exact .refl (Set.notMem_empty _)
        · obtain ⟨n, hn, hw⟩ := hrem i hi
          generalize ha : c i = a at hw
          generalize hb : (target i).posAtIdx 0 a = b at hw
          cases hw with
          | refl _ =>
            subst ha
            refine ⟨c i, .inl rfl, 0, Nat.zero_le rem, ?_⟩
            rw [hb]
            exact .refl (Set.notMem_empty _)
          | @step n' _ v _ _ huv hvw =>
            subst ha
            refine ⟨v, .inr huv, n', Nat.le_of_succ_le_succ hn, ?_⟩
            rw [CopTarget.posAtIdx_zero_eq_of_ne_free hfree v (c i), hb]
            exact hvw
      let c' : Fin k → V := fun i ↦
        if hi : i ∈ Act then c_act i else (hstep_free i hi).choose
      have hmove : G.toDigraph.IsLegalCopMove c c' := fun i ↦ by
        by_cases hi : i ∈ Act
        · simp only [c', hi, ↓reduceDIte]
          exact hc_act_legal i hi
        · simp only [c', hi, ↓reduceDIte]
          exact (hstep_free i hi).choose_spec.1
      refine .step c' hmove fun r' hr' ↦ ?_
      rcases hnext_inv c' hmove (fun i hi ↦ by simp only [c', hi, ↓reduceDIte]) r' hr' with
        hcap' | ⟨hInv', _⟩
      · exact copCapturesFrom_of_capturesImmediately hcap'
      · refine ih c' r' hInv' fun i hi ↦ ?_
        simpa only [c', hi, ↓reduceDIte] using (hstep_free i hi).choose_spec.2

/-- Master multi-round team synchronization combinator on `G`: while an active team `Act`
maintains `Inv` confining uncaptured robber positions to `R`, all free cops `i ∉ Act` walk to and
synchronize with their `CopTarget` assignments (valid on `R` under `G.Adj`), followed by one
bootstrap round establishing the 1-step-delayed guarding invariants on `r_prev'`. -/
theorem copCapturesFrom_sync_team {G : SimpleGraph V} (hconn : G.Connected)
    {k : ℕ} (Act : Set (Fin k)) (R : Set V) (Inv : (Fin k → V) → V → Prop)
    (hInv_step : ∀ (c : Fin k → V) (r : V), Inv c r →
      CapturesImmediately G c r ∨
        (r ∈ R ∧ ∃ c_act : Fin k → V,
          (∀ i ∈ Act, c_act i = c i ∨ G.Adj (c i) (c_act i)) ∧
          ∀ (c' : Fin k → V), G.toDigraph.IsLegalCopMove c c' →
            (∀ i ∈ Act, c' i = c_act i) →
            ∀ r' : V, G.toDigraph.RobberReachable 1 (Set.range c') r r' → Inv c' r'))
    (target : Fin k → CopTarget G)
    (hvalid : ∀ i ∉ Act, (target i).ValidOn R)
    {c₀ : Fin k → V} {r₀ : V} (hInv₀ : Inv c₀ r₀)
    (hwin : ∀ (c' : Fin k → V) (r_prev' r' : V),
      Inv c' r' → r_prev' ∈ R →
      (r' = r_prev' ∨ G.Adj r_prev' r') →
      r' ∉ Set.range c' →
      (∀ i ∉ Act, (target i).IsSynced (c' i) r_prev') →
      (∀ (H : SimpleGraph V) (hle : H ≤ G) {u v : V} (p : H.Walk u v) (hp : IsShortestPath H p),
        (∀ slot : Fin 5, ∃ i ∉ Act, target i = .windowOnPath H hle p hp slot) →
        r_prev' ∉ p.support ∧ ∀ z ∈ p.support, ¬ H.Adj r_prev' z) →
      (∀ (H : SimpleGraph V) (hle : H ≤ G) {u v : V} (p : H.Walk u v) (hp : IsShortestPath H p),
        (∃ i ∉ Act, target i = .primaryOnPath H hle p hp) →
        r_prev' ∉ p.support) →
      (∀ x : V, (∃ i ∉ Act, target i = .stationary x) →
        r_prev' ≠ x ∧ ¬ G.Adj x r_prev') →
      G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ :=
  copCapturesFrom_sync_team_step hconn Act R G.Adj Inv
    (fun c r hInv ↦ (hInv_step c r hInv).imp id fun ⟨hrR, c_act, hleg, hnext⟩ ↦
      ⟨hrR, c_act, hleg, fun c' hmove hagree r' hr' ↦
        .inr ⟨hnext c' hmove hagree r' hr', (robberReachable_one_iff.mp hr').2.2⟩⟩)
    target hvalid hInv₀
    (fun c' r_prev' r' hInv' hr_prev' _ hstep_G hr'_not hsync hwin_b hprim_b hstat_b ↦
      hwin c' r_prev' r' hInv' hr_prev' hstep_G hr'_not hsync hwin_b hprim_b hstat_b)

private lemma reachable_subgraph_of_avoidWalk {G G' : SimpleGraph V} {k : ℕ} {pin : Fin k → V}
    (hpin : ∀ u v : V, G.Adj u v → ¬ G'.Adj u v → u ∈ Set.range pin ∨ v ∈ Set.range pin)
    {n : ℕ} {u v : V} (hw : G.toDigraph.AvoidWalk (Set.range pin) n u v) :
    G'.Reachable u v := by
  induction hw with
  | refl _ => exact Reachable.refl _
  | @step _ a b _ ha hab hrest ih =>
    have hb : b ∉ Set.range pin := hrest.left_notMem
    have hab' : G'.Adj a b := by
      by_contra hnot
      exact (hpin a b hab hnot).elim ha hb
    exact hab'.reachable.trans ih

private lemma copCapturesFrom_pin_simulate {G G' : SimpleGraph V} (hle : G' ≤ G)
    {k m : ℕ} (pin : Fin k → V)
    (hpin : ∀ u v : V, G.Adj u v → ¬ G'.Adj u v → u ∈ Set.range pin ∨ v ∈ Set.range pin)
    {r₀ : V} {d : Fin m → {w : V | G'.Reachable r₀ w}} {s : {w : V | G'.Reachable r₀ w}}
    (hcap : (G'.induce {w : V | G'.Reachable r₀ w}).toDigraph.CopCapturesFrom 1 d s) :
    G.toDigraph.CopCapturesFrom 1 (Fin.addCases pin fun j ↦ (d j).1) s.1 := by
  induction hcap with
  | @step d s d' hmove_H _ ih =>
    let c : Fin (k + m) → V := Fin.addCases pin fun j ↦ (d j).1
    let c' : Fin (k + m) → V := Fin.addCases pin fun j ↦ (d' j).1
    have hmove : G.toDigraph.IsLegalCopMove c c' := fun i ↦ by
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simp [c, c']
      · simp only [c, c', Fin.addCases_right]
        rcases hmove_H b with heq | hadj
        · exact .inl (congrArg Subtype.val heq)
        · exact .inr (hle hadj)
    refine .step c' hmove fun r' hr' ↦ ?_
    obtain ⟨hs_not, hr'_not, hstep⟩ := robberReachable_one_iff.mp hr'
    have hpin_sub : Set.range pin ⊆ Set.range c' := by
      rintro x ⟨a, rfl⟩
      exact ⟨Fin.castAdd m a, by simp [c']⟩
    have hd'_sub : ∀ j : Fin m, (d' j).1 ∈ Set.range c' := fun j ↦
      ⟨Fin.natAdd k j, by simp [c']⟩
    have hs_not_d : s ∉ Set.range d' := by
      rintro ⟨j, hj⟩
      exact hs_not (hj ▸ hd'_sub j)
    rcases hstep with rfl | hadj_G
    · exact ih s (robberReachable_one_iff.mpr ⟨hs_not_d, hs_not_d, .inl rfl⟩)
    · have hadj_G' : G'.Adj s.1 r' := by
        by_contra hnot
        exact (hpin s.1 r' hadj_G hnot).elim
          (fun h ↦ hs_not (hpin_sub h)) (fun h ↦ hr'_not (hpin_sub h))
      let s' : {w : V | G'.Reachable r₀ w} := ⟨r', s.2.trans hadj_G'.reachable⟩
      have hs'_not_d : s' ∉ Set.range d' := by
        rintro ⟨j, hj⟩
        have hval : (d' j).1 = r' := congrArg Subtype.val hj
        exact hr'_not (hval ▸ hd'_sub j)
      exact ih s' (robberReachable_one_iff.mpr ⟨hs_not_d, hs'_not_d, .inr hadj_G'⟩)

/-- **Pin-subgraph component reduction**: if `G' ≤ G` is a spanning subgraph of a finite connected
graph `G` such that every edge of `G \ G'` has at least one endpoint in `Set.range pin` (for
`pin : Fin k → V`) and every connected component of `G'` is `m`-cop-win at speed `1`, then
`G.fastCopNumber 1 ≤ k + m`. -/
theorem fastCopNumber_le_add_of_pin_subgraph [Finite V] {G G' : SimpleGraph V}
    (hconn : G.Connected) (hle : G' ≤ G) {k m : ℕ} (pin : Fin k → V)
    (hpin : ∀ u v : V, G.Adj u v → ¬ G'.Adj u v → u ∈ Set.range pin ∨ v ∈ Set.range pin)
    (hcomp : ∀ v : V, (G'.induce {w : V | G'.Reachable v w}).toDigraph.IsCopWin 1 m) :
    G.fastCopNumber 1 ≤ k + m := by
  obtain ⟨v₀⟩ := hconn.nonempty
  let c₀ : Fin (k + m) → V := Fin.addCases pin fun _ : Fin m ↦ v₀
  refine Digraph.fastCopNumber_le_of_isCopWin ⟨c₀, fun r₀ ↦ ?_⟩
  obtain ⟨d₀, hd₀⟩ := hcomp r₀
  let c₁ : Fin (k + m) → V := Fin.addCases pin fun j : Fin m ↦ (d₀ j).1
  refine Digraph.CopCapturesFrom.of_walk_phase (c' := c₁) (B := Set.range pin)
    (fun b hb ↦ by
      obtain ⟨a, rfl⟩ := hb
      exact ⟨Fin.castAdd m a, by simp [c₀], by simp [c₁]⟩)
    (fun i ↦ reflTransGen_toDigraph_of_connected hconn (c₀ i) (c₁ i))
    fun r₁ hr₁ ↦ ?_
  obtain ⟨_, -, hw⟩ := hr₁
  have hr₁_reach : G'.Reachable r₀ r₁ := reachable_subgraph_of_avoidWalk hpin hw
  exact copCapturesFrom_pin_simulate hle pin hpin (hd₀ ⟨r₁, hr₁_reach⟩)

end SyncAndPinCombinators

end Papers.arxiv_2409_16279

end
