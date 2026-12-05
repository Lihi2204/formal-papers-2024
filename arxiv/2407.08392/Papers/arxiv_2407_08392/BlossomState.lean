module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08392.BlossomDefs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' Primal-Dual State, Invariant, and Linear-Time Tables (`arXiv:2407.08392`)

State representation, primal-dual + alternating-forest invariant (`BlossomInv`), complementary
slackness optimality certificate when all top-level blossoms are matched, and `O(N)` lookup and
owner/potential tables for Edmonds' minimum-weight perfect matching algorithm.

## Main definitions

* `Papers.arxiv_2407_08392.Label`, `Papers.arxiv_2407_08392.BlossomState`: alternating-forest
  label and primal-dual blossom state over `Fin N`.
* `Papers.arxiv_2407_08392.BlossomInv`: complete primal-dual and alternating-forest invariant.
* `Papers.arxiv_2407_08392.fillVerts`, `Papers.arxiv_2407_08392.computeOwner`,
  `Papers.arxiv_2407_08392.computeEffY`, `Papers.arxiv_2407_08392.findPartner`,
  `Papers.arxiv_2407_08392.findBlossomByBase`: `O(N)` state tables and lookup routines.

## Main results

* `BlossomInv.optimality_of_all_matched`: when all top-level blossoms are matched,
  `st.fullMatching` is a minimum-weight perfect matching.
* `BlossomInv.exists_two_outer_of_unmatched`: for even `N`, any unmatched state has at least two
  distinct `Outer` top-level blossoms.
* `computeOwner_apply`, `computeEffY_spec_and_time`: correctness and `O(N)` bounds for state tables.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.VertexCover

/-! ### Alternating-forest labels, state, and invariant -/

/-- Alternating-forest label of a top-level blossom (stored uniformly on all its vertices). -/
inductive Label where
  | free
  | outer
  | inner
  deriving DecidableEq, Repr

/-- Undirected edge membership in a matching list. -/
@[expose] def memUndir {α : Type*} (e : α × α) (M : List (α × α)) : Prop :=
  (e.1, e.2) ∈ M ∨ (e.2, e.1) ∈ M

theorem memUndir_comm {α : Type*} {e : α × α} {M : List (α × α)} :
    memUndir (e.2, e.1) M ↔ memUndir e M := by
  simp [memUndir, or_comm]

/-- State of Edmonds' primal-dual minimum-weight perfect matching algorithm on `Fin N`. -/
structure BlossomState (N : ℕ) where
  /-- Vertex dual variables `y : Fin N → ℝ`. -/
  y : Fin N → ℝ
  /-- Top-level blossoms partitioning `Fin N`. -/
  tops : List (Blossom N)
  /-- Matching edges between bases of distinct top-level blossoms. -/
  topMatches : List (Fin N × Fin N)
  /-- Alternating-forest label (uniform on each top-level blossom). -/
  label : Fin N → Label
  /-- Forest parent pointer keyed by top-level blossom base `(parentVert, entryVert)`. -/
  parent : Fin N → Option (Fin N × Fin N)
  /-- Strictly increasing tree depth keyed by top-level blossom base. -/
  depth : Fin N → ℕ

namespace BlossomState

/-- All odd-set dual pairs across all top-level blossoms. -/
@[expose] def allOddSets {N : ℕ} (st : BlossomState N) : List (Finset (Fin N) × ℝ) :=
  st.tops.flatMap Blossom.oddSets

/-- Complete matching combining top-level matched edges and all internal blossom matchings. -/
@[expose] def fullMatching {N : ℕ} (st : BlossomState N) : List (Fin N × Fin N) :=
  st.topMatches ++ st.tops.flatMap Blossom.internalMatching

/-- Number of vertices currently labeled `Outer`. -/
@[expose] def outerVertCount {N : ℕ} (st : BlossomState N) : ℕ :=
  (List.finRange N).countP fun v => st.label v == .outer

/-- Total internal blossom nodes inside non-`Outer` top-level blossoms. -/
@[expose] def nonOuterNodeCount {N : ℕ} [NeZero N] (st : BlossomState N) : ℕ :=
  ((st.tops.filter fun B => st.label B.base != .outer).map Blossom.nodeCount).sum

/-- Termination potential within a single phase (`≤ 2 * N`). -/
@[expose] def potential {N : ℕ} [NeZero N] (st : BlossomState N) : ℕ :=
  (N - st.outerVertCount) + st.nonOuterNodeCount

/-- Number of currently unmatched top-level blossoms. -/
@[expose] def unmatchedCount {N : ℕ} (st : BlossomState N) : ℕ :=
  st.tops.length - 2 * st.topMatches.length

theorem allOddSets_eq_nil_of_tops_map_leaf {N : ℕ} {st : BlossomState N} {L : List (Fin N)}
    (h : st.tops = L.map Blossom.leaf) : st.allOddSets = [] := by
  simp [allOddSets, h]

theorem allOddSets_eq_of_tops_eq {N : ℕ} {st₁ st₂ : BlossomState N}
    (h : st₁.tops = st₂.tops) : st₁.allOddSets = st₂.allOddSets := by
  simp [allOddSets, h]

theorem allOddSets_eq_flatMap_of_tops_eq {N : ℕ} {st : BlossomState N} {L : List (Blossom N)}
    (h : st.tops = L) : st.allOddSets = L.flatMap Blossom.oddSets := by
  simp [allOddSets, h]

theorem allOddSets_perm_flatMap_of_tops_perm {N : ℕ} {st : BlossomState N} {L : List (Blossom N)}
    (h : st.tops.Perm L) : st.allOddSets.Perm (L.flatMap Blossom.oddSets) :=
  h.flatMap fun _ _ => List.Perm.refl _

theorem effY_allOddSets_congr_add {N : ℕ} {st₁ st₂ : BlossomState N} {u : Fin N} {a b : ℝ}
    (hy : st₁.y u = st₂.y u + a)
    (hs : ((st₁.tops.flatMap Blossom.oddSets).map fun p => if u ∈ p.1 then p.2 else 0).sum =
      ((st₂.tops.flatMap Blossom.oddSets).map fun p => if u ∈ p.1 then p.2 else 0).sum + b) :
    effY st₁.y st₁.allOddSets u = effY st₂.y st₂.allOddSets u + (a + b) :=
  effY_congr_add hy hs

theorem dualLHS_allOddSets_congr {N : ℕ} {st₁ st₂ : BlossomState N} {u v : Fin N}
    (hyu : st₁.y u = st₂.y u) (hyv : st₁.y v = st₂.y v)
    (hs : ((st₁.tops.flatMap Blossom.oddSets).map fun p => if inCut p.1 u v then p.2 else 0).sum =
      ((st₂.tops.flatMap Blossom.oddSets).map fun p => if inCut p.1 u v then p.2 else 0).sum) :
    dualLHS st₁.y st₁.allOddSets u v = dualLHS st₂.y st₂.allOddSets u v :=
  dualLHS_congr hyu hyv hs

theorem outerVertCount_le {N : ℕ} (st : BlossomState N) : st.outerVertCount ≤ N := by
  have := List.countP_le_length (l := List.finRange N) (p := fun v => st.label v == .outer)
  rwa [List.length_finRange] at this

theorem outerVertCount_eq_of_label_eq {N : ℕ} {st₁ st₂ : BlossomState N}
    (h : st₁.label = st₂.label) : st₁.outerVertCount = st₂.outerVertCount := by
  simp [outerVertCount, h]

theorem outerVertCount_mono {N : ℕ} {st₁ st₂ : BlossomState N}
    (h : ∀ v : Fin N, st₁.label v = .outer → st₂.label v = .outer) :
    st₁.outerVertCount ≤ st₂.outerVertCount := by
  unfold outerVertCount
  have hgen : ∀ (L : List (Fin N)) (p q : Fin N → Bool),
      (∀ x ∈ L, p x = true → q x = true) → L.countP p ≤ L.countP q := by
    intro L p q hm
    induction L with
    | nil => simp
    | cons a tl ihr =>
      simp only [List.countP_cons]
      have h1 := hm a (by simp)
      have h2 := ihr fun x hx => hm x (List.mem_cons_of_mem _ hx)
      cases hp : p a <;> cases hq : q a <;> simp_all; omega
  exact hgen (List.finRange N) _ _ fun x _ hx => by
    have : st₁.label x = .outer := by simpa using hx
    simp [h x this]

theorem outerVertCount_lt {N : ℕ} {st₁ st₂ : BlossomState N}
    (h : ∀ v : Fin N, st₁.label v = .outer → st₂.label v = .outer)
    {v₀ : Fin N} (h1 : st₁.label v₀ ≠ .outer) (h2 : st₂.label v₀ = .outer) :
    st₁.outerVertCount < st₂.outerVertCount := by
  unfold outerVertCount
  have hgen : ∀ (L : List (Fin N)) (p q : Fin N → Bool),
      (∀ x ∈ L, p x = true → q x = true) →
      (∃ x ∈ L, p x = false ∧ q x = true) → L.countP p < L.countP q := by
    intro L p q hm hex
    induction L with
    | nil => obtain ⟨_, hmem, _⟩ := hex; simp at hmem
    | cons a rest ihr =>
      have hle_rest : rest.countP p ≤ rest.countP q := by
        have hm' : ∀ x ∈ rest, p x = true → q x = true :=
          fun x hx => hm x (List.mem_cons_of_mem _ hx)
        clear hex ihr hm
        induction rest with
        | nil => simp
        | cons b tl ihl =>
          simp only [List.countP_cons]
          have hb := hm' b (by simp)
          have htl := ihl fun x hx => hm' x (List.mem_cons_of_mem _ hx)
          cases hp : p b <;> cases hq : q b <;> simp_all; omega
      simp only [List.countP_cons]
      obtain ⟨x, hx, hpx, hqx⟩ := hex
      rcases List.mem_cons.mp hx with rfl | hxr
      · simp [hpx, hqx]; omega
      · have hlt_rest := ihr (fun y hy => hm y (List.mem_cons_of_mem _ hy)) ⟨x, hxr, hpx, hqx⟩
        have ha := hm a (by simp)
        cases hp : p a <;> cases hq : q a <;> simp_all
  refine hgen (List.finRange N) _ _ (fun x _ hx => ?_) ⟨v₀, List.mem_finRange _, ?_, ?_⟩
  · have : st₁.label x = .outer := by simpa using hx
    simp [h x this]
  · simp [h1]
  · simp [h2]

theorem nonOuterNodeCount_eq_of_sum_eq {N : ℕ} [NeZero N] {st₁ st₂ : BlossomState N}
    (h : ((st₁.tops.filter fun B => st₁.label B.base != .outer).map Blossom.nodeCount).sum =
      ((st₂.tops.filter fun B => st₂.label B.base != .outer).map Blossom.nodeCount).sum) :
    st₁.nonOuterNodeCount = st₂.nonOuterNodeCount := h

theorem nonOuterNodeCount_le_of_sum_le {N : ℕ} [NeZero N] {st₁ st₂ : BlossomState N}
    (h : ((st₁.tops.filter fun B => st₁.label B.base != .outer).map Blossom.nodeCount).sum ≤
      ((st₂.tops.filter fun B => st₂.label B.base != .outer).map Blossom.nodeCount).sum) :
    st₁.nonOuterNodeCount ≤ st₂.nonOuterNodeCount := h

theorem nonOuterNodeCount_add_one_le_of_sum {N : ℕ} [NeZero N] {st₁ st₂ : BlossomState N}
    (h : ((st₁.tops.filter fun B => st₁.label B.base != .outer).map Blossom.nodeCount).sum + 1 ≤
      ((st₂.tops.filter fun B => st₂.label B.base != .outer).map Blossom.nodeCount).sum) :
    st₁.nonOuterNodeCount + 1 ≤ st₂.nonOuterNodeCount := h

theorem potential_eq_of_counts_eq {N : ℕ} [NeZero N] {st₁ st₂ : BlossomState N}
    (h1 : st₁.outerVertCount = st₂.outerVertCount)
    (h2 : st₁.nonOuterNodeCount = st₂.nonOuterNodeCount) :
    st₁.potential = st₂.potential := by
  simp [potential, h1, h2]

theorem potential_lt_of_outer_lt {N : ℕ} [NeZero N] {st₁ st₂ : BlossomState N}
    (h1 : st₁.outerVertCount < st₂.outerVertCount)
    (h2 : st₂.nonOuterNodeCount ≤ st₁.nonOuterNodeCount) :
    st₂.potential < st₁.potential := by
  have := st₂.outerVertCount_le
  unfold potential
  omega

theorem potential_lt_of_nonOuter_lt {N : ℕ} [NeZero N] {st₁ st₂ : BlossomState N}
    (h1 : st₁.outerVertCount ≤ st₂.outerVertCount)
    (h2 : st₂.nonOuterNodeCount < st₁.nonOuterNodeCount) :
    st₂.potential < st₁.potential := by
  unfold potential
  omega

theorem unmatchedCount_eq_of_topMatches_nil {N : ℕ} {st : BlossomState N}
    (h : st.topMatches = []) : st.unmatchedCount = st.tops.length := by
  simp [unmatchedCount, h]

theorem two_mul_matches_lt_tops_of_unmatchedCount_pos {N : ℕ} {st : BlossomState N}
    (h : 0 < st.unmatchedCount) : 2 * st.topMatches.length < st.tops.length := by
  unfold unmatchedCount at h; omega

theorem two_mul_matches_eq_tops_of_unmatchedCount_eq_zero {N : ℕ} {st : BlossomState N}
    (h0 : st.unmatchedCount = 0) (hle : 2 * st.topMatches.length ≤ st.tops.length) :
    2 * st.topMatches.length = st.tops.length := by
  unfold unmatchedCount at h0; omega

theorem unmatchedCount_eq_of_sub {N : ℕ} {st₁ st₂ : BlossomState N}
    (h : st₁.tops.length - 2 * st₁.topMatches.length =
      st₂.tops.length - 2 * st₂.topMatches.length) :
    st₁.unmatchedCount = st₂.unmatchedCount := h

theorem unmatchedCount_add_two_eq {N : ℕ} {st₁ st₂ : BlossomState N}
    (ht : st₂.tops.length = st₁.tops.length)
    (hm : st₂.topMatches.length = st₁.topMatches.length + 1)
    (hle : 2 * st₂.topMatches.length ≤ st₂.tops.length) :
    st₂.unmatchedCount + 2 = st₁.unmatchedCount := by
  unfold unmatchedCount; omega

end BlossomState

/-- Complete primal-dual and alternating-forest invariant for Edmonds' algorithm. -/
structure BlossomInv {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ) (st : BlossomState N) : Prop where
  tops_valid : ∀ B ∈ st.tops, B.IsValid
  tops_partition : (st.tops.flatMap Blossom.verts).Perm (List.finRange N)
  dual_feas : ∀ u v : Fin N, u ≠ v → dualLHS st.y st.allOddSets u v ≤ w u v
  cycle_tight : ∀ B ∈ st.tops, ∀ e ∈ B.cycleEdgesAll,
    dualLHS st.y st.allOddSets e.1 e.2 = w e.1 e.2
  topMatches_nodup : (endpoints st.topMatches).Nodup
  topMatches_bases : ∀ e ∈ st.topMatches,
    (∃ B₁ ∈ st.tops, e.1 = B₁.base) ∧ (∃ B₂ ∈ st.tops, e.2 = B₂.base)
  topMatches_tight : ∀ e ∈ st.topMatches, dualLHS st.y st.allOddSets e.1 e.2 = w e.1 e.2
  label_uniform : ∀ B ∈ st.tops, ∀ v ∈ B.verts, st.label v = st.label B.base
  free_spec : ∀ B ∈ st.tops, st.label B.base = .free →
    st.parent B.base = none ∧ B.base ∈ endpoints st.topMatches
  outer_spec : ∀ B ∈ st.tops, st.label B.base = .outer →
    (st.parent B.base = none ∧ B.base ∉ endpoints st.topMatches ∧ st.depth B.base = 0) ∨
    (∃ p B_p, st.parent B.base = some (p, B.base) ∧ B_p ∈ st.tops ∧ p = B_p.base ∧
      st.label B_p.base = .inner ∧ st.depth B_p.base < st.depth B.base ∧
      memUndir (p, B.base) st.topMatches)
  inner_spec : ∀ B ∈ st.tops, st.label B.base = .inner →
    B.base ∈ endpoints st.topMatches ∧
    (∃ p c B_p, st.parent B.base = some (p, c) ∧ c ∈ B.verts ∧ B_p ∈ st.tops ∧ p ∈ B_p.verts ∧
      st.label B_p.base = .outer ∧ st.depth B_p.base < st.depth B.base ∧
      dualLHS st.y st.allOddSets p c = w p c)
  match_label_compat : ∀ e ∈ st.topMatches,
    (st.label e.1 = .free ∧ st.label e.2 = .free) ∨
    (st.label e.1 = .inner ∧ st.label e.2 = .outer ∧ st.parent e.2 = some (e.1, e.2)) ∨
    (st.label e.1 = .outer ∧ st.label e.2 = .inner ∧ st.parent e.1 = some (e.2, e.1))

/-! ### Structural consequences of `BlossomInv` -/

namespace BlossomInv

variable {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ} {st : BlossomState N}

theorem nodup_verts (h : BlossomInv w st) : (st.tops.flatMap Blossom.verts).Nodup :=
  h.tops_partition.nodup_iff.mpr (List.nodup_finRange N)

private theorem nodup_flatMap_eq_of_mem {α β : Type*} {f : α → List β} {L : List α}
    (hnd : (L.flatMap f).Nodup) {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    {x : β} (hxa : x ∈ f a) (hxb : x ∈ f b) : a = b := by
  induction L with
  | nil => simp at ha
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.2.2 x hxa x (List.mem_flatMap.mpr ⟨b, hb', hxb⟩) rfl)
    · exact False.elim (hnd.2.2 x hxb x (List.mem_flatMap.mpr ⟨a, ha', hxa⟩) rfl)
    · exact ih hnd.2.1 ha' hb'

theorem eq_of_mem_verts (h : BlossomInv w st) {B₁ B₂ : Blossom N}
    (h1 : B₁ ∈ st.tops) (h2 : B₂ ∈ st.tops) {v : Fin N}
    (hv1 : v ∈ B₁.verts) (hv2 : v ∈ B₂.verts) : B₁ = B₂ :=
  nodup_flatMap_eq_of_mem h.nodup_verts h1 h2 hv1 hv2

theorem eq_of_base_eq (h : BlossomInv w st) {B₁ B₂ : Blossom N}
    (h1 : B₁ ∈ st.tops) (h2 : B₂ ∈ st.tops) (hb : B₁.base = B₂.base) : B₁ = B₂ :=
  h.eq_of_mem_verts h1 h2 (h.tops_valid B₁ h1).base_mem_verts
    (hb ▸ (h.tops_valid B₂ h2).base_mem_verts)

theorem exists_owner (h : BlossomInv w st) (v : Fin N) :
    ∃ B ∈ st.tops, v ∈ B.verts := by
  have hv : v ∈ st.tops.flatMap Blossom.verts :=
    h.tops_partition.mem_iff.mpr (List.mem_finRange v)
  exact List.mem_flatMap.mp hv

theorem nodup_tops (h : BlossomInv w st) : st.tops.Nodup := by
  have hnd := h.nodup_verts
  have hval := h.tops_valid
  generalize st.tops = L at hnd hval
  induction L with
  | nil => simp
  | cons B rest ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    rw [List.nodup_cons]
    refine ⟨?_, ih hnd.2.1 (fun B' hB' => hval B' (List.mem_cons_of_mem _ hB'))⟩
    intro hmem
    have hb := (hval B (by simp)).base_mem_verts
    exact hnd.2.2 B.base hb B.base (List.mem_flatMap.mpr ⟨B, hmem, hb⟩) rfl

theorem nodup_bases (h : BlossomInv w st) : (st.tops.map Blossom.base).Nodup := by
  rw [List.nodup_map_iff_inj_on h.nodup_tops]
  intro B₁ h1 B₂ h2 hb
  exact h.eq_of_base_eq h1 h2 hb

theorem tops_length_le (h : BlossomInv w st) : st.tops.length ≤ N := by
  have hlen : (st.tops.flatMap Blossom.verts).length = N := by
    rw [h.tops_partition.length_eq, List.length_finRange]
  rw [List.length_flatMap] at hlen
  have hle : ∀ L : List (Blossom N), (∀ B ∈ L, B.IsValid) →
      L.length ≤ (L.map fun B => B.verts.length).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons B rest ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := (hL B (by simp)).pos_length_verts
      have h2 := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
      omega
  have := hle st.tops h.tops_valid
  omega

theorem endpoints_topMatches_subset_bases (h : BlossomInv w st) :
    endpoints st.topMatches ⊆ st.tops.map Blossom.base := by
  intro v hv
  obtain ⟨e, he, rfl | rfl⟩ := mem_endpoints.mp hv
  · obtain ⟨⟨B₁, h1, hEq⟩, _⟩ := h.topMatches_bases e he
    exact List.mem_map.mpr ⟨B₁, h1, hEq.symm⟩
  · obtain ⟨_, ⟨B₂, h2, hEq⟩⟩ := h.topMatches_bases e he
    exact List.mem_map.mpr ⟨B₂, h2, hEq.symm⟩

theorem two_mul_matches_le_tops (h : BlossomInv w st) :
    2 * st.topMatches.length ≤ st.tops.length := by
  have h1 := h.topMatches_nodup.subperm h.endpoints_topMatches_subset_bases
  have h2 := h1.length_le
  rw [length_endpoints, List.length_map] at h2
  exact h2

theorem sum_nodeCount_le (h : BlossomInv w st) :
    2 * (st.tops.map Blossom.nodeCount).sum + st.tops.length ≤ N := by
  have hlen : (st.tops.flatMap Blossom.verts).length = N := by
    rw [h.tops_partition.length_eq, List.length_finRange]
  rw [List.length_flatMap] at hlen
  have hsum : ∀ L : List (Blossom N), (∀ B ∈ L, B.IsValid) →
      2 * (L.map Blossom.nodeCount).sum + L.length ≤ (L.map fun B => B.verts.length).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons B rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := (hL B (by simp)).nodeCount_two_mul_add_one_le
      have h2 := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
      omega
  have := hsum st.tops h.tops_valid
  omega

theorem potential_le (h : BlossomInv w st) : st.potential ≤ 2 * N := by
  unfold BlossomState.potential BlossomState.nonOuterNodeCount
  have hfilt : ((st.tops.filter fun B => st.label B.base != .outer).map Blossom.nodeCount).sum ≤
      (st.tops.map Blossom.nodeCount).sum := by
    have hsub := List.filter_sublist (l := st.tops) (p := fun B => st.label B.base != .outer)
    exact (hsub.map Blossom.nodeCount).sum_le_sum (fun _ _ => Nat.zero_le _)
  have hnc := h.sum_nodeCount_le
  omega

theorem dualLHS_eq_effY_of_ne_top (h : BlossomInv w st) {B₁ B₂ : Blossom N}
    (h1 : B₁ ∈ st.tops) (h2 : B₂ ∈ st.tops) (hne : B₁ ≠ B₂)
    {u v : Fin N} (hu : u ∈ B₁.verts) (hv : v ∈ B₂.verts) :
    dualLHS st.y st.allOddSets u v =
      effY st.y st.allOddSets u + effY st.y st.allOddSets v := by
  apply dualLHS_eq_effY_add_effY
  intro p hp ⟨hup, hvp⟩
  obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp
  have hsub := (h.tops_valid B hB).oddSets_props p hpB |>.2.2.2
  have huB : u ∈ B.verts := Blossom.mem_vertSet_iff.mp (hsub hup)
  have hvB : v ∈ B.verts := Blossom.mem_vertSet_iff.mp (hsub hvp)
  have hB1 : B = B₁ := h.eq_of_mem_verts hB h1 huB hu
  have hB2 : B = B₂ := h.eq_of_mem_verts hB h2 hvB hv
  exact hne (hB1.symm.trans hB2)

theorem even_tops_length (h : BlossomInv w st) (hN : Even N) : Even st.tops.length := by
  have hlen : (st.tops.flatMap Blossom.verts).length = N := by
    rw [h.tops_partition.length_eq, List.length_finRange]
  rw [List.length_flatMap] at hlen
  have hmod : ∀ L : List (Blossom N), (∀ B ∈ L, Odd B.verts.length) →
      (L.map fun B => B.verts.length).sum % 2 = L.length % 2 := by
    intro L hL
    induction L with
    | nil => simp
    | cons B rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      obtain ⟨k, hk⟩ := hL B (by simp)
      have hr := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
      omega
  have hm := hmod st.tops (fun B hB => (h.tops_valid B hB).odd_length_verts)
  rw [hlen] at hm
  obtain ⟨k, hk⟩ := hN
  refine ⟨st.tops.length / 2, ?_⟩
  omega

theorem exists_two_outer_of_unmatched (h : BlossomInv w st) (hN : Even N)
    (hunm : 2 * st.topMatches.length < st.tops.length) :
    ∃ B₁ ∈ st.tops, ∃ B₂ ∈ st.tops, B₁ ≠ B₂ ∧
      st.label B₁.base = .outer ∧ st.label B₂.base = .outer := by
  let U := st.tops.filter fun B => decide (B.base ∉ endpoints st.topMatches)
  have hU_len : U.length + 2 * st.topMatches.length = st.tops.length := by
    have hsplit : ∀ (p : Blossom N → Bool) (L : List (Blossom N)),
        (L.filter p).length + (L.filter fun x => !p x).length = L.length := by
      intro p L; induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.filter_cons, List.length_cons]
        cases p a <;> simp <;> omega
    have hsp := hsplit (fun B : Blossom N => decide (B.base ∉ endpoints st.topMatches)) st.tops
    have hmatch_filt :
        (st.tops.filter fun B => !decide (B.base ∉ endpoints st.topMatches)).length =
        2 * st.topMatches.length := by
      have hperm : ((st.tops.filter fun B => !decide (B.base ∉ endpoints st.topMatches)).map
          Blossom.base).Perm (endpoints st.topMatches) := by
        rw [List.perm_ext_iff_of_nodup]
        · intro x
          simp only [List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
            decide_eq_false_iff_not, not_not]
          constructor
          · rintro ⟨B, ⟨_, hmem⟩, rfl⟩; exact hmem
          · intro hx
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp (h.endpoints_topMatches_subset_bases hx)
            exact ⟨B, ⟨hB, hx⟩, rfl⟩
        · exact ((List.filter_sublist).map Blossom.base).nodup h.nodup_bases
        · exact h.topMatches_nodup
      have := hperm.length_eq
      rw [List.length_map, length_endpoints] at this
      exact this
    rw [hmatch_filt] at hsp
    exact hsp
  have hEven := h.even_tops_length hN
  have hU_ge2 : 2 ≤ U.length := by
    obtain ⟨k, hk⟩ := hEven
    omega
  have hU_nd : U.Nodup := (List.filter_sublist).nodup h.nodup_tops
  cases hU : U with
  | nil => rw [hU] at hU_ge2; simp at hU_ge2
  | cons B₁ rest =>
    cases rest with
    | nil => rw [hU] at hU_ge2; simp at hU_ge2
    | cons B₂ tl =>
      have hB1U : B₁ ∈ U := by rw [hU]; simp
      have hB2U : B₂ ∈ U := by rw [hU]; simp
      have hne : B₁ ≠ B₂ := by
        rw [hU, List.nodup_cons] at hU_nd
        intro hEq; subst hEq; exact hU_nd.1 (by simp)
      have hB1 : B₁ ∈ st.tops ∧ B₁.base ∉ endpoints st.topMatches := by
        simpa [U, List.mem_filter] using hB1U
      have hB2 : B₂ ∈ st.tops ∧ B₂.base ∉ endpoints st.topMatches := by
        simpa [U, List.mem_filter] using hB2U
      have houter : ∀ B ∈ st.tops, B.base ∉ endpoints st.topMatches → st.label B.base = .outer := by
        intro B hB hnot
        cases hlbl : st.label B.base
        · exact absurd (h.free_spec B hB hlbl).2 hnot
        · rfl
        · exact absurd (h.inner_spec B hB hlbl).1 hnot
      exact ⟨B₁, hB1.1, B₂, hB2.1, hne, houter B₁ hB1.1 hB1.2, houter B₂ hB2.1 hB2.2⟩

theorem partner_of_mem_endpoints (h : BlossomInv w st) {v : Fin N}
    (hv : v ∈ endpoints st.topMatches) :
    ∃ u : Fin N, memUndir (v, u) st.topMatches ∧ u ≠ v := by
  obtain ⟨e, he, hve⟩ := mem_endpoints.mp hv
  have hne : e.1 ≠ e.2 := by
    have hnd := h.topMatches_nodup
    generalize st.topMatches = M at hnd he
    induction M with
    | nil => simp at he
    | cons a rest ih =>
      simp only [endpoints, List.nodup_cons, List.mem_cons] at hnd
      rcases List.mem_cons.mp he with rfl | he'
      · intro hEq; exact hnd.1 (Or.inl hEq)
      · exact ih hnd.2.2 he'
  rcases hve with rfl | rfl
  · exact ⟨e.2, Or.inl he, hne.symm⟩
  · exact ⟨e.1, Or.inr he, hne⟩

theorem unique_partner (h : BlossomInv w st) {v u₁ u₂ : Fin N}
    (h1 : memUndir (v, u₁) st.topMatches) (h2 : memUndir (v, u₂) st.topMatches) : u₁ = u₂ := by
  have hnd := h.topMatches_nodup
  generalize st.topMatches = M at hnd h1 h2
  induction M with
  | nil => simp [memUndir] at h1
  | cons e rest ih =>
    simp only [endpoints, List.nodup_cons, List.mem_cons] at hnd
    have h1' : (v = e.1 ∧ u₁ = e.2) ∨ (v = e.2 ∧ u₁ = e.1) ∨ memUndir (v, u₁) rest := by
      rcases h1 with h1 | h1 <;> rcases List.mem_cons.mp h1 with heq | hmem
      · left; exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · right; right; exact Or.inl hmem
      · right; left; exact ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
      · right; right; exact Or.inr hmem
    have h2' : (v = e.1 ∧ u₂ = e.2) ∨ (v = e.2 ∧ u₂ = e.1) ∨ memUndir (v, u₂) rest := by
      rcases h2 with h2 | h2 <;> rcases List.mem_cons.mp h2 with heq | hmem
      · left; exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · right; right; exact Or.inl hmem
      · right; left; exact ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
      · right; right; exact Or.inr hmem
    have hv_rest : ∀ u, memUndir (v, u) rest → v ∈ endpoints rest := by
      intro u hu
      rcases hu with hm | hm
      · exact mem_endpoints.mpr ⟨(v, u), hm, Or.inl rfl⟩
      · exact mem_endpoints.mpr ⟨(u, v), hm, Or.inr rfl⟩
    rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hr1
    · rcases h2' with ⟨_, rfl⟩ | ⟨heq, _⟩ | hr2
      · rfl
      · exact absurd (Or.inl heq) hnd.1
      · exact absurd (Or.inr (hv_rest u₂ hr2)) hnd.1
    · rcases h2' with ⟨heq, _⟩ | ⟨_, rfl⟩ | hr2
      · exact absurd (Or.inl heq.symm) hnd.1
      · rfl
      · exact absurd (hv_rest u₂ hr2) hnd.2.1
    · rcases h2' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hr2
      · exact absurd (Or.inr (hv_rest u₁ hr1)) hnd.1
      · exact absurd (hv_rest u₁ hr1) hnd.2.1
      · exact ih hnd.2.2 hr1 hr2

private theorem endpoints_flatMap_internal {L : List (Blossom N)}
    (hval : ∀ B ∈ L, B.IsValid) :
    (L.map Blossom.base ++ endpoints (L.flatMap Blossom.internalMatching)).Perm
      (L.flatMap Blossom.verts) := by
  induction L with
  | nil => simp [endpoints]
  | cons B rest ih =>
    simp only [List.map_cons, List.flatMap_cons, endpoints_append, List.cons_append]
    have hB := (hval B (by simp)).endpoints_internalMatching_perm
    have hR := ih (fun C hC => hval C (List.mem_cons_of_mem _ hC))
    have hstep : (B.base :: (rest.map Blossom.base ++
        (endpoints B.internalMatching ++ endpoints (rest.flatMap Blossom.internalMatching)))).Perm
        ((B.base :: endpoints B.internalMatching) ++
          (rest.map Blossom.base ++ endpoints (rest.flatMap Blossom.internalMatching))) := by
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_cons, List.count_append]
      omega
    exact hstep.trans (hB.append hR)

private theorem endpoints_perm_of_perm {α : Type*} {M₁ M₂ : List (α × α)} (h : M₁.Perm M₂) :
    (endpoints M₁).Perm (endpoints M₂) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact List.Perm.cons _ (List.Perm.cons _ ih)
  | swap x y l =>
    simp only [endpoints]
    exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans <|
      (List.Perm.swap _ _ _).trans <|
        (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans <|
          List.Perm.cons _ (List.Perm.swap _ _ _)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- When every top-level blossom is matched, `st.fullMatching` is a minimum-weight perfect
matching on `Fin N` (certified by complementary slackness). -/
theorem optimality_of_all_matched (h : BlossomInv w st)
    (hall : 2 * st.topMatches.length = st.tops.length) :
    IsPerfectMatching st.fullMatching ∧
    ∀ M : List (Fin N × Fin N), IsPerfectMatching M →
      edgeListCost w st.fullMatching ≤ edgeListCost w M := by
  have hbase_perm : (endpoints st.topMatches).Perm (st.tops.map Blossom.base) := by
    obtain ⟨l, hlp, hls⟩ := h.topMatches_nodup.subperm h.endpoints_topMatches_subset_bases
    have hlen : l.length = (st.tops.map Blossom.base).length := by
      rw [hlp.length_eq, length_endpoints, List.length_map, hall]
    rw [hls.eq_of_length hlen] at hlp
    exact hlp.symm
  have hPM : IsPerfectMatching st.fullMatching := by
    apply isPerfectMatching_of_perm
    unfold BlossomState.fullMatching
    rw [endpoints_append]
    exact ((hbase_perm.append_right _).trans
      (endpoints_flatMap_internal h.tops_valid)).trans h.tops_partition
  refine ⟨hPM, ?_⟩
  apply isMinWeightPerfectMatching_of_complementary_slackness h.dual_feas
  · intro p hp
    obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp
    have hpr := (h.tops_valid B hB).oddSets_props p hpB
    exact ⟨hpr.1, hpr.2.1⟩
  · exact hPM
  · intro e he
    simp only [BlossomState.fullMatching, List.mem_append, List.mem_flatMap] at he
    rcases he with htop | ⟨B, hB, hBi⟩
    · exact h.topMatches_tight e htop
    · exact h.cycle_tight B hB e ((h.tops_valid B hB).internalMatching_subset_cycleEdgesAll hBi)
  · intro p hp
    obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp
    have hp_sub : p.1 ⊆ B.vertSet := ((h.tops_valid B hB).oddSets_props p hpB).2.2.2
    rw [BlossomState.fullMatching, cutCount_append]
    have hflat : cutCount (st.tops.flatMap Blossom.internalMatching) p.1 =
        cutCount B.internalMatching p.1 := by
      have hsum : ∀ L : List (Blossom N),
          cutCount (L.flatMap Blossom.internalMatching) p.1 =
          (L.map fun C => cutCount C.internalMatching p.1).sum := by
        intro L; induction L with
        | nil => simp
        | cons C rest ih => simp [List.flatMap_cons, cutCount_append, ih]
      rw [hsum]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
      have hsingle : ∀ (f : Blossom N → ℕ) (L : List (Blossom N)) (idx : ℕ)
          (hidx : idx < L.length),
          (∀ j (hj : j < L.length), j ≠ idx → f (L[j]'hj) = 0) →
          (L.map f).sum = f (L[idx]'hidx) := by
        intro f L
        induction L with
        | nil => intro _ h0; simp at h0
        | cons a rest ih =>
          intro idx hidx hz'
          cases idx with
          | zero =>
            simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero]
            have hrest0 : (rest.map f).sum = 0 := by
              apply List.sum_eq_zero
              intro y hy
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
              exact hz' (j + 1) (by simp; omega) (by omega)
            omega
          | succ idx' =>
            simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ]
            have ha0 : f a = 0 := hz' 0 (by simp) (by omega)
            rw [ha0, zero_add]
            exact ih idx' (by simp at hidx; omega)
              (fun j hj hne => hz' (j + 1) (by simp; omega) (by omega))
      apply hsingle (fun C => cutCount C.internalMatching p.1) st.tops k hk
      intro j hj hjk
      apply cutCount_eq_zero_of_forall
      intro e he
      have hCj := h.tops_valid (st.tops[j]'hj) (List.getElem_mem hj)
      have hce := hCj.internalMatching_subset_cycleEdgesAll he
      have ⟨h1, h2⟩ := hCj.mem_verts_of_mem_cycleEdgesAll hce
      have hneB : st.tops[j]'hj ≠ st.tops[k]'hk := fun hEq =>
        hjk (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup_tops)
          (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hk⟩) hEq))
      have hn1 : e.1 ∉ p.1 := fun hm =>
        hneB (h.eq_of_mem_verts (List.getElem_mem hj) (List.getElem_mem hk) h1
          (Blossom.mem_vertSet_iff.mp (hp_sub hm)))
      have hn2 : e.2 ∉ p.1 := fun hm =>
        hneB (h.eq_of_mem_verts (List.getElem_mem hj) (List.getElem_mem hk) h2
          (Blossom.mem_vertSet_iff.mp (hp_sub hm)))
      exact inCut_eq_false_of_not_mem hn1 hn2
    have htopCut : cutCount st.topMatches p.1 = if B.base ∈ p.1 then 1 else 0 := by
      have hB_matched : B.base ∈ endpoints st.topMatches :=
        hbase_perm.mem_iff.mpr (List.mem_map.mpr ⟨B, hB, rfl⟩)
      obtain ⟨e₀, he₀, hBe₀⟩ := mem_endpoints.mp hB_matched
      have hpermM : st.topMatches.Perm (e₀ :: st.topMatches.erase e₀) :=
        List.perm_cons_erase he₀
      have hpe : (endpoints st.topMatches).Perm (endpoints (e₀ :: st.topMatches.erase e₀)) :=
        endpoints_perm_of_perm hpermM
      have hndM : (endpoints (e₀ :: st.topMatches.erase e₀)).Nodup :=
        hpe.nodup_iff.mp h.topMatches_nodup
      rw [cutCount_perm hpermM, cutCount_cons]
      have herase0 : cutCount (st.topMatches.erase e₀) p.1 = 0 := by
        apply cutCount_eq_zero_of_forall
        intro e he
        have heM : e ∈ st.topMatches := List.mem_of_mem_erase he
        have hBnot : B.base ∉ endpoints (st.topMatches.erase e₀) := by
          simp only [endpoints, List.nodup_cons, List.mem_cons] at hndM
          rcases hBe₀ with hB1 | hB2
          · rw [hB1]; exact fun hm => hndM.1 (Or.inr hm)
          · rw [hB2]; exact hndM.2.1
        have hnot_in : ∀ v, (∃ C ∈ st.tops, v = C.base) → v ≠ B.base → v ∉ p.1 := by
          rintro v ⟨C, hC, rfl⟩ hne hm
          have hCB := h.eq_of_mem_verts hC hB (h.tops_valid C hC).base_mem_verts
            (Blossom.mem_vertSet_iff.mp (hp_sub hm))
          exact hne (congrArg Blossom.base hCB)
        obtain ⟨hb1, hb2⟩ := h.topMatches_bases e heM
        have hne1 : e.1 ≠ B.base := fun hEq => hBnot (mem_endpoints.mpr ⟨e, he, Or.inl hEq.symm⟩)
        have hne2 : e.2 ≠ B.base := fun hEq => hBnot (mem_endpoints.mpr ⟨e, he, Or.inr hEq.symm⟩)
        exact inCut_eq_false_of_not_mem (hnot_in e.1 hb1 hne1) (hnot_in e.2 hb2 hne2)
      rw [herase0, Nat.add_zero]
      have hne0 : e₀.1 ≠ e₀.2 := by
        simp only [endpoints, List.nodup_cons, List.mem_cons] at hndM
        intro hEq; exact hndM.1 (Or.inl hEq)
      obtain ⟨⟨C₁, hC₁, he1⟩, ⟨C₂, hC₂, he2⟩⟩ := h.topMatches_bases e₀ he₀
      rcases hBe₀ with hB1 | hB2
      · have hnot2 : e₀.2 ∉ p.1 := fun hm => by
          have hCB := h.eq_of_mem_verts hC₂ hB (he2 ▸ (h.tops_valid C₂ hC₂).base_mem_verts)
            (Blossom.mem_vertSet_iff.mp (hp_sub hm))
          exact hne0 (hB1.symm.trans ((congrArg Blossom.base hCB.symm).trans he2.symm))
        rw [← hB1]
        by_cases hm : B.base ∈ p.1
        · simp [hm, inCut_eq_true_of_mem_left hm hnot2]
        · simp [hm, inCut_eq_false_of_not_mem hm hnot2]
      · have hnot1 : e₀.1 ∉ p.1 := fun hm => by
          have hCB := h.eq_of_mem_verts hC₁ hB (he1 ▸ (h.tops_valid C₁ hC₁).base_mem_verts)
            (Blossom.mem_vertSet_iff.mp (hp_sub hm))
          exact hne0 ((he1.trans (congrArg Blossom.base hCB)).trans hB2)
        rw [← hB2]
        by_cases hm : B.base ∈ p.1
        · simp [hm, inCut_eq_true_of_mem_right hnot1 hm]
        · simp [hm, inCut_eq_false_of_not_mem hnot1 hm]
    rw [hflat, (h.tops_valid B hB).cutCount_internalMatching hpB, htopCut]
    by_cases hm : B.base ∈ p.1 <;> simp [hm]

end BlossomInv

/-! ### `O(N)` owner and effective-potential tables -/

/-- Fill `f` on every vertex `v ∈ L` with `val` in `L.length` ticks. -/
def fillVerts {N : ℕ} {α : Type*} (L : List (Fin N)) (val : α) (f : Fin N → α) :
    TimeM ℕ (Fin N → α) :=
  match L with
  | [] => pure f
  | v :: rest => do
      let _ ← TimeM.tick 1
      fillVerts rest val (fun x => if x = v then val else f x)

theorem fillVerts_time {N : ℕ} {α : Type*} (L : List (Fin N)) (val : α) (f : Fin N → α) :
    (fillVerts L val f).time = L.length := by
  induction L generalizing f with
  | nil => simp [fillVerts]
  | cons v rest ih =>
    simp only [fillVerts, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

theorem fillVerts_apply {N : ℕ} {α : Type*} (L : List (Fin N)) (val : α) (f : Fin N → α)
    (x : Fin N) :
    (fillVerts L val f).ret x = if x ∈ L then val else f x := by
  induction L generalizing f with
  | nil => simp [fillVerts]
  | cons v rest ih =>
    simp only [fillVerts, TimeM.ret_bind, ih, List.mem_cons]
    by_cases hxr : x ∈ rest
    · simp [hxr]
    · by_cases hxv : x = v <;> simp [hxr, hxv]

/-- Compute `owner : Fin N → Fin N` mapping every `v ∈ B.verts` to `B.base` in `O(N)` ticks. -/
def computeOwner {N : ℕ} [NeZero N] (tops : List (Blossom N)) : TimeM ℕ (Fin N → Fin N) :=
  let rec go (L : List (Blossom N)) (f : Fin N → Fin N) : TimeM ℕ (Fin N → Fin N) :=
    match L with
    | [] => pure f
    | B :: rest => do
        let _ ← TimeM.tick 1
        let f' ← fillVerts B.verts B.base f
        go rest f'
  go tops (fun _ => 0)

theorem computeOwner_time_le {N : ℕ} [NeZero N] (tops : List (Blossom N)) :
    (computeOwner tops).time ≤ (tops.flatMap Blossom.verts).length + tops.length := by
  have hgo : ∀ (L : List (Blossom N)) (f : Fin N → Fin N),
      (computeOwner.go L f).time ≤ (L.flatMap Blossom.verts).length + L.length := by
    intro L
    induction L with
    | nil => intro _; simp [computeOwner.go]
    | cons B rest ih =>
      intro f
      simp only [computeOwner.go, TimeM.time_bind, TimeM.time_tick, fillVerts_time,
        List.flatMap_cons, List.length_append, List.length_cons]
      have := ih (fillVerts B.verts B.base f).ret
      omega
  exact hgo tops (fun _ => 0)

theorem computeOwner_apply {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ} {st : BlossomState N}
    (h : BlossomInv w st) {B : Blossom N} (hB : B ∈ st.tops) {v : Fin N} (hv : v ∈ B.verts) :
    (computeOwner st.tops).ret v = B.base := by
  have hgo : ∀ (L : List (Blossom N)) (f : Fin N → Fin N),
      (L.flatMap Blossom.verts).Nodup →
      ∀ B ∈ L, ∀ v ∈ B.verts, (computeOwner.go L f).ret v = B.base := by
    intro L
    induction L with
    | nil => intro _ _ _ h0; simp at h0
    | cons C rest ih =>
      intro f hnd B' hB' v' hv'
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      simp only [computeOwner.go, TimeM.ret_bind]
      rcases List.mem_cons.mp hB' with rfl | hrest
      · have hnot : v' ∉ rest.flatMap Blossom.verts := fun hm =>
          hnd.2.2 v' hv' v' hm rfl
        have hpres : ∀ (M : List (Blossom N)) (g : Fin N → Fin N),
            v' ∉ M.flatMap Blossom.verts → (computeOwner.go M g).ret v' = g v' := by
          intro M
          induction M with
          | nil => intro _ _; rfl
          | cons D tl ihM =>
            intro g hnm
            simp only [List.flatMap_cons, List.mem_append, not_or] at hnm
            simp only [computeOwner.go, TimeM.ret_bind]
            rw [ihM _ hnm.2, fillVerts_apply]
            simp [hnm.1]
        rw [hpres rest _ hnot, fillVerts_apply]
        simp [hv']
      · exact ih _ hnd.2.1 B' hrest v' hv'
  exact hgo st.tops (fun _ => 0) h.nodup_verts B hB v hv

/-- Helper folding a tree-update step over a list of sub-blossoms with membership proofs. -/
private def foldBlossomAttach {N : ℕ} {subs : List (Blossom N)}
    (step : (s : Blossom N) → s ∈ subs → (Fin N → ℝ) → TimeM ℕ (Fin N → ℝ)) :
    (L : List (Blossom N)) → (∀ s ∈ L, s ∈ subs) → (Fin N → ℝ) → TimeM ℕ (Fin N → ℝ)
  | [], _, g => pure g
  | s :: rest, hm, g => do
      let g' ← step s (hm s (by simp)) g
      foldBlossomAttach step rest (fun t ht => hm t (List.mem_cons_of_mem _ ht)) g'

/-- Walk a blossom tree top-down, accumulating ancestor odd-set duals into `f` in `O(|B|)` ticks. -/
private def fillEffYTree {N : ℕ} (y : Fin N → ℝ) (acc : ℝ) (B : Blossom N) (f : Fin N → ℝ) :
    TimeM ℕ (Fin N → ℝ) :=
  match B with
  | Blossom.leaf v =>
      TimeM.tick 1 >>= fun _ => pure (fun x => if x = v then y v + acc else f x)
  | Blossom.node z subs _ =>
      TimeM.tick 1 >>= fun _ =>
      foldBlossomAttach (subs := subs) (fun s _ g => fillEffYTree y (acc + z) s g)
        subs (fun _ h => h) f
termination_by sizeOf B
decreasing_by
  have h1 := List.sizeOf_lt_of_mem (by assumption)
  simp only [Blossom.node.sizeOf_spec]
  omega

/-- Compute `effY st.y st.allOddSets` for all vertices in `O(N)` ticks. -/
def computeEffY {N : ℕ} (y : Fin N → ℝ) (tops : List (Blossom N)) : TimeM ℕ (Fin N → ℝ) :=
  let rec go (L : List (Blossom N)) (f : Fin N → ℝ) : TimeM ℕ (Fin N → ℝ) :=
    match L with
    | [] => pure f
    | B :: rest => do
        let f' ← fillEffYTree y 0 B f
        go rest f'
  go tops y

private theorem fillEffYTree_spec_and_time {N : ℕ} [NeZero N] (y : Fin N → ℝ) (acc : ℝ)
    {B : Blossom N} (hB : B.IsValid) (f : Fin N → ℝ) :
    (∀ x, (fillEffYTree y acc B f).ret x =
      if x ∈ B.verts then y x + acc + (B.oddSets.map fun p => if x ∈ p.1 then p.2 else 0).sum
      else f x) ∧
    (fillEffYTree y acc B f).time ≤ B.verts.length + B.nodeCount := by
  induction hB generalizing acc f with
  | leaf v =>
    have hunf : fillEffYTree y acc (Blossom.leaf v) f =
        (TimeM.tick 1 >>= fun _ => pure (fun x => if x = v then y v + acc else f x)) := by
      rw [fillEffYTree]
    rw [hunf]
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      Blossom.verts_leaf, List.mem_singleton, Blossom.oddSets_leaf, List.map_nil, List.sum_nil,
      add_zero, List.length_singleton, Blossom.nodeCount_leaf]
    refine ⟨fun x => ?_, by omega⟩
    by_cases hxv : x = v <;> simp [hxv]
  | @node z subs links hz h3 hodd hlen hsub hnd hinc halign ih =>
    have hgoSubs : ∀ (L : List (Blossom N)) (hm : ∀ s ∈ L, s ∈ subs) (g : Fin N → ℝ),
        (L.flatMap Blossom.verts).Nodup →
        (∀ x, (foldBlossomAttach (subs := subs) (fun s _ g => fillEffYTree y (acc + z) s g)
            L hm g).ret x =
          if x ∈ L.flatMap Blossom.verts then
            y x + (acc + z) +
              ((L.flatMap Blossom.oddSets).map fun p => if x ∈ p.1 then p.2 else 0).sum
          else g x) ∧
        (foldBlossomAttach (subs := subs) (fun s _ g => fillEffYTree y (acc + z) s g)
            L hm g).time ≤
          (L.flatMap Blossom.verts).length + (L.map Blossom.nodeCount).sum := by
      intro L
      induction L with
      | nil =>
        intro hm g _
        simp [foldBlossomAttach]
      | cons s rest ihr =>
        intro hm g hndL
        simp only [List.flatMap_cons, List.nodup_append] at hndL
        have hs_mem : s ∈ subs := hm s (by simp)
        have hstep1 := ih s hs_mem (acc + z) g
        have hstep2 := ihr (fun t ht => hm t (List.mem_cons_of_mem _ ht))
          (fillEffYTree y (acc + z) s g).ret hndL.2.1
        simp only [foldBlossomAttach, TimeM.ret_bind, TimeM.time_bind]
        refine ⟨fun x => ?_, ?_⟩
        · rw [hstep2.1 x]
          simp only [List.flatMap_cons, List.mem_append, List.map_append, List.sum_append]
          by_cases hxr : x ∈ rest.flatMap Blossom.verts
          · have hxs : x ∉ s.verts := fun hm' => hndL.2.2 x hm' x hxr rfl
            have hs0 : (s.oddSets.map fun p => if x ∈ p.1 then p.2 else 0).sum = 0 := by
              apply List.sum_eq_zero
              intro r hr
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
              have hps := (hsub s hs_mem).oddSets_props p hp |>.2.2.2
              have hxp : x ∉ p.1 := fun hm' => hxs (Blossom.mem_vertSet_iff.mp (hps hm'))
              simp [hxp]
            simp only [hxr, or_true, ↓reduceIte, hs0, zero_add]
          · simp only [hxr, or_false, ↓reduceIte]
            rw [hstep1.1 x]
            by_cases hxs : x ∈ s.verts
            · have hr0 : ((rest.flatMap Blossom.oddSets).map fun p =>
                  if x ∈ p.1 then p.2 else 0).sum = 0 := by
                apply List.sum_eq_zero
                intro r hr
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
                obtain ⟨t, ht, hpt⟩ := List.mem_flatMap.mp hp
                have hpt_sub := (hsub t (hm t (List.mem_cons_of_mem _ ht))).oddSets_props p hpt
                  |>.2.2.2
                have hxp : x ∉ p.1 := fun hm' =>
                  hxr (List.mem_flatMap.mpr ⟨t, ht, Blossom.mem_vertSet_iff.mp (hpt_sub hm')⟩)
                simp [hxp]
              simp only [hxs, ↓reduceIte, hr0, add_zero]
            · simp only [hxs, ↓reduceIte]
        · simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
          have := hstep1.2
          have := hstep2.2
          omega
    have hmain := hgoSubs subs (fun _ h => h) f hnd
    have hunf : fillEffYTree y acc (Blossom.node z subs links) f =
        (TimeM.tick 1 >>= fun _ =>
          foldBlossomAttach (subs := subs) (fun s _ g => fillEffYTree y (acc + z) s g)
            subs (fun _ h => h) f) := by
      conv_lhs => rw [fillEffYTree]
    rw [hunf]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, Blossom.verts_node,
      Blossom.oddSets_node, Blossom.nodeCount_node, List.map_cons, List.sum_cons]
    refine ⟨fun x => ?_, ?_⟩
    · rw [hmain.1 x]
      by_cases hx : x ∈ subs.flatMap Blossom.verts
      · have hxv : x ∈ (Blossom.node z subs links).vertSet := by
          rw [Blossom.mem_vertSet_iff, Blossom.verts_node]; exact hx
        simp only [hx, hxv, ↓reduceIte]
        ring
      · simp only [hx, ↓reduceIte]
    · have := hmain.2
      omega

theorem computeEffY_spec_and_time {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ} {st : BlossomState N}
    (h : BlossomInv w st) :
    (∀ x : Fin N, (computeEffY st.y st.tops).ret x = effY st.y st.allOddSets x) ∧
    (computeEffY st.y st.tops).time ≤ 2 * N := by
  have hgo : ∀ (L : List (Blossom N)) (f : Fin N → ℝ),
      (∀ B ∈ L, B.IsValid) → (L.flatMap Blossom.verts).Nodup →
      (∀ x, (computeEffY.go st.y L f).ret x =
        if x ∈ L.flatMap Blossom.verts then
          effY st.y (L.flatMap Blossom.oddSets) x
        else f x) ∧
      (computeEffY.go st.y L f).time ≤
        (L.flatMap Blossom.verts).length + (L.map Blossom.nodeCount).sum := by
    intro L
    induction L with
    | nil =>
      intro f _ _
      simp [computeEffY.go]
    | cons B rest ih =>
      intro f hval hnd
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      have hB := hval B (by simp)
      have hstep1 := fillEffYTree_spec_and_time st.y 0 hB f
      have hstep2 := ih (fillEffYTree st.y 0 B f).ret
        (fun C hC => hval C (List.mem_cons_of_mem _ hC)) hnd.2.1
      simp only [computeEffY.go, TimeM.ret_bind, TimeM.time_bind]
      refine ⟨fun x => ?_, ?_⟩
      · rw [hstep2.1 x]
        simp only [List.flatMap_cons, List.mem_append]
        by_cases hxr : x ∈ rest.flatMap Blossom.verts
        · have hxB : x ∉ B.verts := fun hm => hnd.2.2 x hm x hxr rfl
          have hB0 : ∀ p ∈ B.oddSets, x ∉ p.1 := fun p hp hm =>
            hxB (Blossom.mem_vertSet_iff.mp ((hB.oddSets_props p hp).2.2.2 hm))
          simp only [hxr, or_true, ↓reduceIte]
          exact (effY_append_eq_right st.y B.oddSets (rest.flatMap Blossom.oddSets) hB0).symm
        · simp only [hxr, or_false, ↓reduceIte]
          rw [hstep1.1 x]
          by_cases hxB : x ∈ B.verts
          · have hr0 : ∀ p ∈ rest.flatMap Blossom.oddSets, x ∉ p.1 := by
              intro p hp hm
              obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hp
              have hsub := (hval C (List.mem_cons_of_mem _ hC)).oddSets_props p hpC |>.2.2.2
              exact hxr (List.mem_flatMap.mpr ⟨C, hC, Blossom.mem_vertSet_iff.mp (hsub hm)⟩)
            simp only [hxB, ↓reduceIte]
            rw [effY_append_eq_left st.y B.oddSets (rest.flatMap Blossom.oddSets) hr0]
            have hbe := effY_congr_add (y₁ := st.y) (y₂ := st.y) (𝒪₁ := B.oddSets) (𝒪₂ := [])
              (u := x) (a := 0) (b := (B.oddSets.map fun p => if x ∈ p.1 then p.2 else 0).sum)
              (by ring) (by simp)
            rw [effY_nil] at hbe
            linarith
          · simp only [hxB, ↓reduceIte]
      · simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        have := hstep1.2
        have := hstep2.2
        omega
  have hmain := hgo st.tops st.y h.tops_valid h.nodup_verts
  refine ⟨fun x => ?_, ?_⟩
  · have hx : x ∈ st.tops.flatMap Blossom.verts :=
      h.tops_partition.mem_iff.mpr (List.mem_finRange x)
    simpa [computeEffY, BlossomState.allOddSets, hx] using hmain.1 x
  · have hlen : (st.tops.flatMap Blossom.verts).length = N := by
      rw [h.tops_partition.length_eq, List.length_finRange]
    have hnc := h.sum_nodeCount_le
    have ht := hmain.2
    simp only [computeEffY]
    omega


/-! ### Linear-time matching and blossom lookups -/

/-- Find the matched partner of `b` in `M` in at most `M.length` ticks. -/
def findPartner {N : ℕ} (b : Fin N) : List (Fin N × Fin N) → TimeM ℕ (Option (Fin N))
  | [] => pure none
  | e :: rest => do
      let _ ← TimeM.tick 1
      if e.1 = b then pure (some e.2)
      else if e.2 = b then pure (some e.1)
      else findPartner b rest

theorem findPartner_time_le {N : ℕ} (b : Fin N) (M : List (Fin N × Fin N)) :
    (findPartner b M).time ≤ M.length := by
  induction M with
  | nil => simp [findPartner]
  | cons e rest ih =>
    simp only [findPartner, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega

theorem findPartner_spec {N : ℕ} {b : Fin N} {M : List (Fin N × Fin N)}
    (hb : b ∈ endpoints M) :
    ∃ u, (findPartner b M).ret = some u ∧ memUndir (b, u) M := by
  induction M with
  | nil => simp [endpoints] at hb
  | cons e rest ih =>
    simp only [findPartner, TimeM.ret_bind]
    by_cases h1 : e.1 = b
    · subst h1
      exact ⟨e.2, by simp, Or.inl (by simp)⟩
    · by_cases h2 : e.2 = b
      · subst h2
        exact ⟨e.1, by simp [h1], Or.inr (by simp)⟩
      · simp only [h1, h2, ↓reduceIte]
        have hbr : b ∈ endpoints rest := by
          simp only [endpoints, List.mem_cons] at hb
          rcases hb with rfl | rfl | hr
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact hr
        obtain ⟨u, hu, hmem⟩ := ih hbr
        refine ⟨u, hu, ?_⟩
        rcases hmem with hm | hm
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · exact Or.inr (List.mem_cons_of_mem _ hm)

/-- Find the top-level blossom with base `b` in `tops` in at most `tops.length` ticks. -/
def findBlossomByBase {N : ℕ} [NeZero N] (b : Fin N) :
    List (Blossom N) → TimeM ℕ (Option (Blossom N))
  | [] => pure none
  | B :: rest => do
      let _ ← TimeM.tick 1
      if B.base = b then pure (some B)
      else findBlossomByBase b rest

theorem findBlossomByBase_time_le {N : ℕ} [NeZero N] (b : Fin N) (L : List (Blossom N)) :
    (findBlossomByBase b L).time ≤ L.length := by
  induction L with
  | nil => simp [findBlossomByBase]
  | cons B rest ih =>
    simp only [findBlossomByBase, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega

theorem findBlossomByBase_spec {N : ℕ} [NeZero N] {b : Fin N} {L : List (Blossom N)}
    (hnd : (L.map Blossom.base).Nodup) {B : Blossom N} (hB : B ∈ L) (hb : B.base = b) :
    (findBlossomByBase b L).ret = some B := by
  induction L with
  | nil => simp at hB
  | cons C rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [findBlossomByBase, TimeM.ret_bind]
    rcases List.mem_cons.mp hB with rfl | hrest
    · simp [hb]
    · have hne : C.base ≠ b := fun hEq => hnd.1 ⟨B, hrest, hb.trans hEq.symm⟩
      simp only [hne, ↓reduceIte]
      exact ih hnd.2 hrest


theorem findBlossomByBase_mem {N : ℕ} [NeZero N] {b : Fin N} {L : List (Blossom N)}
    {B : Blossom N} (h : (findBlossomByBase b L).ret = some B) : B ∈ L := by
  induction L with
  | nil => simp [findBlossomByBase] at h
  | cons C rest ih =>
    simp only [findBlossomByBase, TimeM.ret_bind] at h
    by_cases hc : C.base = b
    · simp only [hc, ↓reduceIte, TimeM.ret_pure, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · simp only [hc, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

end Papers.arxiv_2407_08392
