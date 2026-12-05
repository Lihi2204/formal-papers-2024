module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyla Biabani, Ami Paz, "$k$-Center
   Clustering in Distributed Models", arXiv:2407.18031v1, https://arxiv.org/abs/2407.18031v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18031.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Upper Bound): Algorithm 1 and Lemma 1 in `LOCAL` (`arXiv:2407.18031`)

Formalization of Algorithm 1 (`alg:local`) and Lemma 1 (`main.tex:277–325`) of Leyla Biabani and
Ami Paz, *"$k$-Center Clustering in Distributed Models"* (`arXiv:2407.18031`).

## Main definitions

* `Papers.«arxiv-2407.18031».LocalAlgState`: local state for Algorithm 1.
* `Papers.«arxiv-2407.18031».localApproxProtocol`: deterministic `BroadcastProtocol` implementing
  Algorithm 1 (`alg:local`).

## Main results

* `Papers.«arxiv-2407.18031».diam_add_one_le_k_mul_two_opt_add_one`: shortest-path diameter lower
  bound on `optRadius` (`main.tex:311–315`).
* `Papers.«arxiv-2407.18031».lemma_local_upper_bound`: Lemma 1 (`main.tex:277–325`), giving a
  `((2 + ε) * k)`-approximation in `2 * ⌈(2 + 4 / ε) * k⌉ + 1` rounds (`O(k / ε)`).

## References

* L. Biabani and A. Paz, *$k$-Center Clustering in Distributed Models*, `arXiv:2407.18031`, 2024.
-/

public section

namespace Papers.arxiv_2407_18031

open Cslib Cslib.Algorithms.Lean.KCenter Cslib.Distributed.LocalGraph

/-! ### Algorithm 1 and Lemma 1 (`LOCAL` upper bound) -/

section LocalUpper

/-- Local state of a vertex executing Algorithm 1 (`alg:local`) in the broadcast `LOCAL` model. -/
@[ext] structure LocalAlgState where
  /-- The vertex's own unique identifier. -/
  myId : ℕ
  /-- Identifiers of vertices whose incident edges have been fully collected. -/
  expanded : Finset ℕ
  /-- Identifiers of all vertices discovered so far (including neighbors of `expanded`). -/
  verts : Finset ℕ
  /-- Directed adjacency pairs `(a, b)` collected from `expanded` vertices. -/
  edges : Finset (ℕ × ℕ)
  /-- Disseminated optimal center ID set from node `1` (if BFS terminated within `R` hops). -/
  sol : Option (Finset ℕ)
  deriving DecidableEq

/-- Reconstruct a `SimpleGraph` on the subtype `{a // a ∈ verts}` from a collected edge set. -/
private def reconstructedGraph (verts : Finset ℕ) (edges : Finset (ℕ × ℕ)) :
    SimpleGraph {a : ℕ // a ∈ verts} where
  Adj u v := u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Locally choose an optimal `k`-center ID subset on the reconstructed finite graph. -/
private noncomputable def localOptimalCenters (k : ℕ) (verts : Finset ℕ)
    (edges : Finset (ℕ × ℕ)) : Finset ℕ := by
  classical
  exact if hne : verts.Nonempty then
    let _ : Nonempty {a : ℕ // a ∈ verts} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    let H := reconstructedGraph verts edges
    ((exists_radius_eq_optRadius H.dist k).choose).image Subtype.val
  else
    ∅

/-- Merge a multiset of received `LocalAlgState` messages during the gathering phase. -/
private def mergeGather (s : LocalAlgState) (msgs : Multiset LocalAlgState) :
    LocalAlgState :=
  let L := msgs.toFinset
  let nbrIds := L.image LocalAlgState.myId
  let newExp := insert s.myId (s.expanded ∪ L.biUnion LocalAlgState.expanded)
  let newVerts := insert s.myId (s.verts ∪ nbrIds ∪ L.biUnion LocalAlgState.verts)
  let ownEdges := nbrIds.image (fun b => (s.myId, b)) ∪ nbrIds.image (fun b => (b, s.myId))
  let newEdges := s.edges ∪ ownEdges ∪ L.biUnion LocalAlgState.edges
  ⟨s.myId, newExp, newVerts, newEdges, s.sol⟩

/-- State transition function for Algorithm 1 (`alg:local`). -/
private noncomputable def localRecv (k R r : ℕ) (s : LocalAlgState)
    (msgs : Multiset LocalAlgState) : LocalAlgState :=
  if r < R then
    mergeGather s msgs
  else if r = R then
    let s' := mergeGather s msgs
    if s'.myId = 1 ∧ s'.verts ⊆ s'.expanded then
      { s' with sol := some (localOptimalCenters k s'.expanded s'.edges) }
    else
      s'
  else
    match s.sol with
    | some S => { s with sol := some S }
    | none =>
      let sols := (msgs.filterMap LocalAlgState.sol).toFinset
      if h : sols.Nonempty then
        { s with sol := some h.choose }
      else
        s

/-- Deterministic broadcast `LOCAL` protocol implementing Algorithm 1 (`alg:local`) with BFS depth
parameter `R` and target number of centers `k`. It executes `R + 1` gathering rounds (at the end
of round `R`, node `1` checks whether all discovered vertices have been expanded and, if so,
locally computes an exact optimal `k`-center solution), followed by `R` dissemination rounds, for
`2 * R + 1` rounds in total. -/
noncomputable def localApproxProtocol (k R : ℕ) :
    BroadcastProtocol ℕ LocalAlgState LocalAlgState Bool where
  init id := ⟨id, ∅, {id}, ∅, none⟩
  send _ s := s
  recv := localRecv k R
  output s :=
    match s.sol with
    | some S => decide (s.myId ∈ S)
    | none => decide (s.myId = 1)

private theorem localApproxProtocol_send (k R r : ℕ) (s : LocalAlgState) :
    (localApproxProtocol k R).send r s = s := rfl

private theorem localApproxProtocol_output (k R : ℕ) (s : LocalAlgState) :
    (localApproxProtocol k R).output s =
      match s.sol with
      | some S => decide (s.myId ∈ S)
      | none => decide (s.myId = 1) := rfl

private theorem localApproxProtocol_myId {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (k R : ℕ) (id : V → ℕ) (r : ℕ) (u : V) :
    ((localApproxProtocol k R).state G id r u).myId = id u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ]
    change (localRecv k R r _ _).myId = id u
    unfold localRecv
    split_ifs
    · simpa [mergeGather] using ih u
    · dsimp only
      split_ifs <;> simpa [mergeGather] using ih u
    · cases hsol : ((localApproxProtocol k R).state G id r u).sol with
      | some S => simpa [hsol] using ih u
      | none =>
        dsimp only
        split_ifs <;> simpa using ih u

private theorem dist_le_succ_iff {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {r : ℕ} :
    G.dist u v ≤ r + 1 ↔ G.dist u v ≤ r ∨ ∃ w, G.Adj u w ∧ G.dist w v ≤ r := by
  constructor
  · intro h
    by_cases hle : G.dist u v ≤ r
    · exact Or.inl hle
    · right
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
      cases p with
      | nil =>
        simp only [SimpleGraph.Walk.length_nil] at hp
        omega
      | @cons _ w _ hadj q =>
        refine ⟨w, hadj, ?_⟩
        have hq : G.dist w v ≤ q.length := G.dist_le q
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
  · rintro (hle | ⟨w, hadj, hw⟩)
    · omega
    · have h1 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have htri := hconn.dist_triangle (u := u) (v := w) (w := v)
      omega

private theorem localApproxProtocol_gather_spec {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (k R : ℕ) (id : V → ℕ) :
    ∀ r ≤ R, ∀ u : V,
      (∀ x, x ∈ ((localApproxProtocol k R).state G id (r + 1) u).expanded ↔
        ∃ v, id v = x ∧ G.dist u v ≤ r) ∧
      (∀ x, x ∈ ((localApproxProtocol k R).state G id (r + 1) u).verts ↔
        ∃ v, id v = x ∧ G.dist u v ≤ r + 1) ∧
      (∀ a b, (a, b) ∈ ((localApproxProtocol k R).state G id (r + 1) u).edges ↔
        ∃ v w, id v = a ∧ id w = b ∧ G.Adj v w ∧ (G.dist u v ≤ r ∨ G.dist u w ≤ r)) := by
  classical
  intro r hr
  induction r with
  | zero =>
    intro u
    let s1 := mergeGather ((localApproxProtocol k R).state G id 0 u)
      ((G.neighborFinset u).val.map fun w => (localApproxProtocol k R).state G id 0 w)
    have hs1_eq :
        ((localApproxProtocol k R).state G id 1 u).expanded = s1.expanded ∧
        ((localApproxProtocol k R).state G id 1 u).verts = s1.verts ∧
        ((localApproxProtocol k R).state G id 1 u).edges = s1.edges := by
      rw [BroadcastProtocol.state_succ]
      change (localRecv k R 0 _ _).expanded = s1.expanded ∧
        (localRecv k R 0 _ _).verts = s1.verts ∧
        (localRecv k R 0 _ _).edges = s1.edges
      simp only [localApproxProtocol_send]
      unfold localRecv
      split_ifs
      · exact ⟨rfl, rfl, rfl⟩
      · dsimp only
        split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      · omega
    have hm :
        s1.expanded = {id u} ∧
        s1.verts = insert (id u) ((G.neighborFinset u).image id) ∧
        s1.edges = ((G.neighborFinset u).image fun w => (id u, id w)) ∪
          ((G.neighborFinset u).image fun w => (id w, id u)) := by
      dsimp only [s1, mergeGather, BroadcastProtocol.state_zero, localApproxProtocol]
      refine ⟨by ext x; simp, ?_, ?_⟩
      · ext x
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset,
          Finset.mem_biUnion]
        constructor
        · rintro (rfl | ((rfl | ⟨s, ⟨w, hw, rfl⟩, rfl⟩) | ⟨s, ⟨w, hw, rfl⟩, hx⟩))
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨w, hw, rfl⟩
          · exact Or.inr ⟨w, hw, (Finset.mem_singleton.mp hx).symm⟩
        · rintro (rfl | ⟨w, hw, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inr ⟨_, ⟨w, hw, rfl⟩, rfl⟩))
      · ext ⟨a, b⟩
        simp only [Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_image,
          Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset,
          Finset.mem_biUnion, Prod.mk.injEq]
        constructor
        · rintro ((⟨c, ⟨s, ⟨w, hw, rfl⟩, rfl⟩, rfl, rfl⟩ |
              ⟨c, ⟨s, ⟨w, hw, rfl⟩, rfl⟩, rfl, rfl⟩) | ⟨s, ⟨w, _, rfl⟩, hmem⟩)
          · exact Or.inl ⟨w, hw, rfl, rfl⟩
          · exact Or.inr ⟨w, hw, rfl, rfl⟩
          · exact False.elim (Finset.notMem_empty _ hmem)
        · rintro (⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩)
          · exact Or.inl (Or.inl ⟨id w, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨id w, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl, rfl⟩)
    rcases hs1_eq with ⟨h1e, h1v, h1ed⟩
    rcases hm with ⟨hexp, hverts, hedges⟩
    rw [h1e, h1v, h1ed]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [hexp, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨u, rfl, by simp⟩
      · rintro ⟨v, rfl, hv⟩
        rw [Nat.le_zero, hconn.dist_eq_zero_iff] at hv
        rw [hv]
    · intro x
      rw [hverts, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨u, rfl, by simp⟩
        · refine ⟨w, rfl, ?_⟩
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset u w).mp hw)]
      · rintro ⟨v, rfl, hv⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with h0 | h1
        · rw [hconn.dist_eq_zero_iff] at h0; exact Or.inl (congrArg id h0.symm)
        · exact Or.inr ⟨v, (G.mem_neighborFinset u v).mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1),
            rfl⟩
    · intro a b
      rw [hedges, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro (⟨w, hw, hpair⟩ | ⟨w, hw, hpair⟩)
        · cases hpair
          exact ⟨u, w, rfl, rfl, (G.mem_neighborFinset u w).mp hw, Or.inl (by simp)⟩
        · cases hpair
          exact ⟨w, u, rfl, rfl, ((G.mem_neighborFinset u w).mp hw).symm, Or.inr (by simp)⟩
      · rintro ⟨v, w, hv_eq, hw_eq, hadj, hv | hw⟩
        · subst hv_eq hw_eq
          rw [Nat.le_zero, hconn.dist_eq_zero_iff] at hv
          subst hv
          exact Or.inl ⟨w, (G.mem_neighborFinset u w).mpr hadj, rfl⟩
        · subst hv_eq hw_eq
          rw [Nat.le_zero, hconn.dist_eq_zero_iff] at hw
          subst hw
          exact Or.inr ⟨v, (G.mem_neighborFinset u v).mpr hadj.symm, rfl⟩
  | succ r ih =>
    have ihr := ih (by omega)
    intro u
    let s' := mergeGather ((localApproxProtocol k R).state G id (r + 1) u)
      ((G.neighborFinset u).val.map fun w => (localApproxProtocol k R).state G id (r + 1) w)
    have hstep_fields :
        ((localApproxProtocol k R).state G id (r + 2) u).expanded = s'.expanded ∧
        ((localApproxProtocol k R).state G id (r + 2) u).verts = s'.verts ∧
        ((localApproxProtocol k R).state G id (r + 2) u).edges = s'.edges := by
      rw [BroadcastProtocol.state_succ]
      change (localRecv k R (r + 1) _ _).expanded = s'.expanded ∧
        (localRecv k R (r + 1) _ _).verts = s'.verts ∧
        (localRecv k R (r + 1) _ _).edges = s'.edges
      simp only [localApproxProtocol_send]
      unfold localRecv
      split_ifs
      · exact ⟨rfl, rfl, rfl⟩
      · dsimp only
        split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      · omega
    rcases hstep_fields with ⟨hexp, hverts, hedges⟩
    have hmy : ((localApproxProtocol k R).state G id (r + 1) u).myId = id u :=
      localApproxProtocol_myId G k R id (r + 1) u
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [hexp]
      simp only [s', mergeGather, hmy, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
        Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (rfl | hx | ⟨_, ⟨w, hw, rfl⟩, hx⟩)
        · exact ⟨u, rfl, by simp⟩
        · obtain ⟨v, rfl, hv⟩ := (ihr u).1 x |>.mp hx
          exact ⟨v, rfl, by omega⟩
        · obtain ⟨v, rfl, hv⟩ := (ihr w).1 x |>.mp hx
          exact ⟨v, rfl, (dist_le_succ_iff hconn).mpr (Or.inr ⟨w, hw, hv⟩)⟩
      · rintro ⟨v, rfl, hv⟩
        rcases (dist_le_succ_iff hconn).mp hv with hle | ⟨w, hw, hvw⟩
        · exact Or.inr (Or.inl ((ihr u).1 (id v) |>.mpr ⟨v, rfl, hle⟩))
        · exact Or.inr (Or.inr ⟨_, ⟨w, hw, rfl⟩, (ihr w).1 (id v) |>.mpr ⟨v, rfl, hvw⟩⟩)
    · intro x
      rw [hverts]
      simp only [s', mergeGather, hmy, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (rfl | ((hx | ⟨_, ⟨w, hw, rfl⟩, rfl⟩) | ⟨_, ⟨w, hw, rfl⟩, hx⟩))
        · exact ⟨u, rfl, by simp⟩
        · obtain ⟨v, rfl, hv⟩ := (ihr u).2.1 x |>.mp hx
          exact ⟨v, rfl, by omega⟩
        · rw [localApproxProtocol_myId]
          exact ⟨w, rfl, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hw]; omega⟩
        · obtain ⟨v, rfl, hv⟩ := (ihr w).2.1 x |>.mp hx
          exact ⟨v, rfl, (dist_le_succ_iff hconn).mpr (Or.inr ⟨w, hw, hv⟩)⟩
      · rintro ⟨v, rfl, hv⟩
        rcases (dist_le_succ_iff hconn).mp hv with hle | ⟨w, hw, hvw⟩
        · exact Or.inr (Or.inl (Or.inl ((ihr u).2.1 (id v) |>.mpr ⟨v, rfl, hle⟩)))
        · exact Or.inr (Or.inr ⟨_, ⟨w, hw, rfl⟩, (ihr w).2.1 (id v) |>.mpr ⟨v, rfl, hvw⟩⟩)
    · intro a b
      rw [hedges]
      simp only [s', mergeGather, hmy, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
        Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset,
        Prod.mk.injEq]
      constructor
      · rintro ((hab | (⟨c, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl, rfl⟩ |
            ⟨c, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl, rfl⟩)) | ⟨_, ⟨w, hw, rfl⟩, hab⟩)
        · obtain ⟨v, w, rfl, rfl, hadj, hvw⟩ := (ihr u).2.2 a b |>.mp hab
          exact ⟨v, w, rfl, rfl, hadj, hvw.elim (fun h => Or.inl (by omega))
            (fun h => Or.inr (by omega))⟩
        · rw [localApproxProtocol_myId]
          exact ⟨u, w, rfl, rfl, hw, Or.inl (by simp)⟩
        · rw [localApproxProtocol_myId]
          exact ⟨w, u, rfl, rfl, hw.symm, Or.inr (by simp)⟩
        · obtain ⟨v, z, rfl, rfl, hadj, hvz⟩ := (ihr w).2.2 a b |>.mp hab
          exact ⟨v, z, rfl, rfl, hadj, hvz.elim
            (fun h => Or.inl ((dist_le_succ_iff hconn).mpr (Or.inr ⟨w, hw, h⟩)))
            (fun h => Or.inr ((dist_le_succ_iff hconn).mpr (Or.inr ⟨w, hw, h⟩)))⟩
      · rintro ⟨v, z, rfl, rfl, hadj, hv | hz⟩
        · rcases (dist_le_succ_iff hconn).mp hv with hle | ⟨w, hw, hvw⟩
          · exact Or.inl (Or.inl ((ihr u).2.2 _ _ |>.mpr ⟨v, z, rfl, rfl, hadj, Or.inl hle⟩))
          · exact Or.inr ⟨_, ⟨w, hw, rfl⟩,
              (ihr w).2.2 _ _ |>.mpr ⟨v, z, rfl, rfl, hadj, Or.inl hvw⟩⟩
        · rcases (dist_le_succ_iff hconn).mp hz with hle | ⟨w, hw, hwz⟩
          · exact Or.inl (Or.inl ((ihr u).2.2 _ _ |>.mpr ⟨v, z, rfl, rfl, hadj, Or.inr hle⟩))
          · exact Or.inr ⟨_, ⟨w, hw, rfl⟩,
              (ihr w).2.2 _ _ |>.mpr ⟨v, z, rfl, rfl, hadj, Or.inr hwz⟩⟩

private theorem localApproxProtocol_sol_lt {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (k R : ℕ) (id : V → ℕ) : ∀ r ≤ R, ∀ u : V,
    ((localApproxProtocol k R).state G id r u).sol = none := by
  intro r hr
  induction r with
  | zero => intro u; rfl
  | succ r ih =>
    intro u
    rw [BroadcastProtocol.state_succ]
    have hlt : r < R := by omega
    change (localRecv k R r _ _).sol = none
    unfold localRecv
    simp only [hlt, ↓reduceIte, mergeGather]
    exact ih (by omega) u

private theorem localApproxProtocol_sol_at_succ {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (k R : ℕ) (id : V → ℕ) (hinj : Function.Injective id) (u : V) :
    ((id u = 1 ∧ ∀ v : V, G.dist u v ≤ R) →
      ((localApproxProtocol k R).state G id (R + 1) u).sol =
        some (localOptimalCenters k
          ((localApproxProtocol k R).state G id (R + 1) u).expanded
          ((localApproxProtocol k R).state G id (R + 1) u).edges)) ∧
    (¬(id u = 1 ∧ ∀ v : V, G.dist u v ≤ R) →
      ((localApproxProtocol k R).state G id (R + 1) u).sol = none) := by
  classical
  have hspec := localApproxProtocol_gather_spec G hconn k R id R le_rfl u
  have hsub_iff :
      ((localApproxProtocol k R).state G id (R + 1) u).verts ⊆
        ((localApproxProtocol k R).state G id (R + 1) u).expanded ↔
      ∀ v : V, G.dist u v ≤ R := by
    constructor
    · intro hsub v
      obtain ⟨p⟩ := hconn u v
      suffices h : ∀ {x y : V}, G.Walk x y → G.dist u x ≤ R → G.dist u y ≤ R from
        h p (by simp)
      intro x y q
      induction q with
      | nil => intro hx; exact hx
      | @cons a b c hab _ ih =>
        intro ha
        apply ih
        have hdist : G.dist u b ≤ R + 1 := by
          have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hab
          have htri := hconn.dist_triangle (u := u) (v := a) (w := b)
          omega
        have hmemV : id b ∈ ((localApproxProtocol k R).state G id (R + 1) u).verts :=
          hspec.2.1 (id b) |>.mpr ⟨b, rfl, hdist⟩
        obtain ⟨z, hzid, hzdist⟩ := hspec.1 (id b) |>.mp (hsub hmemV)
        rw [hinj hzid] at hzdist
        exact hzdist
    · intro hall x hx
      obtain ⟨v, rfl, _⟩ := hspec.2.1 x |>.mp hx
      exact hspec.1 (id v) |>.mpr ⟨v, rfl, hall v⟩
  have hmy : ((localApproxProtocol k R).state G id R u).myId = id u :=
    localApproxProtocol_myId G k R id R u
  have hsolR : ((localApproxProtocol k R).state G id R u).sol = none :=
    localApproxProtocol_sol_lt G k R id R le_rfl u
  let s' := mergeGather ((localApproxProtocol k R).state G id R u)
    ((G.neighborFinset u).val.map fun w => (localApproxProtocol k R).state G id R w)
  have hstep : (localApproxProtocol k R).state G id (R + 1) u =
      if s'.myId = 1 ∧ s'.verts ⊆ s'.expanded then
        { s' with sol := some (localOptimalCenters k s'.expanded s'.edges) }
      else s' := by
    rw [BroadcastProtocol.state_succ]
    change localRecv k R R _ _ = _
    simp only [localApproxProtocol_send]
    unfold localRecv
    simp only [lt_irrefl, ↓reduceIte]
    rfl
  have hs'my : s'.myId = id u := by simp [s', mergeGather, hmy]
  have hs'sol : s'.sol = none := by simp [s', mergeGather, hsolR]
  have hs'exp : ((localApproxProtocol k R).state G id (R + 1) u).expanded = s'.expanded := by
    rw [hstep]; split_ifs <;> rfl
  have hs'verts : ((localApproxProtocol k R).state G id (R + 1) u).verts = s'.verts := by
    rw [hstep]; split_ifs <;> rfl
  have hs'edges : ((localApproxProtocol k R).state G id (R + 1) u).edges = s'.edges := by
    rw [hstep]; split_ifs <;> rfl
  rw [hs'exp, hs'verts] at hsub_iff
  rw [hs'exp, hs'edges, hstep]
  constructor
  · intro hcond
    have hcond' : s'.myId = 1 ∧ s'.verts ⊆ s'.expanded :=
      ⟨hs'my.trans hcond.1, hsub_iff.mpr hcond.2⟩
    simp [hcond']
  · intro hcond
    have hcond' : ¬(s'.myId = 1 ∧ s'.verts ⊆ s'.expanded) := fun h =>
      hcond ⟨hs'my ▸ h.1, hsub_iff.mp h.2⟩
    simp [hcond', hs'sol]

private theorem localApproxProtocol_dissem_none {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (k R : ℕ) (id : V → ℕ)
    (hnone : ∀ u : V, ((localApproxProtocol k R).state G id (R + 1) u).sol = none) :
    ∀ t u, ((localApproxProtocol k R).state G id (R + 1 + t) u).sol = none := by
  classical
  intro t
  induction t with
  | zero => intro u; simpa using hnone u
  | succ t ih =>
    intro u
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
    have hgt : ¬(R + 1 + t < R) := by omega
    have hne : ¬(R + 1 + t = R) := by omega
    change (localRecv k R (R + 1 + t) _ _).sol = none
    simp only [localApproxProtocol_send]
    unfold localRecv
    simp only [hgt, hne, ↓reduceIte]
    rw [ih u]
    dsimp only
    have hempty : ((((G.neighborFinset u).val.map fun w =>
        (localApproxProtocol k R).state G id (R + 1 + t) w).filterMap
        LocalAlgState.sol).toFinset) = ∅ := by
      ext S
      simp only [Multiset.mem_toFinset, Multiset.mem_filterMap, Multiset.mem_map, Finset.mem_val,
        Finset.notMem_empty, iff_false, not_exists, not_and]
      rintro s ⟨w, _, rfl⟩
      rw [ih w]
      simp
    rw [hempty]
    simp [ih u]

private theorem localApproxProtocol_dissem_some {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (k R : ℕ) (id : V → ℕ) (S : Finset ℕ)
    (hall : ∀ u : V, ((localApproxProtocol k R).state G id (R + 1) u).sol = none ∨
      ((localApproxProtocol k R).state G id (R + 1) u).sol = some S)
    {v₀ : V} (hv₀ : ((localApproxProtocol k R).state G id (R + 1) v₀).sol = some S) :
    ∀ t u, G.dist v₀ u ≤ t →
      ((localApproxProtocol k R).state G id (R + 1 + t) u).sol = some S := by
  classical
  have hinv : ∀ t u, ((localApproxProtocol k R).state G id (R + 1 + t) u).sol = none ∨
      ((localApproxProtocol k R).state G id (R + 1 + t) u).sol = some S := by
    intro t
    induction t with
    | zero => intro u; simpa using hall u
    | succ t ih =>
      intro u
      rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
      have hgt : ¬(R + 1 + t < R) := by omega
      have hne : ¬(R + 1 + t = R) := by omega
      change (localRecv k R (R + 1 + t) _ _).sol = none ∨
        (localRecv k R (R + 1 + t) _ _).sol = some S
      simp only [localApproxProtocol_send]
      unfold localRecv
      simp only [hgt, hne, ↓reduceIte]
      rcases ih u with hu | hu
      · rw [hu]
        dsimp only
        split_ifs with hne'
        · right
          have hmem := hne'.choose_spec
          simp only [Multiset.mem_toFinset, Multiset.mem_filterMap, Multiset.mem_map,
            Finset.mem_val] at hmem
          rcases hmem with ⟨s, ⟨w, _, rfl⟩, hsw⟩
          rcases ih w with hw | hw
          · rw [hw] at hsw; cases hsw
          · rw [hw] at hsw; exact hsw.symm
        · exact Or.inl hu
      · rw [hu]
        exact Or.inr rfl
  intro t
  induction t with
  | zero =>
    intro u hu
    rw [Nat.le_zero, hconn.dist_eq_zero_iff] at hu
    subst hu
    simpa using hv₀
  | succ t ih =>
    intro u hu
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
    have hgt : ¬(R + 1 + t < R) := by omega
    have hne : ¬(R + 1 + t = R) := by omega
    change (localRecv k R (R + 1 + t) _ _).sol = some S
    simp only [localApproxProtocol_send]
    unfold localRecv
    simp only [hgt, hne, ↓reduceIte]
    rcases (dist_le_succ_iff hconn).mp (by rw [SimpleGraph.dist_comm]; exact hu) with
      hle | ⟨w, hw, hvw⟩
    · have huS := ih u (by rw [SimpleGraph.dist_comm]; exact hle)
      rw [huS]
    · have hwS := ih w (by rw [SimpleGraph.dist_comm]; exact hvw)
      rcases hinv t u with hu' | hu'
      · rw [hu']
        dsimp only
        have hmemS : S ∈ ((((G.neighborFinset u).val.map fun w' =>
            (localApproxProtocol k R).state G id (R + 1 + t) w').filterMap
            LocalAlgState.sol).toFinset) := by
          simp only [Multiset.mem_toFinset, Multiset.mem_filterMap, Multiset.mem_map,
            Finset.mem_val, SimpleGraph.mem_neighborFinset]
          exact ⟨_, ⟨w, hw, rfl⟩, hwS⟩
        have hne' : ((((G.neighborFinset u).val.map fun w' =>
            (localApproxProtocol k R).state G id (R + 1 + t) w').filterMap
            LocalAlgState.sol).toFinset).Nonempty := ⟨S, hmemS⟩
        rw [dite_eq_left_of_eq_true (eq_true hne')]
        have hch := hne'.choose_spec
        simp only [Multiset.mem_toFinset, Multiset.mem_filterMap, Multiset.mem_map,
          Finset.mem_val] at hch
        rcases hch with ⟨s, ⟨z, _, rfl⟩, hsz⟩
        rcases hinv t z with hz | hz
        · rw [hz] at hsz; cases hsz
        · rw [hz] at hsz; exact hsz.symm
      · rw [hu']

/-- Distance along any walk is bounded above by the index difference. -/
private theorem dist_getVert_le {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hconn : G.Connected) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ p.length → G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hadj : G.Adj (p.getVert (i + d)) (p.getVert (i + d + 1)) :=
      p.adj_getVert_succ (by omega)
    have h1 : G.dist (p.getVert (i + d)) (p.getVert (i + d + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have htri := hconn.dist_triangle
      (u := p.getVert i) (v := p.getVert (i + d)) (w := p.getVert (i + d + 1))
    have hih := ih (by omega) (by omega)
    rw [← Nat.add_assoc]
    omega

/-- Shortest-path diameter lower bound on the optimal `k`-center radius (`main.tex:311–315`):
in any finite connected graph `G`, `G.diam + 1 ≤ k * (2 * r + 1)` whenever `optRadius G.dist k ≤ r`.
-/
theorem diam_add_one_le_k_mul_two_opt_add_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hconn : G.Connected) {k r : ℕ}
    (hr : optRadius G.dist k ≤ (r : WithTop ℕ)) :
    G.diam + 1 ≤ k * (2 * r + 1) := by
  classical
  obtain ⟨S, hScard, hSrad⟩ := optRadius_le_iff.mp hr
  have hSrad' : ∀ v : V, ∃ c ∈ S, G.dist v c ≤ r := fun v =>
    centerDist_le_coe_iff.mp ((centerDist_le_radius v).trans hSrad)
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hplen : p.length = G.diam := hp.trans huv
  have hdist_eq : ∀ i j : Fin (G.diam + 1), i.val ≤ j.val →
      G.dist (p.getVert i.val) (p.getVert j.val) = j.val - i.val := by
    intro i j hij
    have hi : i.val ≤ p.length := by omega
    have hj : j.val ≤ p.length := by omega
    have hle := dist_getVert_le p hconn hij hj
    have h0i := dist_getVert_le p hconn (Nat.zero_le i.val) hi
    have hjD := dist_getVert_le p hconn hj le_rfl
    rw [p.getVert_zero] at h0i
    rw [p.getVert_length] at hjD
    have htri1 := hconn.dist_triangle (u := u) (v := p.getVert i.val) (w := p.getVert j.val)
    have htri2 := hconn.dist_triangle (u := u) (v := p.getVert j.val) (w := v)
    omega
  let I : V → Finset (Fin (G.diam + 1)) := fun c =>
    Finset.univ.filter fun i => G.dist (p.getVert i.val) c ≤ r
  have hcov : (Finset.univ : Finset (Fin (G.diam + 1))) ⊆ S.biUnion I := by
    intro i _
    obtain ⟨c, hc, hci⟩ := hSrad' (p.getVert i.val)
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
  have hcardI : ∀ c ∈ S, (I c).card ≤ 2 * r + 1 := by
    intro c _
    by_cases hne : (I c).Nonempty
    · let m := (I c).min' hne
      have hm : m ∈ I c := Finset.min'_mem _ hne
      have hm_dist : G.dist (p.getVert m.val) c ≤ r := (Finset.mem_filter.mp hm).2
      have hsub : (I c).image Fin.val ⊆ Finset.Icc m.val (m.val + 2 * r) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hmi : m ≤ i := Finset.min'_le _ _ hi
        have hi_dist : G.dist (p.getVert i.val) c ≤ r := (Finset.mem_filter.mp hi).2
        have htri := hconn.dist_triangle (u := p.getVert m.val) (v := c) (w := p.getVert i.val)
        have hcomm : G.dist c (p.getVert i.val) = G.dist (p.getVert i.val) c :=
          SimpleGraph.dist_comm
        have heq := hdist_eq m i hmi
        exact Finset.mem_Icc.mpr ⟨hmi, by omega⟩
      calc (I c).card = ((I c).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc m.val (m.val + 2 * r)).card := Finset.card_le_card hsub
        _ = 2 * r + 1 := by rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc G.diam + 1 = (Finset.univ : Finset (Fin (G.diam + 1))).card := by simp
    _ ≤ (S.biUnion I).card := Finset.card_le_card hcov
    _ ≤ ∑ c ∈ S, (I c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ S, (2 * r + 1) := Finset.sum_le_sum hcardI
    _ = S.card * (2 * r + 1) := by simp
    _ ≤ k * (2 * r + 1) := Nat.mul_le_mul_right _ hScard

/-- **Lemma 1 (`main.tex:277–325`)**: For any `ε > 0` and `k ≥ 1`, `localApproxProtocol k R` with
`R = ⌈(2 + 4 / ε) * k⌉` is a deterministic broadcast `LOCAL` protocol running in `2 * R + 1`
rounds (at most `15 * (k / ε)` rounds whenever `0 < ε ≤ 1`, and at most `4 * k + 8 * k / ε + 3`
for all `ε > 0`) that outputs a `((2 + ε) * k)`-approximate solution to the `k`-center problem on
every finite connected graph with unique IDs in `{1, ..., n}`. -/
theorem lemma_local_upper_bound {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    let R := Nat.ceil ((2 + 4 / ε) * (k : ℝ))
    (2 * R + 1 : ℝ) ≤ 4 * (k : ℝ) + 8 * (k : ℝ) / ε + 3 ∧
    (ε ≤ 1 → (2 * R + 1 : ℝ) ≤ 15 * ((k : ℝ) / ε)) ∧
    ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → ∀ {id : V → ℕ}, UniqueIdIn (Fintype.card V) id →
      IsKCenterSolution (graphDistReal G) k 1 ((2 + ε) * (k : ℝ))
        (broadcastCenters (localApproxProtocol k R) G id (2 * R + 1)) := by
  classical
  intro R
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hR_ge : (2 + 4 / ε) * (k : ℝ) ≤ R := Nat.le_ceil _
  have hR_lt : (R : ℝ) < (2 + 4 / ε) * (k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrounds1 : (2 * R + 1 : ℝ) ≤ 4 * (k : ℝ) + 8 * (k : ℝ) / ε + 3 := by
    have : (2 * R + 1 : ℝ) < 2 * ((2 + 4 / ε) * (k : ℝ) + 1) + 1 := by linarith
    have hring : 2 * ((2 + 4 / ε) * (k : ℝ) + 1) + 1 = 4 * (k : ℝ) + 8 * (k : ℝ) / ε + 3 := by
      field_simp; ring
    linarith
  have hrounds2 : ε ≤ 1 → (2 * R + 1 : ℝ) ≤ 15 * ((k : ℝ) / ε) := by
    intro hε1
    have h1 : (1 : ℝ) ≤ (k : ℝ) / ε := by
      rw [one_le_div hε]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h2 : (k : ℝ) ≤ (k : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      nlinarith
    have hdiv : 8 * (k : ℝ) / ε = 8 * ((k : ℝ) / ε) := by ring
    linarith
  refine ⟨hrounds1, hrounds2, ?_⟩
  intro V _ _ G _ hconn id hid
  obtain ⟨v₁, hv₁⟩ := hid.exists_id_eq_one rfl
  have hround_eq : 2 * R + 1 = R + 1 + R := by omega
  by_cases hecc : eccentricity G v₁ ≤ R
  · have hall_dist : ∀ v : V, G.dist v₁ v ≤ R := (eccentricity_le_iff G hconn v₁ R).mp hecc
    let exp₁ := ((localApproxProtocol k R).state G id (R + 1) v₁).expanded
    let edg₁ := ((localApproxProtocol k R).state G id (R + 1) v₁).edges
    let Sopt := localOptimalCenters k exp₁ edg₁
    have hsol_v1 : ((localApproxProtocol k R).state G id (R + 1) v₁).sol = some Sopt :=
      (localApproxProtocol_sol_at_succ G hconn k R id hid.injective v₁).1 ⟨hv₁, hall_dist⟩
    have hsol_all : ∀ u : V, ((localApproxProtocol k R).state G id (R + 1) u).sol = none ∨
        ((localApproxProtocol k R).state G id (R + 1) u).sol = some Sopt := by
      intro u
      by_cases hu : id u = 1 ∧ ∀ v : V, G.dist u v ≤ R
      · have huv : u = v₁ := hid.injective (hu.1.trans hv₁.symm)
        subst huv
        exact Or.inr ((localApproxProtocol_sol_at_succ G hconn k R id hid.injective u).1 hu)
      · exact Or.inl ((localApproxProtocol_sol_at_succ G hconn k R id hid.injective u).2 hu)
    have hfinal_sol : ∀ u : V,
        ((localApproxProtocol k R).state G id (2 * R + 1) u).sol = some Sopt := by
      intro u
      rw [hround_eq]
      exact localApproxProtocol_dissem_some G hconn k R id Sopt hsol_all hsol_v1 R u (hall_dist u)
    have hspec := localApproxProtocol_gather_spec G hconn k R id R le_rfl v₁
    have hexp_eq : ∀ u : V, id u ∈ exp₁ := fun u =>
      hspec.1 (id u) |>.mpr ⟨u, rfl, hall_dist u⟩
    have hexp_ne : exp₁.Nonempty := ⟨id v₁, hexp_eq v₁⟩
    let φ : G ≃g reconstructedGraph exp₁ edg₁ :=
      { toFun := fun u => ⟨id u, hexp_eq u⟩
        invFun := fun a => (hspec.1 a.1 |>.mp a.2).choose
        left_inv := fun u => hid.injective (hspec.1 (id u) |>.mp (hexp_eq u)).choose_spec.1
        right_inv := fun a => Subtype.ext (hspec.1 a.1 |>.mp a.2).choose_spec.1
        map_rel_iff' := by
          intro u w
          change (id u ≠ id w ∧ ((id u, id w) ∈ edg₁ ∨ (id w, id u) ∈ edg₁)) ↔ G.Adj u w
          constructor
          · rintro ⟨_, h | h⟩
            · obtain ⟨a, b, ha, hb, hadj, _⟩ := hspec.2.2 (id u) (id w) |>.mp h
              rw [← hid.injective ha, ← hid.injective hb]; exact hadj
            · obtain ⟨a, b, ha, hb, hadj, _⟩ := hspec.2.2 (id w) (id u) |>.mp h
              rw [← hid.injective ha, ← hid.injective hb]; exact hadj.symm
          · intro hadj
            refine ⟨fun heq => G.ne_of_adj hadj (hid.injective heq), Or.inl ?_⟩
            exact (hspec.2.2 (id u) (id w)).mpr ⟨u, w, rfl, rfl, hadj, Or.inl (hall_dist u)⟩ }
    have : Nonempty {a : ℕ // a ∈ exp₁} := ⟨⟨hexp_ne.choose, hexp_ne.choose_spec⟩⟩
    let H := reconstructedGraph exp₁ edg₁
    let S_H := (exists_radius_eq_optRadius H.dist k).choose
    have hS_H_spec : S_H.card ≤ k ∧ radius H.dist S_H = optRadius H.dist k :=
      (exists_radius_eq_optRadius H.dist k).choose_spec
    have hSopt_eq : Sopt = S_H.image Subtype.val := by
      simp [Sopt, localOptimalCenters, hexp_ne, S_H, H]
    let S_V : Finset V := S_H.image φ.symm
    have hcenters_eq : broadcastCenters (localApproxProtocol k R) G id (2 * R + 1) = S_V := by
      ext u
      simp only [mem_broadcastCenters, BroadcastProtocol.run,
        localApproxProtocol_output, hfinal_sol u, localApproxProtocol_myId, decide_eq_true_eq,
        hSopt_eq, Finset.mem_image, S_V]
      constructor
      · rintro ⟨a, ha, hau⟩
        refine ⟨a, ha, ?_⟩
        apply φ.injective
        rw [φ.apply_symm_apply]
        exact Subtype.ext hau
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, (congrArg Subtype.val (φ.apply_symm_apply a)).symm⟩
    have hdist_iso : ∀ u w : V, H.dist (φ u) (φ w) = G.dist u w := fun u w =>
      φ.dist_eq u w
    have hcard_SV : S_V.card ≤ k :=
      Finset.card_image_le.trans hS_H_spec.1
    have hS_V_ne : S_V.Nonempty := by
      have hlt : radius H.dist S_H < ⊤ := hS_H_spec.2 ▸ optRadius_lt_top (by omega)
      have hneH : S_H.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, radius_empty] at hlt
        exact lt_irrefl ⊤ hlt
      exact hneH.image _
    have hrad_eq : radius G.dist S_V = optRadius G.dist k := by
      apply le_antisymm
      · obtain ⟨C, hCcard, hCrad⟩ := exists_radius_eq_optRadius G.dist k
        rw [← hCrad]
        have hrad_H : radius H.dist S_H ≤ radius H.dist (C.image φ) := by
          rw [hS_H_spec.2]
          exact optRadius_le_radius (Finset.card_image_le.trans hCcard)
        have hrad_SV : radius G.dist S_V = radius H.dist S_H := by
          apply le_antisymm
          · refine radius_le_iff.mpr fun v => ?_
            have hle := centerDist_le_radius (d := H.dist) (S := S_H) (φ v)
            cases hr : radius H.dist S_H with
            | top => simp
            | coe m =>
              rw [hr, centerDist_le_coe_iff] at hle
              obtain ⟨a, ha, hva⟩ := hle
              rw [centerDist_le_coe_iff]
              refine ⟨φ.symm a, Finset.mem_image_of_mem _ ha, ?_⟩
              rw [← hdist_iso v (φ.symm a), φ.apply_symm_apply]
              exact hva
          · refine radius_le_iff.mpr fun a => ?_
            have hle := centerDist_le_radius (d := G.dist) (S := S_V) (φ.symm a)
            cases hr : radius G.dist S_V with
            | top => simp
            | coe m =>
              rw [hr, centerDist_le_coe_iff] at hle
              obtain ⟨c, hc, hca⟩ := hle
              rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
              rw [centerDist_le_coe_iff]
              refine ⟨b, hb, ?_⟩
              have := hdist_iso (φ.symm a) (φ.symm b)
              rw [φ.apply_symm_apply, φ.apply_symm_apply] at this
              exact this.symm ▸ hca
        have hrad_C : radius H.dist (C.image φ) ≤ radius G.dist C := by
          refine radius_le_iff.mpr fun a => ?_
          have hle := centerDist_le_radius (d := G.dist) (S := C) (φ.symm a)
          cases hr : radius G.dist C with
          | top => simp
          | coe m =>
            rw [hr, centerDist_le_coe_iff] at hle
            obtain ⟨c, hc, hca⟩ := hle
            rw [centerDist_le_coe_iff]
            refine ⟨φ c, Finset.mem_image_of_mem _ hc, ?_⟩
            have := hdist_iso (φ.symm a) c
            rw [φ.apply_symm_apply] at this
            exact this.symm ▸ hca
        exact (hrad_SV.le.trans hrad_H).trans hrad_C
      · exact optRadius_le_radius hcard_SV
    rw [hcenters_eq]
    refine isKCenterSolution_of_radius_le (by simpa using hcard_SV) hS_V_ne fun rOpt hrOpt => ?_
    rw [radius_graphDistReal, hrad_eq]
    rw [optRadius_graphDistReal] at hrOpt
    cases hopt : optRadius G.dist k with
    | top =>
      rw [hopt] at hrOpt; exact absurd hrOpt WithTop.top_ne_coe
    | coe m =>
      rw [hopt] at hrOpt
      simp only [WithTop.map_coe, WithTop.coe_eq_coe] at hrOpt
      simp only [WithTop.map_coe, WithTop.coe_le_coe]
      rw [← hrOpt]
      have hfac : (1 : ℝ) ≤ (2 + ε) * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · push Not at hecc
    have hD_gt_R : R < G.diam := lt_of_lt_of_le hecc (eccentricity_le_diam G hconn v₁)
    have hnone_all : ∀ u : V, ((localApproxProtocol k R).state G id (R + 1) u).sol = none := by
      intro u
      refine (localApproxProtocol_sol_at_succ G hconn k R id hid.injective u).2 fun hcond => ?_
      have huv : u = v₁ := hid.injective (hcond.1.trans hv₁.symm)
      subst huv
      have := (eccentricity_le_iff G hconn u R).mpr hcond.2
      omega
    have hfinal_none : ∀ u : V,
        ((localApproxProtocol k R).state G id (2 * R + 1) u).sol = none := by
      intro u
      rw [hround_eq]
      exact localApproxProtocol_dissem_none G k R id hnone_all R u
    have hcenters_eq : broadcastCenters (localApproxProtocol k R) G id (2 * R + 1) = {v₁} := by
      ext u
      simp only [mem_broadcastCenters, BroadcastProtocol.run,
        localApproxProtocol_output, hfinal_none u, localApproxProtocol_myId, decide_eq_true_eq,
        Finset.mem_singleton]
      exact ⟨fun h => hid.injective (h.trans hv₁.symm), fun h => h ▸ hv₁⟩
    rw [hcenters_eq]
    refine isKCenterSolution_of_radius_le
      (by simp only [Finset.card_singleton, Nat.cast_one, one_mul, Nat.one_le_cast]; exact hk)
      (Finset.singleton_nonempty v₁) fun rOpt hrOpt => ?_
    rw [optRadius_graphDistReal] at hrOpt
    cases hopt : optRadius G.dist k with
    | top => rw [hopt] at hrOpt; exact absurd hrOpt WithTop.top_ne_coe
    | coe m =>
      rw [hopt] at hrOpt
      simp only [WithTop.map_coe, WithTop.coe_eq_coe] at hrOpt
      have hdiam_lb := diam_add_one_le_k_mul_two_opt_add_one G hconn (r := m) hopt.le
      have hrad_le_D : radius (graphDistReal G) {v₁} ≤ ((G.diam : ℝ) : WithTop ℝ) := by
        rw [radius_le_coe_iff]
        intro v
        refine ⟨v₁, Finset.mem_singleton_self v₁, ?_⟩
        rw [graphDistReal_eq_cast]
        exact_mod_cast dist_le_diam_of_connected G hconn v v₁
      refine hrad_le_D.trans (WithTop.coe_le_coe.mpr ?_)
      rw [← hrOpt]
      have hD_gt : (2 + 4 / ε) * (k : ℝ) < (G.diam : ℝ) := by
        have hR_lt_D : (R : ℝ) < (G.diam : ℝ) := by exact_mod_cast hD_gt_R
        linarith
      have hlb_real : (G.diam : ℝ) + 1 ≤ (k : ℝ) * (2 * (m : ℝ) + 1) := by
        exact_mod_cast hdiam_lb
      have hm_lb : ((G.diam : ℝ) + 1 - (k : ℝ)) / (2 * (k : ℝ)) ≤ (m : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hkey : (G.diam : ℝ) ≤
          (2 + ε) * (k : ℝ) * (((G.diam : ℝ) + 1 - (k : ℝ)) / (2 * (k : ℝ))) := by
        have hsimp : (2 + ε) * (k : ℝ) * (((G.diam : ℝ) + 1 - (k : ℝ)) / (2 * (k : ℝ))) =
            (2 + ε) * ((G.diam : ℝ) + 1 - (k : ℝ)) / 2 := by
          field_simp
        rw [hsimp, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hεD : (2 * ε + 4) * (k : ℝ) < ε * (G.diam : ℝ) := by
          have := mul_lt_mul_of_pos_left hD_gt hε
          have hring : ε * ((2 + 4 / ε) * (k : ℝ)) = (2 * ε + 4) * (k : ℝ) := by
            field_simp
          linarith
        nlinarith
      calc (G.diam : ℝ)
          ≤ (2 + ε) * (k : ℝ) * (((G.diam : ℝ) + 1 - (k : ℝ)) / (2 * (k : ℝ))) := hkey
        _ ≤ (2 + ε) * (k : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hm_lb (by positivity)

end LocalUpper

end Papers.arxiv_2407_18031
