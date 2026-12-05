module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Dufoulon, Gopal Pandurangan, Peter
   Robinson, Michele Scquizzato, "The Singular Optimality of Distributed Computation in LOCAL",
   arXiv:2411.07011, https://arxiv.org/abs/2411.07011. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07011.DeterministicSpanner
public import Papers.arxiv_2411_07011.ProtocolCombinators

/-!
# Spanner-Based BFS Protocol and Phase 1 (Flooding) Analysis

This module defines the local canonical BFS computation (`canonBFSParents`) and the event-driven
`bfsViaSpannerProtocol` used in **Theorem `thm:deterministicResult` (`main.tex:463-466`)**,
together with its message-membership lemmas, receive-transition characterizations, and Phase 1
(flooding and `T_H`-child discovery) invariants.

## Main definitions

- `Papers.arxiv_2411_07011.bfsStepOnTopo`
- `Papers.arxiv_2411_07011.canonBFSParents`
- `Papers.arxiv_2411_07011.lookupParent`
- `Papers.arxiv_2411_07011.DetBFSMsg`
- `Papers.arxiv_2411_07011.DetBFSState`
- `Papers.arxiv_2411_07011.bfsViaSpannerProtocol`

## Main results

- `Papers.arxiv_2411_07011.lookupParent_canonBFSParents`
- `Papers.arxiv_2411_07011.bfsViaSpanner_flood`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Local Canonical BFS Computation on Collected Graph Topology -/

section LocalBFS

/-- One BFS layer expansion on a finite adjacency table `topo : Finset (ℕ × Finset ℕ)`.
Adds all unvisited vertices having at least one visited neighbor, assigning each the minimum-ID
visited neighbor as its parent. -/
def bfsStepOnTopo (topo : Finset (ℕ × Finset ℕ)) (st : Finset ℕ × Finset (ℕ × ℕ)) :
    Finset ℕ × Finset (ℕ × ℕ) :=
  let visited := st.1
  let parents := st.2
  let newEntries : Finset (ℕ × ℕ) := topo.biUnion fun e ↦
    if e.1 ∉ visited then
      let cands := e.2 ∩ visited
      if h : cands.Nonempty then {(e.1, cands.min' h)} else ∅
    else ∅
  (visited ∪ newEntries.image Prod.fst, parents ∪ newEntries)

/-- Canonical BFS parent table `(vId, parentId)` computed locally from `topo` in `topo.card`
iterations starting from `{rootId}`. -/
def canonBFSParents (topo : Finset (ℕ × Finset ℕ)) (rootId : ℕ) : Finset (ℕ × ℕ) :=
  ((bfsStepOnTopo topo)^[topo.card] ({rootId}, ∅)).2

/-- Deterministic parent lookup for vertex ID `myId` in a parent table `pm : Finset (ℕ × ℕ)`. -/
def lookupParent (pm : Finset (ℕ × ℕ)) (myId : ℕ) : Option ℕ :=
  let ps := (pm.filter fun p ↦ p.1 = myId).image Prod.snd
  if h : ps.Nonempty then some (ps.min' h) else none

/-- Correctness of `canonBFSParents` on the full adjacency table of any finite connected graph `G`
with injective vertex IDs. -/
theorem lookupParent_canonBFSParents {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    (hconn : G.Connected) (root : V) :
    let fullTopo : Finset (ℕ × Finset ℕ) :=
      Finset.univ.image fun v : V ↦ (id v, KT1Protocol.neighborIds G id v)
    let pm := canonBFSParents fullTopo (id root)
    lookupParent pm (id root) = none ∧
    ∀ u : V, u ≠ root →
      ∃ q : V, lookupParent pm (id u) = some (id q) ∧ G.Adj q u ∧
        G.dist root u = G.dist root q + 1 := by
  classical
  dsimp only
  set fullTopo : Finset (ℕ × Finset ℕ) :=
    Finset.univ.image fun v : V ↦ (id v, KT1Protocol.neighborIds G id v)
  have hmem_topo : ∀ e, e ∈ fullTopo ↔ ∃ v : V, e = (id v, KT1Protocol.neighborIds G id v) := by
    intro e
    simp only [fullTopo, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, h⟩ ↦ ⟨v, h.symm⟩, fun ⟨v, h⟩ ↦ ⟨v, h.symm⟩⟩
  have hdist0 : ∀ u : V, G.dist root u = 0 ↔ u = root := fun u ↦ by
    rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
    exact ⟨fun h ↦ h.elim Eq.symm (fun hnr ↦ absurd (hconn root u) hnr), fun h ↦ Or.inl h.symm⟩
  have hiter : ∀ k : ℕ,
      let st := (bfsStepOnTopo fullTopo)^[k] ({id root}, ∅)
      st.1 = (Finset.univ.filter fun v : V ↦ G.dist root v ≤ k).image id ∧
      (∀ v : V, ∀ pid : ℕ, (id v, pid) ∈ st.2 ↔
        v ≠ root ∧ G.dist root v ≤ k ∧
        ∃ q : V, pid = id q ∧ G.Adj q v ∧ G.dist root v = G.dist root q + 1 ∧
          ∀ q' : V, G.Adj q' v → G.dist root v = G.dist root q' + 1 → id q ≤ id q') := by
    intro k
    induction k with
    | zero =>
      dsimp only [Function.iterate_zero, id_eq]
      refine ⟨?_, ?_⟩
      · ext x
        simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Nat.le_zero, hdist0]
        exact ⟨fun h ↦ ⟨root, rfl, h.symm⟩, fun ⟨v, hv, h⟩ ↦ by subst hv; exact h.symm⟩
      · intro v pid
        simp only [Finset.notMem_empty, false_iff, not_and]
        intro hne hle
        exact absurd ((hdist0 v).mp (Nat.le_zero.mp hle)) hne
    | succ k ih =>
      rcases ih with ⟨hvis, hpar⟩
      rw [Function.iterate_succ_apply']
      set st := (bfsStepOnTopo fullTopo)^[k] ({id root}, ∅)
      let newEntries : Finset (ℕ × ℕ) := fullTopo.biUnion fun e ↦
        if e.1 ∉ st.1 then
          let cands := e.2 ∩ st.1
          if h : cands.Nonempty then {(e.1, cands.min' h)} else ∅
        else ∅
      have hnew_iff : ∀ p : ℕ × ℕ, p ∈ newEntries ↔
          ∃ v : V, p.1 = id v ∧ G.dist root v = k + 1 ∧
            ∃ q : V, p.2 = id q ∧ G.Adj q v ∧ G.dist root q = k ∧
              ∀ q' : V, G.Adj q' v → G.dist root q' = k → id q ≤ id q' := by
        intro p
        simp only [newEntries, Finset.mem_biUnion, hmem_topo]
        constructor
        · rintro ⟨e, ⟨v, rfl⟩, hp⟩
          dsimp only at hp
          by_cases hnot : id v ∉ st.1
          · simp only [hnot, not_false_eq_true, ↓reduceIte] at hp
            by_cases hne : (KT1Protocol.neighborIds G id v ∩ st.1).Nonempty
            · simp only [hne, ↓reduceDIte, Finset.mem_singleton] at hp
              have hgt : k < G.dist root v := by
                by_contra hle
                apply hnot
                rw [hvis]
                exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
                  rfl⟩
              set m := (KT1Protocol.neighborIds G id v ∩ st.1).min' hne
              have hmin_mem : m ∈ KT1Protocol.neighborIds G id v ∩ st.1 := Finset.min'_mem _ hne
              rcases Finset.mem_inter.mp hmin_mem with ⟨hq_nbr, hq_vis⟩
              rw [KT1Protocol.neighborIds_eq, Finset.mem_image] at hq_nbr
              rcases hq_nbr with ⟨q, hqv, hqid⟩
              rw [SimpleGraph.mem_neighborFinset] at hqv
              rw [hvis, Finset.mem_image] at hq_vis
              rcases hq_vis with ⟨q', hq'le, hq'id⟩
              have hqq' : q' = q := hid (hq'id.trans hqid.symm)
              subst hqq'
              have hq_le : G.dist root q' ≤ k := (Finset.mem_filter.mp hq'le).2
              have hv_le : G.dist root v ≤ G.dist root q' + 1 := by
                have htri : G.edist root v ≤ G.edist root q' + 1 :=
                  G.edist_triangle.trans (by rw [G.edist_eq_one_iff_adj.mpr hqv.symm])
                rw [← (hconn root q').coe_dist_eq_edist, ← (hconn root v).coe_dist_eq_edist] at htri
                exact_mod_cast htri
              have hdv : G.dist root v = k + 1 := by omega
              have hdq : G.dist root q' = k := by omega
              refine ⟨v, by rw [hp], hdv, q', by rw [hp, hqid], hqv.symm, hdq, fun r hrv hdr ↦ ?_⟩
              rw [hqid]
              apply Finset.min'_le
              refine Finset.mem_inter.mpr ⟨?_, ?_⟩
              · rw [KT1Protocol.neighborIds_eq]
                exact Finset.mem_image.mpr ⟨r, (SimpleGraph.mem_neighborFinset G v r).mpr hrv.symm,
                  rfl⟩
              · rw [hvis]
                exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
                  rfl⟩
            · simp [hne] at hp
          · simp [hnot] at hp
        · rintro ⟨v, hp1, hdv, q, hp2, hqv, hdq, hmin⟩
          refine ⟨(id v, KT1Protocol.neighborIds G id v), ⟨v, rfl⟩, ?_⟩
          dsimp only
          have hnot : id v ∉ st.1 := by
            rw [hvis, Finset.mem_image]
            rintro ⟨v', hv'le, hv'id⟩
            cases hid hv'id
            have := (Finset.mem_filter.mp hv'le).2
            omega
          have hq_cand : id q ∈ KT1Protocol.neighborIds G id v ∩ st.1 := by
            refine Finset.mem_inter.mpr ⟨?_, ?_⟩
            · rw [KT1Protocol.neighborIds_eq]
              exact Finset.mem_image.mpr ⟨q, (SimpleGraph.mem_neighborFinset G v q).mpr hqv.symm,
                rfl⟩
            · rw [hvis]
              exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
                rfl⟩
          have hne : (KT1Protocol.neighborIds G id v ∩ st.1).Nonempty := ⟨id q, hq_cand⟩
          simp only [hnot, not_false_eq_true, ↓reduceIte, hne, ↓reduceDIte, Finset.mem_singleton]
          have hmin_eq : (KT1Protocol.neighborIds G id v ∩ st.1).min' hne = id q := by
            apply le_antisymm
            · exact Finset.min'_le _ _ hq_cand
            · set m := (KT1Protocol.neighborIds G id v ∩ st.1).min' hne
              have hm : m ∈ KT1Protocol.neighborIds G id v ∩ st.1 := Finset.min'_mem _ hne
              rcases Finset.mem_inter.mp hm with ⟨hr_nbr, hr_vis⟩
              rw [KT1Protocol.neighborIds_eq, Finset.mem_image] at hr_nbr
              rcases hr_nbr with ⟨r, hrv, hrid⟩
              rw [SimpleGraph.mem_neighborFinset] at hrv
              rw [hvis, Finset.mem_image] at hr_vis
              rcases hr_vis with ⟨r', hr'le, hr'id⟩
              have hrr' : r' = r := hid (hr'id.trans hrid.symm)
              subst hrr'
              have hr_le : G.dist root r' ≤ k := (Finset.mem_filter.mp hr'le).2
              have hv_le : G.dist root v ≤ G.dist root r' + 1 := by
                have htri : G.edist root v ≤ G.edist root r' + 1 :=
                  G.edist_triangle.trans (by rw [G.edist_eq_one_iff_adj.mpr hrv.symm])
                rw [← (hconn root r').coe_dist_eq_edist, ← (hconn root v).coe_dist_eq_edist] at htri
                exact_mod_cast htri
              rw [← hrid]
              exact hmin r' hrv.symm (by omega)
          exact Prod.ext hp1 (hp2.trans hmin_eq.symm)
      change (st.1 ∪ newEntries.image Prod.fst) = _ ∧
        ∀ v pid, (id v, pid) ∈ st.2 ∪ newEntries ↔ _
      refine ⟨?_, ?_⟩
      · ext x
        simp only [Finset.mem_union, hvis, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, hnew_iff]
        constructor
        · rintro (⟨v, hv, rfl⟩ | ⟨p, ⟨v, hp1, hdv, _⟩, rfl⟩)
          · exact ⟨v, by omega, rfl⟩
          · exact ⟨v, by omega, hp1.symm⟩
        · rintro ⟨v, hv, rfl⟩
          by_cases hle : G.dist root v ≤ k
          · exact Or.inl ⟨v, hle, rfl⟩
          · have hdv : G.dist root v = k + 1 := by omega
            obtain ⟨walk, hlen⟩ := (hconn root v).exists_walk_length_eq_dist
            have hwnil : ¬ walk.Nil := by
              intro hnil; have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil; omega
            let u₁ := walk.penultimate
            have hu₁v : G.Adj u₁ v := walk.adj_penultimate hwnil
            have hdu₁ : G.dist root u₁ = k := by
              dsimp only [u₁]
              have h1 : G.dist root walk.penultimate ≤ k := by
                have := G.dist_le walk.dropLast
                have hcat := congrArg SimpleGraph.Walk.length (walk.concat_dropLast hu₁v)
                rw [SimpleGraph.Walk.length_concat, hlen, hdv] at hcat
                omega
              have htri : G.edist root v ≤ G.edist root walk.penultimate + 1 :=
                G.edist_triangle.trans (by rw [G.edist_eq_one_iff_adj.mpr hu₁v])
              rw [← (hconn root walk.penultimate).coe_dist_eq_edist,
                ← (hconn root v).coe_dist_eq_edist, hdv] at htri
              have : k + 1 ≤ G.dist root walk.penultimate + 1 := by exact_mod_cast htri
              omega
            let cands : Finset V := Finset.univ.filter fun u ↦ G.Adj u v ∧ G.dist root u = k
            have hcne : cands.Nonempty :=
              ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁v, hdu₁⟩⟩
            obtain ⟨q, hq_mem, hq_min⟩ := Finset.exists_min_image cands id hcne
            rcases (Finset.mem_filter.mp hq_mem).2 with ⟨hqv, hdq⟩
            exact Or.inr ⟨(id v, id q), ⟨v, rfl, hdv, q, rfl, hqv, hdq,
              fun q' hq'v hdq' ↦ hq_min q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'v, hdq'⟩)⟩,
              rfl⟩
      · intro v pid
        simp only [Finset.mem_union, hpar, hnew_iff]
        constructor
        · rintro (⟨hne, hle, q, rfl, hqv, hdist, hmin⟩ | ⟨v', hvv', hdv, q, rfl, hqv, hdq, hmin⟩)
          · exact ⟨hne, by omega, q, rfl, hqv, hdist, hmin⟩
          · cases hid hvv'.symm
            have hne : v ≠ root := by rintro rfl; simp at hdv
            exact ⟨hne, by omega, q, rfl, hqv, by omega, fun q' hq'v hdq' ↦ hmin q' hq'v (by omega)⟩
        · rintro ⟨hne, hle, q, rfl, hqv, hdist, hmin⟩
          by_cases hlek : G.dist root v ≤ k
          · exact Or.inl ⟨hne, hlek, q, rfl, hqv, hdist, hmin⟩
          · have hdv : G.dist root v = k + 1 := by omega
            exact Or.inr ⟨v, rfl, hdv, q, rfl, hqv, by omega,
              fun q' hq'v hdq' ↦ hmin q' hq'v (by omega)⟩
  have hcard_topo : fullTopo.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ hid (Prod.mk.inj h).1, Finset.card_univ]
  have hdist_le_card : ∀ u : V, G.dist root u ≤ fullTopo.card := fun u ↦ by
    rw [hcard_topo]
    obtain ⟨w, _⟩ := (hconn root u).exists_walk_length_eq_dist
    have hpath := w.toPath
    have hlen_le : hpath.1.length ≤ Fintype.card V := by
      have hnd := hpath.2.support_nodup
      have hcard_s : hpath.1.support.length ≤ Fintype.card V := hnd.length_le_card
      rw [SimpleGraph.Walk.length_support] at hcard_s
      omega
    exact (G.dist_le hpath.1).trans hlen_le
  have hspec := (hiter fullTopo.card).2
  set pm := canonBFSParents fullTopo (id root)
  refine ⟨?_, ?_⟩
  · unfold lookupParent
    have hemp : ((pm.filter fun p ↦ p.1 = id root).image Prod.snd) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro pid hpid
      rcases Finset.mem_image.mp hpid with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_filter.mp hab with ⟨hpm, ha⟩
      dsimp only at ha
      subst ha
      exact ((hspec root b).mp hpm).1 rfl
    simp [hemp]
  · intro u hne
    have hdu_pos : 0 < G.dist root u := by
      by_contra h0
      exact hne ((hdist0 u).mp (by omega))
    obtain ⟨walk, hlen⟩ := (hconn root u).exists_walk_length_eq_dist
    have hwnil : ¬ walk.Nil := by
      intro hnil; have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil; omega
    let u₁ := walk.penultimate
    have hu₁u : G.Adj u₁ u := walk.adj_penultimate hwnil
    have hdu₁ : G.dist root u = G.dist root u₁ + 1 := by
      dsimp only [u₁]
      have h1 : G.dist root walk.penultimate + 1 ≤ G.dist root u := by
        have := G.dist_le walk.dropLast
        have hcat := congrArg SimpleGraph.Walk.length (walk.concat_dropLast hu₁u)
        rw [SimpleGraph.Walk.length_concat, hlen] at hcat
        omega
      have htri : G.edist root u ≤ G.edist root walk.penultimate + 1 :=
        G.edist_triangle.trans (by rw [G.edist_eq_one_iff_adj.mpr hu₁u])
      rw [← (hconn root walk.penultimate).coe_dist_eq_edist,
        ← (hconn root u).coe_dist_eq_edist] at htri
      have : G.dist root u ≤ G.dist root walk.penultimate + 1 := by exact_mod_cast htri
      omega
    let cands : Finset V := Finset.univ.filter fun q ↦ G.Adj q u ∧ G.dist root u = G.dist root q + 1
    have hcne : cands.Nonempty := ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁u, hdu₁⟩⟩
    obtain ⟨q, hq_mem, hq_min⟩ := Finset.exists_min_image cands id hcne
    rcases (Finset.mem_filter.mp hq_mem).2 with ⟨hqu, hdistq⟩
    have hsing : ((pm.filter fun p ↦ p.1 = id u).image Prod.snd) = {id q} := by
      ext pid
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨hpm, ha⟩, rfl⟩
        dsimp only at ha; subst ha
        rcases (hspec u b).mp hpm with ⟨_, _, q', rfl, hq'u, hdistq', hmin'⟩
        have h1 : id q' ≤ id q := hmin' q hqu hdistq
        have h2 : id q ≤ id q' :=
          hq_min q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'u, hdistq'⟩)
        exact le_antisymm h1 h2
      · rintro rfl
        refine ⟨(id u, id q), ⟨(hspec u (id q)).mpr
          ⟨hne, hdist_le_card u, q, rfl, hqu, hdistq,
            fun q' hq'u hdq' ↦ hq_min q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'u, hdq'⟩)⟩,
          rfl⟩, rfl⟩
    refine ⟨q, ?_, hqu, hdistq⟩
    unfold lookupParent
    simp [hsing]

end LocalBFS

/-! ### Event-Driven Flooding + Convergecast + Broadcast Protocol on a Spanner `H` -/

section BFSViaSpannerDef

/-- Messages exchanged by `bfsViaSpannerProtocol` strictly along spanner `H`-edges. -/
inductive DetBFSMsg where
  /-- Flooding message carrying the sender's `T_H`-parent ID (`none` for root). -/
  | flood (parId : Option ℕ)
  /-- Upward convergecast of `(id v, nbrIdsG v)` topology pairs along `T_H`. -/
  | conv (topo : Finset (ℕ × Finset ℕ))
  /-- Downward broadcast of the canonical `G`-BFS parent table along `T_H`. -/
  | bcast (parMap : Finset (ℕ × ℕ))
  deriving DecidableEq

/-- Local state of `bfsViaSpannerProtocol`. -/
@[ext]
structure DetBFSState where
  /-- Node's own identifier. -/
  myId : ℕ
  /-- Node's `KT1` neighbor identifiers in `G`. -/
  nbrIdsG : Finset ℕ
  /-- Spanner `H`-neighbor identifiers output by Stage 1. -/
  hNbrs : Finset ℕ
  /-- Whether this node is the BFS root. -/
  isRoot : Bool
  /-- Round in which this node joined `T_H` (`some (H.dist root u)`). -/
  joinRound : Option ℕ
  /-- `T_H`-parent ID (`none` for root or before joining `T_H`). -/
  parH : Option ℕ
  /-- Whether this node has already broadcast `flood` to its `H`-neighbors. -/
  floodSent : Bool
  /-- Discovered `T_H`-children IDs (exact for all rounds `≥ joinRound + 2`). -/
  childrenH : Finset ℕ
  /-- Accumulated `(id, nbrIdsG)` topology entries received from `T_H`-children. -/
  convAcc : Finset (ℕ × Finset ℕ)
  /-- IDs of `T_H`-children from which a `conv` message has been received. -/
  convHeard : Finset ℕ
  /-- Whether this non-root node has already sent its `conv` message to `parH`. -/
  convSent : Bool
  /-- Broadcasted `G`-BFS parent map received (or computed at root). -/
  bcastMap : Option (Finset (ℕ × ℕ))
  /-- Whether this node has already forwarded `bcast` down `childrenH`. -/
  bcastSent : Bool

/-- Own topology accumulator `(myId, nbrIdsG)` inserted into `convAcc`. -/
def DetBFSState.ownTopo (st : DetBFSState) : Finset (ℕ × Finset ℕ) :=
  insert (st.myId, st.nbrIdsG) st.convAcc

lemma DetBFSState.ownTopo_eq (st : DetBFSState) :
    st.ownTopo = insert (st.myId, st.nbrIdsG) st.convAcc := by rfl

/-- Whether `st` has finished child discovery (`joinRound + 2 ≤ r`) and received `conv` from all
discovered `T_H`-children. -/
def DetBFSState.readyToConv (st : DetBFSState) (r : ℕ) : Bool :=
  match st.joinRound with
  | some t => decide (t + 2 ≤ r) && decide (st.childrenH ⊆ st.convHeard)
  | none => false

lemma DetBFSState.readyToConv_eq (st : DetBFSState) (r : ℕ) :
    st.readyToConv r = match st.joinRound with
      | some t => decide (t + 2 ≤ r) && decide (st.childrenH ⊆ st.convHeard)
      | none => false := by rfl

/-- Known `G`-BFS parent map at node `st` in round `r` (locally computed at `root` once
`readyToConv r = true`, otherwise received via `bcastMap`). -/
def DetBFSState.knownParMap (st : DetBFSState) (r : ℕ) : Option (Finset (ℕ × ℕ)) :=
  if st.isRoot = true ∧ st.readyToConv r = true then
    some (canonBFSParents st.ownTopo st.myId)
  else st.bcastMap

lemma DetBFSState.knownParMap_eq (st : DetBFSState) (r : ℕ) :
    st.knownParMap r =
      if st.isRoot = true ∧ st.readyToConv r = true then
        some (canonBFSParents st.ownTopo st.myId)
      else st.bcastMap := by rfl

/-- Flatten bundled neighbor messages into `(senderId, msg)` pairs. -/
def flattenDetBFSMsgs (ms : Multiset (ℕ × Multiset DetBFSMsg)) : Multiset (ℕ × DetBFSMsg) :=
  ms.bind fun sm ↦ sm.2.map fun m ↦ (sm.1, m)

/-- Multiset of messages sent by `st` to neighbor `dst` in round `r` (strictly on `H`-edges). -/
def bfsViaSpannerSendMsgs (r : ℕ) (st : DetBFSState) (dst : ℕ) : Multiset DetBFSMsg :=
  let mFlood : Multiset DetBFSMsg :=
    if st.joinRound.isSome ∧ st.floodSent = false ∧ dst ∈ st.hNbrs then
      {DetBFSMsg.flood st.parH}
    else 0
  let mConv : Multiset DetBFSMsg :=
    if st.isRoot = false ∧ st.readyToConv r = true ∧ st.convSent = false ∧
        st.parH = some dst then
      {DetBFSMsg.conv st.ownTopo}
    else 0
  let mBcast : Multiset DetBFSMsg :=
    match st.knownParMap r with
    | some pm =>
      if st.bcastSent = false ∧ dst ∈ st.childrenH then {DetBFSMsg.bcast pm} else 0
    | none => 0
  mFlood + mConv + mBcast

lemma mem_bfsViaSpannerSendMsgs_flood_iff (r : ℕ) (st : DetBFSState) (dst : ℕ) (pid : Option ℕ) :
    DetBFSMsg.flood pid ∈ bfsViaSpannerSendMsgs r st dst ↔
      st.joinRound.isSome ∧ st.floodSent = false ∧ dst ∈ st.hNbrs ∧ pid = st.parH := by
  unfold bfsViaSpannerSendMsgs
  have hc : DetBFSMsg.flood pid ∉ (if st.isRoot = false ∧ st.readyToConv r = true ∧
      st.convSent = false ∧ st.parH = some dst then ({DetBFSMsg.conv st.ownTopo} : Multiset _)
      else 0) := by split_ifs <;> simp
  have hb : DetBFSMsg.flood pid ∉ (match st.knownParMap r with
      | some pm => if st.bcastSent = false ∧ dst ∈ st.childrenH then
          ({DetBFSMsg.bcast pm} : Multiset _) else 0
      | none => 0) := by cases st.knownParMap r <;> [simp; split_ifs <;> simp]
  simp only [Multiset.mem_add, hc, hb, or_false]
  split_ifs with h
  · simp [h]
  · simp only [Multiset.notMem_zero, false_iff]
    intro h'; exact h ⟨h'.1, h'.2.1, h'.2.2.1⟩

lemma mem_bfsViaSpannerSendMsgs_conv_iff (r : ℕ) (st : DetBFSState) (dst : ℕ)
    (topo : Finset (ℕ × Finset ℕ)) :
    DetBFSMsg.conv topo ∈ bfsViaSpannerSendMsgs r st dst ↔
      st.isRoot = false ∧ st.readyToConv r = true ∧ st.convSent = false ∧
      st.parH = some dst ∧ topo = st.ownTopo := by
  unfold bfsViaSpannerSendMsgs
  have hf : DetBFSMsg.conv topo ∉ (if st.joinRound.isSome ∧ st.floodSent = false ∧
      dst ∈ st.hNbrs then ({DetBFSMsg.flood st.parH} : Multiset _) else 0) := by
    split_ifs <;> simp
  have hb : DetBFSMsg.conv topo ∉ (match st.knownParMap r with
      | some pm => if st.bcastSent = false ∧ dst ∈ st.childrenH then
          ({DetBFSMsg.bcast pm} : Multiset _) else 0
      | none => 0) := by cases st.knownParMap r <;> [simp; split_ifs <;> simp]
  simp only [Multiset.mem_add, hf, hb, false_or, or_false]
  split_ifs with h
  · simp [h]
  · simp only [Multiset.notMem_zero, false_iff]
    intro h'; exact h ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩

lemma mem_bfsViaSpannerSendMsgs_bcast_iff (r : ℕ) (st : DetBFSState) (dst : ℕ)
    (pm : Finset (ℕ × ℕ)) :
    DetBFSMsg.bcast pm ∈ bfsViaSpannerSendMsgs r st dst ↔
      st.knownParMap r = some pm ∧ st.bcastSent = false ∧ dst ∈ st.childrenH := by
  unfold bfsViaSpannerSendMsgs
  have hf : DetBFSMsg.bcast pm ∉ (if st.joinRound.isSome ∧ st.floodSent = false ∧
      dst ∈ st.hNbrs then ({DetBFSMsg.flood st.parH} : Multiset _) else 0) := by
    split_ifs <;> simp
  have hc : DetBFSMsg.bcast pm ∉ (if st.isRoot = false ∧ st.readyToConv r = true ∧
      st.convSent = false ∧ st.parH = some dst then ({DetBFSMsg.conv st.ownTopo} : Multiset _)
      else 0) := by split_ifs <;> simp
  simp only [Multiset.mem_add, hf, hc, or_self, false_or]
  cases hk : st.knownParMap r with
  | none => simp
  | some pm' =>
    split_ifs with h
    · simp [h, eq_comm]
    · simp only [Multiset.notMem_zero, false_iff]
      intro h'; exact h ⟨h'.2.1, h'.2.2⟩

lemma bfsViaSpannerSendMsgs_ne_zero_iff (r : ℕ) (st : DetBFSState) (dst : ℕ) :
    bfsViaSpannerSendMsgs r st dst ≠ 0 ↔
      (st.joinRound.isSome ∧ st.floodSent = false ∧ dst ∈ st.hNbrs) ∨
      (st.isRoot = false ∧ st.readyToConv r = true ∧ st.convSent = false ∧ st.parH = some dst) ∨
      ((st.knownParMap r).isSome ∧ st.bcastSent = false ∧ dst ∈ st.childrenH) := by
  constructor
  · intro hne
    obtain ⟨msg, hmsg⟩ := Multiset.exists_mem_of_ne_zero hne
    cases msg with
    | flood pid =>
      have h := (mem_bfsViaSpannerSendMsgs_flood_iff r st dst pid).mp hmsg
      exact Or.inl ⟨h.1, h.2.1, h.2.2.1⟩
    | conv topo =>
      have h := (mem_bfsViaSpannerSendMsgs_conv_iff r st dst topo).mp hmsg
      exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    | bcast pm =>
      have h := (mem_bfsViaSpannerSendMsgs_bcast_iff r st dst pm).mp hmsg
      exact Or.inr (Or.inr ⟨by simp [h.1], h.2.1, h.2.2⟩)
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
    · exact fun h0 ↦ Multiset.notMem_zero _
        (h0 ▸ (mem_bfsViaSpannerSendMsgs_flood_iff r st dst st.parH).mpr ⟨h1, h2, h3, rfl⟩)
    · exact fun h0 ↦ Multiset.notMem_zero _
        (h0 ▸ (mem_bfsViaSpannerSendMsgs_conv_iff r st dst st.ownTopo).mpr ⟨h1, h2, h3, h4, rfl⟩)
    · obtain ⟨pm, hpm⟩ := Option.isSome_iff_exists.mp h1
      exact fun h0 ↦ Multiset.notMem_zero _
        (h0 ▸ (mem_bfsViaSpannerSendMsgs_bcast_iff r st dst pm).mpr ⟨hpm, h2, h3⟩)

/-- Event-driven BFS-via-spanner `KT1` LOCAL protocol. Takes `(hNbrs, isRoot)` at each vertex and
outputs `Option ℕ` (the canonical BFS parent ID in `G`). -/
noncomputable def bfsViaSpannerProtocol :
    KT1Protocol (Finset ℕ × Bool) DetBFSState (Multiset DetBFSMsg) (Option ℕ) where
  init myId nbrs x :=
    { myId := myId
      nbrIdsG := nbrs
      hNbrs := x.1
      isRoot := x.2
      joinRound := if x.2 = true then some 0 else none
      parH := none
      floodSent := false
      childrenH := ∅
      convAcc := ∅
      convHeard := ∅
      convSent := false
      bcastMap := none
      bcastSent := false }
  send r st dst :=
    let msgs := bfsViaSpannerSendMsgs r st dst
    if msgs.card = 0 then none else some msgs
  recv r st ms :=
    let flat := flattenDetBFSMsgs ms
    let floodSenders : Finset ℕ := (flat.filterMap fun pm ↦
      match pm.2 with
      | DetBFSMsg.flood _ => if pm.1 ∈ st.hNbrs then some pm.1 else none
      | _ => none).toFinset
    let newChildren : Finset ℕ := (flat.filterMap fun pm ↦
      match pm.2 with
      | DetBFSMsg.flood pid =>
        if pm.1 ∈ st.hNbrs ∧ pid = some st.myId then some pm.1 else none
      | _ => none).toFinset
    let newConvTopo : Finset (ℕ × Finset ℕ) := ((flat.filterMap fun pm ↦
      match pm.2 with
      | DetBFSMsg.conv topo => if pm.1 ∈ st.hNbrs then some topo else none
      | _ => none).toFinset).biUnion id
    let newConvHeard : Finset ℕ := (flat.filterMap fun pm ↦
      match pm.2 with
      | DetBFSMsg.conv _ => if pm.1 ∈ st.hNbrs then some pm.1 else none
      | _ => none).toFinset
    let recBcast : Option (Finset (ℕ × ℕ)) := (flat.filterMap fun pm ↦
      match pm.2 with
      | DetBFSMsg.bcast pm' => if st.parH = some pm.1 then some pm' else none
      | _ => none).toList.head?
    let joinRound' : Option ℕ :=
      match st.joinRound with
      | some t => some t
      | none => if floodSenders.Nonempty then some (r + 1) else none
    let parH' : Option ℕ :=
      match st.joinRound with
      | some _ => st.parH
      | none => if h : floodSenders.Nonempty then some (floodSenders.min' h) else none
    let bcastMap' : Option (Finset (ℕ × ℕ)) :=
      match st.bcastMap with
      | some pm' => some pm'
      | none =>
        if st.isRoot = true ∧ st.readyToConv r = true then
          some (canonBFSParents st.ownTopo st.myId)
        else recBcast
    { st with
      joinRound := joinRound'
      parH := parH'
      floodSent := st.floodSent || st.joinRound.isSome
      childrenH := st.childrenH ∪ newChildren
      convAcc := st.convAcc ∪ newConvTopo
      convHeard := st.convHeard ∪ newConvHeard
      convSent := st.convSent || (st.isRoot = false && st.readyToConv r)
      bcastMap := bcastMap'
      bcastSent := st.bcastSent || (st.knownParMap r).isSome }
  output st := lookupParent (st.bcastMap.getD ∅) st.myId

lemma bfsViaSpannerProtocol_init (m : ℕ) (n : Finset ℕ) (x : Finset ℕ × Bool) :
    bfsViaSpannerProtocol.init m n x =
      { myId := m, nbrIdsG := n, hNbrs := x.1, isRoot := x.2,
        joinRound := if x.2 = true then some 0 else none,
        parH := none, floodSent := false, childrenH := ∅,
        convAcc := ∅, convHeard := ∅, convSent := false,
        bcastMap := none, bcastSent := false } := by rfl

lemma bfsViaSpannerProtocol_send (r : ℕ) (st : DetBFSState) (dst : ℕ) :
    bfsViaSpannerProtocol.send r st dst =
      let msgs := bfsViaSpannerSendMsgs r st dst
      if msgs.card = 0 then none else some msgs := by rfl

lemma bfsViaSpannerProtocol_output (st : DetBFSState) :
    bfsViaSpannerProtocol.output st = lookupParent (st.bcastMap.getD ∅) st.myId := by rfl

lemma bfsViaSpannerProtocol_recv_convSent (r : ℕ) (st : DetBFSState)
    (ms : Multiset (ℕ × Multiset DetBFSMsg)) :
    (bfsViaSpannerProtocol.recv r st ms).convSent =
      (st.convSent || (st.isRoot = false && st.readyToConv r)) := by rfl

lemma bfsViaSpannerProtocol_recv_bcastSent (r : ℕ) (st : DetBFSState)
    (ms : Multiset (ℕ × Multiset DetBFSMsg)) :
    (bfsViaSpannerProtocol.recv r st ms).bcastSent =
      (st.bcastSent || (st.knownParMap r).isSome) := by rfl

lemma mem_bfsViaSpanner_recv_convAcc_iff (r : ℕ) (st : DetBFSState)
    (ms : Multiset (ℕ × Multiset DetBFSMsg)) (x : ℕ × Finset ℕ) :
    x ∈ (bfsViaSpannerProtocol.recv r st ms).convAcc ↔
      x ∈ st.convAcc ∨
      ∃ sid topo, sid ∈ st.hNbrs ∧ (sid, DetBFSMsg.conv topo) ∈ flattenDetBFSMsgs ms ∧
        x ∈ topo := by
  dsimp only [bfsViaSpannerProtocol]
  simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filterMap,
    id_eq]
  constructor
  · rintro (hold | ⟨tbl, ⟨⟨sid, msg⟩, hflat, hopt⟩, hxt⟩)
    · exact Or.inl hold
    · cases msg with
      | conv topo =>
        dsimp only at hopt
        split_ifs at hopt with hhn
        cases Option.some.inj hopt
        exact Or.inr ⟨sid, tbl, hhn, hflat, hxt⟩
      | flood _ => cases hopt
      | bcast _ => cases hopt
  · rintro (hold | ⟨sid, topo, hhn, hflat, hxt⟩)
    · exact Or.inl hold
    · exact Or.inr ⟨topo, ⟨(sid, DetBFSMsg.conv topo), hflat, by simp [hhn]⟩, hxt⟩

lemma mem_bfsViaSpanner_recv_convHeard_iff (r : ℕ) (st : DetBFSState)
    (ms : Multiset (ℕ × Multiset DetBFSMsg)) (sid : ℕ) :
    sid ∈ (bfsViaSpannerProtocol.recv r st ms).convHeard ↔
      sid ∈ st.convHeard ∨
      (sid ∈ st.hNbrs ∧ ∃ topo, (sid, DetBFSMsg.conv topo) ∈ flattenDetBFSMsgs ms) := by
  dsimp only [bfsViaSpannerProtocol]
  simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap]
  constructor
  · rintro (hold | ⟨⟨sid', msg⟩, hflat, hopt⟩)
    · exact Or.inl hold
    · cases msg with
      | conv topo =>
        dsimp only at hopt
        split_ifs at hopt with hhn
        cases Option.some.inj hopt
        exact Or.inr ⟨hhn, topo, hflat⟩
      | flood _ => cases hopt
      | bcast _ => cases hopt
  · rintro (hold | ⟨hhn, topo, hflat⟩)
    · exact Or.inl hold
    · exact Or.inr ⟨(sid, DetBFSMsg.conv topo), hflat, by simp [hhn]⟩

lemma bfsViaSpanner_recv_bcastMap_of_some (r : ℕ) (st : DetBFSState)
    (ms : Multiset (ℕ × Multiset DetBFSMsg)) (pm : Finset (ℕ × ℕ))
    (h : st.bcastMap = some pm) :
    (bfsViaSpannerProtocol.recv r st ms).bcastMap = some pm := by
  dsimp only [bfsViaSpannerProtocol]
  simp [h]

lemma bfsViaSpanner_recv_bcastMap_of_root_ready (r : ℕ) (st : DetBFSState)
    (ms : Multiset (ℕ × Multiset DetBFSMsg))
    (hnone : st.bcastMap = none) (hrt : st.isRoot = true) (hready : st.readyToConv r = true) :
    (bfsViaSpannerProtocol.recv r st ms).bcastMap = some (canonBFSParents st.ownTopo st.myId) := by
  dsimp only [bfsViaSpannerProtocol]
  simp [hnone, hrt, hready]

lemma bfsViaSpanner_recv_bcastMap_eq_some_elim (r : ℕ) (st : DetBFSState)
    (ms : Multiset (ℕ × Multiset DetBFSMsg)) (pm : Finset (ℕ × ℕ))
    (h : (bfsViaSpannerProtocol.recv r st ms).bcastMap = some pm) :
    st.bcastMap = some pm ∨
    (st.bcastMap = none ∧ st.isRoot = true ∧ st.readyToConv r = true ∧
      pm = canonBFSParents st.ownTopo st.myId) ∨
    (st.bcastMap = none ∧ ∃ sid, st.parH = some sid ∧
      (sid, DetBFSMsg.bcast pm) ∈ flattenDetBFSMsgs ms) := by
  dsimp only [bfsViaSpannerProtocol] at h
  cases hprev : st.bcastMap with
  | some pm0 =>
    simp only [hprev, Option.some.injEq] at h
    exact Or.inl (h ▸ rfl)
  | none =>
    simp only [hprev] at h
    split_ifs at h with hc
    · exact Or.inr (Or.inl ⟨rfl, hc.1, hc.2, (Option.some.inj h).symm⟩)
    · have hmem := List.mem_of_head? h
      rw [Multiset.mem_toList, Multiset.mem_filterMap] at hmem
      rcases hmem with ⟨⟨sid, msg⟩, hflat, hopt⟩
      cases msg with
      | bcast pm' =>
        dsimp only at hopt
        split_ifs at hopt with hpar
        cases Option.some.inj hopt
        exact Or.inr (Or.inr ⟨rfl, sid, hpar, hflat⟩)
      | flood _ => cases hopt
      | conv _ => cases hopt

lemma bfsViaSpanner_recv_bcastMap_isSome_of_mem (r : ℕ) (st : DetBFSState)
    (ms : Multiset (ℕ × Multiset DetBFSMsg)) {sid : ℕ} {pm : Finset (ℕ × ℕ)}
    (hpar : st.parH = some sid) (hflat : (sid, DetBFSMsg.bcast pm) ∈ flattenDetBFSMsgs ms) :
    ∃ pm', (bfsViaSpannerProtocol.recv r st ms).bcastMap = some pm' := by
  dsimp only [bfsViaSpannerProtocol]
  cases hprev : st.bcastMap with
  | some pm0 => exact ⟨pm0, rfl⟩
  | none =>
    split_ifs with hc
    · exact ⟨_, rfl⟩
    · refine Option.ne_none_iff_exists'.mp ?_
      rw [ne_eq, List.head?_eq_none_iff]
      intro hemp
      have hm : pm ∈ [] := by
        rw [← hemp, Multiset.mem_toList, Multiset.mem_filterMap]
        exact ⟨(sid, DetBFSMsg.bcast pm), hflat, by simp [hpar]⟩
      cases hm

/-- Extraction lemma for flattened messages in `bfsViaSpannerProtocol`. -/
lemma mem_flattenDetBFSMsgs_inbox_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    (r : ℕ) (st : V → DetBFSState) (u : V) (sid : ℕ) (msg : DetBFSMsg) :
    (sid, msg) ∈ flattenDetBFSMsgs (bfsViaSpannerProtocol.inbox G id r st u) ↔
      ∃ w : V, G.Adj u w ∧ id w = sid ∧ msg ∈ bfsViaSpannerSendMsgs r (st w) (id u) := by
  simp only [flattenDetBFSMsgs, Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨⟨k, msgs⟩, hin, m', hm', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [KT1Protocol.mem_inbox_iff] at hin
    rcases hin with ⟨w, hadj, rfl, hsend⟩
    simp only [bfsViaSpannerProtocol_send] at hsend
    split_ifs at hsend with h0
    have hms := Option.some.inj hsend
    exact ⟨w, hadj, rfl, hms ▸ hm'⟩
  · rintro ⟨w, hadj, rfl, hmem⟩
    have hne0 : (bfsViaSpannerSendMsgs r (st w) (id u)).card ≠ 0 := by
      intro h0
      exact Multiset.notMem_zero msg (Multiset.card_eq_zero.mp h0 ▸ hmem)
    refine ⟨(id w, bfsViaSpannerSendMsgs r (st w) (id u)), ?_, msg, hmem, rfl⟩
    rw [KT1Protocol.mem_inbox_iff_of_injective _ G hid]
    refine ⟨hadj, ?_⟩
    simp [bfsViaSpannerProtocol_send, hne0]

/-- Utility: summing a constant `c` over rounds `r ∈ range T` where a once-only predicate `P r`
holds yields at most `c`. -/
lemma detSum_ite_atMostOnce (T c : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (huniq : ∀ r₁ r₂, r₁ < T → r₂ < T → P r₁ → P r₂ → r₁ = r₂) :
    (∑ r ∈ Finset.range T, if P r then c else 0) ≤ c := by
  by_cases hex : ∃ r ∈ Finset.range T, P r
  · rcases hex with ⟨r₀, hr₀, hP₀⟩
    have hfilt : (Finset.range T).filter P = {r₀} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hr, hP⟩ ↦ huniq r r₀ hr (Finset.mem_range.mp hr₀) hP hP₀,
        fun h ↦ h ▸ ⟨Finset.mem_range.mp hr₀, hP₀⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
  · push Not at hex
    have hzero : (∑ r ∈ Finset.range T, if P r then c else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp only [hex r hr, ↓reduceIte]
    omega

/-- Phase 1 (Flooding) invariants for `bfsViaSpannerProtocol`: immutable node fields, exact
`joinRound`/`parH`/`floodSent` at every round `r`, and soundness + completion of `childrenH` by
round `H.dist root u + 2`. -/
theorem bfsViaSpanner_flood {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj]
    (hHG : H ≤ G) (hconnH : H.Connected)
    {id : V → ℕ} (hid : Function.Injective id)
    (hNbrs : V → Finset ℕ) (hhNbrs : ∀ u v, id v ∈ hNbrs u ↔ H.Adj u v)
    (root : V) :
    ∃ parHMap : V → Option V,
      parHMap root = none ∧
      (∀ u : V, u ≠ root →
        ∃ q : V, parHMap u = some q ∧ H.Adj q u ∧ H.dist root u = H.dist root q + 1 ∧
          ∀ q' : V, H.Adj q' u → H.dist root u = H.dist root q' + 1 → id q ≤ id q') ∧
      let inp : V → Finset ℕ × Bool := fun v ↦ (hNbrs v, decide (v = root))
      let st := bfsViaSpannerProtocol.state G id inp
      let kidsH : V → Finset V := fun u ↦ Finset.univ.filter fun c ↦ parHMap c = some u
      (∀ r u,
        (st r u).myId = id u ∧
        (st r u).nbrIdsG = KT1Protocol.neighborIds G id u ∧
        (st r u).hNbrs = hNbrs u ∧
        (st r u).isRoot = decide (u = root)) ∧
      (∀ r u,
        (st r u).joinRound = (if H.dist root u ≤ r then some (H.dist root u) else none) ∧
        (st r u).parH = (if H.dist root u ≤ r then (parHMap u).map id else none) ∧
        (st r u).floodSent = decide (H.dist root u < r)) ∧
      (∀ r u, (st r u).childrenH ⊆ (kidsH u).image id) ∧
      (∀ r u, H.dist root u + 2 ≤ r → (st r u).childrenH = (kidsH u).image id) := by
  classical
  have hHdist0 : ∀ u : V, H.dist root u = 0 ↔ u = root := fun u ↦ by
    rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
    exact ⟨fun h ↦ h.elim Eq.symm (fun hnr ↦ absurd (hconnH root u) hnr), fun h ↦ Or.inl h.symm⟩
  have hparH_exists : ∀ u : V, u ≠ root →
      ∃ q : V, H.Adj q u ∧ H.dist root u = H.dist root q + 1 ∧
        ∀ q' : V, H.Adj q' u → H.dist root u = H.dist root q' + 1 → id q ≤ id q' := by
    intro u hne
    have hdu_pos : 0 < H.dist root u := by
      by_contra h0; exact hne ((hHdist0 u).mp (by omega))
    obtain ⟨walk, hlen⟩ := (hconnH root u).exists_walk_length_eq_dist
    have hwnil : ¬ walk.Nil := by
      intro hnil; have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil; omega
    let u₁ := walk.penultimate
    have hu₁u : H.Adj u₁ u := walk.adj_penultimate hwnil
    have hdu₁ : H.dist root u = H.dist root u₁ + 1 := by
      dsimp only [u₁]
      have h1 : H.dist root walk.penultimate + 1 ≤ H.dist root u := by
        have := H.dist_le walk.dropLast
        have hcat := congrArg SimpleGraph.Walk.length (walk.concat_dropLast hu₁u)
        rw [SimpleGraph.Walk.length_concat, hlen] at hcat
        omega
      have htri : H.edist root u ≤ H.edist root walk.penultimate + 1 :=
        H.edist_triangle.trans (by rw [H.edist_eq_one_iff_adj.mpr hu₁u])
      rw [← (hconnH root walk.penultimate).coe_dist_eq_edist,
        ← (hconnH root u).coe_dist_eq_edist] at htri
      have : H.dist root u ≤ H.dist root walk.penultimate + 1 := by exact_mod_cast htri
      omega
    let cands : Finset V := Finset.univ.filter fun q ↦ H.Adj q u ∧ H.dist root u = H.dist root q + 1
    have hcne : cands.Nonempty := ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁u, hdu₁⟩⟩
    obtain ⟨q, hq_mem, hq_min⟩ := Finset.exists_min_image cands id hcne
    rcases (Finset.mem_filter.mp hq_mem).2 with ⟨hqu, hdistq⟩
    exact ⟨q, hqu, hdistq,
      fun q' hq'u hdq' ↦ hq_min q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'u, hdq'⟩)⟩
  let parHMap : V → Option V := fun u ↦
    if h : u = root then none else some (Classical.choose (hparH_exists u h))
  have hparHMap_spec : ∀ u : V, u ≠ root →
      ∃ q : V, parHMap u = some q ∧ H.Adj q u ∧ H.dist root u = H.dist root q + 1 ∧
        ∀ q' : V, H.Adj q' u → H.dist root u = H.dist root q' + 1 → id q ≤ id q' := by
    intro u hne
    refine ⟨Classical.choose (hparH_exists u hne), by simp [parHMap, hne],
      Classical.choose_spec (hparH_exists u hne)⟩
  have hparHMap_root : parHMap root = none := by simp [parHMap]
  refine ⟨parHMap, hparHMap_root, hparHMap_spec, ?_⟩
  dsimp only
  set inp : V → Finset ℕ × Bool := fun v ↦ (hNbrs v, decide (v = root))
  set st := bfsViaSpannerProtocol.state G id inp
  set kidsH : V → Finset V := fun u ↦ Finset.univ.filter fun c ↦ parHMap c = some u
  have hst_zero : ∀ v, st 0 v =
      bfsViaSpannerProtocol.init (id v) (KT1Protocol.neighborIds G id v) (inp v) :=
    fun v ↦ KT1Protocol.state_zero _ G id inp v
  have hst_succ : ∀ r v, st (r + 1) v =
      bfsViaSpannerProtocol.recv r (st r v) (bfsViaSpannerProtocol.inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id inp r v
  have himmut : ∀ r u,
      (st r u).myId = id u ∧
      (st r u).nbrIdsG = KT1Protocol.neighborIds G id u ∧
      (st r u).hNbrs = hNbrs u ∧
      (st r u).isRoot = decide (u = root) := by
    intro r
    induction r with
    | zero =>
      intro u
      rw [hst_zero, bfsViaSpannerProtocol_init]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ r ih =>
      intro u
      rw [hst_succ]; dsimp only [bfsViaSpannerProtocol]; exact ih u
  have hflood_invar : ∀ r u,
      (st r u).joinRound = (if H.dist root u ≤ r then some (H.dist root u) else none) ∧
      (st r u).parH = (if H.dist root u ≤ r then (parHMap u).map id else none) ∧
      (st r u).floodSent = decide (H.dist root u < r) := by
    intro r
    induction r with
    | zero =>
      intro u
      rw [hst_zero, bfsViaSpannerProtocol_init]
      by_cases hur : u = root
      · subst hur; simp [inp, hparHMap_root]
      · have hpos : ¬ H.dist root u ≤ 0 := by
          intro h; exact hur ((hHdist0 u).mp (Nat.le_zero.mp h))
        simp [inp, hur, hpos]
    | succ r ih =>
      intro u
      have ihu := ih u
      have hsend_flood_iff : ∀ w,
          (∃ pid, DetBFSMsg.flood pid ∈ bfsViaSpannerSendMsgs r (st r w) (id u)) ↔
            H.dist root w = r ∧ H.Adj w u := by
        intro w
        simp only [mem_bfsViaSpannerSendMsgs_flood_iff]
        have ihw := ih w
        have himw := himmut r w
        constructor
        · rintro ⟨_, hjs, hfs, hhn, _⟩
          rw [ihw.1] at hjs; rw [ihw.2.2] at hfs; rw [himw.2.2.1, hhNbrs] at hhn
          split_ifs at hjs with hle
          · simp only [decide_eq_false_iff_not, not_lt] at hfs
            exact ⟨by omega, hhn⟩
          · simp at hjs
        · rintro ⟨hdw, hwu⟩
          refine ⟨(st r w).parH, ?_, ?_, ?_, rfl⟩
          · rw [ihw.1]; simp [hdw]
          · rw [ihw.2.2]; simp [hdw]
          · rw [himw.2.2.1, hhNbrs]; exact hwu
      have hsenders_iff : ∀ sid,
          sid ∈ ((flattenDetBFSMsgs (bfsViaSpannerProtocol.inbox G id r (st r) u)).filterMap
            fun pm ↦ match pm.2 with
              | DetBFSMsg.flood _ => if pm.1 ∈ (st r u).hNbrs then some pm.1 else none
              | _ => none).toFinset ↔
            ∃ w : V, id w = sid ∧ H.dist root w = r ∧ H.Adj w u := by
        intro sid
        simp only [Multiset.mem_toFinset, Multiset.mem_filterMap]
        constructor
        · rintro ⟨⟨sid', msg⟩, hflat, hopt⟩
          cases msg with
          | flood pid =>
            dsimp only at hopt; split_ifs at hopt with hhn
            cases Option.some.inj hopt
            rw [mem_flattenDetBFSMsgs_inbox_iff hid] at hflat
            rcases hflat with ⟨w, _, rfl, hmsg⟩
            have := (hsend_flood_iff w).mp ⟨pid, hmsg⟩
            exact ⟨w, rfl, this.1, this.2⟩
          | conv _ => cases hopt
          | bcast _ => cases hopt
        · rintro ⟨w, rfl, hdw, hwu⟩
          obtain ⟨pid, hmsg⟩ := (hsend_flood_iff w).mpr ⟨hdw, hwu⟩
          have hflat := (mem_flattenDetBFSMsgs_inbox_iff hid r (st r) u (id w) _).mpr
            ⟨w, hHG hwu.symm, rfl, hmsg⟩
          refine ⟨(id w, DetBFSMsg.flood pid), hflat, ?_⟩
          have : id w ∈ (st r u).hNbrs := by rw [(himmut r u).2.2.1, hhNbrs]; exact hwu.symm
          simp [this]
      rw [hst_succ]
      set ms := bfsViaSpannerProtocol.inbox G id r (st r) u
      dsimp only [bfsViaSpannerProtocol]
      by_cases hle : H.dist root u ≤ r
      · have hj : (st r u).joinRound = some (H.dist root u) := by rw [ihu.1]; simp [hle]
        have hp : (st r u).parH = (parHMap u).map id := by rw [ihu.2.1]; simp [hle]
        have hle1 : H.dist root u ≤ r + 1 := by omega
        have hlt1 : H.dist root u < r + 1 := by omega
        simp [hj, hp, hle1, hlt1]
      · have hj : (st r u).joinRound = none := by rw [ihu.1]; simp [hle]
        have hfs : (st r u).floodSent = false := by
          rw [ihu.2.2]; simp [show ¬ H.dist root u < r by omega]
        by_cases heq : H.dist root u = r + 1
        · have hne_rt : u ≠ root := by rintro rfl; simp at heq
          obtain ⟨q, hq_eq, hqu, hdistq, hq_min⟩ := hparHMap_spec u hne_rt
          have hq_in : id q ∈ ((flattenDetBFSMsgs ms).filterMap
              fun pm ↦ match pm.2 with
                | DetBFSMsg.flood _ => if pm.1 ∈ (st r u).hNbrs then some pm.1 else none
                | _ => none).toFinset :=
            (hsenders_iff (id q)).mpr ⟨q, rfl, by omega, hqu⟩
          have hne_s : (((flattenDetBFSMsgs ms).filterMap
              fun pm ↦ match pm.2 with
                | DetBFSMsg.flood _ => if pm.1 ∈ (st r u).hNbrs then some pm.1 else none
                | _ => none).toFinset).Nonempty := ⟨id q, hq_in⟩
          have hmin_eq : (((flattenDetBFSMsgs ms).filterMap
              fun pm ↦ match pm.2 with
                | DetBFSMsg.flood _ => if pm.1 ∈ (st r u).hNbrs then some pm.1 else none
                | _ => none).toFinset).min' hne_s = id q := by
            apply le_antisymm
            · exact Finset.min'_le _ _ hq_in
            · have hm := Finset.min'_mem _ hne_s
              rcases (hsenders_iff _).mp hm with ⟨w, hwid, hdw, hwu⟩
              rw [← hwid]
              exact hq_min w hwu (by omega)
          simp only [hj, hfs, hne_s, ↓reduceIte, ↓reduceDIte, hmin_eq, hq_eq, Option.map_some,
            heq, le_refl, lt_self_iff_false, decide_false, Option.isSome_none, Bool.or_false,
            and_self]
        · have hnot1 : ¬ H.dist root u ≤ r + 1 := by omega
          have hnotlt : ¬ H.dist root u < r + 1 := by omega
          have hemp : ¬ (((flattenDetBFSMsgs ms).filterMap
              fun pm ↦ match pm.2 with
                | DetBFSMsg.flood _ => if pm.1 ∈ (st r u).hNbrs then some pm.1 else none
                | _ => none).toFinset).Nonempty := by
            rintro ⟨sid, hsid⟩
            rcases (hsenders_iff sid).mp hsid with ⟨w, _, hdw, hwu⟩
            have htri : H.edist root u ≤ H.edist root w + 1 :=
              H.edist_triangle.trans (by rw [H.edist_eq_one_iff_adj.mpr hwu])
            rw [← (hconnH root w).coe_dist_eq_edist, ← (hconnH root u).coe_dist_eq_edist, hdw]
              at htri
            have : H.dist root u ≤ r + 1 := by exact_mod_cast htri
            omega
          simp [hj, hfs, hemp, hnot1, hnotlt]
  have hkids_sub : ∀ r u, (st r u).childrenH ⊆ (kidsH u).image id := by
    intro r
    induction r with
    | zero => intro u; rw [hst_zero, bfsViaSpannerProtocol_init]; exact Finset.empty_subset _
    | succ r ih =>
      intro u cid hcid
      rw [hst_succ] at hcid
      set ms := bfsViaSpannerProtocol.inbox G id r (st r) u
      dsimp only [bfsViaSpannerProtocol] at hcid
      rcases Finset.mem_union.mp hcid with hold | hnew
      · exact ih u hold
      · rw [Multiset.mem_toFinset, Multiset.mem_filterMap] at hnew
        rcases hnew with ⟨⟨sid, msg⟩, hflat, hopt⟩
        cases msg with
        | flood pid =>
          dsimp only at hopt; split_ifs at hopt with hc
          cases Option.some.inj hopt
          rcases hc with ⟨_, hpid⟩
          rw [(himmut r u).1] at hpid
          rw [show ms = bfsViaSpannerProtocol.inbox G id r (st r) u from rfl,
            mem_flattenDetBFSMsgs_inbox_iff hid] at hflat
          rcases hflat with ⟨c, _, rfl, hmsg⟩
          rcases (mem_bfsViaSpannerSendMsgs_flood_iff r (st r c) (id u) pid).mp hmsg with
            ⟨_, _, _, rfl⟩
          rw [(hflood_invar r c).2.1] at hpid
          split_ifs at hpid with hle
          cases hpc : parHMap c with
          | none => rw [hpc] at hpid; simp at hpid
          | some q =>
            rw [hpc] at hpid
            simp only [Option.map_some, Option.some.injEq] at hpid
            cases hid hpid
            exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩, rfl⟩
        | conv _ => cases hopt
        | bcast _ => cases hopt
  have hkids_eq : ∀ r u, H.dist root u + 2 ≤ r → (st r u).childrenH = (kidsH u).image id := by
    have hmono_k : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u, (st r₁ u).childrenH ⊆ (st r₂ u).childrenH := by
      intro r₁ r₂ hle u
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction m with
      | zero => exact Finset.Subset.refl _
      | succ m ihm =>
        refine ihm.trans ?_
        rw [← Nat.add_assoc, hst_succ]
        dsimp only [bfsViaSpannerProtocol]
        exact Finset.subset_union_left
    intro r u hr
    apply Finset.Subset.antisymm (hkids_sub r u)
    intro cid hcid
    rcases Finset.mem_image.mp hcid with ⟨c, hc, rfl⟩
    have hpc : parHMap c = some u := (Finset.mem_filter.mp hc).2
    have hc_ne : c ≠ root := by rintro rfl; rw [hparHMap_root] at hpc; cases hpc
    obtain ⟨q, hq_eq, hqc, hdistc, _⟩ := hparHMap_spec c hc_ne
    rw [hpc] at hq_eq; cases Option.some.inj hq_eq
    let rc := H.dist root u + 1
    have hrc_in : id c ∈ (st (rc + 1) u).childrenH := by
      have ihc := hflood_invar rc c
      have himc := himmut rc c
      have himu := himmut rc u
      have hsend : DetBFSMsg.flood (some (id u)) ∈ bfsViaSpannerSendMsgs rc (st rc c) (id u) := by
        rw [mem_bfsViaSpannerSendMsgs_flood_iff]
        refine ⟨by rw [ihc.1]; simp [rc, hdistc], by rw [ihc.2.2]; simp [rc, hdistc],
          by rw [himc.2.2.1, hhNbrs]; exact hqc.symm, by rw [ihc.2.1]; simp [rc, hdistc, hpc]⟩
      have hflat := (mem_flattenDetBFSMsgs_inbox_iff hid rc (st rc) u (id c) _).mpr
        ⟨c, hHG hqc, rfl, hsend⟩
      rw [hst_succ]; dsimp only [bfsViaSpannerProtocol]
      refine Finset.mem_union_right _ ?_
      rw [Multiset.mem_toFinset, Multiset.mem_filterMap]
      refine ⟨(id c, DetBFSMsg.flood (some (id u))), hflat, ?_⟩
      have hu_hn : id c ∈ (st rc u).hNbrs := by rw [himu.2.2.1, hhNbrs]; exact hqc
      simp [hu_hn, himu.1]
    exact hmono_k (rc + 1) r (by omega) u hrc_in
  exact ⟨himmut, hflood_invar, hkids_sub, hkids_eq⟩

end BFSViaSpannerDef

end Papers.arxiv_2411_07011
