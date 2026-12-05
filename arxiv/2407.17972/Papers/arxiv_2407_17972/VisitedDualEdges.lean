/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_17972.FirstReturnBridge

/-!
# Visited Dual Edges and Primal Block Decomposition

Formalizes the visited dual edge lists $M_i$ and primal block decomposition along twisted dual
transitions from Section 3.1 of Weiß–Niemeyer (`arXiv:2407.17972`) under standard Lean axioms:

1. **Dual vertex visits (`DualVertexVisit`)**: pairs `(w_i, M_i)` recording a dual vertex and the
   ordered list of untwisted dual edges visited at that corner.
2. **Return steps and visited-edge API (`dualReturnSteps`, `visitedDualDarts`, `visitedEdges`)**:
   minimal positive return step count, `Nodup` of `visitedEdges`, reversal under
   `revState ∘ faceStep`, and intermediate primal-to-dual step correspondence.
3. **Primal block decomposition (`dualBlockOffset`, `primalBlockEquiv`)**: exact block
   decomposition of a twisted primal facial walk into dual transitions, showing an untwisted primal
   edge occurs twice in the primal facial walk iff its dual edge occurs in two distinct
   `visitedEdges` blocks (`visitedEdges_two_occurrences_iff_primal`).

## Main declarations

* `Papers.«arxiv-2407.17972».DualVertexVisit`.
* `Papers.«arxiv-2407.17972».dualReturnSteps`,
  `Papers.«arxiv-2407.17972».visitedDualDarts`,
  `Papers.«arxiv-2407.17972».visitedEdges`,
  `Papers.«arxiv-2407.17972».visitedEdges_nodup`,
  `Papers.«arxiv-2407.17972».visitedEdges_revState_faceStep`.
* `Papers.«arxiv-2407.17972».dualBlockOffset`,
  `Papers.«arxiv-2407.17972».primalBlockEquiv`,
  `Papers.«arxiv-2407.17972».mem_visitedEdges_iff_mem_primal_faceWalk`,
  `Papers.«arxiv-2407.17972».visitedEdges_two_occurrences_iff_primal`.

## Source correspondence

* `Strong_Graph_Embeddings.tex`: `\label{def:dualcycles}`,
  `\label{def:corr}`, `\label{lemma:dualCycle}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

private lemma perm_inv_iterate_sub {α : Type*} (σ : Perm α) (x : α) :
    ∀ k j : ℕ, j ≤ k → ((σ⁻¹ : Perm α)^[j]) ((σ^[k]) x) = (σ^[k - j]) x
  | _, 0, _ => by simp
  | k, j + 1, hjk => by
    rw [Function.iterate_succ_apply', perm_inv_iterate_sub σ x k j (by omega),
      show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    exact σ.left_inv _

/-- A vertex-and-visited-edges entry $w_i^{M_i}$ along a dual facial walk of
`dualSubgraphReembed`. -/
@[ext] structure DualVertexVisit {V : Type*} {G : SimpleGraph V} (M : RotationMap G) where
  /-- Dual vertex `w_i : M.Face`. -/
  vertex : M.Face
  /-- Ordered list of visited dual edges $M_i \subseteq E(G^\ast) \setminus E(H_\mathcal{T})$. -/
  visited : List (Sym2 M.Face)

/-- Reversing a `DualVertexVisit` reverses its visited-edge tuple while fixing the vertex. -/
@[expose] def DualVertexVisit.rev {V : Type*} {G : SimpleGraph V} {M : RotationMap G}
    (s : DualVertexVisit M) : DualVertexVisit M := ⟨s.vertex, s.visited.reverse⟩

@[simp] theorem DualVertexVisit.rev_vertex {V : Type*} {G : SimpleGraph V} {M : RotationMap G}
    (s : DualVertexVisit M) : s.rev.vertex = s.vertex := rfl
@[simp] theorem DualVertexVisit.rev_visited {V : Type*} {G : SimpleGraph V} {M : RotationMap G}
    (s : DualVertexVisit M) : s.rev.visited = s.visited.reverse := rfl
@[simp] theorem DualVertexVisit.rev_rev {V : Type*} {G : SimpleGraph V} {M : RotationMap G}
    (s : DualVertexVisit M) : s.rev.rev = s := by cases s; simp [DualVertexVisit.rev]

theorem signedRot_true_eq {W : Type*} {K : SimpleGraph W} (N : RotationMap K) :
    EmbeddingScheme.signedRot N true = N.rot := funext (EmbeddingScheme.signedRot_true N)

theorem signedRot_false_eq {W : Type*} {K : SimpleGraph W} (N : RotationMap K) :
    EmbeddingScheme.signedRot N false = (N.rot⁻¹ : Perm K.Dart) :=
  funext (EmbeddingScheme.signedRot_false N)

section DualWalkSec

variable {V : Type*} [Finite V] {G : SimpleGraph V} {M : RotationMap G}
  (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))

private lemma dualEdgeBij_eq_of_edge {e : Sym2 V} (hm : e ∈ G.edgeSet) {d : G.Dart}
    (he : e = d.edge) : (dualEdgeBij hM h3 ⟨e, hm⟩).1 = (dualDartBij hM h3 d).edge := by
  have : (⟨e, hm⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ := Subtype.ext he
  rw [this, dualEdgeBij_apply_dart hM h3 d d.edge_mem, dualDartBij_edge]

/-- Number of ambient dual rotation steps (under `(dualRotMap hM h3).signedRot r.2`) from
`subDartIncl r.1.symm` to the next `twistedSubgraph`-dart along the dual facial walk at `r`. -/
noncomputable def dualReturnSteps (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) : ℕ :=
  twistedFirstReturnSteps hM h3 T ((twistedStateEquiv hM h3 T).symm r)

theorem dualReturnSteps_eq_twistedFirstReturnSteps
    (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    dualReturnSteps hM h3 T r =
      twistedFirstReturnSteps hM h3 T ((twistedStateEquiv hM h3 T).symm r) := by
  dsimp only [dualReturnSteps]

theorem dualReturnSteps_pos (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    0 < dualReturnSteps hM h3 T r := twistedFirstReturnSteps_pos hM h3 T _

private lemma signedRot_iterate_subDartIncl_false {r : (twistedSubgraph hM h3 T).coe.Dart × Bool}
    {d : G.Dart} {hd : (d, false).1.edge ∈ T}
    (hx : (twistedStateEquiv hM h3 T).symm r = ⟨(d, false), hd⟩) (j : ℕ) :
    r.2 = false ∧
      (((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[j]) (subDartIncl r.1.symm)) =
        dualDartBij hM h3 (((M.facePerm⁻¹ : Perm G.Dart)^[j]) d.symm) := by
  have hr : r = (twistedSubDart hM h3 hd, false) := by
    simpa [hx] using ((twistedStateEquiv hM h3 T).apply_symm_apply r).symm
  have hr2 : r.2 = false := congrArg Prod.snd hr
  refine ⟨hr2, ?_⟩
  have hsub : subDartIncl r.1.symm = dualDartBij hM h3 d.symm := by rw [hr]; simp
  rw [hr2, signedRot_false_eq, hsub, dualRotMap_rot_inv_iterate_dualDartBij]

private lemma signedRot_iterate_subDartIncl_true {r : (twistedSubgraph hM h3 T).coe.Dart × Bool}
    {d : G.Dart} {hd : (d, true).1.edge ∈ T}
    (hx : (twistedStateEquiv hM h3 T).symm r = ⟨(d, true), hd⟩) (j : ℕ) :
    r.2 = true ∧
      (((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[j]) (subDartIncl r.1.symm)) =
        dualDartBij hM h3 ((M.facePerm^[j]) d) := by
  have hr : r = (twistedSubDart hM h3 (d := d.symm) (by simpa using hd), true) := by
    simpa [hx] using ((twistedStateEquiv hM h3 T).apply_symm_apply r).symm
  have hr2 : r.2 = true := congrArg Prod.snd hr
  refine ⟨hr2, ?_⟩
  have hsub : subDartIncl r.1.symm = dualDartBij hM h3 d := by rw [hr]; simp
  rw [hr2, signedRot_true_eq, hsub, dualRotMap_rot_iterate_dualDartBij]

theorem subDartIncl_faceStep_dualSubgraphReembed
    (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    subDartIncl ((dualSubgraphReembed hM h3 T).faceStep r).1 =
      (((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[dualReturnSteps hM h3 T r])
        (subDartIncl r.1.symm)) := by
  have hstep := twistedStateEquiv_faceStep_firstReturn hM h3 T ((twistedStateEquiv hM h3 T).symm r)
  rw [(twistedStateEquiv hM h3 T).apply_symm_apply r] at hstep; rw [← hstep]
  rcases hx : (twistedStateEquiv hM h3 T).symm r with ⟨⟨d, _ | _⟩, hd⟩
  · have hdk : dualReturnSteps hM h3 T r = twistedFirstReturnSteps hM h3 T ⟨(d, false), hd⟩ := by
      rw [dualReturnSteps_eq_twistedFirstReturnSteps, hx]
    obtain ⟨_, hs⟩ := signedRot_iterate_subDartIncl_false hM h3 T hx (dualReturnSteps hM h3 T r)
    have hst := reembed_faceStep_iterate_false_firstReturn hM h3 T hd
    have hval : ((EmbeddingScheme.reembed M T).faceStep^[
        twistedFirstReturnSteps hM h3 T ⟨(d, false), hd⟩]) (d, false) =
        ((((M.facePerm⁻¹ : Perm G.Dart)^[dualReturnSteps hM h3 T r]) d.symm).symm, true) := by
      rw [hdk]; exact hst
    have hcongr : twistedStateEquiv hM h3 T
        ⟨((EmbeddingScheme.reembed M T).faceStep^[twistedFirstReturnSteps hM h3 T ⟨(d, false), hd⟩])
          (d, false), twistedFirstReturnSteps_edge_mem hM h3 T ⟨(d, false), hd⟩⟩ =
        twistedStateEquiv hM h3 T
          ⟨((((M.facePerm⁻¹ : Perm G.Dart)^[dualReturnSteps hM h3 T r]) d.symm).symm, true),
            hval ▸ twistedFirstReturnSteps_edge_mem hM h3 T ⟨(d, false), hd⟩⟩ :=
      congrArg (twistedStateEquiv hM h3 T) (Subtype.ext hval)
    rw [hcongr, twistedStateEquiv_apply_true, subDartIncl_twistedSubDart, hs, Dart.symm_symm]
  · have hdk : dualReturnSteps hM h3 T r = twistedFirstReturnSteps hM h3 T ⟨(d, true), hd⟩ := by
      rw [dualReturnSteps_eq_twistedFirstReturnSteps, hx]
    obtain ⟨_, hs⟩ := signedRot_iterate_subDartIncl_true hM h3 T hx (dualReturnSteps hM h3 T r)
    have hst := reembed_faceStep_iterate_true_firstReturn hM h3 T hd
    have hval : ((EmbeddingScheme.reembed M T).faceStep^[
        twistedFirstReturnSteps hM h3 T ⟨(d, true), hd⟩]) (d, true) =
        ((M.facePerm^[dualReturnSteps hM h3 T r]) d, false) := by
      rw [hdk]; exact hst
    have hcongr : twistedStateEquiv hM h3 T
        ⟨((EmbeddingScheme.reembed M T).faceStep^[twistedFirstReturnSteps hM h3 T ⟨(d, true), hd⟩])
          (d, true), twistedFirstReturnSteps_edge_mem hM h3 T ⟨(d, true), hd⟩⟩ =
        twistedStateEquiv hM h3 T ⟨((M.facePerm^[dualReturnSteps hM h3 T r]) d, false),
          hval ▸ twistedFirstReturnSteps_edge_mem hM h3 T ⟨(d, true), hd⟩⟩ :=
      congrArg (twistedStateEquiv hM h3 T) (Subtype.ext hval)
    rw [hcongr, twistedStateEquiv_apply_false, subDartIncl_twistedSubDart, hs]

theorem dualReturnSteps_adj (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    (twistedSubgraph hM h3 T).Adj
      ((((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[dualReturnSteps hM h3 T r])
        (subDartIncl r.1.symm)).fst)
      ((((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[dualReturnSteps hM h3 T r])
        (subDartIncl r.1.symm)).snd) := by
  rw [← subDartIncl_faceStep_dualSubgraphReembed]
  exact ((dualSubgraphReembed hM h3 T).faceStep r).1.adj

theorem dualReturnSteps_not_adj_of_lt (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) {j : ℕ}
    (hj0 : 0 < j) (hjlt : j < dualReturnSteps hM h3 T r) :
    ¬ (twistedSubgraph hM h3 T).Adj
        ((((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[j])
          (subDartIncl r.1.symm)).fst)
        ((((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[j])
          (subDartIncl r.1.symm)).snd) := by
  have hm := twistedFirstReturnSteps_not_mem_of_lt hM h3 T ((twistedStateEquiv hM h3 T).symm r) hj0
    (by rwa [← dualReturnSteps_eq_twistedFirstReturnSteps])
  rcases hx : (twistedStateEquiv hM h3 T).symm r with ⟨⟨d, _ | _⟩, hd⟩
  · obtain ⟨_, hs⟩ := signedRot_iterate_subDartIncl_false hM h3 T hx j
    rw [hx] at hm
    rw [dualReturnSteps_eq_twistedFirstReturnSteps, hx] at hjlt
    rw [reembed_faceStep_iterate_false_lt hM h3 T hd hjlt] at hm
    rw [hs, twistedSubgraph_adj_dualDartBij_iff]
    simpa using hm
  · obtain ⟨_, hs⟩ := signedRot_iterate_subDartIncl_true hM h3 T hx j
    rw [hx] at hm
    rw [dualReturnSteps_eq_twistedFirstReturnSteps, hx] at hjlt
    rw [reembed_faceStep_iterate_true_lt hM h3 T hd hjlt] at hm
    rw [hs, twistedSubgraph_adj_dualDartBij_iff]
    exact hm

theorem dualReturnSteps_eq_of_minimal (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) {k : ℕ}
    (hk0 : 0 < k)
    (hkadj : (twistedSubgraph hM h3 T).Adj
      ((((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[k]) (subDartIncl r.1.symm)).fst)
      ((((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[k]) (subDartIncl r.1.symm)).snd))
    (hkmin : ∀ j : ℕ, 0 < j → j < k → ¬ (twistedSubgraph hM h3 T).Adj
      ((((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[j]) (subDartIncl r.1.symm)).fst)
      ((((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[j]) (subDartIncl r.1.symm)).snd)) :
    dualReturnSteps hM h3 T r = k :=
  le_antisymm
    (by by_contra hlt; exact dualReturnSteps_not_adj_of_lt hM h3 T r hk0 (by omega) hkadj)
    (by
      by_contra hlt
      exact hkmin (dualReturnSteps hM h3 T r) (dualReturnSteps_pos hM h3 T r)
        (Nat.lt_of_not_ge hlt) (dualReturnSteps_adj hM h3 T r))

theorem dualReturnSteps_le_facePeriod (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    dualReturnSteps hM h3 T r ≤
      Function.minimalPeriod (dualRotMap hM h3).rot (subDartIncl r.1.symm) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (dualGraph M).Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  set L := Function.minimalPeriod (dualRotMap hM h3).rot (subDartIncl r.1.symm)
  have hLpos := Function.minimalPeriod_pos_of_mem_periodicPts
    ((dualRotMap hM h3).rot.injective.mem_periodicPts (subDartIncl r.1.symm))
  have hper : ((dualRotMap hM h3).rot^[L]) (subDartIncl r.1.symm) = subDartIncl r.1.symm :=
    Function.iterate_minimalPeriod
  have hper_signed :
      (((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[L]) (subDartIncl r.1.symm)) =
        subDartIncl r.1.symm := by
    cases hb : r.2
    · rw [signedRot_false_eq]
      conv_lhs => rw [← hper]
      rw [perm_inv_iterate_sub _ _ L L le_rfl, Nat.sub_self, Function.iterate_zero_apply]
    · rw [signedRot_true_eq]; exact hper
  by_contra hlt
  have hnadj := dualReturnSteps_not_adj_of_lt hM h3 T r hLpos (Nat.lt_of_not_ge hlt)
  rw [hper_signed] at hnadj; exact hnadj r.1.symm.adj

/-- The ordered list of ambient dual darts strictly between `subDartIncl r.1.symm` and
`subDartIncl ((dualSubgraphReembed hM h3 T).faceStep r).1` in the rotation around `r.1.snd`. -/
noncomputable def visitedDualDarts
    (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) : List (dualGraph M).Dart :=
  List.ofFn fun j : Fin (dualReturnSteps hM h3 T r - 1) ↦
    (((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[j.1 + 1]) (subDartIncl r.1.symm))

/-- The ordered list $M_i$ of visited dual edges in $E(G^\ast) \setminus E(H_\mathcal{T})$
encountered at vertex `r.1.snd` along a dual facial walk of `dualSubgraphReembed hM h3 T`. -/
noncomputable def visitedEdges
    (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) : List (Sym2 M.Face) :=
  (visitedDualDarts hM h3 T r).map Dart.edge

theorem visitedDualDarts_def (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    visitedDualDarts hM h3 T r =
      List.ofFn fun j : Fin (dualReturnSteps hM h3 T r - 1) ↦
        (((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[j.1 + 1])
          (subDartIncl r.1.symm)) := by
  dsimp only [visitedDualDarts]

theorem visitedEdges_def (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    visitedEdges hM h3 T r = (visitedDualDarts hM h3 T r).map Dart.edge := by
  dsimp only [visitedEdges]

@[simp] theorem visitedDualDarts_length (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    (visitedDualDarts hM h3 T r).length = dualReturnSteps hM h3 T r - 1 := by
  simp [visitedDualDarts]

@[simp] theorem visitedEdges_length (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    (visitedEdges hM h3 T r).length = dualReturnSteps hM h3 T r - 1 := by simp [visitedEdges]

theorem mem_visitedDualDarts_iff (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    (d : (dualGraph M).Dart) :
    d ∈ visitedDualDarts hM h3 T r ↔ ∃ j : ℕ, 0 < j ∧ j < dualReturnSteps hM h3 T r ∧
      (((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[j]) (subDartIncl r.1.symm)) = d := by
  rw [visitedDualDarts, List.mem_ofFn]
  exact ⟨fun ⟨⟨j, hj⟩, hj_eq⟩ ↦ ⟨j + 1, by omega, by omega, hj_eq⟩,
    fun ⟨j, hj0, hjlt, hj_eq⟩ ↦ ⟨⟨j - 1, by omega⟩, by simpa [Nat.sub_add_cancel hj0] using hj_eq⟩⟩

theorem mem_visitedEdges_iff (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) (e : Sym2 M.Face) :
    e ∈ visitedEdges hM h3 T r ↔ ∃ d ∈ visitedDualDarts hM h3 T r, d.edge = e := by
  simp [visitedEdges]

theorem visitedDualDarts_fst (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    {d : (dualGraph M).Dart} (hd : d ∈ visitedDualDarts hM h3 T r) : d.fst = r.1.snd.1 := by
  obtain ⟨j, _, _, rfl⟩ := (mem_visitedDualDarts_iff hM h3 T r d).mp hd
  have hfst : ∀ n : ℕ, ∀ x : (dualGraph M).Dart,
      (((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[n]) x).fst = x.fst := fun n x ↦ by
    induction n with | zero => rfl | succ n ih =>
      rw [Function.iterate_succ_apply', EmbeddingScheme.fst_signedRot, ih]
  exact (hfst j (subDartIncl r.1.symm)).trans rfl

theorem visitedEdges_not_mem_twistedSubgraph (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    {e : Sym2 M.Face} (he : e ∈ visitedEdges hM h3 T r) :
    e ∉ (twistedSubgraph hM h3 T).edgeSet := by
  obtain ⟨d, hd, rfl⟩ := (mem_visitedEdges_iff hM h3 T r e).mp he
  obtain ⟨j, hj0, hjlt, rfl⟩ := (mem_visitedDualDarts_iff hM h3 T r d).mp hd
  exact dualReturnSteps_not_adj_of_lt hM h3 T r hj0 hjlt

theorem visitedEdges_subset_dualGraph_edgeSet (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    {e : Sym2 M.Face} (he : e ∈ visitedEdges hM h3 T r) : e ∈ (dualGraph M).edgeSet := by
  obtain ⟨d, _, rfl⟩ := (mem_visitedEdges_iff hM h3 T r e).mp he; exact d.edge_mem

private lemma dualDartBij_edge_eq_iff (d₁ d₂ : G.Dart) :
    (dualDartBij hM h3 d₁).edge = (dualDartBij hM h3 d₂).edge ↔ d₁.edge = d₂.edge := by
  refine ⟨fun he ↦ ?_, fun he ↦ by rcases (dart_edge_eq_iff d₁ d₂).mp he with rfl | rfl <;> simp⟩
  rw [dualDartBij_edge, dualDartBij_edge, Sym2.eq_iff] at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hM.edge_eq_of_faceOf_eq h3 h1 h2
  · rw [← Dart.edge_symm d₂]; exact hM.edge_eq_of_faceOf_eq h3 h1 (by simpa using h2)

private lemma dualRotMap_rot_period_eq (d : (dualGraph M).Dart) :
    Function.minimalPeriod (dualRotMap hM h3).rot d =
      Function.minimalPeriod M.facePerm ((dualDartBij hM h3).symm d) := by
  have hd := (dualDartBij hM h3).apply_symm_apply d
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n; simp only [Function.IsPeriodicPt, Function.IsFixedPt]
  conv_lhs => rw [← hd, dualRotMap_rot_iterate_dualDartBij, (dualDartBij hM h3).injective.eq_iff]

theorem dualRotMap_rot_iterate_edge_injOn (d : (dualGraph M).Dart) :
    Set.InjOn (fun a : ℕ ↦ (((dualRotMap hM h3).rot^[a]) d).edge)
      (Set.Iio (Function.minimalPeriod (dualRotMap hM h3).rot d)) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  let d₀ := (dualDartBij hM h3).symm d
  have hd₀ : dualDartBij hM h3 d₀ = d := (dualDartBij hM h3).apply_symm_apply d
  have hnd : ((M.faceCycle d₀).darts.map Dart.edge).Nodup :=
    (hM.isCycle_faceCycle (isVertexConnected_two_of_three h3)
      (by have := h3.four_le_natCard_of_three; omega) d₀).edges_nodup
  rw [M.faceCycle_darts, List.map_map, List.nodup_map_iff_inj_on List.nodup_range] at hnd
  rw [dualRotMap_rot_period_eq hM h3 d]
  intro a ha b hb he; dsimp only at he; simp only [Set.mem_Iio] at ha hb
  rw [← hd₀, dualRotMap_rot_iterate_dualDartBij, dualRotMap_rot_iterate_dualDartBij,
    dualDartBij_edge_eq_iff] at he
  exact hnd a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) he

theorem dualRotMap_rot_period_ge_three (d : (dualGraph M).Dart) :
    3 ≤ Function.minimalPeriod (dualRotMap hM h3).rot d := by
  rw [dualRotMap_rot_period_eq hM h3 d, ← M.faceCycle_length]
  exact (hM.isCycle_faceCycle (isVertexConnected_two_of_three h3)
    (by have := h3.four_le_natCard_of_three; omega) _).three_le_length

theorem dualRotMap_rot_inv_iterate_eq_rot_sub (d : (dualGraph M).Dart) {j : ℕ}
    (hj : j ≤ Function.minimalPeriod (dualRotMap hM h3).rot d) :
    (((dualRotMap hM h3).rot⁻¹ : Perm (dualGraph M).Dart)^[j]) d =
      ((dualRotMap hM h3).rot^[Function.minimalPeriod (dualRotMap hM h3).rot d - j]) d := by
  have hper : ((dualRotMap hM h3).rot^[Function.minimalPeriod (dualRotMap hM h3).rot d]) d = d :=
    Function.iterate_minimalPeriod
  conv_lhs => rw [← hper]
  exact perm_inv_iterate_sub (dualRotMap hM h3).rot d _ j hj

theorem visitedEdges_nodup (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    (visitedEdges hM h3 T r).Nodup := by
  rw [visitedEdges, visitedDualDarts, List.map_ofFn, List.nodup_ofFn]
  have hkL := dualReturnSteps_le_facePeriod hM h3 T r
  have hinj := dualRotMap_rot_iterate_edge_injOn hM h3 (subDartIncl r.1.symm)
  intro i₁ i₂ he; dsimp only [Function.comp_apply] at he
  cases hb : r.2
  · rw [hb, signedRot_false_eq,
      dualRotMap_rot_inv_iterate_eq_rot_sub hM h3 (subDartIncl r.1.symm) (by omega),
      dualRotMap_rot_inv_iterate_eq_rot_sub hM h3 (subDartIncl r.1.symm) (by omega)] at he
    have hidx := hinj (by rw [Set.mem_Iio]; omega) (by rw [Set.mem_Iio]; omega) he
    exact Fin.ext (by omega)
  · rw [hb, signedRot_true_eq] at he
    have hidx := hinj (x₁ := i₁.1 + 1) (x₂ := i₂.1 + 1)
      (by rw [Set.mem_Iio]; omega) (by rw [Set.mem_Iio]; omega) he
    exact Fin.ext (by omega)

private lemma signedRot_revState_faceStep_iterate (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    {j : ℕ} (hj : j ≤ dualReturnSteps hM h3 T r) :
    (((EmbeddingScheme.signedRot (dualRotMap hM h3)
        ((dualSubgraphReembed hM h3 T).revState ((dualSubgraphReembed hM h3 T).faceStep r)).2)^[j])
        (subDartIncl ((dualSubgraphReembed hM h3 T).revState
          ((dualSubgraphReembed hM h3 T).faceStep r)).1.symm)) =
      (((EmbeddingScheme.signedRot (dualRotMap hM h3) r.2)^[dualReturnSteps hM h3 T r - j])
        (subDartIncl r.1.symm)) := by
  have hdart : subDartIncl ((dualSubgraphReembed hM h3 T).revState
      ((dualSubgraphReembed hM h3 T).faceStep r)).1.symm =
      subDartIncl ((dualSubgraphReembed hM h3 T).faceStep r).1 := by
    rw [EmbeddingScheme.revState_apply, subDartIncl_symm, subDartIncl_symm, Dart.symm_symm]
  have hsnd : ((dualSubgraphReembed hM h3 T).revState
      ((dualSubgraphReembed hM h3 T).faceStep r)).2 = !r.2 := by
    rcases r with ⟨e, _ | _⟩ <;> simp [EmbeddingScheme.faceStep_apply]
  rw [hdart, subDartIncl_faceStep_dualSubgraphReembed, hsnd]
  cases hb : r.2
  · rw [Bool.not_false, signedRot_true_eq, signedRot_false_eq]
    simpa using perm_inv_iterate_sub (dualRotMap hM h3).rot⁻¹ (subDartIncl r.1.symm)
      (dualReturnSteps hM h3 T r) j hj
  · rw [Bool.not_true, signedRot_false_eq, signedRot_true_eq]
    exact perm_inv_iterate_sub (dualRotMap hM h3).rot (subDartIncl r.1.symm)
      (dualReturnSteps hM h3 T r) j hj

theorem dualReturnSteps_revState_faceStep (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    dualReturnSteps hM h3 T
        ((dualSubgraphReembed hM h3 T).revState ((dualSubgraphReembed hM h3 T).faceStep r)) =
      dualReturnSteps hM h3 T r := by
  refine dualReturnSteps_eq_of_minimal hM h3 T _ (dualReturnSteps_pos hM h3 T r) ?_
    fun j hj0 hjlt ↦ ?_
  · rw [signedRot_revState_faceStep_iterate hM h3 T r le_rfl, Nat.sub_self,
      Function.iterate_zero_apply]; exact r.1.symm.adj
  · rw [signedRot_revState_faceStep_iterate hM h3 T r hjlt.le]
    exact dualReturnSteps_not_adj_of_lt hM h3 T r (by omega) (by omega)

theorem visitedEdges_revState_faceStep (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    visitedEdges hM h3 T
        ((dualSubgraphReembed hM h3 T).revState ((dualSubgraphReembed hM h3 T).faceStep r)) =
      (visitedEdges hM h3 T r).reverse := by
  have hk' := dualReturnSteps_revState_faceStep hM h3 T r
  apply List.ext_getElem (by simp [hk'])
  intro i hi₁ _
  have hi : i < dualReturnSteps hM h3 T r - 1 := by simpa [hk'] using hi₁
  simp only [visitedEdges, visitedDualDarts, List.getElem_reverse, List.getElem_map,
    List.getElem_ofFn, List.length_map, List.length_ofFn, hk']
  congr 1
  rw [show dualReturnSteps hM h3 T r - 1 - 1 - i + 1 = dualReturnSteps hM h3 T r - (i + 1) by omega]
  simpa [hk'] using signedRot_revState_faceStep_iterate hM h3 T r (j := i + 1) (by omega)

theorem reembed_faceStep_iterate_lt_dualEdge (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    {j : ℕ} (hj0 : 0 < j) (hjlt : j < dualReturnSteps hM h3 T r) :
    (((EmbeddingScheme.reembed M T).faceStep^[j])
        ((twistedStateEquiv hM h3 T).symm r).1).1.edge ∉ T ∧
      (dualEdgeBij hM h3 ⟨_, ((((EmbeddingScheme.reembed M T).faceStep^[j])
        ((twistedStateEquiv hM h3 T).symm r).1).1).edge_mem⟩).1 =
        (visitedEdges hM h3 T r)[j - 1]'(by simp; omega) := by
  refine ⟨twistedFirstReturnSteps_not_mem_of_lt hM h3 T _ hj0
    (by rwa [← dualReturnSteps_eq_twistedFirstReturnSteps]), ?_⟩
  simp only [visitedEdges, visitedDualDarts, List.getElem_map, List.getElem_ofFn,
    Nat.sub_add_cancel hj0]
  rcases hx : (twistedStateEquiv hM h3 T).symm r with ⟨⟨d, _ | _⟩, hd⟩
  · obtain ⟨_, hs⟩ := signedRot_iterate_subDartIncl_false hM h3 T hx j
    have hjlt' := hjlt
    rw [dualReturnSteps_eq_twistedFirstReturnSteps, hx] at hjlt'
    have hlt := reembed_faceStep_iterate_false_lt hM h3 T hd hjlt'
    have hedge : (((EmbeddingScheme.reembed M T).faceStep^[j]) (d, false)).1.edge =
        (((M.facePerm⁻¹ : Perm G.Dart)^[j]) d.symm).edge :=
      (congrArg (fun p ↦ p.1.edge) hlt).trans (Dart.edge_symm _)
    rw [hs, dualEdgeBij_eq_of_edge hM h3 _ hedge, dualDartBij_edge]
  · obtain ⟨_, hs⟩ := signedRot_iterate_subDartIncl_true hM h3 T hx j
    have hjlt' := hjlt
    rw [dualReturnSteps_eq_twistedFirstReturnSteps, hx] at hjlt'
    have hlt := reembed_faceStep_iterate_true_lt hM h3 T hd hjlt'
    have hedge : (((EmbeddingScheme.reembed M T).faceStep^[j]) (d, true)).1.edge =
        ((M.facePerm^[j]) d).edge := congrArg (fun p ↦ p.1.edge) hlt
    rw [hs, dualEdgeBij_eq_of_edge hM h3 _ hedge, dualDartBij_edge]

/-- Cumulative primal step offset before the `i`-th dual step along `faceWalkState r`. -/
noncomputable def dualBlockOffset (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) (i : ℕ) : ℕ :=
  ∑ m ∈ Finset.range i, dualReturnSteps hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r m)

@[simp] theorem dualBlockOffset_zero (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    dualBlockOffset hM h3 T r 0 = 0 := by simp [dualBlockOffset]

theorem dualBlockOffset_succ (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) (i : ℕ) :
    dualBlockOffset hM h3 T r (i + 1) =
      dualBlockOffset hM h3 T r i +
        dualReturnSteps hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i) :=
  Finset.sum_range_succ _ i

theorem dualBlockOffset_strictMono (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    StrictMono (dualBlockOffset hM h3 T r) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [dualBlockOffset_succ]; exact Nat.lt_add_of_pos_right (dualReturnSteps_pos hM h3 T _)

theorem reembed_faceStep_dualBlockOffset (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) (i : ℕ) :
    ((EmbeddingScheme.reembed M T).faceStep^[dualBlockOffset hM h3 T r i])
        ((twistedStateEquiv hM h3 T).symm r).1 =
      ((twistedStateEquiv hM h3 T).symm
        ((dualSubgraphReembed hM h3 T).faceWalkState r i)).1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [dualBlockOffset_succ, add_comm, Function.iterate_add_apply, ih,
      dualReturnSteps_eq_twistedFirstReturnSteps]
    set ri := (dualSubgraphReembed hM h3 T).faceWalkState r i
    have hstep :=
      twistedStateEquiv_faceStep_firstReturn hM h3 T ((twistedStateEquiv hM h3 T).symm ri)
    rw [(twistedStateEquiv hM h3 T).apply_symm_apply ri,
      ← EmbeddingScheme.faceWalkState_succ] at hstep
    exact (congrArg Subtype.val (show (twistedStateEquiv hM h3 T).symm
      ((dualSubgraphReembed hM h3 T).faceWalkState r (i + 1)) = _ by
      rw [← hstep, (twistedStateEquiv hM h3 T).symm_apply_apply])).symm

private lemma dualBlockOffset_interval (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) {n : ℕ}
    (hn : n < dualBlockOffset hM h3 T r ((dualSubgraphReembed hM h3 T).faceWalkLen r)) :
    ∃ i : ℕ, i < (dualSubgraphReembed hM h3 T).faceWalkLen r ∧
      dualBlockOffset hM h3 T r i ≤ n ∧ n < dualBlockOffset hM h3 T r (i + 1) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have hfound : ∃ m : ℕ, n < dualBlockOffset hM h3 T r (m + 1) :=
    ⟨(dualSubgraphReembed hM h3 T).faceWalkLen r - 1, by
      rwa [Nat.sub_add_cancel ((dualSubgraphReembed hM h3 T).faceWalkLen_pos r)]⟩
  let i := Nat.find hfound
  have hilt : n < dualBlockOffset hM h3 T r (i + 1) := Nat.find_spec hfound
  have hile : dualBlockOffset hM h3 T r i ≤ n := by
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · rw [hi0, dualBlockOffset_zero]; omega
    · have := Nat.find_min hfound (m := i - 1) (by omega)
      rw [Nat.sub_add_cancel hipos] at this; exact Nat.le_of_not_lt this
  have hiL : i < (dualSubgraphReembed hM h3 T).faceWalkLen r := by
    by_contra hge
    have := (dualBlockOffset_strictMono hM h3 T r).monotone (Nat.le_of_not_lt hge); omega
  exact ⟨i, hiL, hile, hilt⟩

theorem faceWalkLen_twistedStateEquiv_symm (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    (EmbeddingScheme.reembed M T).faceWalkLen ((twistedStateEquiv hM h3 T).symm r).1 =
      dualBlockOffset hM h3 T r ((dualSubgraphReembed hM h3 T).faceWalkLen r) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have hNpos : 0 < dualBlockOffset hM h3 T r ((dualSubgraphReembed hM h3 T).faceWalkLen r) := by
    simpa using (dualBlockOffset_strictMono hM h3 T r)
      ((dualSubgraphReembed hM h3 T).faceWalkLen_pos r)
  have hperN : Function.IsPeriodicPt (EmbeddingScheme.reembed M T).faceStep
      (dualBlockOffset hM h3 T r ((dualSubgraphReembed hM h3 T).faceWalkLen r))
      ((twistedStateEquiv hM h3 T).symm r).1 := by
    change ((EmbeddingScheme.reembed M T).faceStep^[
      dualBlockOffset hM h3 T r ((dualSubgraphReembed hM h3 T).faceWalkLen r)]) _ = _
    rw [reembed_faceStep_dualBlockOffset]
    have hperH : (dualSubgraphReembed hM h3 T).faceWalkState r
        ((dualSubgraphReembed hM h3 T).faceWalkLen r) = r := by
      change ((dualSubgraphReembed hM h3 T).faceStep ^
        (dualSubgraphReembed hM h3 T).faceWalkLen r) r = r
      rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
    rw [hperH]
  refine le_antisymm (hperN.minimalPeriod_le hNpos) ?_
  by_contra hlt
  obtain ⟨i, hiL, hile, hilt⟩ := dualBlockOffset_interval hM h3 T r (Nat.lt_of_not_ge hlt)
  set j := (EmbeddingScheme.reembed M T).faceWalkLen ((twistedStateEquiv hM h3 T).symm r).1 -
    dualBlockOffset hM h3 T r i
  have hnj : (EmbeddingScheme.reembed M T).faceWalkLen ((twistedStateEquiv hM h3 T).symm r).1 =
      dualBlockOffset hM h3 T r i + j := (Nat.add_sub_cancel' hile).symm
  have hjlt : j < dualReturnSteps hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i) := by
    rw [dualBlockOffset_succ] at hilt; omega
  have hperE : ((EmbeddingScheme.reembed M T).faceStep^[
      (EmbeddingScheme.reembed M T).faceWalkLen ((twistedStateEquiv hM h3 T).symm r).1])
      ((twistedStateEquiv hM h3 T).symm r).1 = ((twistedStateEquiv hM h3 T).symm r).1 :=
    Function.iterate_minimalPeriod
  rw [hnj, add_comm, Function.iterate_add_apply, reembed_faceStep_dualBlockOffset] at hperE
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · rw [hj0, Function.iterate_zero_apply] at hperE
    have heq_r := (twistedStateEquiv hM h3 T).symm.injective (Subtype.ext hperE)
    have hi0 : i ≠ 0 := fun hi0 ↦ by
      rw [hi0, dualBlockOffset_zero, zero_add] at hnj
      exact ((EmbeddingScheme.reembed M T).faceWalkLen_pos _).ne' (hnj.trans hj0)
    exact hi0 (Function.iterate_injOn_Iio_minimalPeriod
      (f := (dualSubgraphReembed hM h3 T).faceStep) (x := r) hiL
      ((dualSubgraphReembed hM h3 T).faceWalkLen_pos r)
      (by
        change (((dualSubgraphReembed hM h3 T).faceStep ^ i) r) = r at heq_r
        rwa [Perm.coe_pow] at heq_r))
  · have hnot := twistedFirstReturnSteps_not_mem_of_lt hM h3 T _ hj0
      (by rwa [← dualReturnSteps_eq_twistedFirstReturnSteps])
    rw [hperE] at hnot; exact hnot ((twistedStateEquiv hM h3 T).symm r).2

/-- Order-preserving bijection decomposing the primal facial walk of
`((twistedStateEquiv).symm r).1` into blocks corresponding to steps of
`dualSubgraphReembed hM h3 T` starting at `r`. -/
noncomputable def primalBlockEquiv (r : (twistedSubgraph hM h3 T).coe.Dart × Bool) :
    ((i : Fin ((dualSubgraphReembed hM h3 T).faceWalkLen r)) ×
        Fin (dualReturnSteps hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i.1))) ≃
      Fin ((EmbeddingScheme.reembed M T).faceWalkLen ((twistedStateEquiv hM h3 T).symm r).1) := by
  refine Equiv.ofBijective (fun p ↦ ⟨dualBlockOffset hM h3 T r p.1.1 + p.2.1, ?_⟩) ⟨?_, ?_⟩
  · rw [faceWalkLen_twistedStateEquiv_symm]
    have hstep : dualBlockOffset hM h3 T r p.1.1 + p.2.1 <
        dualBlockOffset hM h3 T r (p.1.1 + 1) := by
      rw [dualBlockOffset_succ]; exact Nat.add_lt_add_left p.2.2 _
    exact Nat.lt_of_lt_of_le hstep
      ((dualBlockOffset_strictMono hM h3 T r).monotone (show p.1.1 + 1 ≤ _ from p.1.2))
  · rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ heq
    have hval := congrArg Fin.val heq; dsimp only at hval
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have h1 : dualBlockOffset hM h3 T r i₁ + j₁ < dualBlockOffset hM h3 T r (i₁ + 1) := by
        rw [dualBlockOffset_succ]; exact Nat.add_lt_add_left hj₁ _
      have h2 := (dualBlockOffset_strictMono hM h3 T r).monotone (show i₁ + 1 ≤ i₂ by omega)
      omega
    · have : j₁ = j₂ := by omega
      subst this; rfl
    · have h1 : dualBlockOffset hM h3 T r i₂ + j₂ < dualBlockOffset hM h3 T r (i₂ + 1) := by
        rw [dualBlockOffset_succ]; exact Nat.add_lt_add_left hj₂ _
      have h2 := (dualBlockOffset_strictMono hM h3 T r).monotone (show i₂ + 1 ≤ i₁ by omega)
      omega
  · rintro ⟨n, hn⟩
    rw [faceWalkLen_twistedStateEquiv_symm] at hn
    obtain ⟨i, hiL, hile, hilt⟩ := dualBlockOffset_interval hM h3 T r hn
    rw [dualBlockOffset_succ] at hilt
    exact ⟨⟨⟨i, hiL⟩, ⟨n - dualBlockOffset hM h3 T r i, Nat.sub_lt_left_of_lt_add hile hilt⟩⟩,
      Fin.ext (Nat.add_sub_cancel' hile)⟩

theorem primalBlockEquiv_zero (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    (i : Fin ((dualSubgraphReembed hM h3 T).faceWalkLen r)) :
    (EmbeddingScheme.reembed M T).faceWalkEdge ((twistedStateEquiv hM h3 T).symm r).1
        (primalBlockEquiv hM h3 T r ⟨i, ⟨0, dualReturnSteps_pos hM h3 T _⟩⟩).1 ∈ T ∧
      (dualEdgeBij hM h3 ⟨_, ((EmbeddingScheme.reembed M T).faceWalkState
        ((twistedStateEquiv hM h3 T).symm r).1
        (primalBlockEquiv hM h3 T r ⟨i, ⟨0, dualReturnSteps_pos hM h3 T _⟩⟩).1).1.edge_mem⟩).1 =
        (subDartIncl ((dualSubgraphReembed hM h3 T).faceWalkState r i.1).1).edge := by
  let ri := (dualSubgraphReembed hM h3 T).faceWalkState r i.1
  let xi := (twistedStateEquiv hM h3 T).symm ri
  have hstate : (EmbeddingScheme.reembed M T).faceWalkState
      ((twistedStateEquiv hM h3 T).symm r).1
      (primalBlockEquiv hM h3 T r ⟨i, ⟨0, dualReturnSteps_pos hM h3 T ri⟩⟩).1 = xi.1 := by
    change ((EmbeddingScheme.reembed M T).faceStep ^ (dualBlockOffset hM h3 T r i.1 + 0))
      ((twistedStateEquiv hM h3 T).symm r).1 = xi.1
    rw [add_zero, Perm.coe_pow]; exact reembed_faceStep_dualBlockOffset hM h3 T r i.1
  refine ⟨by
    change ((EmbeddingScheme.reembed M T).faceWalkState _ _).1.edge ∈ T
    rw [hstate]; exact xi.2, ?_⟩
  have hxi : twistedStateEquiv hM h3 T xi = ri := (twistedStateEquiv hM h3 T).apply_symm_apply ri
  rw [dualEdgeBij_eq_of_edge hM h3 _ (congrArg (fun p ↦ p.1.edge) hstate)]
  change (dualDartBij hM h3 xi.1.1).edge = (subDartIncl ri.1).edge
  rw [← hxi]; rcases xi with ⟨⟨d, _ | _⟩, hd⟩ <;> simp [dualDartBij_edge]

theorem primalBlockEquiv_succ (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    (i : Fin ((dualSubgraphReembed hM h3 T).faceWalkLen r)) {j : ℕ}
    (hj : j + 1 < dualReturnSteps hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i.1)) :
    (EmbeddingScheme.reembed M T).faceWalkEdge ((twistedStateEquiv hM h3 T).symm r).1
        (primalBlockEquiv hM h3 T r ⟨i, ⟨j + 1, hj⟩⟩).1 ∉ T ∧
      (dualEdgeBij hM h3 ⟨_, ((EmbeddingScheme.reembed M T).faceWalkState
        ((twistedStateEquiv hM h3 T).symm r).1
        (primalBlockEquiv hM h3 T r ⟨i, ⟨j + 1, hj⟩⟩).1).1.edge_mem⟩).1 =
        (visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i.1))[j]'(by
          simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj) := by
  let ri := (dualSubgraphReembed hM h3 T).faceWalkState r i.1
  have hstate : (EmbeddingScheme.reembed M T).faceWalkState
      ((twistedStateEquiv hM h3 T).symm r).1
      (primalBlockEquiv hM h3 T r ⟨i, ⟨j + 1, hj⟩⟩).1 =
      (((EmbeddingScheme.reembed M T).faceStep^[j + 1])
        ((twistedStateEquiv hM h3 T).symm ri).1) := by
    change ((EmbeddingScheme.reembed M T).faceStep ^
      (dualBlockOffset hM h3 T r i.1 + (j + 1))) _ = _
    rw [Perm.coe_pow, add_comm, Function.iterate_add_apply,
      reembed_faceStep_dualBlockOffset hM h3 T r i.1]
  obtain ⟨hnot, hdual⟩ := reembed_faceStep_iterate_lt_dualEdge hM h3 T ri (by omega) hj
  have hedge : (EmbeddingScheme.reembed M T).faceWalkEdge ((twistedStateEquiv hM h3 T).symm r).1
      (primalBlockEquiv hM h3 T r ⟨i, ⟨j + 1, hj⟩⟩).1 =
      (((EmbeddingScheme.reembed M T).faceStep^[j + 1])
        ((twistedStateEquiv hM h3 T).symm ri).1).1.edge := congrArg (fun p ↦ p.1.edge) hstate
  refine ⟨hedge ▸ hnot, ?_⟩
  have hbij := congrArg (fun x : G.edgeSet ↦ (dualEdgeBij hM h3 x).1)
    (Subtype.ext hedge : (⟨_, ((EmbeddingScheme.reembed M T).faceWalkState _ _).1.edge_mem⟩ :
      G.edgeSet) = ⟨_, (((EmbeddingScheme.reembed M T).faceStep^[j + 1]) _).1.edge_mem⟩)
  exact hbij.trans (by simpa using hdual)

/-- An untwisted primal edge `e ∉ T` occurs in the primal facial walk of
`((twistedStateEquiv).symm r).1` iff its dual edge `dualEdgeBij e` appears among the
`visitedEdges` at some dual step along `r`. -/
theorem mem_visitedEdges_iff_mem_primal_faceWalk (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    {e : G.edgeSet} (he : e.1 ∉ T) :
    (∃ n : Fin ((EmbeddingScheme.reembed M T).faceWalkLen
        ((twistedStateEquiv hM h3 T).symm r).1),
      (EmbeddingScheme.reembed M T).faceWalkEdge ((twistedStateEquiv hM h3 T).symm r).1 n.1 =
        e.1) ↔
      ∃ i : Fin ((dualSubgraphReembed hM h3 T).faceWalkLen r),
        (dualEdgeBij hM h3 e).1 ∈
          visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i.1) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨⟨i, ⟨j, hj⟩⟩, rfl⟩ := (primalBlockEquiv hM h3 T r).surjective n
    rcases j with _ | j
    · exact absurd (hn ▸ (primalBlockEquiv_zero hM h3 T r i).1) he
    · obtain ⟨_, hdual⟩ := primalBlockEquiv_succ hM h3 T r i hj
      have he_eq : e = ⟨_, ((EmbeddingScheme.reembed M T).faceWalkState
          ((twistedStateEquiv hM h3 T).symm r).1
          (primalBlockEquiv hM h3 T r ⟨i, ⟨j + 1, hj⟩⟩).1).1.edge_mem⟩ := Subtype.ext hn.symm
      exact ⟨i, by rw [he_eq, hdual]; exact List.getElem_mem _⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hi
    have hj : j + 1 < dualReturnSteps hM h3 T
        ((dualSubgraphReembed hM h3 T).faceWalkState r i.1) := by
      rw [visitedEdges_length] at hj_len
      have := dualReturnSteps_pos hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i.1)
      omega
    obtain ⟨_, hdual⟩ := primalBlockEquiv_succ hM h3 T r i hj
    exact ⟨primalBlockEquiv hM h3 T r ⟨i, ⟨j + 1, hj⟩⟩,
      congrArg Subtype.val ((dualEdgeBij hM h3).injective (Subtype.ext (hdual.trans hj_eq)))⟩

/-- An untwisted primal edge `e ∉ T` occurs at two distinct primal steps along
`((twistedStateEquiv).symm r).1` iff its dual edge occurs in `visitedEdges` at two distinct dual
steps `i₁ ≠ i₂` along `r`. -/
theorem visitedEdges_two_occurrences_iff_primal (r : (twistedSubgraph hM h3 T).coe.Dart × Bool)
    {e : G.edgeSet} (he : e.1 ∉ T) :
    (∃ n₁ n₂ : Fin ((EmbeddingScheme.reembed M T).faceWalkLen
        ((twistedStateEquiv hM h3 T).symm r).1),
      n₁ ≠ n₂ ∧
      (EmbeddingScheme.reembed M T).faceWalkEdge ((twistedStateEquiv hM h3 T).symm r).1 n₁.1 =
        e.1 ∧
      (EmbeddingScheme.reembed M T).faceWalkEdge ((twistedStateEquiv hM h3 T).symm r).1 n₂.1 =
        e.1) ↔
      ∃ i₁ i₂ : Fin ((dualSubgraphReembed hM h3 T).faceWalkLen r), i₁ ≠ i₂ ∧
        (dualEdgeBij hM h3 e).1 ∈
          visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1) ∧
        (dualEdgeBij hM h3 e).1 ∈
          visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₂.1) := by
  constructor
  · rintro ⟨n₁, n₂, hne, hn₁, hn₂⟩
    obtain ⟨⟨i₁, ⟨j₁, hj₁⟩⟩, rfl⟩ := (primalBlockEquiv hM h3 T r).surjective n₁
    obtain ⟨⟨i₂, ⟨j₂, hj₂⟩⟩, rfl⟩ := (primalBlockEquiv hM h3 T r).surjective n₂
    rcases j₁ with _ | j₁
    · exact absurd (hn₁ ▸ (primalBlockEquiv_zero hM h3 T r i₁).1) he
    rcases j₂ with _ | j₂
    · exact absurd (hn₂ ▸ (primalBlockEquiv_zero hM h3 T r i₂).1) he
    obtain ⟨_, hdual₁⟩ := primalBlockEquiv_succ hM h3 T r i₁ hj₁
    obtain ⟨_, hdual₂⟩ := primalBlockEquiv_succ hM h3 T r i₂ hj₂
    have he₁ : e = ⟨_, ((EmbeddingScheme.reembed M T).faceWalkState
        ((twistedStateEquiv hM h3 T).symm r).1
        (primalBlockEquiv hM h3 T r ⟨i₁, ⟨j₁ + 1, hj₁⟩⟩).1).1.edge_mem⟩ := Subtype.ext hn₁.symm
    have he₂ : e = ⟨_, ((EmbeddingScheme.reembed M T).faceWalkState
        ((twistedStateEquiv hM h3 T).symm r).1
        (primalBlockEquiv hM h3 T r ⟨i₂, ⟨j₂ + 1, hj₂⟩⟩).1).1.edge_mem⟩ := Subtype.ext hn₂.symm
    have hi_ne : i₁ ≠ i₂ := by
      rintro rfl
      have hsame : (visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1))[j₁]'(
            by simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj₁) =
          (visitedEdges hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1))[j₂]'(
            by simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj₂) := by
        rw [← hdual₁, ← hdual₂, ← he₁, ← he₂]
      have hj_eq := Fin.val_eq_of_eq (List.nodup_iff_injective_getElem.mp
        (visitedEdges_nodup hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1))
        (a₁ := ⟨j₁, by simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj₁⟩)
        (a₂ := ⟨j₂, by simp only [visitedEdges_length]; exact Nat.lt_sub_of_add_lt hj₂⟩) hsame)
      subst hj_eq; exact hne rfl
    exact ⟨i₁, i₂, hi_ne, by rw [he₁, hdual₁]; exact List.getElem_mem _,
      by rw [he₂, hdual₂]; exact List.getElem_mem _⟩
  · rintro ⟨i₁, i₂, hi_ne, hmem₁, hmem₂⟩
    obtain ⟨j₁, hj₁_len, hj₁_eq⟩ := List.mem_iff_getElem.mp hmem₁
    obtain ⟨j₂, hj₂_len, hj₂_eq⟩ := List.mem_iff_getElem.mp hmem₂
    have hj₁ : j₁ + 1 < dualReturnSteps hM h3 T
        ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1) := by
      rw [visitedEdges_length] at hj₁_len
      have := dualReturnSteps_pos hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₁.1)
      omega
    have hj₂ : j₂ + 1 < dualReturnSteps hM h3 T
        ((dualSubgraphReembed hM h3 T).faceWalkState r i₂.1) := by
      rw [visitedEdges_length] at hj₂_len
      have := dualReturnSteps_pos hM h3 T ((dualSubgraphReembed hM h3 T).faceWalkState r i₂.1)
      omega
    obtain ⟨_, hdual₁⟩ := primalBlockEquiv_succ hM h3 T r i₁ hj₁
    obtain ⟨_, hdual₂⟩ := primalBlockEquiv_succ hM h3 T r i₂ hj₂
    refine ⟨primalBlockEquiv hM h3 T r ⟨i₁, ⟨j₁ + 1, hj₁⟩⟩,
      primalBlockEquiv hM h3 T r ⟨i₂, ⟨j₂ + 1, hj₂⟩⟩,
      fun h ↦ hi_ne (congrArg Sigma.fst ((primalBlockEquiv hM h3 T r).injective h)),
      congrArg Subtype.val ((dualEdgeBij hM h3).injective (Subtype.ext (hdual₁.trans hj₁_eq))),
      congrArg Subtype.val ((dualEdgeBij hM h3).injective (Subtype.ext (hdual₂.trans hj₂_eq)))⟩

end DualWalkSec

end Papers.arxiv_2407_17972
