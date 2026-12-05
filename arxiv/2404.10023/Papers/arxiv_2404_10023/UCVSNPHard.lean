module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCVSInNP
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 3.0 Reduction from `TriangleEdgePartition` to `UCIVS` and `UCEVS` (`arXiv:2404.10023`, §3)

This module proves the polynomial-time reduction `k3EdgePartToUCVS : Graph → Graph × ℕ` from
`TriangleEdgePartition` (`K_3`-Edge Partition) simultaneously to `UCIVS` and `UCEVS`, including
the double-counting **Claim** (`arXiv_version.tex` line 1100).
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

private theorem bin_eq_red :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encPair encNat encNat) encBool :=
  (ComputableInPolyTime.beq (fst encNat encNat) (snd encNat encNat)).of_enc_eq fun p => by
    by_cases h : p.1 = p.2 <;> simp [h]

private theorem bin_lt_red :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encPair encNat encNat) encBool := by
  polytime

/-! ### Section 3: Section 3.0 Reduction from `TriangleEdgePartition` to `UCIVS` and `UCEVS` -/

/-- Drop all isolated vertices from `G` and re-index the remaining vertices to `0, ..., n - 1`. -/
@[expose] def nonIsolatedSubgraph (G : Graph) : Graph :=
  let G₀ := normalizeGraph G
  let vs := G₀.vertices.filter fun v => decide (0 < degreeNat G₀ v)
  let es := G₀.edges.filter fun e => vs.contains e.1 && vs.contains e.2
  normalizeGraph ⟨vs, es⟩

/-- Ordered list of undirected edges `(u, v)` (`u < v`) of `G`. -/
@[expose] def orderedEdgesList (G : Graph) : List (ℕ × ℕ) :=
  G.vertices.flatMap fun u =>
    (G.vertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u, v)

/-- Polynomial-time reduction from `TriangleEdgePartition` (`K_3`-Edge Partition) simultaneously to
`UCIVS` and `UCEVS` (`arXiv_version.tex` §3.0, lines 1066–1135): after dropping isolated vertices
to obtain `G₁` with `n` vertices and `m` edges, attach `m - n + 1` disjoint triangles (`K_3`s) and
set budget `k = m - n`. -/
@[expose] def k3EdgePartToUCVS (G : Graph) : Graph × ℕ :=
  let G₁ := nonIsolatedSubgraph G
  let n := G₁.vertices.length
  let m := (orderedEdgesList G₁).length
  if decide (n = 0) then
    (graphK2, 0)
  else if decide (m < n) then
    (graphP3, 0)
  else
    (disjointUnionCliquesGraph G₁ (m - n + 1) 3, m - n)

/-- Dropping isolated vertices preserves membership in `TriangleEdgePartition`. -/
private theorem mem_triangleEdgePartition_nonIsolated_iff (G : Graph) :
    nonIsolatedSubgraph G ∈ TriangleEdgePartition ↔ G ∈ TriangleEdgePartition := by
  classical
  set G₀ := normalizeGraph G
  let vs := G₀.vertices.filter fun v => decide (0 < degreeNat G₀ v)
  let es := G₀.edges.filter fun e => vs.contains e.1 && vs.contains e.2
  have hnorm : (nonIsolatedSubgraph G).induced ≃g (Graph.mk vs es).induced :=
    normalizeGraphIso ⟨vs, es⟩
  have hiso0 : G₀.induced ≃g G.induced := normalizeGraphIso G
  have hsub_adj : ∀ a b : {v // v ∈ vs},
      (Graph.mk vs es).induced.Adj a b ↔
        G₀.induced.Adj ⟨a.1, (List.mem_filter.mp a.2).1⟩ ⟨b.1, (List.mem_filter.mp b.2).1⟩ := by
    intro a b
    simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, es, List.mem_filter, Bool.and_eq_true,
      List.contains_iff_mem, a.2, b.2, and_self, and_true]
  have hdeg_pos : ∀ (v : ℕ) (hv : v ∈ G₀.vertices), v ∈ vs ↔ ∃ w : {x // x ∈ G₀.vertices},
      G₀.induced.Adj ⟨v, hv⟩ w := by
    intro v hv
    simp only [vs, List.mem_filter, hv, true_and, decide_eq_true_eq]
    rw [degreeNat_eq_degree G₀ ⟨v, hv⟩, ← SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_pos]
    simp only [Finset.Nonempty, SimpleGraph.mem_neighborFinset]
  have hiff_iso : ∀ {A B : Type} [DecidableEq A] [DecidableEq B]
      {H₁ : SimpleGraph A} {H₂ : SimpleGraph B}, (H₁ ≃g H₂) →
      ((∃ P, IsKdEdgePartition H₁ 3 P) ↔ (∃ P, IsKdEdgePartition H₂ 3 P)) := by
    intro A B _ _ H₁ H₂ e
    constructor
    · rintro ⟨P, hP⟩
      refine ⟨P.image (fun C => C.image e), ⟨?_, ?_, ?_⟩⟩
      · intro C' hC'
        rw [Finset.mem_image] at hC'
        obtain ⟨C, hCP, rfl⟩ := hC'
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, rfl⟩ := hy
          exact e.map_rel_iff.mpr ((hP.isNClique C hCP).1 ha hb fun h => hxy (congrArg e h))
        · rw [Finset.card_image_of_injective _ e.injective, (hP.isNClique C hCP).2]
      · intro C₁' hC₁' C₂' hC₂' hne
        rw [Finset.mem_image] at hC₁' hC₂'
        obtain ⟨C₁, hC₁, rfl⟩ := hC₁'
        obtain ⟨C₂, hC₂, rfl⟩ := hC₂'
        have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
        rw [← Finset.image_inter _ _ e.injective, Finset.card_image_of_injective _ e.injective]
        exact hP.edge_disjoint C₁ hC₁ C₂ hC₂ hCne
      · intro x y hxy
        have hxy' : H₁.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr hxy
        obtain ⟨C, hCP, hxC, hyC⟩ := hP.covers_edges _ _ hxy'
        exact ⟨C.image e, Finset.mem_image_of_mem _ hCP,
          Finset.mem_image.mpr ⟨e.symm x, hxC, by simp⟩,
          Finset.mem_image.mpr ⟨e.symm y, hyC, by simp⟩⟩
    · rintro ⟨P, hP⟩
      refine ⟨P.image (fun C => C.image e.symm), ⟨?_, ?_, ?_⟩⟩
      · intro C' hC'
        rw [Finset.mem_image] at hC'
        obtain ⟨C, hCP, rfl⟩ := hC'
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, rfl⟩ := hy
          exact e.symm.map_rel_iff.mpr
            ((hP.isNClique C hCP).1 ha hb fun h => hxy (congrArg e.symm h))
        · rw [Finset.card_image_of_injective _ e.symm.injective, (hP.isNClique C hCP).2]
      · intro C₁' hC₁' C₂' hC₂' hne
        rw [Finset.mem_image] at hC₁' hC₂'
        obtain ⟨C₁, hC₁, rfl⟩ := hC₁'
        obtain ⟨C₂, hC₂, rfl⟩ := hC₂'
        have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
        rw [← Finset.image_inter _ _ e.symm.injective,
          Finset.card_image_of_injective _ e.symm.injective]
        exact hP.edge_disjoint C₁ hC₁ C₂ hC₂ hCne
      · intro x y hxy
        have hxy' : H₂.Adj (e x) (e y) := e.map_rel_iff.mpr hxy
        obtain ⟨C, hCP, hxC, hyC⟩ := hP.covers_edges _ _ hxy'
        exact ⟨C.image e.symm, Finset.mem_image_of_mem _ hCP,
          Finset.mem_image.mpr ⟨e x, hxC, by simp⟩,
          Finset.mem_image.mpr ⟨e y, hyC, by simp⟩⟩
  change (∃ P, IsKdEdgePartition (nonIsolatedSubgraph G).induced 3 P) ↔
    (∃ P, IsKdEdgePartition G.induced 3 P)
  refine (hiff_iso hnorm).trans (Iff.trans ?_ (hiff_iso hiso0))
  let lift : {v // v ∈ vs} → {v // v ∈ G₀.vertices} := fun v => ⟨v.1, (List.mem_filter.mp v.2).1⟩
  have hlift_inj : Function.Injective lift := fun a b h => by
    apply Subtype.ext
    simpa [lift] using congrArg Subtype.val h
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P.image (fun C => C.image lift), ⟨?_, ?_, ?_⟩⟩
    · intro C' hC'
      rw [Finset.mem_image] at hC'
      obtain ⟨C, hCP, rfl⟩ := hC'
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_image] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact (hsub_adj a b).mp ((hP.isNClique C hCP).1 ha hb fun h => hxy (congrArg lift h))
      · rw [Finset.card_image_of_injective _ hlift_inj, (hP.isNClique C hCP).2]
    · intro C₁' hC₁' C₂' hC₂' hne
      rw [Finset.mem_image] at hC₁' hC₂'
      obtain ⟨C₁, hC₁, rfl⟩ := hC₁'
      obtain ⟨C₂, hC₂, rfl⟩ := hC₂'
      have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
      rw [← Finset.image_inter _ _ hlift_inj, Finset.card_image_of_injective _ hlift_inj]
      exact hP.edge_disjoint C₁ hC₁ C₂ hC₂ hCne
    · intro u v huv
      have hu : u.1 ∈ vs := (hdeg_pos u.1 u.2).mpr ⟨v, huv⟩
      have hv : v.1 ∈ vs := (hdeg_pos v.1 v.2).mpr ⟨u, huv.symm⟩
      have huv' : (Graph.mk vs es).induced.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := (hsub_adj _ _).mpr huv
      obtain ⟨C, hCP, huC, hvC⟩ := hP.covers_edges _ _ huv'
      exact ⟨C.image lift, Finset.mem_image_of_mem _ hCP,
        Finset.mem_image.mpr ⟨⟨u.1, hu⟩, huC, Subtype.ext rfl⟩,
        Finset.mem_image.mpr ⟨⟨v.1, hv⟩, hvC, Subtype.ext rfl⟩⟩
  · rintro ⟨P, hP⟩
    have hmem_vs : ∀ C ∈ P, ∀ u ∈ C, u.1 ∈ vs := by
      intro C hCP u huC
      have hcard : C.card = 3 := (hP.isNClique C hCP).2
      obtain ⟨v, hvC, hvu⟩ : ∃ v ∈ C, v ≠ u := by
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
        by_cases hxu : x = u
        · exact ⟨y, hy, fun hyu => hxy (hxu.trans hyu.symm)⟩
        · exact ⟨x, hx, hxu⟩
      exact (hdeg_pos u.1 u.2).mpr ⟨v, (hP.isNClique C hCP).1 huC hvC hvu.symm⟩
    let proj : Finset {v // v ∈ G₀.vertices} → Finset {v // v ∈ vs} := fun C =>
      C.attach.filterMap (fun ⟨u, _⟩ => if h : u.1 ∈ vs then some ⟨u.1, h⟩ else none)
        (fun ⟨u, _⟩ ⟨v, _⟩ _ h1 h2 => by
          dsimp only at h1 h2
          split_ifs at h1 h2 with ha hb
          · have hu := congrArg Subtype.val (Option.some.inj h1)
            have hv := congrArg Subtype.val (Option.some.inj h2)
            exact Subtype.ext (Subtype.ext (hu.trans hv.symm))
          · cases h2
          · cases h1
          · cases h1)
    have hmem_proj : ∀ C ∈ P, ∀ a : {v // v ∈ vs}, a ∈ proj C ↔ lift a ∈ C := by
      intro C hCP a
      simp only [proj, Finset.mem_filterMap, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨u, huC⟩, hsome⟩
        dsimp only at hsome
        split_ifs at hsome with hu
        · cases Option.some.inj hsome; exact huC
      · intro haC
        exact ⟨⟨lift a, haC⟩, by simp [lift, a.2]⟩
    have hcard_proj : ∀ C ∈ P, (proj C).card = C.card := by
      intro C hCP
      refine Finset.card_bij (fun a _ => lift a)
        (fun a ha => (hmem_proj C hCP a).mp ha)
        (fun _ _ _ _ h => hlift_inj h) ?_
      intro u huC
      have hu : u.1 ∈ vs := hmem_vs C hCP u huC
      exact ⟨⟨u.1, hu⟩, (hmem_proj C hCP ⟨u.1, hu⟩).mpr huC, Subtype.ext rfl⟩
    refine ⟨P.image proj, ⟨?_, ?_, ?_⟩⟩
    · intro C' hC'
      rw [Finset.mem_image] at hC'
      obtain ⟨C, hCP, rfl⟩ := hC'
      refine ⟨?_, by rw [hcard_proj C hCP, (hP.isNClique C hCP).2]⟩
      intro a ha b hb hab
      rw [hsub_adj]
      exact (hP.isNClique C hCP).1 ((hmem_proj C hCP a).mp ha) ((hmem_proj C hCP b).mp hb)
        fun h => hab (hlift_inj h)
    · intro C₁' hC₁' C₂' hC₂' hne
      rw [Finset.mem_image] at hC₁' hC₂'
      obtain ⟨C₁, hC₁, rfl⟩ := hC₁'
      obtain ⟨C₂, hC₂, rfl⟩ := hC₂'
      have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
      have hle : (proj C₁ ∩ proj C₂).card ≤ (C₁ ∩ C₂).card := by
        refine Finset.card_le_card_of_injOn lift (fun a ha => ?_) (fun _ _ _ _ h => hlift_inj h)
        rw [Finset.mem_coe, Finset.mem_inter] at ha ⊢
        exact ⟨(hmem_proj C₁ hC₁ a).mp ha.1, (hmem_proj C₂ hC₂ a).mp ha.2⟩
      exact hle.trans (hP.edge_disjoint C₁ hC₁ C₂ hC₂ hCne)
    · intro a b hab
      obtain ⟨C, hCP, haC, hbC⟩ := hP.covers_edges (lift a) (lift b) ((hsub_adj a b).mp hab)
      exact ⟨proj C, Finset.mem_image_of_mem _ hCP,
        (hmem_proj C hCP a).mpr haC, (hmem_proj C hCP b).mpr hbC⟩

private theorem nonIsolatedSubgraph_no_isolated (G : Graph) :
    ∀ v : {u // u ∈ (nonIsolatedSubgraph G).vertices},
      ∃ w, (nonIsolatedSubgraph G).induced.Adj v w := by
  set G₀ := normalizeGraph G
  let vs := G₀.vertices.filter fun v => decide (0 < degreeNat G₀ v)
  let es := G₀.edges.filter fun e => vs.contains e.1 && vs.contains e.2
  have hnorm : (nonIsolatedSubgraph G).induced ≃g (Graph.mk vs es).induced :=
    normalizeGraphIso ⟨vs, es⟩
  intro v
  set a := hnorm v
  have ha_deg : 0 < degreeNat G₀ a.1 := by
    have ha := List.mem_filter.mp a.2
    simpa using ha.2
  have ha0 : a.1 ∈ G₀.vertices := (List.mem_filter.mp a.2).1
  rw [degreeNat_eq_degree G₀ ⟨a.1, ha0⟩, ← SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_pos] at ha_deg
  obtain ⟨b, hb⟩ := ha_deg
  rw [SimpleGraph.mem_neighborFinset] at hb
  have hb_vs : b.1 ∈ vs := by
    refine List.mem_filter.mpr ⟨b.2, ?_⟩
    simp only [decide_eq_true_eq]
    rw [degreeNat_eq_degree G₀ b, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨⟨a.1, ha0⟩, (SimpleGraph.mem_neighborFinset G₀.induced b ⟨a.1, ha0⟩).mpr hb.symm⟩
  have hab : (Graph.mk vs es).induced.Adj a ⟨b.1, hb_vs⟩ := by
    simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, es, List.mem_filter, Bool.and_eq_true,
      List.contains_iff_mem, a.2, hb_vs, and_self, and_true]
    exact hb
  exact ⟨hnorm.symm ⟨b.1, hb_vs⟩, hnorm.map_rel_iff.mp (by simpa [a] using hab)⟩

private theorem two_mul_orderedEdgesList_length (G : Graph) (hnd : G.vertices.Nodup) :
    2 * (orderedEdgesList G).length =
      (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} =>
        G.induced.Adj p.1 p.2).card := by
  classical
  have hnd_e : (orderedEdgesList G).Nodup := by
    unfold orderedEdgesList
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => (hnd.filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
    exact hnd.imp fun {u₁ u₂} hne => by
      intro x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁
      obtain ⟨_, _, h⟩ := hx₂
      exact hne (Prod.mk.inj h).1.symm
  have hlt_card : (orderedEdgesList G).length =
      (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} =>
        p.1.1 < p.2.1 ∧ G.induced.Adj p.1 p.2).card := by
    rw [← List.toFinset_card_of_nodup hnd_e]
    refine Finset.card_bij (fun p hp =>
        have hmem := List.mem_toFinset.mp hp
        have ⟨hu, hv, _⟩ : p.1 ∈ G.vertices ∧ p.2 ∈ G.vertices ∧
            p.1 < p.2 ∧ G.adjBool p.1 p.2 = true := by
          simp only [orderedEdgesList, List.mem_flatMap, List.mem_map, List.mem_filter,
            Bool.and_eq_true, decide_eq_true_eq] at hmem
          obtain ⟨u, hu, v, ⟨hv, hlt, hadj⟩, heq⟩ := hmem
          cases heq
          exact ⟨hu, hv, hlt, hadj⟩
        (⟨p.1, hu⟩, ⟨p.2, hv⟩))
      ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      have hmem := List.mem_toFinset.mp hp
      simp only [orderedEdgesList, List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, decide_eq_true_eq] at hmem
      obtain ⟨u, hu, v, ⟨hv, hlt, hadj⟩, heq⟩ := hmem
      cases heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, (Graph.adjBool_eq_true_iff G a b).mp hadj⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Prod.ext h.1 h.2
    · intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(u, v), List.mem_toFinset.mpr ?_, rfl⟩
      simp only [orderedEdgesList, List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨u, hu, v, ⟨hv, hp.1, (Graph.adjBool_eq_true_iff G u v).mpr hp.2⟩, rfl⟩
  have hgt_card :
      (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} =>
        p.2.1 < p.1.1 ∧ G.induced.Adj p.1 p.2).card =
      (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} =>
        p.1.1 < p.2.1 ∧ G.induced.Adj p.1 p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.symm⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.symm⟩, rfl⟩
  have hunion :
      (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} =>
        G.induced.Adj p.1 p.2) =
      (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} =>
        p.1.1 < p.2.1 ∧ G.induced.Adj p.1 p.2) ∪
      (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} =>
        p.2.1 < p.1.1 ∧ G.induced.Adj p.1 p.2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hab
      rcases Nat.lt_or_gt_of_ne (fun h => hab.ne (Subtype.ext h)) with h | h
      · exact Or.inl ⟨h, hab⟩
      · exact Or.inr ⟨h, hab⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hdisj : Disjoint
      (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} =>
        p.1.1 < p.2.1 ∧ G.induced.Adj p.1 p.2)
      (Finset.univ.filter fun p : {v // v ∈ G.vertices} × {v // v ∈ G.vertices} =>
        p.2.1 < p.1.1 ∧ G.induced.Adj p.1 p.2) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hgt_card, hlt_card]
  omega

private lemma k3_cost_add_card_eq_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hnoH : ∀ v : V, ∃ w : V, H.Adj v w)
    {P : Finset (Finset V)} (hP : IsSigmaUniformCliqueCover H 3 P) :
    cliqueFamilyCost P + Fintype.card V = P.card * 3 := by
  have hfreq1 : ∀ v : V, 1 ≤ cliqueFreq P v := fun v => by
    obtain ⟨w, hvw⟩ := hnoH v
    obtain ⟨Q, hQP, hvQ, _⟩ := hP.covers_edges v w hvw
    exact Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQP, hvQ⟩⟩
  have hwt : cliqueFamilyWeight P = P.card * 3 := by
    rw [cliqueFamilyWeight_eq_sum_card]
    calc ∑ Q ∈ P, Q.card = ∑ _Q ∈ P, 3 := Finset.sum_congr rfl fun Q hQ => (hP.isNClique Q hQ).2
      _ = P.card * 3 := by simp
  have hrel := cliqueFamilyCost_add_card_eq_weight hfreq1
  omega

/-- **Claim (`arXiv_version.tex`, line 1100)** (double-counting core of
Theorem `\ref{NP-hard UCIVS}`):
For an isolated-vertex-free graph `H` with `n` vertices and `m ≥ n` edges, `H` has a Sigma
`3`-clique cover of cost `≤ m - n` if and only if `H` has a `K_3`-edge partition (and every
`K_3`-edge partition has exact cost `m - n`). -/
theorem sigma3CliqueCover_cost_iff_k3EdgePartition {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {m : ℕ}
    (hnoH : ∀ v : V, ∃ w : V, H.Adj v w)
    (hm : (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2).card = 2 * m)
    (hmn : Fintype.card V ≤ m) :
    (∃ C : Finset (Finset V), IsSigmaUniformCliqueCover H 3 C ∧
        cliqueFamilyCost C ≤ m - Fintype.card V) ↔
      ∃ P : Finset (Finset V), IsKdEdgePartition H 3 P := by
  constructor
  · rintro ⟨C, hC, hcost⟩
    have hrel := k3_cost_add_card_eq_three_mul hnoH hC
    have hC3_le : 3 * C.card ≤ m := by omega
    have hbi : (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2) =
        C.biUnion fun Q => (Q ×ˢ Q).filter fun p => p.1 ≠ p.2 := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      constructor
      · intro huv
        obtain ⟨Q, hQC, huQ, hvQ⟩ := hC.covers_edges u v huv
        exact ⟨Q, hQC, ⟨huQ, hvQ⟩, huv.ne⟩
      · rintro ⟨Q, hQC, ⟨huQ, hvQ⟩, hne⟩
        exact (hC.isNClique Q hQC).1 huQ hvQ hne
    have hpiece : ∀ Q ∈ C, ((Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2).card = 6 := by
      intro Q hQC
      have hcard : Q.card = 3 := (hC.isNClique Q hQC).2
      have hdiag : ((Q ×ˢ Q).filter fun p : V × V => p.1 = p.2).card = Q.card := by
        have hEq : ((Q ×ˢ Q).filter fun p : V × V => p.1 = p.2) = Q.image fun x => (x, x) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
          · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      have hsum := Finset.card_filter_add_card_filter_not
        (s := Q ×ˢ Q) (p := fun p : V × V => p.1 = p.2)
      rw [hdiag, Finset.card_product, hcard] at hsum
      have hne_eq : ((Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2).card =
          ((Q ×ˢ Q).filter fun p : V × V => ¬ p.1 = p.2).card := rfl
      omega
    have hsum6 : ∑ Q ∈ C, ((Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2).card = 6 * C.card := by
      calc ∑ Q ∈ C, ((Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2).card
          = ∑ _Q ∈ C, 6 := Finset.sum_congr rfl hpiece
        _ = 6 * C.card := by simp [Nat.mul_comm]
    have hcard_le : (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2).card ≤ 6 * C.card := by
      rw [hbi, ← hsum6]
      exact Finset.card_biUnion_le
    have hEq_card : (C.biUnion fun Q => (Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2).card =
        ∑ Q ∈ C, ((Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2).card := by
      rw [← hbi, hsum6, hm]
      rw [hm] at hcard_le
      omega
    refine ⟨C, ⟨hC.isNClique, ?_, hC.covers_edges⟩⟩
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    by_contra hgt
    push Not at hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_inter] at hu hv
    have hC1 : C = insert Q₁ (C.erase Q₁) := (Finset.insert_erase hQ₁).symm
    have hQ₂' : Q₂ ∈ C.erase Q₁ := Finset.mem_erase.mpr ⟨hne.symm, hQ₂⟩
    have huv_in1 : (u, v) ∈ ((Q₁ ×ˢ Q₁).filter fun p : V × V => p.1 ≠ p.2) := by
      simp [hu.1, hv.1, huv]
    have huv_in2 : (u, v) ∈ (C.erase Q₁).biUnion (fun Q => (Q ×ˢ Q).filter fun p => p.1 ≠ p.2) :=
      Finset.mem_biUnion.mpr ⟨Q₂, hQ₂', by simp [hu.2, hv.2, huv]⟩
    have hlt_bi : (C.biUnion fun Q => (Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2).card <
        ∑ Q ∈ C, ((Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2).card := by
      conv_lhs => rw [hC1, Finset.biUnion_insert]
      conv_rhs => rw [hC1, Finset.sum_insert (Finset.notMem_erase Q₁ C)]
      have hcard_un := Finset.card_union_add_card_inter
        ((Q₁ ×ˢ Q₁).filter fun p : V × V => p.1 ≠ p.2)
        ((C.erase Q₁).biUnion fun Q => (Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2)
      have hinter_pos : 0 < (((Q₁ ×ˢ Q₁).filter fun p : V × V => p.1 ≠ p.2) ∩
          ((C.erase Q₁).biUnion fun Q => (Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2)).card :=
        Finset.card_pos.mpr ⟨(u, v), Finset.mem_inter.mpr ⟨huv_in1, huv_in2⟩⟩
      have hrest_le := Finset.card_biUnion_le (s := C.erase Q₁)
        (t := fun Q => (Q ×ˢ Q).filter fun p : V × V => p.1 ≠ p.2)
      omega
    omega
  · rintro ⟨P, hP⟩
    have hdc := kdEdgePartition_two_mul_edges hP
    rw [hm] at hdc
    have hP3 : 3 * P.card = m := by omega
    have hrel := k3_cost_add_card_eq_three_mul hnoH hP.toSigmaUniformCliqueCover
    exact ⟨P, hP.toSigmaUniformCliqueCover, by omega⟩

/-- Same equivalence for `K_3`-edge partition with cost `≤ m - n` (the `UCEVS` side). -/
theorem k3EdgePartition_cost_iff_k3EdgePartition {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {m : ℕ}
    (hnoH : ∀ v : V, ∃ w : V, H.Adj v w)
    (hm : (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2).card = 2 * m)
    (hmn : Fintype.card V ≤ m) :
    (∃ P : Finset (Finset V), IsKdEdgePartition H 3 P ∧
        cliqueFamilyCost P ≤ m - Fintype.card V) ↔
      ∃ P : Finset (Finset V), IsKdEdgePartition H 3 P := by
  constructor
  · rintro ⟨P, hP, _⟩; exact ⟨P, hP⟩
  · rintro ⟨P, hP⟩
    have hdc := kdEdgePartition_two_mul_edges hP
    rw [hm] at hdc
    have hP3 : 3 * P.card = m := by omega
    have hrel := k3_cost_add_card_eq_three_mul hnoH hP.toSigmaUniformCliqueCover
    exact ⟨P, hP, by omega⟩

/-- If an isolated-vertex-free graph has `m < n`, it has NO `K_3`-edge partition (every vertex
in a `K_3`-edge partition has degree `≥ 2`, so `2m = ∑ deg ≥ 2n`). -/
private theorem not_k3EdgePartition_of_edges_lt_verts {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {m : ℕ}
    (hnoH : ∀ v : V, ∃ w : V, H.Adj v w)
    (hm : (Finset.univ.filter fun p : V × V => H.Adj p.1 p.2).card = 2 * m)
    (hlt : m < Fintype.card V) :
    ¬ ∃ P : Finset (Finset V), IsKdEdgePartition H 3 P := by
  rintro ⟨P, hP⟩
  have hdc := kdEdgePartition_two_mul_edges hP
  rw [hm] at hdc
  have hrel := k3_cost_add_card_eq_three_mul hnoH hP.toSigmaUniformCliqueCover
  omega

/-- Soundness of `k3EdgePartToUCVS` for **UCIVS**
(`arXiv_version.tex`, Theorem `\ref{NP-hard UCIVS}`). -/
theorem mem_UCIVS_k3EdgePartToUCVS_iff (G : Graph) :
    k3EdgePartToUCVS G ∈ UCIVS ↔ G ∈ TriangleEdgePartition := by
  classical
  rw [← mem_triangleEdgePartition_nonIsolated_iff G]
  unfold k3EdgePartToUCVS
  dsimp only
  set G₁ := nonIsolatedSubgraph G
  set n := G₁.vertices.length
  set m := (orderedEdgesList G₁).length
  have hnd₁ : G₁.vertices.Nodup := by
    simp [G₁, nonIsolatedSubgraph, normalizeGraph_def, List.nodup_range]
  have hcard₁ : Fintype.card {v // v ∈ G₁.vertices} = n := by
    rw [Fintype.card_of_subtype G₁.vertices.toFinset (by simp),
      List.toFinset_card_of_nodup hnd₁]
  have hno₁ : ∀ v : {u // u ∈ G₁.vertices}, ∃ w, G₁.induced.Adj v w :=
    nonIsolatedSubgraph_no_isolated G
  have hm₁ : (Finset.univ.filter fun p : {v // v ∈ G₁.vertices} × {v // v ∈ G₁.vertices} =>
      G₁.induced.Adj p.1 p.2).card = 2 * m :=
    (two_mul_orderedEdgesList_length G₁ hnd₁).symm
  by_cases hn0 : n = 0
  · simp only [hn0, decide_true, ↓reduceIte]
    refine ⟨fun _ => ⟨∅, ⟨by simp, by simp, fun ⟨u, hu⟩ => ?_⟩⟩,
      fun _ => (graphK2_mem_all_problems 0).2.1⟩
    have : G₁.vertices = [] := List.eq_nil_of_length_eq_zero hn0
    rw [this] at hu; simp at hu
  · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hmn : m < n
    · simp only [hmn, decide_true, ↓reduceIte]
      have hno := not_k3EdgePartition_of_edges_lt_verts hno₁ hm₁ (hcard₁ ▸ hmn)
      exact ⟨fun h => absurd h (graphP3_notMem_zero_all_problems).2.1, fun h => absurd h hno⟩
    · simp only [hmn, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge : Fintype.card {v // v ∈ G₁.vertices} ≤ m := by rw [hcard₁]; omega
      obtain ⟨hiso⟩ := disjointUnionCliquesGraph_iso G₁ (m - n + 1) 3
      have hgad := disjoint_union_cliques_ucivs_iff (H := G₁.induced) (d := 2)
        (t := m - n + 1) (k := m - n) (by omega) (by omega) hno₁
      dsimp only at hiso hgad
      have hiff_gad : HasInclusiveSplitSeqTo
          (disjointUnionCliquesGraph G₁ (m - n + 1) 3).induced (m - n) IsUniformClusterGraph ↔
          ∃ C : Finset (Finset {v // v ∈ G₁.vertices}),
            IsSigmaUniformCliqueCover G₁.induced 3 C ∧ cliqueFamilyCost C ≤ m - n :=
        Iff.trans
          ⟨hasInclusiveSplitSeq_of_iso hiso, hasInclusiveSplitSeq_of_iso hiso.symm⟩
          (by convert hgad; rename_i a b; cases a <;> cases b <;> rfl)
      change HasInclusiveSplitSeqTo
        (disjointUnionCliquesGraph G₁ (m - n + 1) 3).induced (m - n) IsUniformClusterGraph ↔ _
      rw [hiff_gad, ← hcard₁]
      exact sigma3CliqueCover_cost_iff_k3EdgePartition hno₁ hm₁ hge

/-- Soundness of `k3EdgePartToUCVS` for **UCEVS**
(`arXiv_version.tex`, Corollary `\ref{NP-hard UCEVS}`). -/
theorem mem_UCEVS_k3EdgePartToUCVS_iff (G : Graph) :
    k3EdgePartToUCVS G ∈ UCEVS ↔ G ∈ TriangleEdgePartition := by
  classical
  rw [← mem_triangleEdgePartition_nonIsolated_iff G]
  unfold k3EdgePartToUCVS
  dsimp only
  set G₁ := nonIsolatedSubgraph G
  set n := G₁.vertices.length
  set m := (orderedEdgesList G₁).length
  have hnd₁ : G₁.vertices.Nodup := by
    simp [G₁, nonIsolatedSubgraph, normalizeGraph_def, List.nodup_range]
  have hcard₁ : Fintype.card {v // v ∈ G₁.vertices} = n := by
    rw [Fintype.card_of_subtype G₁.vertices.toFinset (by simp),
      List.toFinset_card_of_nodup hnd₁]
  have hno₁ : ∀ v : {u // u ∈ G₁.vertices}, ∃ w, G₁.induced.Adj v w :=
    nonIsolatedSubgraph_no_isolated G
  have hm₁ : (Finset.univ.filter fun p : {v // v ∈ G₁.vertices} × {v // v ∈ G₁.vertices} =>
      G₁.induced.Adj p.1 p.2).card = 2 * m :=
    (two_mul_orderedEdgesList_length G₁ hnd₁).symm
  by_cases hn0 : n = 0
  · simp only [hn0, decide_true, ↓reduceIte]
    refine ⟨fun _ => ⟨∅, ⟨by simp, by simp, fun ⟨u, hu⟩ => ?_⟩⟩,
      fun _ => (graphK2_mem_all_problems 0).2.2.1⟩
    have : G₁.vertices = [] := List.eq_nil_of_length_eq_zero hn0
    rw [this] at hu; simp at hu
  · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hmn : m < n
    · simp only [hmn, decide_true, ↓reduceIte]
      have hno := not_k3EdgePartition_of_edges_lt_verts hno₁ hm₁ (hcard₁ ▸ hmn)
      exact ⟨fun h => absurd h (graphP3_notMem_zero_all_problems).2.2.1, fun h => absurd h hno⟩
    · simp only [hmn, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge : Fintype.card {v // v ∈ G₁.vertices} ≤ m := by rw [hcard₁]; omega
      obtain ⟨hiso⟩ := disjointUnionCliquesGraph_iso G₁ (m - n + 1) 3
      have hgad := disjoint_union_cliques_ucevs_iff (H := G₁.induced) (d := 2)
        (t := m - n + 1) (k := m - n) (by omega) (by omega) hno₁
      dsimp only at hiso hgad
      have hiff_gad : HasExclusiveSplitSeqTo
          (disjointUnionCliquesGraph G₁ (m - n + 1) 3).induced (m - n) IsUniformClusterGraph ↔
          ∃ P : Finset (Finset {v // v ∈ G₁.vertices}),
            IsKdEdgePartition G₁.induced 3 P ∧ cliqueFamilyCost P ≤ m - n :=
        Iff.trans
          ⟨hasExclusiveSplitSeq_of_iso hiso, hasExclusiveSplitSeq_of_iso hiso.symm⟩
          (by convert hgad; rename_i a b; cases a <;> cases b <;> rfl)
      change HasExclusiveSplitSeqTo
        (disjointUnionCliquesGraph G₁ (m - n + 1) 3).induced (m - n) IsUniformClusterGraph ↔ _
      rw [hiff_gad, ← hcard₁]
      exact k3EdgePartition_cost_iff_k3EdgePartition hno₁ hm₁ hge

@[fun_prop]
theorem computableInPolyTime_nonIsolatedSubgraph :
    ComputableInPolyTime nonIsolatedSubgraph encGraph encGraph := by
  unfold nonIsolatedSubgraph
  have hG₀ : ComputableInPolyTime normalizeGraph encGraph encGraph :=
    computableInPolyTime_normalizeGraph
  have hV₀ : ComputableInPolyTime (fun G : Graph => (normalizeGraph G).vertices)
      encGraph (encList encNat) := by fun_prop
  have hE₀ : ComputableInPolyTime (fun G : Graph => (normalizeGraph G).edges)
      encGraph (encList (encPair encNat encNat)) := by fun_prop
  have hvs : ComputableInPolyTime
      (fun G : Graph => (normalizeGraph G).vertices.filter fun v =>
        decide (0 < degreeNat (normalizeGraph G) v))
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV₀ ?_
    have hdeg := (unary_to_binary.comp computableInPolyTime_degreeNat).comp
      ((hG₀.comp (fst encGraph encNat)).prod (snd encGraph encNat))
    exact bin_lt_red.comp ((const 0).prod hdeg)
  have hes : ComputableInPolyTime
      (fun G : Graph => (normalizeGraph G).edges.filter fun e =>
        ((normalizeGraph G).vertices.filter fun v =>
          decide (0 < degreeNat (normalizeGraph G) v)).contains e.1 &&
        ((normalizeGraph G).vertices.filter fun v =>
          decide (0 < degreeNat (normalizeGraph G) v)).contains e.2)
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hE₀ ?_
    have hvsQ := hvs.comp (fst encGraph (encPair encNat encNat))
    have he1 : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.2.1)
        (encPair encGraph (encPair encNat encNat)) encNat := (fst _ _).comp (snd _ _)
    have he2 : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.2.2)
        (encPair encGraph (encPair encNat encNat)) encNat := (snd _ _).comp (snd _ _)
    exact bool_and.comp
      ((ComputableInPolyTime.contains hvsQ he1).prod (ComputableInPolyTime.contains hvsQ he2))
  exact computableInPolyTime_normalizeGraph.comp (encGraph_mk_polyTime hvs hes)

@[fun_prop]
theorem computableInPolyTime_orderedEdgesList :
    ComputableInPolyTime orderedEdgesList encGraph (encList (encPair encNat encNat)) := by
  unfold orderedEdgesList
  have hV : ComputableInPolyTime (fun G : Graph => G.vertices) encGraph (encList encNat) := by
    fun_prop
  refine ComputableInPolyTime.flatMapWithInput hV ?_
  have hVQ : ComputableInPolyTime (fun q : Graph × ℕ => q.1.vertices)
      (encPair encGraph encNat) (encList encNat) := hV.comp (fst _ _)
  have hfilt : ComputableInPolyTime
      (fun q : Graph × ℕ => q.1.vertices.filter fun v => decide (q.2 < v) && q.1.adjBool q.2 v)
      (encPair encGraph encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hVQ ?_
    let encR := encPair (encPair encGraph encNat) encNat
    have hGR : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ => r.1.1) encR encGraph := by fun_prop
    have huR : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ => r.1.2) encR encNat := by fun_prop
    have hvR : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ => r.2) encR encNat := by fun_prop
    exact bool_and.comp ((bin_lt_red.comp (huR.prod hvR)).prod
      (Graph.computableInPolyTime_adjBool_comp hGR huR hvR))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact ((snd _ _).comp (fst _ _)).prod (snd _ _)

private def k3N (G : Graph) : ℕ := (nonIsolatedSubgraph G).vertices.length
private def k3M (G : Graph) : ℕ := (orderedEdgesList (nonIsolatedSubgraph G)).length
private def k3Diff (G : Graph) : ℕ := k3M G - k3N G
private def k3T (G : Graph) : ℕ := k3Diff G + 1
private def k3Gad (G : Graph) : Graph := disjointUnionCliquesGraph (nonIsolatedSubgraph G) (k3T G) 3
private def k3MainOut (G : Graph) : Graph × ℕ := (k3Gad G, k3Diff G)

private theorem cpt_k3N_unary : ComputableInPolyTime k3N encGraph encUnary :=
  (ComputableInPolyTime.length (enc := encNat)).comp
    (encGraph_vertices_polyTime computableInPolyTime_nonIsolatedSubgraph)

private theorem cpt_k3M_unary : ComputableInPolyTime k3M encGraph encUnary :=
  (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp
    (computableInPolyTime_orderedEdgesList.comp computableInPolyTime_nonIsolatedSubgraph)

private theorem cpt_k3Diff_unary : ComputableInPolyTime k3Diff encGraph encUnary :=
  unary_sub' cpt_k3M_unary cpt_k3N_unary

private theorem cpt_k3T_unary : ComputableInPolyTime k3T encGraph encUnary :=
  unary_add' cpt_k3Diff_unary (const 1)

private theorem cpt_k3Diff_bin : ComputableInPolyTime k3Diff encGraph encNat :=
  unary_to_binary.comp cpt_k3Diff_unary

private theorem cpt_k3Gad : ComputableInPolyTime k3Gad encGraph encGraph :=
  (computableInPolyTime_disjointUnionCliquesGraph.comp
    (computableInPolyTime_nonIsolatedSubgraph.prod (cpt_k3T_unary.prod (const 3)))).of_enc_eq
    fun _ => rfl

private theorem cpt_k3MainOut : ComputableInPolyTime k3MainOut encGraph encGraphParam :=
  (cpt_k3Gad.prod cpt_k3Diff_bin).of_enc_eq fun _ => rfl

private theorem cpt_k3N_bin : ComputableInPolyTime k3N encGraph encNat :=
  unary_to_binary.comp cpt_k3N_unary

private theorem cpt_k3M_bin : ComputableInPolyTime k3M encGraph encNat :=
  unary_to_binary.comp cpt_k3M_unary

private theorem cpt_k3N0 : ComputableInPolyTime (fun G : Graph => decide (k3N G = 0))
    encGraph encBool := (bin_eq_red.comp (cpt_k3N_bin.prod (const 0))).of_enc_eq fun _ => rfl

private theorem cpt_k3MN : ComputableInPolyTime (fun G : Graph => decide (k3M G < k3N G))
    encGraph encBool := (bin_lt_red.comp (cpt_k3M_bin.prod cpt_k3N_bin)).of_enc_eq fun _ => rfl

private theorem cpt_k3Inner :
    ComputableInPolyTime
      (fun G : Graph => if decide (k3M G < k3N G) then (graphP3, 0) else k3MainOut G)
      encGraph encGraphParam :=
  ComputableInPolyTime.ite cpt_k3MN (const (graphP3, 0)) cpt_k3MainOut

private theorem k3EdgePartToUCVS_eq (G : Graph) :
    (if decide (k3N G = 0) then (graphK2, 0)
      else if decide (k3M G < k3N G) then (graphP3, 0) else k3MainOut G) =
      k3EdgePartToUCVS G := rfl

theorem computableInPolyTime_k3EdgePartToUCVS :
    ComputableInPolyTime k3EdgePartToUCVS encGraph encGraphParam :=
  (ComputableInPolyTime.ite cpt_k3N0 (const (graphK2, 0)) cpt_k3Inner).of_enc_eq fun G =>
    congrArg encGraphParam (k3EdgePartToUCVS_eq G)

/-- `TriangleEdgePartition` polynomial-time reduces to `UCIVS`. -/
theorem polyTimeReducible_TriangleEdgePartition_UCIVS :
    PolyTimeReducible encGraph encGraphParam TriangleEdgePartition UCIVS :=
  ⟨k3EdgePartToUCVS, computableInPolyTime_k3EdgePartToUCVS,
    fun G => (mem_UCIVS_k3EdgePartToUCVS_iff G).symm⟩

/-- `TriangleEdgePartition` polynomial-time reduces to `UCEVS`. -/
theorem polyTimeReducible_TriangleEdgePartition_UCEVS :
    PolyTimeReducible encGraph encGraphParam TriangleEdgePartition UCEVS :=
  ⟨k3EdgePartToUCVS, computableInPolyTime_k3EdgePartToUCVS,
    fun G => (mem_UCEVS_k3EdgePartToUCVS_iff G).symm⟩

end Papers.arxiv_2404_10023
