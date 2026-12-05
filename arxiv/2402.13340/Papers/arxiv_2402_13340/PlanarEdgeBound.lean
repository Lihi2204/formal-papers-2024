module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
public import Papers.arxiv_2402_13340.ConvexAlternating

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Simple-Graph Edge Bound and Convex Contact Graph Bound (Section 4)

Derives the classical `|E| ≤ 3 |V| - 6` planar edge bound directly from `CslibFrontier`'s
`PolygonalDrawing.IsEmbedding`,
`RotationSystem.exists_numericalGenusZero_iff_exists_polygonalDrawing`,
and componentwise Euler formula `RotationSystem.NumericalGenusZero`, and applies it to contact
graphs of pairwise-disjoint-interior convex sets in `ℝ²` via 2-segment polygonal embeddings.

## Main results

* `Papers.arxiv_2402_13340.planar_simple_edge_bound`: every simple listed graph `G` with
  `3 ≤ G.vertices.length` admitting a `Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding`
  satisfies `G.edges.length ≤ 3 * G.vertices.length - 6`.
* `Papers.arxiv_2402_13340.disjoint_interior_convex_contact_bound`: for any `m ≥ 3` convex sets
  `C 0, ..., C (m - 1)` in `ℝ²` with nonempty pairwise-disjoint interiors, any set `E` of pairs
  `(i, j)` (`i < j`) admitting pairwise-distinct contact points `w e ∈ C e.1 ∩ C e.2` has
  `E.card ≤ 3 * m - 6`.
-/

public section

namespace Papers.arxiv_2402_13340

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Polygonal

/-! ### Part 1: Euler Bound `|E| ≤ 3 |V| - 6` for Simple Planar Graphs via `CslibFrontier` -/

/-- Every simple graph `G` (no duplicate vertex declarations, no self-loops, no parallel edges,
all edge endpoints declared) with `3 ≤ G.vertices.length` admitting a geometric
`PolygonalDrawing.IsEmbedding` satisfies `G.edges.length ≤ 3 * G.vertices.length - 6`. -/
theorem planar_simple_edge_bound (G : Cslib.Complexity.Graph)
    (hnodup : G.vertices.Nodup) (h3 : 3 ≤ G.vertices.length)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hloopless : ∀ e ∈ G.edges, e.1 ≠ e.2)
    (hsimple : ∀ i j : Fin G.edges.length, i ≠ j →
      ¬ (G.edges[i] = G.edges[j] ∨ (G.edges[i].1 = G.edges[j].2 ∧ G.edges[i].2 = G.edges[j].1)))
    (hemb : ∃ D : PolygonalDrawing G, D.IsEmbedding) :
    G.edges.length ≤ 3 * G.vertices.length - 6 := by
  classical
  obtain ⟨r, hr⟩ :=
    (RotationSystem.exists_numericalGenusZero_iff_exists_polygonalDrawing hG).mpr hemb
  let Vset : Finset ℕ := G.vertices.toFinset
  have hVcard : Vset.card = G.vertices.length := List.toFinset_card_of_nodup hnodup
  -- Component vertex set `compV root` and component edge index set `compE root`.
  let compV (root : ℕ) : Finset ℕ :=
    Vset.filter fun v ↦ RotationCertificate.SameComponent G root v
  let compE (root : ℕ) : Finset (Fin G.edges.length) :=
    Finset.univ.filter fun e ↦ RotationCertificate.SameComponent G root (G.edges[e]).1
  let compF (root : ℕ) : Finset (Dart G) :=
    Finset.univ.filter fun d ↦
      RotationCertificate.SameComponent G root d.vertex ∧ r.IsFaceRepresentative d
  -- Helper: darts have distinct endpoints (`d.vertex ≠ d.reverse.vertex`).
  have hdart_ne : ∀ d : Dart G, d.vertex ≠ d.reverse.vertex := by
    intro ⟨e, b⟩
    have hmem : G.edges[e] ∈ G.edges := List.getElem_mem e.isLt
    have hne := hloopless _ hmem
    have heq := Dart.edge_eq_vertices e
    rw [heq] at hne
    cases b
    · exact hne
    · exact Ne.symm hne
  -- Helper: `G.distinctVertices.countP P = (Vset.filter P).card`.
  have hcountV : ∀ root : ℕ,
      G.distinctVertices.countP (fun v ↦ decide (RotationCertificate.SameComponent G root v)) =
        (compV root).card := by
    intro root
    rw [List.countP_eq_length_filter]
    have hnd : (G.distinctVertices.filter fun v ↦
        decide (RotationCertificate.SameComponent G root v)).Nodup :=
      G.nodup_distinctVertices.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext v
    simp only [compV, Vset, List.mem_toFinset, List.mem_filter, Finset.mem_filter,
      decide_eq_true_eq, Graph.mem_distinctVertices]
  have hcountE : ∀ root : ℕ,
      G.edges.countP (fun e ↦ decide (RotationCertificate.SameComponent G root e.1)) =
        (compE root).card := by
    intro root
    rw [List.countP_eq_length_filter]
    have hbij : (G.edges.filter fun e ↦
        decide (RotationCertificate.SameComponent G root e.1)).length =
        ((List.finRange G.edges.length).filter fun i ↦
          decide (RotationCertificate.SameComponent G root (G.edges[i]).1)).length := by
      have hmap : G.edges = (List.finRange G.edges.length).map (fun i ↦ G.edges[i]) := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp
      conv_lhs => rw [hmap]
      rw [List.filter_map, List.length_map]; rfl
    rw [hbij]
    have hnd : ((List.finRange G.edges.length).filter fun i ↦
        decide (RotationCertificate.SameComponent G root (G.edges[i]).1)).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext e
    simp [compE]
  have hcountF : ∀ root : ℕ,
      ((List.finRange (2 * G.edges.length)).countP fun i ↦
        decide (RotationCertificate.SameComponent G root ((Dart.indexEquiv G).symm i).vertex ∧
          r.IsFaceRepresentative ((Dart.indexEquiv G).symm i))) = (compF root).card := by
    intro root
    rw [List.countP_eq_length_filter]
    have hnd : ((List.finRange (2 * G.edges.length)).filter fun i ↦
        decide (RotationCertificate.SameComponent G root ((Dart.indexEquiv G).symm i).vertex ∧
          r.IsFaceRepresentative ((Dart.indexEquiv G).symm i))).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun i _ ↦ (Dart.indexEquiv G).symm i) ?_ ?_ ?_
    · intro i hi
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · intro i₁ _ i₂ _ h; exact (Dart.indexEquiv G).symm.injective h
    · intro d hd
      refine ⟨Dart.indexEquiv G d, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Equiv.symm_apply_apply]
      exact (Finset.mem_filter.mp hd).2
  -- Key per-component edge bound!
  have hcomp_bound : ∀ root ∈ Vset,
      ((compV root).card = 1 → (compE root).card = 0) ∧
      ((compV root).card = 2 → (compE root).card ≤ 1) ∧
      (3 ≤ (compV root).card → (compE root).card + 6 ≤ 3 * (compV root).card) := by
    intro root hroot
    have hroot_mem : root ∈ G.vertices := List.mem_toFinset.mp hroot
    have hsame_dart : ∀ d : Dart G,
        RotationCertificate.SameComponent G root d.vertex ↔ d.1 ∈ compE root := by
      intro d
      simp only [compE, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : (G.edges[d.1]).1 = Dart.vertex (G := G) (d.1, false) := by
        rw [Dart.edge_eq_vertices]
      rw [h0]
      rcases d with ⟨e, b⟩
      cases b
      · rfl
      · have hsc := RotationSystem.sameComponent_reverse hG (e, false)
        exact ⟨fun h ↦ h.trans hsc.symm, fun h ↦ h.trans hsc⟩
    refine ⟨?_, ?_, ?_⟩
    · -- `|V_C| = 1 → |E_C| = 0`
      intro hV1
      by_contra hne0
      obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      let d : Dart G := (e, false)
      have hd1 : RotationCertificate.SameComponent G root d.vertex := (hsame_dart d).mpr he
      have hd2 : RotationCertificate.SameComponent G root d.reverse.vertex :=
        hd1.trans (RotationSystem.sameComponent_reverse hG d)
      have hv1 : d.vertex ∈ compV root := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (RotationSystem.vertex_mem hG d), hd1⟩
      have hv2 : d.reverse.vertex ∈ compV root := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (RotationSystem.vertex_mem hG d.reverse), hd2⟩
      have heq := Finset.card_le_one.mp (le_of_eq hV1) d.vertex hv1 d.reverse.vertex hv2
      exact hdart_ne d heq
    · -- `|V_C| = 2 → |E_C| ≤ 1`
      intro hV2
      obtain ⟨u, v, huv, hcomp_eq⟩ := Finset.card_eq_two.mp hV2
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      by_contra hne
      have hend : ∀ e ∈ compE root,
          ((G.edges[e]).1 = u ∧ (G.edges[e]).2 = v) ∨
          ((G.edges[e]).1 = v ∧ (G.edges[e]).2 = u) := by
        intro e he
        have h1 : (G.edges[e]).1 ∈ compV root := by
          have := (hsame_dart (e, false)).mpr he
          have heq : (G.edges[e]).1 = Dart.vertex (G := G) (e, false) := by
            rw [Dart.edge_eq_vertices]
          rw [heq]
          exact Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (RotationSystem.vertex_mem hG (e, false)), this⟩
        have h2 : (G.edges[e]).2 ∈ compV root := by
          have := (hsame_dart (e, true)).mpr he
          have heq : (G.edges[e]).2 = Dart.vertex (G := G) (e, true) := by
            rw [Dart.edge_eq_vertices]
          rw [heq]
          exact Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (RotationSystem.vertex_mem hG (e, true)), this⟩
        have hne_e := hloopless _ (List.getElem_mem e.isLt)
        rw [hcomp_eq] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_e
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hne_e
      rcases hend e₁ he₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hend e₂ he₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact hsimple e₁ e₂ hne (Or.inl (Prod.ext (a1.trans a2.symm) (b1.trans b2.symm)))
      · exact hsimple e₁ e₂ hne (Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩)
      · exact hsimple e₁ e₂ hne (Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩)
      · exact hsimple e₁ e₂ hne (Or.inl (Prod.ext (a1.trans a2.symm) (b1.trans b2.symm)))
    · -- `3 ≤ |V_C| → |E_C| + 6 ≤ 3 * |V_C|`
      intro hV3
      -- Since `|V_C| ≥ 3`, `root` has an incident dart!
      have hex_dart : ∃ d : Dart G, d.vertex = root := by
        have hne_other : ∃ v ∈ compV root, v ≠ root := by
          by_contra hall; push Not at hall
          have hsub : compV root ⊆ {root} := fun v hv ↦ Finset.mem_singleton.mpr (hall v hv)
          have := (Finset.card_le_card hsub).trans (Finset.card_singleton root).le
          omega
        obtain ⟨v, hv, hvr⟩ := hne_other
        obtain ⟨_, _, hreach⟩ := (Finset.mem_filter.mp hv).2
        obtain ⟨walk⟩ := hreach
        cases walk with
        | nil => exact absurd rfl hvr
        | @cons _ w _ hadj _ =>
          rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
          rcases hadj.2 with h1 | h2
          · obtain ⟨e, he, hget⟩ := List.mem_iff_getElem.mp h1
            refine ⟨(⟨e, he⟩, false), ?_⟩
            have hde := Dart.edge_eq_vertices (G := G) ⟨e, he⟩
            change G.edges[e] = _ at hde
            rw [hget] at hde; exact (congr_arg Prod.fst hde).symm
          · obtain ⟨e, he, hget⟩ := List.mem_iff_getElem.mp h2
            refine ⟨(⟨e, he⟩, true), ?_⟩
            have hde := Dart.edge_eq_vertices (G := G) ⟨e, he⟩
            change G.edges[e] = _ at hde
            rw [hget] at hde; exact (congr_arg Prod.snd hde).symm
      -- Euler formula for component `root`: `|V_C| + |F_C| = |E_C| + 2`!
      have heuler := hr root hroot_mem
      simp only [hex_dart, ↓reduceIte, hcountV, hcountF, hcountE] at heuler
      -- Show `3 * |F_C| ≤ 2 * |E_C|` by showing every face orbit in `compF root` has `≥ 3` darts!
      let compDarts : Finset (Dart G) :=
        Finset.univ.filter fun d ↦ RotationCertificate.SameComponent G root d.vertex
      have hcard_darts : compDarts.card = 2 * (compE root).card := by
        have hbij : compDarts.card = ((compE root) ×ˢ (Finset.univ : Finset Bool)).card := by
          refine Finset.card_bij (fun d _ ↦ d) ?_ (fun _ _ _ _ h ↦ h) ?_
          · intro d hd
            exact Finset.mem_product.mpr
              ⟨(hsame_dart d).mp (Finset.mem_filter.mp hd).2, Finset.mem_univ _⟩
          · intro d hd
            exact ⟨d, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (hsame_dart d).mpr (Finset.mem_product.mp hd).1⟩, rfl⟩
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
      -- Each face rep `d ∈ compF root` yields 3 distinct darts `d`, `r.faceNext d`, `r.faceNext²
      -- d`.
      have hface3 : ∀ d ∈ compF root,
          d ≠ r.faceNext d ∧ d ≠ r.faceNext (r.faceNext d) ∧
            r.faceNext d ≠ r.faceNext (r.faceNext d) := by
        intro d hd
        have hfn_vtx : ∀ x : Dart G, (r.faceNext x).vertex = x.reverse.vertex := fun x ↦ by
          change (r.rotate.symm x.reverse).vertex = x.reverse.vertex
          have := r.vertex_rotate (r.rotate.symm x.reverse)
          simpa using this.symm
        have hne1 : d ≠ r.faceNext d := fun h ↦
          hdart_ne d (by rw [← hfn_vtx d, ← h])
        have hne3 : r.faceNext d ≠ r.faceNext (r.faceNext d) := fun h ↦
          hdart_ne (r.faceNext d) (by rw [← hfn_vtx (r.faceNext d), ← h])
        have hne2 : d ≠ r.faceNext (r.faceNext d) := by
          intro h2
          let d₁ := r.faceNext d
          have hv1 : d₁.vertex = d.reverse.vertex := hfn_vtx d
          have hv2 : d.vertex = d₁.reverse.vertex := by
            have := hfn_vtx d₁; rw [← h2] at this; exact this
          -- `d.1` and `d₁.1` connect the same pair `{d.vertex, d.reverse.vertex}`, so `d₁.1 = d.1`!
          have hedge_eq : d₁.1 = d.1 := by
            by_contra hne_e
            have he1 := Dart.edge_eq_vertices d.1
            have he2 := Dart.edge_eq_vertices d₁.1
            rcases d with ⟨e, b⟩; rcases d₁ with ⟨e₁, b₁⟩
            cases b <;> cases b₁ <;>
              simp only [Dart.reverse, Bool.not_false, Bool.not_true] at hv1 hv2
            · exact hsimple e₁ e hne_e (Or.inr ⟨by rw [he2, he1]; exact hv1,
                by rw [he2, he1]; exact hv2.symm⟩)
            · exact hsimple e₁ e hne_e (Or.inl (Prod.ext (by rw [he2, he1]; exact hv2.symm)
                (by rw [he2, he1]; exact hv1)))
            · exact hsimple e₁ e hne_e (Or.inl (Prod.ext (by rw [he2, he1]; exact hv1)
                (by rw [he2, he1]; exact hv2.symm)))
            · exact hsimple e₁ e hne_e (Or.inr ⟨by rw [he2, he1]; exact hv2.symm,
                by rw [he2, he1]; exact hv1⟩)
          have hd1_rev : d₁ = d.reverse := by
            rcases d with ⟨e, b⟩; rcases d₁ with ⟨e₁, b₁⟩
            dsimp only at hedge_eq; subst hedge_eq
            cases b <;> cases b₁ <;> simp only [Dart.reverse, Bool.not_false,
              Bool.not_true] at hv1 ⊢
            · exact absurd hv1 (hdart_ne (e₁, false))
            · exact absurd hv1 (hdart_ne (e₁, true))
          -- Then `r.rotate` fixes BOTH `d.reverse` and `d`, so no other dart touches `d.vertex`
          -- or `d.reverse.vertex`!
          have hfix_rev : r.rotate d.reverse = d.reverse := by
            have h1 : r.rotate.symm d.reverse = d.reverse := hd1_rev
            have h2 := congr_arg r.rotate h1; simpa using h2.symm
          have hfix_d : r.rotate d = d := by
            have h1 : r.rotate.symm d = d := by
              have : r.faceNext d₁ = d := h2.symm
              change r.rotate.symm d₁.reverse = d at this
              rwa [hd1_rev, Dart.reverse_reverse] at this
            have h2 := congr_arg r.rotate h1; simpa using h2.symm
          -- Show every vertex in `compV root` belongs to `{d.vertex, d.reverse.vertex}`!
          have hclosed : ∀ v : {x // x ∈ G.vertices},
              G.induced.Adj ⟨d.vertex, RotationSystem.vertex_mem hG d⟩ v →
                v.val = d.reverse.vertex := by
            intro v hadj
            rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
            obtain ⟨e, he⟩ : ∃ (e : Fin G.edges.length),
                (G.edges[e] = (d.vertex, v.val) ∨ G.edges[e] = (v.val, d.vertex)) := by
              rcases hadj.2 with h | h
              · obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp h
                exact ⟨⟨i, hi⟩, Or.inl hgi⟩
              · obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp h
                exact ⟨⟨i, hi⟩, Or.inr hgi⟩
            have hex_x : ∃ x : Dart G, x.vertex = d.vertex ∧ x.reverse.vertex = v.val := by
              have hev := Dart.edge_eq_vertices e
              rcases he with h | h <;> rw [h] at hev
              · exact ⟨(e, false), (congr_arg Prod.fst hev).symm, (congr_arg Prod.snd hev).symm⟩
              · exact ⟨(e, true), (congr_arg Prod.snd hev).symm, (congr_arg Prod.fst hev).symm⟩
            obtain ⟨x, hx1, hx2⟩ := hex_x
            have hsc : r.rotate.SameCycle d x := (r.sameCycle_iff d x).mpr hx1.symm
            obtain ⟨k, rfl⟩ := hsc
            have hpow : ∀ n : ℤ, (r.rotate ^ n) d = d := fun n ↦ by
              induction n using Int.induction_on with
              | zero => simp
              | succ n ih => rw [zpow_add, Equiv.Perm.mul_apply, zpow_one, hfix_d, ih]
              | pred n ih =>
                rw [zpow_sub, Equiv.Perm.mul_apply, zpow_one]
                have hinv : r.rotate⁻¹ d = d := by
                  rw [Equiv.Perm.inv_def]; exact r.rotate.symm_apply_eq.mpr hfix_d.symm
                rw [hinv, ih]
            rw [hpow k] at hx2; exact hx2.symm
          have hclosed_rev : ∀ v : {x // x ∈ G.vertices},
              G.induced.Adj ⟨d.reverse.vertex, RotationSystem.vertex_mem hG d.reverse⟩ v →
                v.val = d.vertex := by
            intro v hadj
            rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
            obtain ⟨e, he⟩ : ∃ (e : Fin G.edges.length),
                (G.edges[e] = (d.reverse.vertex, v.val) ∨
                  G.edges[e] = (v.val, d.reverse.vertex)) := by
              rcases hadj.2 with h | h
              · obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp h; exact ⟨⟨i, hi⟩, Or.inl hgi⟩
              · obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp h; exact ⟨⟨i, hi⟩, Or.inr hgi⟩
            have hex_x : ∃ x : Dart G, x.vertex = d.reverse.vertex ∧ x.reverse.vertex = v.val := by
              have hev := Dart.edge_eq_vertices e
              rcases he with h | h <;> rw [h] at hev
              · exact ⟨(e, false), (congr_arg Prod.fst hev).symm, (congr_arg Prod.snd hev).symm⟩
              · exact ⟨(e, true), (congr_arg Prod.snd hev).symm, (congr_arg Prod.fst hev).symm⟩
            obtain ⟨x, hx1, hx2⟩ := hex_x
            have hsc : r.rotate.SameCycle d.reverse x := (r.sameCycle_iff d.reverse x).mpr hx1.symm
            obtain ⟨k, rfl⟩ := hsc
            have hpow : ∀ n : ℤ, (r.rotate ^ n) d.reverse = d.reverse := fun n ↦ by
              induction n using Int.induction_on with
              | zero => simp
              | succ n ih => rw [zpow_add, Equiv.Perm.mul_apply, zpow_one, hfix_rev, ih]
              | pred n ih =>
                rw [zpow_sub, Equiv.Perm.mul_apply, zpow_one]
                have hinv : r.rotate⁻¹ d.reverse = d.reverse := by
                  rw [Equiv.Perm.inv_def]; exact r.rotate.symm_apply_eq.mpr hfix_rev.symm
                rw [hinv, ih]
            rw [hpow k, Dart.reverse_reverse] at hx2; exact hx2.symm
          have hwalk_sub : ∀ {u v : {x // x ∈ G.vertices}} (p : G.induced.Walk u v),
              (u.val = d.vertex ∨ u.val = d.reverse.vertex) →
                v.val = d.vertex ∨ v.val = d.reverse.vertex := by
            intro u v p
            induction p with
            | nil => exact id
            | @cons u w v hadj _ ih =>
              intro hu; apply ih
              rcases hu with hu | hu
              · right; exact hclosed w (by rwa [show u = ⟨d.vertex, _⟩ from Subtype.ext hu] at hadj)
              · left; exact hclosed_rev w
                  (by rwa [show u = ⟨d.reverse.vertex, _⟩ from Subtype.ext hu] at hadj)
          have hcomp_sub : compV root ⊆ {d.vertex, d.reverse.vertex} := by
            intro v hv
            have hsc_d : RotationCertificate.SameComponent G root d.vertex :=
              (Finset.mem_filter.mp hd).2.1
            have hsc_dv : RotationCertificate.SameComponent G d.vertex v :=
              hsc_d.symm.trans (Finset.mem_filter.mp hv).2
            obtain ⟨_, _, ⟨walk⟩⟩ := hsc_dv
            rcases hwalk_sub walk (Or.inl rfl) with h | h
            · exact Finset.mem_insert.mpr (Or.inl h)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
          have hle2 : (compV root).card ≤ 2 :=
            (Finset.card_le_card hcomp_sub).trans Finset.card_le_two
          omega
        exact ⟨hne1, hne2, hne3⟩
      -- Map `(d, k) ∈ compF root × Fin 3` injectively into `compDarts`!
      let tripleMap (p : Dart G × Fin 3) : Dart G := (r.faceNext)^[p.2.val] p.1
      have hsame_iter : ∀ (d : Dart G) (k : ℕ), r.faceNext.SameCycle d ((r.faceNext)^[k] d) :=
        fun d k ↦ ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
      have htriple_sub : ((compF root) ×ˢ (Finset.univ : Finset (Fin 3))).image tripleMap ⊆
          compDarts := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨⟨d, k⟩, hdk, rfl⟩
        have hd := (Finset.mem_product.mp hdk).1
        have hsc_d : RotationCertificate.SameComponent G root d.vertex :=
          (Finset.mem_filter.mp hd).2.1
        have hsc_x : RotationCertificate.SameComponent G d.vertex (tripleMap (d, k)).vertex :=
          r.sameComponent_of_sameFace hG (hsame_iter d k.val)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc_d.trans hsc_x⟩
      have htriple_inj : Set.InjOn tripleMap
          ((compF root ×ˢ (Finset.univ : Finset (Fin 3)) : Finset _) : Set _) := by
        intro ⟨d₁, k₁⟩ h1 ⟨d₂, k₂⟩ h2 heq
        have hd1 := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1
        have hd2 := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).1
        have hcy1 : r.faceNext.SameCycle d₁ (tripleMap (d₁, k₁)) := hsame_iter d₁ k₁.val
        have hcy2 : r.faceNext.SameCycle d₂ (tripleMap (d₂, k₂)) := hsame_iter d₂ k₂.val
        have hcy12 : r.faceNext.SameCycle d₁ d₂ := hcy1.trans (heq ▸ hcy2.symm)
        have hd_eq : d₁ = d₂ := by
          have hu := r.existsUnique_faceRepresentative d₁
          have h1' := (Finset.mem_filter.mp hd1).2.2
          have h2' := (Finset.mem_filter.mp hd2).2.2
          exact hu.unique ⟨.rfl, h1'⟩ ⟨hcy12, h2'⟩
        subst hd_eq
        have h3d := hface3 d₁ hd1
        have hk_eq : k₁ = k₂ := by
          fin_cases k₁ <;> fin_cases k₂ <;> simp only [tripleMap, Function.iterate_zero, id_eq,
            Function.iterate_succ_apply'] at heq ⊢
          · exact absurd heq h3d.1
          · exact absurd heq h3d.2.1
          · exact absurd heq.symm h3d.1
          · exact absurd heq h3d.2.2
          · exact absurd heq.symm h3d.2.1
          · exact absurd heq.symm h3d.2.2
        rw [hk_eq]
      have h3F_le : 3 * (compF root).card ≤ 2 * (compE root).card := by
        have hc := Finset.card_le_card htriple_sub
        rw [Finset.card_image_of_injOn htriple_inj, Finset.card_product, Finset.card_univ,
          Fintype.card_fin, mul_comm, hcard_darts] at hc
        exact hc
      omega
  -- Sum over distinct connected components of `Vset`!
  let comps : Finset (Finset ℕ) := Vset.image compV
  have hcomp_eq_of_mem : ∀ u ∈ Vset, ∀ v ∈ compV u, compV v = compV u := by
    intro u _ v hv
    have huv := (Finset.mem_filter.mp hv).2
    ext w; simp only [compV, Finset.mem_filter, and_congr_right_iff]
    intro _; exact ⟨fun hvw ↦ huv.trans hvw, fun huw ↦ huv.symm.trans huw⟩
  have hcomps_disj : (comps : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨v, hv, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwu hwv
    have h1 := hcomp_eq_of_mem u hu w hwu
    have h2 := hcomp_eq_of_mem v hv w hwv
    exact hne (h1.symm.trans h2)
  have hcomps_V : comps.biUnion id = Vset := by
    ext v; simp only [comps, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨u, _, rfl⟩, hv⟩; exact (Finset.mem_filter.mp hv).1
    · intro hv
      exact ⟨compV v, ⟨v, hv, rfl⟩,
        Finset.mem_filter.mpr ⟨hv,
          RotationCertificate.SameComponent.refl (List.mem_toFinset.mp hv)⟩⟩
  have hsum_V : ∑ C ∈ comps, C.card = G.vertices.length := by
    rw [← hVcard, ← hcomps_V, Finset.card_biUnion hcomps_disj]; rfl
  -- Pick one representative vertex `rep C ∈ Vset` for each component `C ∈ comps`.
  have hrep_ex : ∀ C ∈ comps, ∃ u ∈ Vset, compV u = C := fun C hC ↦
    Finset.mem_image.mp hC
  choose rep hrep_V hrep_eq using fun C : {C // C ∈ comps} ↦ hrep_ex C.1 C.2
  have hE_disj : (comps.attach : Set {C // C ∈ comps}).PairwiseDisjoint
      (fun C ↦ compE (rep C)) := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    have h1 := (Finset.mem_filter.mp he1).2
    have h2 := (Finset.mem_filter.mp he2).2
    have h12 : RotationCertificate.SameComponent G (rep C₁) (rep C₂) := h1.trans h2.symm
    have heq : compV (rep C₁) = compV (rep C₂) := by
      ext w; simp only [compV, Finset.mem_filter, and_congr_right_iff]
      intro _; exact ⟨fun h ↦ h12.symm.trans h, fun h ↦ h12.trans h⟩
    exact hne (Subtype.ext ((hrep_eq C₁).symm.trans (heq.trans (hrep_eq C₂))))
  have hE_cov : comps.attach.biUnion (fun C ↦ compE (rep C)) = Finset.univ := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_univ, iff_true]
    have hv_mem : (G.edges[e]).1 ∈ G.vertices := by
      have hvm := RotationSystem.vertex_mem hG (e, false)
      rw [Dart.edge_eq_vertices e]; exact hvm
    have hvV : (G.edges[e]).1 ∈ Vset := List.mem_toFinset.mpr hv_mem
    let C : {C // C ∈ comps} := ⟨compV (G.edges[e]).1, Finset.mem_image.mpr ⟨_, hvV, rfl⟩⟩
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hmem : (G.edges[e]).1 ∈ compV (rep C) := by
      rw [hrep_eq C]
      exact Finset.mem_filter.mpr ⟨hvV, RotationCertificate.SameComponent.refl hv_mem⟩
    exact (Finset.mem_filter.mp hmem).2
  have hsum_E : ∑ C ∈ comps.attach, (compE (rep C)).card = G.edges.length := by
    rw [← Finset.card_biUnion hE_disj, hE_cov, Finset.card_univ, Fintype.card_fin]
  -- Case split on number of components (`comps.card = 1` vs `2 ≤ comps.card`)!
  have hcomps_pos : 1 ≤ comps.card := by
    have hVne : Vset.Nonempty := Finset.card_pos.mp (by omega)
    exact (hVne.image compV).card_pos
  rcases eq_or_lt_of_le hcomps_pos with h1 | h2
  · obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp h1.symm
    have hC₀_in : C₀ ∈ comps := hC₀ ▸ Finset.mem_singleton_self C₀
    let C : {C // C ∈ comps} := ⟨C₀, hC₀_in⟩
    have hV_eq : (compV (rep C)).card = G.vertices.length := by
      rw [hrep_eq C]
      calc C.1.card = C₀.card := rfl
        _ = ∑ D ∈ comps, D.card := by rw [hC₀, Finset.sum_singleton]
        _ = G.vertices.length := hsum_V
    have hE_eq : (compE (rep C)).card = G.edges.length := by
      have ha : comps.attach = {C} := by
        ext x; simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
        apply Subtype.ext
        have hx : x.1 ∈ ({C₀} : Finset (Finset ℕ)) := hC₀ ▸ x.2
        exact Finset.mem_singleton.mp hx
      calc (compE (rep C)).card = ∑ D ∈ comps.attach, (compE (rep D)).card := by
            rw [ha, Finset.sum_singleton]
        _ = G.edges.length := hsum_E
    have hb := (hcomp_bound (rep C) (hrep_V C)).2.2 (by omega)
    omega
  · -- `2 ≤ comps.card`: each component has `E_C + 3 ≤ 3 * V_C`, summing gives `E + 6 ≤ 3 * V`!
    have hcomp_3 : ∀ C : {C // C ∈ comps},
        (compE (rep C)).card + 3 ≤ 3 * C.1.card := by
      intro C
      have hb := hcomp_bound (rep C) (hrep_V C)
      rw [hrep_eq C] at hb
      have hpos : 1 ≤ C.1.card := by
        rw [← hrep_eq C]
        exact Finset.card_pos.mpr ⟨rep C, Finset.mem_filter.mpr
          ⟨hrep_V C, RotationCertificate.SameComponent.refl (List.mem_toFinset.mp (hrep_V C))⟩⟩
      rcases (by omega : C.1.card = 1 ∨ C.1.card = 2 ∨ 3 ≤ C.1.card) with h1' | h2' | h3'
      · have := hb.1 h1'; omega
      · have := hb.2.1 h2'; omega
      · have := hb.2.2 h3'; omega
    have hsum_le : ∑ C ∈ comps.attach, ((compE (rep C)).card + 3) ≤
        ∑ C ∈ comps.attach, 3 * C.1.card :=
      Finset.sum_le_sum fun C _ ↦ hcomp_3 C
    rw [Finset.sum_add_distrib, hsum_E, Finset.sum_const, Finset.card_attach, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_attach comps (fun C ↦ C.card), hsum_V] at hsum_le
    omega

/-! ### Part 2: Contact Graph Bound for Pairwise-Disjoint-Interior Convex Sets -/

/-- Half-open segment `[x, y)` from an interior point `x` to a boundary/closure point `y` of a
convex set `K` stays inside `interior K`. -/
private lemma open_segment_subset_interior {K : Set Point} (hK : Convex ℝ K)
    {x y : Point} (hx : x ∈ interior K) (hy : y ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • x + t • y ∈ interior K := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have h1t : 0 < 1 - t := by linarith
  refine mem_interior.mpr ⟨Metric.ball ((1 - t) • x + t • y) ((1 - t) * ε), ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (mul_pos h1t hε)⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let x' := x + (1 - t)⁻¹ • (z - ((1 - t) • x + t • y))
  have hx'_K : x' ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x' - x = (1 - t)⁻¹ • (z - ((1 - t) • x + t • y)) := by simp [x']
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1t]
    have hmul : (1 - t)⁻¹ * ‖z - ((1 - t) • x + t • y)‖ < (1 - t)⁻¹ * ((1 - t) * ε) :=
      mul_lt_mul_of_pos_left hz (inv_pos.mpr h1t)
    rwa [inv_mul_cancel_left₀ h1t.ne'] at hmul))
  have hz_eq : z = (1 - t) • x' + t • y := by
    simp only [x', smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel
  rw [hz_eq]; exact hK hx'_K hy h1t.le ht0 (by ring)

/-- Every point of a convex set `K` with nonempty interior lies in `closure (interior K)`. -/
private lemma subset_closure_interior_of_convex {K : Set Point} (hK : Convex ℝ K)
    (hne : (interior K).Nonempty) : K ⊆ closure (interior K) := by
  obtain ⟨O, hO⟩ := hne
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d := ‖y - O‖ + 1
  let s := min (1 / 2 : ℝ) (ε / (2 * d))
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z := s • O + (1 - s) • y
  refine ⟨z, ?_, ?_⟩
  · have hrew : z = (1 - (1 - s)) • O + (1 - s) • y := by simp [z]
    rw [hrew]; exact open_segment_subset_interior hK hO hy (by linarith) (by linarith)
  · rw [dist_eq_norm]
    have hsub : y - z = s • (y - O) := by ext c; fin_cases c <;> (simp [z]; ring)
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have hle1 : s ≤ ε / (2 * d) := min_le_right _ _
    have hle2 : ‖y - O‖ < d := by dsimp only [d]; linarith
    have hmul : s * d ≤ ε / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * d)).mp hle1; linarith
    nlinarith [norm_nonneg (y - O)]

/-- Two distinct non-interior points of a convex set `K` cannot lie on the same open ray from an
interior point `x ∈ interior K`. -/
private lemma ray_hits_boundary_unique {K : Set Point} (hK : Convex ℝ K)
    {x w₁ w₂ : Point} (hx : x ∈ interior K) (hw1 : w₁ ∈ K) (hw1_not : w₁ ∉ interior K)
    (hw2 : w₂ ∈ K) (hw2_not : w₂ ∉ interior K) {lam : ℝ} (hlam : 0 < lam)
    (hray : w₂ - x = lam • (w₁ - x)) : w₁ = w₂ := by
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · exfalso; apply hw2_not
    have hcomb : w₂ = (1 - lam) • x + lam • w₁ := by
      rw [← sub_eq_zero]
      have h1 : w₂ - ((1 - lam) • x + lam • w₁) = (w₂ - x) - lam • (w₁ - x) := by
        ext c; fin_cases c <;> (simp; ring)
      rw [h1, hray, sub_self]
    rw [hcomb]; exact open_segment_subset_interior hK hx hw1 hlam.le hlt
  · exact eq_of_sub_eq_zero (by
      rw [← sub_sub_sub_cancel_right w₁ w₂ x, show w₁ - x = w₂ - x by simpa using hray.symm,
        sub_self])
  · exfalso; apply hw1_not
    have hcomb : w₁ = (1 - lam⁻¹) • x + lam⁻¹ • w₂ := by
      rw [← sub_eq_zero]
      have h1 : w₁ - ((1 - lam⁻¹) • x + lam⁻¹ • w₂) = (w₁ - x) - lam⁻¹ • (w₂ - x) := by
        ext c; fin_cases c <;> (simp; ring)
      rw [h1, hray, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, sub_self]
    rw [hcomb]
    exact open_segment_subset_interior hK hx hw2 (inv_pos.mpr hlam).le
      ((inv_lt_one_iff₀.mpr (Or.inr hgt)))

/-- **Convex Contact Graph Bound (`≤ 3m - 6`)**:
For any `m ≥ 3` convex sets `C 0, ..., C (m - 1)` in `ℝ²` with nonempty pairwise-disjoint
interiors, any set `E` of pairs `(i, j)` (`i < j`) admitting pairwise-distinct contact points
`w e ∈ C e.1 ∩ C e.2` has cardinality at most `3 * m - 6`. -/
theorem disjoint_interior_convex_contact_bound {m : ℕ} (hm : 3 ≤ m)
    {C : Fin m → Set Point}
    (hconv : ∀ i, Convex ℝ (C i)) (hne : ∀ i, (interior (C i)).Nonempty)
    (hdisj : Pairwise fun i j : Fin m ↦ Disjoint (interior (C i)) (interior (C j)))
    {E : Finset (Fin m × Fin m)} (hlt : ∀ e ∈ E, e.1 < e.2)
    {w : Fin m × Fin m → Point} (hw_mem : ∀ e ∈ E, w e ∈ C e.1 ∩ C e.2)
    (hw_inj : Set.InjOn w (E : Set (Fin m × Fin m))) :
    E.card ≤ 3 * m - 6 := by
  classical
  choose ctr hctr using hne
  -- Contact points `w e` cannot lie in `interior (C k)` for ANY `k : Fin m`!
  have hw_not_int : ∀ e ∈ E, ∀ k : Fin m, w e ∉ interior (C k) := by
    intro e he k hmem
    have hne_pair : e.1 ≠ e.2 := (hlt e he).ne
    have hother : ∃ j : Fin m, j ≠ k ∧ w e ∈ C j := by
      by_cases h1 : e.1 = k
      · exact ⟨e.2, h1 ▸ hne_pair.symm, (hw_mem e he).2⟩
      · exact ⟨e.1, h1, (hw_mem e he).1⟩
    obtain ⟨j, hjk, hwj⟩ := hother
    have hcl : w e ∈ closure (interior (C j)) :=
      subset_closure_interior_of_convex (hconv j) ⟨ctr j, hctr j⟩ hwj
    obtain ⟨z, hzk, hzj⟩ := mem_closure_iff.mp hcl (interior (C k)) isOpen_interior hmem
    exact Set.disjoint_left.mp (hdisj hjk) hzj hzk
  -- Build listed graph `G` with vertices `[0, ..., m - 1]` and edges `Elist`.
  let Elist : List (Fin m × Fin m) := E.toList
  have hElist_nodup : Elist.Nodup := Finset.nodup_toList E
  have hElist_len : Elist.length = E.card := Finset.length_toList E
  let G : Cslib.Complexity.Graph :=
    ⟨List.range m, Elist.map fun e ↦ (e.1.val, e.2.val)⟩
  have hG_vlen : G.vertices.length = m := List.length_range
  have hG_elen : G.edges.length = E.card := by simp [G, hElist_len]
  have hG_nodup : G.vertices.Nodup := List.nodup_range
  have hG_inc : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := by
    intro v hv
    simp only [G, Graph.incidenceVertices, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_range] at hv ⊢
    rcases hv with ⟨_, ⟨e, _, rfl⟩, rfl | rfl⟩
    · exact e.1.isLt
    · exact e.2.isLt
  have hG_loopless : ∀ e ∈ G.edges, e.1 ≠ e.2 := by
    intro e he
    simp only [G, List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩
    exact Fin.val_ne_of_ne (hlt p (Finset.mem_toList.mp hp)).ne
  have hG_simple : ∀ i j : Fin G.edges.length, i ≠ j →
      ¬ (G.edges[i] = G.edges[j] ∨ (G.edges[i].1 = G.edges[j].2 ∧
        G.edges[i].2 = G.edges[j].1)) := by
    intro i j hij hbad
    have hi : i.val < Elist.length := by simpa [G] using i.isLt
    have hj : j.val < Elist.length := by simpa [G] using j.isLt
    have hgi : G.edges[i] = (Elist[i.val].1.val, Elist[i.val].2.val) := by simp [G]
    have hgj : G.edges[j] = (Elist[j.val].1.val, Elist[j.val].2.val) := by simp [G]
    rw [hgi, hgj] at hbad
    rcases hbad with heq | ⟨h1, h2⟩
    · have hp_eq : Elist[i.val] = Elist[j.val] :=
        Prod.ext (Fin.ext (congr_arg Prod.fst heq)) (Fin.ext (congr_arg Prod.snd heq))
      have hfin : (⟨i.val, hi⟩ : Fin Elist.length) = ⟨j.val, hj⟩ :=
        List.nodup_iff_injective_getElem.mp hElist_nodup hp_eq
      exact hij (Fin.ext (congr_arg (Fin.val (n := Elist.length)) hfin))
    · have hlti := hlt Elist[i.val] (Finset.mem_toList.mp (List.getElem_mem hi))
      have hltj := hlt Elist[j.val] (Finset.mem_toList.mp (List.getElem_mem hj))
      have : Elist[i.val].1.val < Elist[i.val].2.val := hlti
      have : Elist[j.val].1.val < Elist[j.val].2.val := hltj
      omega
  -- `toComplex` affine preservation!
  have htc_lineMap : ∀ (a b : Point) (t : ℝ),
      AffineMap.lineMap (toComplex a) (toComplex b) t = toComplex ((1 - t) • a + t • b) := by
    intro a b t
    apply Complex.ext
    · simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        toComplex_re, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · simp only [AffineMap.lineMap_apply_module, Complex.add_im, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        toComplex_im, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have htc_inj : Function.Injective toComplex := fun x y h ↦ by
    ext c; fin_cases c
    · have := congr_arg Complex.re h; simpa using this
    · have := congr_arg Complex.im h; simpa using this
  -- Construct 2-segment `PolygonalDrawing G`!
  let edgeAt (e : Fin G.edges.length) : Fin m × Fin m := Elist[e.val]'(by simpa [G] using e.isLt)
  have hedgeAt_mem : ∀ e : Fin G.edges.length, edgeAt e ∈ E := fun e ↦
    Finset.mem_toList.mp (List.getElem_mem (show e.val < Elist.length by simpa [G] using e.isLt))
  let vPt (v : ℕ) : Point := if hv : v < m then ctr ⟨v, hv⟩ else 0
  let mkRoute (e : Fin G.edges.length) : Route :=
    { bends := 1
      point := ![toComplex (ctr (edgeAt e).1), toComplex (w (edgeAt e)),
        toComplex (ctr (edgeAt e).2)] }
  have hD_end : ∀ (e : Fin G.edges.length) (b : Bool),
      (mkRoute e).endpoint b = toComplex (vPt (Dart.vertex (G := G) (e, b))) := by
    intro e b
    have hge : G.edges[e] = ((edgeAt e).1.val, (edgeAt e).2.val) := by simp [G, edgeAt]
    have hev := Dart.edge_eq_vertices e
    rw [hge] at hev
    cases b
    · have hv : Dart.vertex (G := G) (e, false) = (edgeAt e).1.val := (congr_arg Prod.fst hev).symm
      rw [hv]; simp [mkRoute, Route.endpoint, Route.start, vPt, (edgeAt e).1.isLt]
    · have hv : Dart.vertex (G := G) (e, true) = (edgeAt e).2.val := (congr_arg Prod.snd hev).symm
      rw [hv]; simp [mkRoute, Route.endpoint, Route.finish, Route.segments, vPt, (edgeAt e).2.isLt]
  let D : PolygonalDrawing G :=
    { vertex := fun v ↦ toComplex (vPt v)
      route := mkRoute
      endpoint_eq := hD_end }
  -- Helper: evaluate `mkRoute e` at segment `i : Fin 2` and parameter `t ∈ [0, 1]`.
  let segPt (e : Fin G.edges.length) (i : Fin 2) (t : ℝ) : Point :=
    if i.val = 0 then (1 - t) • ctr (edgeAt e).1 + t • w (edgeAt e)
    else (1 - t) • w (edgeAt e) + t • ctr (edgeAt e).2
  have heval_eq : ∀ (e : Fin G.edges.length) (i : Fin (D.route e).segments) (t : ℝ),
      (D.route e).eval i t = toComplex (segPt e i t) := by
    intro e i t
    fin_cases i
    · change AffineMap.lineMap (toComplex (ctr (edgeAt e).1)) (toComplex (w (edgeAt e))) t =
        toComplex ((1 - t) • ctr (edgeAt e).1 + t • w (edgeAt e))
      exact htc_lineMap _ _ _
    · change AffineMap.lineMap (toComplex (w (edgeAt e))) (toComplex (ctr (edgeAt e).2)) t =
        toComplex ((1 - t) • w (edgeAt e) + t • ctr (edgeAt e).2)
      exact htc_lineMap _ _ _
  -- Where does `segPt e i t` live (`interior (C ...)` vs `w (edgeAt e)`)?
  have hsegPt_loc : ∀ (e : Fin G.edges.length) (i : Fin 2) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      (i.val = 0 ∧ t < 1 → segPt e i t ∈ interior (C (edgeAt e).1)) ∧
      (i.val = 1 ∧ 0 < t → segPt e i t ∈ interior (C (edgeAt e).2)) ∧
      ((i.val = 0 ∧ t = 1) ∨ (i.val = 1 ∧ t = 0) → segPt e i t = w (edgeAt e)) := by
    intro e i t ht
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hi0, ht1⟩
      simp only [segPt, hi0, ↓reduceIte]
      exact open_segment_subset_interior (hconv _) (hctr _) (hw_mem _ (hedgeAt_mem e)).1 ht.1 ht1
    · rintro ⟨hi1, ht0⟩
      simp only [segPt, hi1, one_ne_zero, ↓reduceIte]
      have hrew : (1 - t) • w (edgeAt e) + t • ctr (edgeAt e).2 =
          (1 - (1 - t)) • ctr (edgeAt e).2 + (1 - t) • w (edgeAt e) := by
        ext c; fin_cases c <;> (simp; ring)
      rw [hrew]
      exact open_segment_subset_interior (hconv _) (hctr _) (hw_mem _ (hedgeAt_mem e)).2
        (by linarith [ht.2]) (by linarith)
    · rintro (⟨hi0, rfl⟩ | ⟨hi1, rfl⟩)
      · simp only [segPt, hi0, ↓reduceIte]; simp
      · simp only [segPt, hi1, one_ne_zero, ↓reduceIte]; simp
  have hctr_ne_w : ∀ e : Fin G.edges.length,
      ctr (edgeAt e).1 ≠ w (edgeAt e) ∧ ctr (edgeAt e).2 ≠ w (edgeAt e) := fun e ↦
    ⟨fun h ↦ hw_not_int _ (hedgeAt_mem e) (edgeAt e).1 (h ▸ hctr _),
     fun h ↦ hw_not_int _ (hedgeAt_mem e) (edgeAt e).2 (h ▸ hctr _)⟩
  -- Verify `D.IsEmbedding`!
  have hD_emb : D.IsEmbedding := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- 1. `vertices_injective`
      intro u hu v hv heq
      have hum : u < m := List.mem_range.mp hu
      have hvm : v < m := List.mem_range.mp hv
      have hpt := htc_inj heq
      simp only [vPt, hum, hvm, ↓reduceDIte] at hpt
      by_contra hne
      have hfin : (⟨u, hum⟩ : Fin m) ≠ ⟨v, hvm⟩ := fun h ↦ hne (congr_arg Fin.val h)
      exact Set.disjoint_left.mp (hdisj hfin) (hctr ⟨u, hum⟩) (hpt ▸ hctr ⟨v, hvm⟩)
    · -- 2. `simple`
      intro e i j s t hs ht heq
      rw [heval_eq, heval_eq] at heq
      have hpt := htc_inj heq
      left
      fin_cases i <;> fin_cases j
      · -- Both segment 0 (`[c_1, w]`)
        simp only [segPt, ↓reduceIte] at hpt
        have hdiff : (s - t) • (w (edgeAt e) - ctr (edgeAt e).1) = 0 := by
          have h1 : ((1 - s) • ctr (edgeAt e).1 + s • w (edgeAt e)) -
              ((1 - t) • ctr (edgeAt e).1 + t • w (edgeAt e)) =
              (s - t) • (w (edgeAt e) - ctr (edgeAt e).1) := by ext c; fin_cases c <;> (simp; ring)
          rw [← h1, hpt, sub_self]
        rcases smul_eq_zero.mp hdiff with h1 | h2
        · simp [Route.position]; linarith
        · exact absurd (sub_eq_zero.mp h2).symm (hctr_ne_w e).1
      · -- Segment 0 vs Segment 1: can only meet at `s = 1, t = 0` (`position = 1`)!
        have hs1 : s = 1 := by
          by_contra hne1
          have hlt1 : s < 1 := lt_of_le_of_ne hs.2 hne1
          have hmem1 := (hsegPt_loc e 0 hs).1 ⟨rfl, hlt1⟩
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · have h2 := (hsegPt_loc e 1 ht).2.2 (Or.inr ⟨rfl, rfl⟩)
            exact hw_not_int _ (hedgeAt_mem e) (edgeAt e).1 (h2 ▸ hpt ▸ hmem1)
          · have hmem2 := (hsegPt_loc e 1 ht).2.1 ⟨rfl, ht0⟩
            exact Set.disjoint_left.mp (hdisj (hlt _ (hedgeAt_mem e)).ne) hmem1 (hpt ▸ hmem2)
        have ht0 : t = 0 := by
          by_contra hne0
          have hgt0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne0)
          have hmem2 := (hsegPt_loc e 1 ht).2.1 ⟨rfl, hgt0⟩
          have h1 := (hsegPt_loc e 0 hs).2.2 (Or.inl ⟨rfl, hs1⟩)
          exact hw_not_int _ (hedgeAt_mem e) (edgeAt e).2 (h1 ▸ hpt.symm ▸ hmem2)
        simp [Route.position, D, mkRoute, hs1, ht0]
      · -- Segment 1 vs Segment 0: symmetric!
        have ht1 : t = 1 := by
          by_contra hne1
          have hlt1 : t < 1 := lt_of_le_of_ne ht.2 hne1
          have hmem1 := (hsegPt_loc e 0 ht).1 ⟨rfl, hlt1⟩
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · have h2 := (hsegPt_loc e 1 hs).2.2 (Or.inr ⟨rfl, rfl⟩)
            exact hw_not_int _ (hedgeAt_mem e) (edgeAt e).1 (h2 ▸ hpt.symm ▸ hmem1)
          · have hmem2 := (hsegPt_loc e 1 hs).2.1 ⟨rfl, hs0⟩
            exact Set.disjoint_left.mp (hdisj (hlt _ (hedgeAt_mem e)).ne) hmem1 (hpt.symm ▸ hmem2)
        have hs0 : s = 0 := by
          by_contra hne0
          have hgt0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne0)
          have hmem2 := (hsegPt_loc e 1 hs).2.1 ⟨rfl, hgt0⟩
          have h1 := (hsegPt_loc e 0 ht).2.2 (Or.inl ⟨rfl, ht1⟩)
          exact hw_not_int _ (hedgeAt_mem e) (edgeAt e).2 (h1 ▸ hpt ▸ hmem2)
        simp [Route.position, D, mkRoute, hs0, ht1]
      · -- Both segment 1 (`[w, c_2]`)
        simp only [segPt, D, mkRoute, one_ne_zero, ↓reduceIte] at hpt
        have hdiff : (s - t) • (ctr (edgeAt e).2 - w (edgeAt e)) = 0 := by
          have h1 : ((1 - s) • w (edgeAt e) + s • ctr (edgeAt e).2) -
              ((1 - t) • w (edgeAt e) + t • ctr (edgeAt e).2) =
              (s - t) • (ctr (edgeAt e).2 - w (edgeAt e)) := by ext c; fin_cases c <;> (simp; ring)
          rw [← h1, hpt, sub_self]
        rcases smul_eq_zero.mp hdiff with h1 | h2
        · simp [Route.position]; linarith
        · exact absurd (sub_eq_zero.mp h2) (hctr_ne_w e).2
    · -- 3. `vertex_contacts`
      intro e i t ht v hv heq
      have hvm : v < m := List.mem_range.mp hv
      rw [heval_eq] at heq
      have hpt := htc_inj heq
      simp only [vPt, hvm, ↓reduceDIte] at hpt
      have hge : G.edges[e] = ((edgeAt e).1.val, (edgeAt e).2.val) := by simp [G, edgeAt]
      have hev := Dart.edge_eq_vertices e; rw [hge] at hev
      fin_cases i
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · have hw := (hsegPt_loc e 0 ht).2.2 (Or.inl ⟨rfl, rfl⟩)
          exact absurd (hw ▸ hpt ▸ hctr ⟨v, hvm⟩) (hw_not_int _ (hedgeAt_mem e) ⟨v, hvm⟩)
        · have hmem := (hsegPt_loc e 0 ht).1 ⟨rfl, ht1⟩
          have hveq : (⟨v, hvm⟩ : Fin m) = (edgeAt e).1 := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj hne) (hctr _) (hpt ▸ hmem)
          have ht0 : t = 0 := by
            simp only [segPt, ↓reduceIte] at hpt
            rw [hveq] at hpt
            have hdiff : t • (w (edgeAt e) - ctr (edgeAt e).1) = 0 := by
              have h1 : ((1 - t) • ctr (edgeAt e).1 + t • w (edgeAt e)) - ctr (edgeAt e).1 =
                  t • (w (edgeAt e) - ctr (edgeAt e).1) := by ext c; fin_cases c <;> (simp; ring)
              rw [← h1, hpt, sub_self]
            rcases smul_eq_zero.mp hdiff with h1 | h2
            · exact h1
            · exact absurd (sub_eq_zero.mp h2).symm (hctr_ne_w e).1
          refine ⟨false, ?_, ?_⟩
          · simp [Route.AtEnd, Route.position, ht0]
          · have hv' : v = (edgeAt e).1.val := congr_arg Fin.val hveq
            rw [hv']; exact (congr_arg Prod.fst hev).symm
      · rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · have hw := (hsegPt_loc e 1 ht).2.2 (Or.inr ⟨rfl, rfl⟩)
          exact absurd (hw ▸ hpt ▸ hctr ⟨v, hvm⟩) (hw_not_int _ (hedgeAt_mem e) ⟨v, hvm⟩)
        · have hmem := (hsegPt_loc e 1 ht).2.1 ⟨rfl, ht0⟩
          have hveq : (⟨v, hvm⟩ : Fin m) = (edgeAt e).2 := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj hne) (hctr _) (hpt ▸ hmem)
          have ht1 : t = 1 := by
            simp only [segPt, D, mkRoute, one_ne_zero, ↓reduceIte] at hpt
            rw [hveq] at hpt
            have hdiff : (1 - t) • (w (edgeAt e) - ctr (edgeAt e).2) = 0 := by
              have h1 : ((1 - t) • w (edgeAt e) + t • ctr (edgeAt e).2) - ctr (edgeAt e).2 =
                  (1 - t) • (w (edgeAt e) - ctr (edgeAt e).2) := by
                ext c; fin_cases c <;> (simp; ring)
              rw [← h1, hpt, sub_self]
            rcases smul_eq_zero.mp hdiff with h1 | h2
            · linarith
            · exact absurd (sub_eq_zero.mp h2).symm (hctr_ne_w e).2
          refine ⟨true, ?_, ?_⟩
          · simp [Route.AtEnd, Route.position, Route.segments, D, mkRoute, ht1]; norm_num
          · have hv' : v = (edgeAt e).2.val := congr_arg Fin.val hveq
            rw [hv']; exact (congr_arg Prod.snd hev).symm
    · -- 4. `edge_contacts`
      intro e f hef i j s t hs ht heq
      rw [heval_eq, heval_eq] at heq
      have hpt := htc_inj heq
      have hwef : w (edgeAt e) ≠ w (edgeAt f) := fun hw ↦ by
        have hp_eq := hw_inj (hedgeAt_mem e) (hedgeAt_mem f) hw
        have hi : e.val < Elist.length := by simpa [G] using e.isLt
        have hj : f.val < Elist.length := by simpa [G] using f.isLt
        have hfin : (⟨e.val, hi⟩ : Fin Elist.length) = ⟨f.val, hj⟩ :=
          List.nodup_iff_injective_getElem.mp hElist_nodup hp_eq
        exact hef (Fin.ext (congr_arg (Fin.val (n := Elist.length)) hfin))
      -- Helper: if two open segments from the same center `ctr k` to distinct boundary points
      -- `w (edgeAt e)` and `w (edgeAt f)` intersect at parameter `s, t`, both must be at `ctr k`!
      have hsame_ctr : ∀ {k : Fin m} {a b : ℝ},
          a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
          w (edgeAt e) ∈ C k → w (edgeAt f) ∈ C k →
          (1 - a) • ctr k + a • w (edgeAt e) = (1 - b) • ctr k + b • w (edgeAt f) →
          a = 0 ∧ b = 0 := by
        intro k a b ha hb hwe hwf hEq
        have hsub : a • (w (edgeAt e) - ctr k) = b • (w (edgeAt f) - ctr k) := by
          ext c; fin_cases c
          · have h0 := congr_arg (fun p : Point ↦ p 0) hEq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
            change a * (w (edgeAt e) 0 - ctr k 0) = b * (w (edgeAt f) 0 - ctr k 0)
            linear_combination h0
          · have h1 := congr_arg (fun p : Point ↦ p 1) hEq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
            change a * (w (edgeAt e) 1 - ctr k 1) = b * (w (edgeAt f) 1 - ctr k 1)
            linear_combination h1
        by_cases ha0 : a = 0
        · refine ⟨ha0, ?_⟩
          rw [ha0, zero_smul] at hsub
          rcases smul_eq_zero.mp hsub.symm with h1 | h2
          · exact h1
          · exact absurd (sub_eq_zero.mp h2 ▸ hctr k) (hw_not_int _ (hedgeAt_mem f) k)
        · by_cases hb0 : b = 0
          · rw [hb0, zero_smul] at hsub
            rcases smul_eq_zero.mp hsub with h1 | h2
            · exact absurd h1 ha0
            · exact absurd (sub_eq_zero.mp h2 ▸ hctr k) (hw_not_int _ (hedgeAt_mem e) k)
          · exfalso
            have hap : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
            have hbp : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
            have hray : w (edgeAt f) - ctr k = (a / b) • (w (edgeAt e) - ctr k) := by
              have hsc := congr_arg (b⁻¹ • ·) hsub.symm
              rw [smul_smul, inv_mul_cancel₀ hbp.ne', one_smul, smul_smul,
                mul_comm, ← div_eq_mul_inv] at hsc
              exact hsc
            exact hwef (ray_hits_boundary_unique (hconv k) (hctr k)
              hwe (hw_not_int _ (hedgeAt_mem e) k) hwf (hw_not_int _ (hedgeAt_mem f) k)
              (div_pos hap hbp) hray)
      have hge := Dart.edge_eq_vertices e
      have hgf := Dart.edge_eq_vertices f
      have hge' : G.edges[e] = ((edgeAt e).1.val, (edgeAt e).2.val) := by simp [G, edgeAt]
      have hgf' : G.edges[f] = ((edgeAt f).1.val, (edgeAt f).2.val) := by simp [G, edgeAt]
      rw [hge'] at hge; rw [hgf'] at hgf
      have hge0 : Dart.vertex (G := G) (e, false) = (edgeAt e).1.val :=
        (congr_arg Prod.fst hge).symm
      have hge1 : Dart.vertex (G := G) (e, true) = (edgeAt e).2.val := (congr_arg Prod.snd hge).symm
      have hgf0 : Dart.vertex (G := G) (f, false) = (edgeAt f).1.val :=
        (congr_arg Prod.fst hgf).symm
      have hgf1 : Dart.vertex (G := G) (f, true) = (edgeAt f).2.val := (congr_arg Prod.snd hgf).symm
      fin_cases i <;> fin_cases j
      · -- `i = 0, j = 0`: `[c_{e.1}, w_e]` meets `[c_{f.1}, w_f]`
        rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · have hew := (hsegPt_loc e 0 hs).2.2 (Or.inl ⟨rfl, rfl⟩)
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · exact absurd (hew.symm.trans (hpt.trans ((hsegPt_loc f 0 ht).2.2 (Or.inl ⟨rfl, rfl⟩))))
              hwef
          · exact absurd (hew ▸ hpt ▸ (hsegPt_loc f 0 ht).1 ⟨rfl, ht1⟩)
              (hw_not_int _ (hedgeAt_mem e) (edgeAt f).1)
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · exact absurd ((hsegPt_loc f 0 ht).2.2 (Or.inl ⟨rfl, rfl⟩) ▸ hpt.symm ▸
              (hsegPt_loc e 0 hs).1 ⟨rfl, hs1⟩) (hw_not_int _ (hedgeAt_mem f) (edgeAt e).1)
          · have hk : (edgeAt e).1 = (edgeAt f).1 := by
              by_contra hne
              exact Set.disjoint_left.mp (hdisj hne) ((hsegPt_loc e 0 hs).1 ⟨rfl, hs1⟩)
                (hpt ▸ (hsegPt_loc f 0 ht).1 ⟨rfl, ht1⟩)
            simp only [segPt, ↓reduceIte] at hpt
            have hst := hsame_ctr (k := (edgeAt e).1) hs ht (hw_mem _ (hedgeAt_mem e)).1
              (hk ▸ (hw_mem _ (hedgeAt_mem f)).1) (hk ▸ hpt)
            refine ⟨false, false, by simp [Route.AtEnd, Route.position, hst.1],
              by simp [Route.AtEnd, Route.position, hst.2], ?_⟩
            rw [hge0, hgf0, hk]
      · -- `i = 0, j = 1`: `[c_{e.1}, w_e]` meets `[w_f, c_{f.2}]`
        rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · have hew := (hsegPt_loc e 0 hs).2.2 (Or.inl ⟨rfl, rfl⟩)
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact absurd (hew.symm.trans (hpt.trans ((hsegPt_loc f 1 ht).2.2 (Or.inr ⟨rfl, rfl⟩))))
              hwef
          · exact absurd (hew ▸ hpt ▸ (hsegPt_loc f 1 ht).2.1 ⟨rfl, ht0⟩)
              (hw_not_int _ (hedgeAt_mem e) (edgeAt f).2)
        · rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact absurd ((hsegPt_loc f 1 ht).2.2 (Or.inr ⟨rfl, rfl⟩) ▸ hpt.symm ▸
              (hsegPt_loc e 0 hs).1 ⟨rfl, hs1⟩) (hw_not_int _ (hedgeAt_mem f) (edgeAt e).1)
          · have hk : (edgeAt e).1 = (edgeAt f).2 := by
              by_contra hne
              exact Set.disjoint_left.mp (hdisj hne) ((hsegPt_loc e 0 hs).1 ⟨rfl, hs1⟩)
                (hpt ▸ (hsegPt_loc f 1 ht).2.1 ⟨rfl, ht0⟩)
            simp only [segPt, D, mkRoute, one_ne_zero, ↓reduceIte] at hpt
            have hpt' : (1 - s) • ctr (edgeAt e).1 + s • w (edgeAt e) =
                (1 - (1 - t)) • ctr (edgeAt e).1 + (1 - t) • w (edgeAt f) := by
              rw [hpt, ← hk]; ext c; fin_cases c <;> (simp; ring)
            have hst := hsame_ctr (k := (edgeAt e).1) hs ⟨by linarith [ht.2], by linarith [ht.1]⟩
              (hw_mem _ (hedgeAt_mem e)).1 (hk ▸ (hw_mem _ (hedgeAt_mem f)).2) hpt'
            refine ⟨false, true, by simp [Route.AtEnd, Route.position, hst.1], ?_, ?_⟩
            · simp [Route.AtEnd, Route.position, Route.segments, D, mkRoute]; linarith [hst.2]
            · rw [hge0, hgf1, hk]
      · -- `i = 1, j = 0`: `[w_e, c_{e.2}]` meets `[c_{f.1}, w_f]`
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · have hew := (hsegPt_loc e 1 hs).2.2 (Or.inr ⟨rfl, rfl⟩)
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · exact absurd (hew.symm.trans (hpt.trans ((hsegPt_loc f 0 ht).2.2 (Or.inl ⟨rfl, rfl⟩))))
              hwef
          · exact absurd (hew ▸ hpt ▸ (hsegPt_loc f 0 ht).1 ⟨rfl, ht1⟩)
              (hw_not_int _ (hedgeAt_mem e) (edgeAt f).1)
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · exact absurd ((hsegPt_loc f 0 ht).2.2 (Or.inl ⟨rfl, rfl⟩) ▸ hpt.symm ▸
              (hsegPt_loc e 1 hs).2.1 ⟨rfl, hs0⟩) (hw_not_int _ (hedgeAt_mem f) (edgeAt e).2)
          · have hk : (edgeAt e).2 = (edgeAt f).1 := by
              by_contra hne
              exact Set.disjoint_left.mp (hdisj hne) ((hsegPt_loc e 1 hs).2.1 ⟨rfl, hs0⟩)
                (hpt ▸ (hsegPt_loc f 0 ht).1 ⟨rfl, ht1⟩)
            simp only [segPt, D, mkRoute, one_ne_zero, ↓reduceIte] at hpt
            have hpt' : (1 - (1 - s)) • ctr (edgeAt e).2 + (1 - s) • w (edgeAt e) =
                (1 - t) • ctr (edgeAt e).2 + t • w (edgeAt f) := by
              rw [← hk] at hpt; rw [← hpt]; ext c; fin_cases c <;> (simp; ring)
            have hst := hsame_ctr (k := (edgeAt e).2) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ht
              (hw_mem _ (hedgeAt_mem e)).2 (hk ▸ (hw_mem _ (hedgeAt_mem f)).1) hpt'
            refine ⟨true, false, ?_, by simp [Route.AtEnd, Route.position, hst.2], ?_⟩
            · simp [Route.AtEnd, Route.position, Route.segments, D, mkRoute]; linarith [hst.1]
            · rw [hge1, hgf0, hk]
      · -- `i = 1, j = 1`: `[w_e, c_{e.2}]` meets `[w_f, c_{f.2}]`
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · have hew := (hsegPt_loc e 1 hs).2.2 (Or.inr ⟨rfl, rfl⟩)
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact absurd (hew.symm.trans (hpt.trans ((hsegPt_loc f 1 ht).2.2 (Or.inr ⟨rfl, rfl⟩))))
              hwef
          · exact absurd (hew ▸ hpt ▸ (hsegPt_loc f 1 ht).2.1 ⟨rfl, ht0⟩)
              (hw_not_int _ (hedgeAt_mem e) (edgeAt f).2)
        · rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact absurd ((hsegPt_loc f 1 ht).2.2 (Or.inr ⟨rfl, rfl⟩) ▸ hpt.symm ▸
              (hsegPt_loc e 1 hs).2.1 ⟨rfl, hs0⟩) (hw_not_int _ (hedgeAt_mem f) (edgeAt e).2)
          · have hk : (edgeAt e).2 = (edgeAt f).2 := by
              by_contra hne
              exact Set.disjoint_left.mp (hdisj hne) ((hsegPt_loc e 1 hs).2.1 ⟨rfl, hs0⟩)
                (hpt ▸ (hsegPt_loc f 1 ht).2.1 ⟨rfl, ht0⟩)
            simp only [segPt, D, mkRoute, one_ne_zero, ↓reduceIte] at hpt
            have hpt' : (1 - (1 - s)) • ctr (edgeAt e).2 + (1 - s) • w (edgeAt e) =
                (1 - (1 - t)) • ctr (edgeAt e).2 + (1 - t) • w (edgeAt f) := by
              rw [← hk] at hpt
              have h1 : (1 - (1 - s)) • ctr (edgeAt e).2 + (1 - s) • w (edgeAt e) =
                  (1 - s) • w (edgeAt e) + s • ctr (edgeAt e).2 := by
                ext c; fin_cases c <;> (simp; ring)
              have h2 : (1 - (1 - t)) • ctr (edgeAt e).2 + (1 - t) • w (edgeAt f) =
                  (1 - t) • w (edgeAt f) + t • ctr (edgeAt e).2 := by
                ext c; fin_cases c <;> (simp; ring)
              rw [h1, h2, hpt]
            have hst := hsame_ctr (k := (edgeAt e).2)
              ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩
              (hw_mem _ (hedgeAt_mem e)).2 (hk ▸ (hw_mem _ (hedgeAt_mem f)).2) hpt'
            refine ⟨true, true, ?_, ?_, ?_⟩
            · simp [Route.AtEnd, Route.position, Route.segments, D, mkRoute]; linarith [hst.1]
            · simp [Route.AtEnd, Route.position, Route.segments, D, mkRoute]; linarith [hst.2]
            · rw [hge1, hgf1, hk]
  have hbd := planar_simple_edge_bound G hG_nodup (by omega) hG_inc hG_loopless hG_simple ⟨D,
    hD_emb⟩
  omega

end Papers.arxiv_2402_13340
