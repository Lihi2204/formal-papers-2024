module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagdeep Singh, Vaidy Sivaraman,
   "Edge-apexing in hereditary classes of graphs", arXiv:2403.09456,
   https://arxiv.org/abs/2403.09456, DOI: https://doi.org/10.1016/j.disc.2024.114234. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09456.CographApex

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Eight-Vertex Obstructions Containing Two Vertex-Disjoint $P_4$'s

Formalization of the three eight-vertex minimal forbidden induced subgraphs of Figure
`\ref{cograph_8_3}` and Proposition `\ref{8_vtx}` (together with Sublemmas 1–5) from Jagdeep Singh
and Vaidy Sivaraman, *Edge-apexing in hereditary classes of graphs* (`arXiv:2403.09456`).

## Main declarations

- **Eight-vertex witnesses (`Figure \ref{cograph_8_3}`)**: `figEightA`, `figEightB`, `figEightC`,
  `figEightA_adj`, `figEightB_adj`, `figEightC_adj`, `figEightA_iso_sum`, `figEightC_iso_join`,
  `isForbiddenInducedSubgraph_figEightA`, `isForbiddenInducedSubgraph_figEightB`,
  `isForbiddenInducedSubgraph_figEightC`, `isEmpty_iso_figEightA_figEightB`,
  `isEmpty_iso_figEightA_figEightC`, `isEmpty_iso_figEightB_figEightC`.
- **Small non-edge-apex obstructions**: `c5PlusEdgeGraph`, `not_isEdgeApexCograph_c5PlusEdge`,
  `k3CoronaK2Graph`, `not_isEdgeApexCograph_k3CoronaK2`.
- **Classification of 8-vertex obstructions with two disjoint `P₄`s (`Proposition \ref{8_vtx}`)**:
  `adj_all_of_adj_endpoint`, `adj_mid_of_adj_all`, `exists_deg_one_endpoint_of_no_corner_adj`,
  `other_endpoint_leaf_of_leaf`, `adj_mid_of_adj_mid_in_q`, `iso_figEight_of_disjoint_p4`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09456`):
- Figure `\ref{cograph_8_3}` (lines 531–548): `figEightA` (`(a)`), `figEightB` (`(b)`),
  `figEightC` (`(c)`).
- `\label{sublemma1}` (line 272): `adj_all_of_adj_endpoint`.
- `\label{sublemma2}` (line 283): `adj_mid_of_adj_all`.
- `\label{sublemma3}` (line 295): `exists_deg_one_endpoint_of_no_corner_adj`.
- `\label{sublemma4}` (line 306): `other_endpoint_leaf_of_leaf`.
- `\label{sublemma5}` (line 316): `adj_mid_of_adj_mid_in_q`.
- `\label{8_vtx}` (line 264): `iso_figEight_of_disjoint_p4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09456

open SimpleGraph

/-! ### 1. The Three Eight-Vertex Graphs of Figure `\ref{cograph_8_3}` -/

section FigEightGraphs

/-- First eight-vertex graph of Figure `\ref{cograph_8_3}`(a): two disjoint `P₄`s on
`{0, 1, 2, 3}` and `{4, 5, 6, 7}`. -/
def figEightA : SimpleGraph (Fin 8) where
  Adj i j :=
    ((i.1 < 4 ∧ j.1 < 4) ∨ (4 ≤ i.1 ∧ 4 ≤ j.1)) ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.imp And.symm And.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ by omega⟩

theorem figEightA_def : figEightA.Adj = fun i j : Fin 8 ↦
    ((i.1 < 4 ∧ j.1 < 4) ∨ (4 ≤ i.1 ∧ 4 ≤ j.1)) ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by rfl

@[simp, grind =] theorem figEightA_adj (i j : Fin 8) : figEightA.Adj i j ↔
    ((i.1 < 4 ∧ j.1 < 4) ∨ (4 ≤ i.1 ∧ 4 ≤ j.1)) ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by rfl

/-- Second eight-vertex graph of Figure `\ref{cograph_8_3}`(b): two disjoint `P₄`s on
`{0, 1, 2, 3}` and `{4, 5, 6, 7}` together with all edges `{1, 2} × {4, 5, 6, 7}`. -/
def figEightB : SimpleGraph (Fin 8) where
  Adj i j :=
    (((i.1 < 4 ∧ j.1 < 4) ∨ (4 ≤ i.1 ∧ 4 ≤ j.1)) ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      ((i.1 = 1 ∨ i.1 = 2) ∧ 4 ≤ j.1) ∨ ((j.1 = 1 ∨ j.1 = 2) ∧ 4 ≤ i.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.imp And.symm And.symm, h2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

theorem figEightB_def : figEightB.Adj = fun i j : Fin 8 ↦
    (((i.1 < 4 ∧ j.1 < 4) ∨ (4 ≤ i.1 ∧ 4 ≤ j.1)) ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      ((i.1 = 1 ∨ i.1 = 2) ∧ 4 ≤ j.1) ∨ ((j.1 = 1 ∨ j.1 = 2) ∧ 4 ≤ i.1) := by rfl

@[simp, grind =] theorem figEightB_adj (i j : Fin 8) : figEightB.Adj i j ↔
    (((i.1 < 4 ∧ j.1 < 4) ∨ (4 ≤ i.1 ∧ 4 ≤ j.1)) ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      ((i.1 = 1 ∨ i.1 = 2) ∧ 4 ≤ j.1) ∨ ((j.1 = 1 ∨ j.1 = 2) ∧ 4 ≤ i.1) := by rfl

/-- Third eight-vertex graph of Figure `\ref{cograph_8_3}`(c): the complete join of two `P₄`s on
`{0, 1, 2, 3}` and `{4, 5, 6, 7}`. -/
def figEightC : SimpleGraph (Fin 8) where
  Adj i j :=
    (((i.1 < 4 ∧ j.1 < 4) ∨ (4 ≤ i.1 ∧ 4 ≤ j.1)) ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (i.1 < 4 ∧ 4 ≤ j.1) ∨ (j.1 < 4 ∧ 4 ≤ i.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.imp And.symm And.symm, h2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

theorem figEightC_def : figEightC.Adj = fun i j : Fin 8 ↦
    (((i.1 < 4 ∧ j.1 < 4) ∨ (4 ≤ i.1 ∧ 4 ≤ j.1)) ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (i.1 < 4 ∧ 4 ≤ j.1) ∨ (j.1 < 4 ∧ 4 ≤ i.1) := by rfl

@[simp, grind =] theorem figEightC_adj (i j : Fin 8) : figEightC.Adj i j ↔
    (((i.1 < 4 ∧ j.1 < 4) ∨ (4 ≤ i.1 ∧ 4 ≤ j.1)) ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (i.1 < 4 ∧ 4 ≤ j.1) ∨ (j.1 < 4 ∧ 4 ≤ i.1) := by rfl

private def finEightEquivSum : Fin 8 ≃ Fin 4 ⊕ Fin 4 where
  toFun i := if h : i.1 < 4 then .inl ⟨i.1, h⟩ else .inr ⟨i.1 - 4, by omega⟩
  invFun | .inl i => ⟨i.1, by omega⟩ | .inr i => ⟨i.1 + 4, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv
    | .inl i => by simp [i.2]
    | .inr i => by simp [show ¬ i.1 + 4 < 4 by omega]

/-- `figEightA` is isomorphic to the disjoint union `pathGraph 4 ⊕g pathGraph 4`. -/
theorem figEightA_iso_sum : Nonempty (figEightA ≃g pathGraph 4 ⊕g pathGraph 4) := by
  refine ⟨⟨finEightEquivSum, fun {i j} ↦ ?_⟩⟩
  simp only [finEightEquivSum, Equiv.coe_fn_mk]
  split_ifs with hi hj
  · rw [sum_adj_inl, pathGraph_adj, figEightA_adj]; dsimp; omega
  · refine iff_of_false (not_adj_sum_inl_inr _ _) ?_; rw [figEightA_adj]; omega
  · rw [adj_comm]; refine iff_of_false (not_adj_sum_inl_inr _ _) ?_; rw [figEightA_adj]; omega
  · rw [sum_adj_inr, pathGraph_adj, figEightA_adj]; dsimp; omega

/-- `figEightC` is isomorphic to the complete join `(pathGraph 4).join (pathGraph 4)`. -/
theorem figEightC_iso_join : Nonempty (figEightC ≃g (pathGraph 4).join (pathGraph 4)) := by
  refine ⟨⟨finEightEquivSum, fun {i j} ↦ ?_⟩⟩
  simp only [finEightEquivSum, Equiv.coe_fn_mk]
  split_ifs with hi hj
  · rw [join_adj_inl, pathGraph_adj, figEightC_adj]; dsimp; omega
  · refine iff_of_true (join_adj_inl_inr _ _) ?_; rw [figEightC_adj]; omega
  · refine iff_of_true (join_adj_inr_inl _ _) ?_; rw [figEightC_adj]; omega
  · rw [join_adj_inr, pathGraph_adj, figEightC_adj]; dsimp; omega

end FigEightGraphs

/-! ### 2. Minimal Forbidden Verification and Pairwise Non-Isomorphism -/

section FigEightWitnesses

private lemma not_isCograph_of_vertices {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : ¬ G.IsCograph :=
  fun hG ↦ hG.false (pathGraphFourEmbedding hab hbc hcd hnac hnad hnbd)

private lemma p4_pairwise_ne {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) :
    a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ d :=
  ⟨hab.ne, hbc.ne, hcd.ne, fun h ↦ hnad (h ▸ hcd), fun h ↦ hnac (h ▸ hcd.symm),
    fun h ↦ hnad (h ▸ hab)⟩

private lemma not_isEdgeApexCograph_of_two_p4 {G : SimpleGraph (Fin 8)}
    (hL : ∀ i j : Fin 8, i.1 < 4 → j.1 < 4 → (G.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))
    (hR : ∀ i j : Fin 8, 4 ≤ i.1 → 4 ≤ j.1 → (G.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) :
    ¬ IsEdgeApexCograph G := by
  rw [isEdgeApexCograph_iff_or_exists_adj]
  rintro (hG | ⟨u, v, _, hdel⟩)
  · exact not_isCograph_of_vertices ((hL 0 1 (by decide) (by decide)).mpr (by decide))
      ((hL 1 2 (by decide) (by decide)).mpr (by decide))
      ((hL 2 3 (by decide) (by decide)).mpr (by decide))
      (mt (hL 0 2 (by decide) (by decide)).mp (by decide))
      (mt (hL 0 3 (by decide) (by decide)).mp (by decide))
      (mt (hL 1 3 (by decide) (by decide)).mp (by decide)) hG
  · by_cases huv : u.1 < 4 ∧ v.1 < 4
    · have hne {x y : Fin 8} (hx : 4 ≤ x.1) : s(x, y) ≠ s(u, v) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega
      exact not_isCograph_of_vertices (G := G.deleteEdges {s(u, v)})
        (deleteEdges_adj.mpr
          ⟨(hR 4 5 (by decide) (by decide)).mpr (by decide), @hne 4 5 (by decide)⟩)
        (deleteEdges_adj.mpr
          ⟨(hR 5 6 (by decide) (by decide)).mpr (by decide), @hne 5 6 (by decide)⟩)
        (deleteEdges_adj.mpr
          ⟨(hR 6 7 (by decide) (by decide)).mpr (by decide), @hne 6 7 (by decide)⟩)
        (fun h ↦ absurd ((hR 4 6 (by decide) (by decide)).mp h.1) (by decide))
        (fun h ↦ absurd ((hR 4 7 (by decide) (by decide)).mp h.1) (by decide))
        (fun h ↦ absurd ((hR 5 7 (by decide) (by decide)).mp h.1) (by decide)) hdel
    · have hne {x y : Fin 8} (hx : x.1 < 4) (hy : y.1 < 4) : s(x, y) ≠ s(u, v) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv ⟨hx, hy⟩
        · exact huv ⟨hy, hx⟩
      exact not_isCograph_of_vertices (G := G.deleteEdges {s(u, v)})
        (deleteEdges_adj.mpr
          ⟨(hL 0 1 (by decide) (by decide)).mpr (by decide), @hne 0 1 (by decide) (by decide)⟩)
        (deleteEdges_adj.mpr
          ⟨(hL 1 2 (by decide) (by decide)).mpr (by decide), @hne 1 2 (by decide) (by decide)⟩)
        (deleteEdges_adj.mpr
          ⟨(hL 2 3 (by decide) (by decide)).mpr (by decide), @hne 2 3 (by decide) (by decide)⟩)
        (fun h ↦ absurd ((hL 0 2 (by decide) (by decide)).mp h.1) (by decide))
        (fun h ↦ absurd ((hL 0 3 (by decide) (by decide)).mp h.1) (by decide))
        (fun h ↦ absurd ((hL 1 3 (by decide) (by decide)).mp h.1) (by decide)) hdel

private lemma ne_p4_of_iso {v : Fin 8} {H : SimpleGraph ({v}ᶜ : Set (Fin 8))}
    {a b c d : ({v}ᶜ : Set (Fin 8))}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d)
    (k : Fin 8) (hk : k ∈ ({v}ᶜ : Set (Fin 8))) (P : ({v}ᶜ : Set (Fin 8)) → Prop)
    (hPb : P b) (hPc : P c) (hPd : P d)
    (hiso : ∀ y : ({v}ᶜ : Set (Fin 8)), P y → ¬ H.Adj ⟨k, hk⟩ y) :
    a.1.1 ≠ k.1 ∧ b.1.1 ≠ k.1 ∧ c.1.1 ≠ k.1 ∧ d.1.1 ≠ k.1 :=
  ⟨fun h ↦ hiso b hPb (by rwa [show (⟨k, hk⟩ : ({v}ᶜ : Set (Fin 8))) = a by ext; exact h.symm]),
   fun h ↦ hiso c hPc (by rwa [show (⟨k, hk⟩ : ({v}ᶜ : Set (Fin 8))) = b by ext; exact h.symm]),
   fun h ↦ hiso d hPd (by rwa [show (⟨k, hk⟩ : ({v}ᶜ : Set (Fin 8))) = c by ext; exact h.symm]),
   fun h ↦ hiso c hPc (by
     rw [show (⟨k, hk⟩ : ({v}ᶜ : Set (Fin 8))) = d by ext; exact h.symm]; exact hcd.symm)⟩

private lemma ne_p4_of_univ {v : Fin 8} {H : SimpleGraph ({v}ᶜ : Set (Fin 8))}
    {a b c d : ({v}ᶜ : Set (Fin 8))}
    (hab : H.Adj a b) (hcd : H.Adj c d)
    (hnac : ¬ H.Adj a c) (hnad : ¬ H.Adj a d) (hnbd : ¬ H.Adj b d)
    (k : Fin 8) (hk : k ∈ ({v}ᶜ : Set (Fin 8))) (P : ({v}ᶜ : Set (Fin 8)) → Prop)
    (hPa : P a) (hPc : P c) (hPd : P d)
    (huniv : ∀ y : ({v}ᶜ : Set (Fin 8)), P y → y ≠ ⟨k, hk⟩ → H.Adj ⟨k, hk⟩ y) :
    a.1.1 ≠ k.1 ∧ b.1.1 ≠ k.1 ∧ c.1.1 ≠ k.1 ∧ d.1.1 ≠ k.1 :=
  ⟨fun h ↦ hnac (by
     have hka : ⟨k, hk⟩ = a := Subtype.ext (Fin.ext h.symm)
     rw [← hka]; refine huniv c hPc fun hc ↦ hnad ?_
     rw [← hka, ← hc]; exact hcd),
   fun h ↦ hnbd (by
     have hkb : ⟨k, hk⟩ = b := Subtype.ext (Fin.ext h.symm)
     rw [← hkb]; refine huniv d hPd fun hd ↦ hnad ?_
     rw [← hkb, ← hd] at hab; exact hab),
   fun h ↦ hnac (by
     have hkc : ⟨k, hk⟩ = c := Subtype.ext (Fin.ext h.symm)
     rw [← hkc, H.adj_comm]; refine huniv a hPa fun ha ↦ hnad ?_
     rw [← hkc, ← ha] at hcd; exact hcd),
   fun h ↦ hnad (by
     have hkd : ⟨k, hk⟩ = d := Subtype.ext (Fin.ext h.symm)
     rw [← hkd, H.adj_comm]; refine huniv a hPa fun ha ↦ hnac ?_
     rw [← hkd, ← ha] at hcd; exact hcd.symm)⟩

private lemma false_of_p4_right_del_56 {G : SimpleGraph (Fin 8)} {v : Fin 8}
    (hv5 : (5 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8))) (hv6 : (6 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8)))
    (hR : ∀ x y : Fin 8, 4 ≤ x.1 → 4 ≤ y.1 → (G.Adj x y ↔ x.1 + 1 = y.1 ∨ y.1 + 1 = x.1))
    {a b c d : ({v}ᶜ : Set (Fin 8))}
    (ha4 : 4 ≤ a.1.1) (hb4 : 4 ≤ b.1.1) (hc4 : 4 ≤ c.1.1) (hd4 : 4 ≤ d.1.1)
    (hab : ((G.induce {v}ᶜ).deleteEdges {s(⟨5, hv5⟩, ⟨6, hv6⟩)}).Adj a b)
    (hbc : ((G.induce {v}ᶜ).deleteEdges {s(⟨5, hv5⟩, ⟨6, hv6⟩)}).Adj b c)
    (hcd : ((G.induce {v}ᶜ).deleteEdges {s(⟨5, hv5⟩, ⟨6, hv6⟩)}).Adj c d)
    (hnac : ¬ ((G.induce {v}ᶜ).deleteEdges {s(⟨5, hv5⟩, ⟨6, hv6⟩)}).Adj a c)
    (hnad : ¬ ((G.induce {v}ᶜ).deleteEdges {s(⟨5, hv5⟩, ⟨6, hv6⟩)}).Adj a d) : False := by
  obtain ⟨hnab, hnbc, hncd, hnac', hnad', hnbd'⟩ := p4_pairwise_ne hab hbc hcd hnac hnad
  have step {x y : ({v}ᶜ : Set (Fin 8))}
      (hxy : ((G.induce {v}ᶜ).deleteEdges {s(⟨5, hv5⟩, ⟨6, hv6⟩)}).Adj x y)
      (hx4 : 4 ≤ x.1.1) (hy4 : 4 ≤ y.1.1) :
      (x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1) ∧
        ¬ (x.1.1 = 5 ∧ y.1.1 = 6 ∨ x.1.1 = 6 ∧ y.1.1 = 5) := by
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
    refine ⟨(hR x.1 y.1 hx4 hy4).mp hxy.1, fun h ↦ hxy.2 ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show x = ⟨5, hv5⟩ by ext; exact h1, show y = ⟨6, hv6⟩ by ext; exact h2]
    · rw [show x = ⟨6, hv6⟩ by ext; exact h1, show y = ⟨5, hv5⟩ by ext; exact h2, Sym2.eq_swap]
  have h1 := step hab ha4 hb4; have h2 := step hbc hb4 hc4; have h3 := step hcd hc4 hd4
  simp only [ne_eq, Subtype.ext_iff, Fin.ext_iff] at hnab hnbc hncd hnac' hnad' hnbd'
  omega

private def finEightSwapHalf : Fin 8 ≃ Fin 8 where
  toFun i := if h : i.1 < 4 then ⟨i.1 + 4, by omega⟩ else ⟨i.1 - 4, by omega⟩
  invFun i := if h : i.1 < 4 then ⟨i.1 + 4, by omega⟩ else ⟨i.1 - 4, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def induceComplIsoOfIso {V : Type*} {G : SimpleGraph V} (e : G ≃g G) (v : V) :
    G.induce {v}ᶜ ≃g G.induce {e v}ᶜ where
  toEquiv :=
    ⟨fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩,
     fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (by simpa [Set.mem_singleton_iff] using congrArg e h)⟩,
     fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
     fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩
  map_rel_iff' := e.map_rel_iff

private def figEightAFlip : figEightA ≃g figEightA where
  toEquiv := finEightSwapHalf
  map_rel_iff' {i j} := by dsimp [finEightSwapHalf]; split_ifs <;> simp <;> omega

private def figEightCFlip : figEightC ≃g figEightC where
  toEquiv := finEightSwapHalf
  map_rel_iff' {i j} := by dsimp [finEightSwapHalf]; split_ifs <;> simp <;> omega

private def figEightBFlipLeft : figEightB ≃g figEightB where
  toFun i := if h : i.1 < 4 then ⟨3 - i.1, by omega⟩ else i
  invFun i := if h : i.1 < 4 then ⟨3 - i.1, by omega⟩ else i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {i j} := by dsimp; split_ifs <;> simp <;> omega

private lemma isForbiddenInducedSubgraph_figEight_aux {G : SimpleGraph (Fin 8)}
    (hL : ∀ i j : Fin 8, i.1 < 4 → j.1 < 4 → (G.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))
    (hR : ∀ i j : Fin 8, 4 ≤ i.1 → 4 ≤ j.1 → (G.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))
    (hv : ∀ v : Fin 8, IsEdgeApexCograph (G.induce {v}ᶜ)) :
    IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G := by
  rw [isForbiddenInducedSubgraph_iff_induce_compl_singleton
    isHereditaryGraphClass_edgeApexClass_cographClass]
  simp only [edgeApexClass_cographClass_iff]
  exact ⟨not_isEdgeApexCograph_of_two_p4 hL hR, hv⟩

/-- `figEightA` is a minimal forbidden induced subgraph for edge-apex cographs. -/
theorem isForbiddenInducedSubgraph_figEightA :
    IsForbiddenInducedSubgraph (EdgeApexClass CographClass) figEightA := by
  refine isForbiddenInducedSubgraph_figEight_aux (fun i j hi hj ↦ by simp; omega)
    (fun i j hi hj ↦ by simp; omega) fun v ↦ ?_
  have hlt (w : Fin 8) (hw : w.1 < 4) : IsEdgeApexCograph (figEightA.induce {w}ᶜ) := by
    have hw5 : (5 : Fin 8) ∈ ({w}ᶜ : Set (Fin 8)) := fun h ↦ by
      simp only [Set.mem_singleton_iff, Fin.ext_iff] at h; omega
    have hw6 : (6 : Fin 8) ∈ ({w}ᶜ : Set (Fin 8)) := fun h ↦ by
      simp only [Set.mem_singleton_iff, Fin.ext_iff] at h; omega
    rw [isEdgeApexCograph_iff_or_exists_adj]
    refine Or.inr ⟨⟨5, hw5⟩, ⟨6, hw6⟩, by simp, isCograph_iff_forall_four.mpr fun a b c d h ↦ ?_⟩
    rcases h with ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
    obtain ⟨hnab, hnbc, hncd, hnac', hnad', hnbd'⟩ := p4_pairwise_ne hab hbc hcd hnac hnad
    have hconn : ∀ x y : ({w}ᶜ : Set (Fin 8)),
        ((figEightA.induce {w}ᶜ).deleteEdges {s(⟨5, hw5⟩, ⟨6, hw6⟩)}).Adj x y →
        (x.1.1 < 4 ↔ y.1.1 < 4) := fun _ _ hxy ↦ by
      have h' := hxy.1; simp only [comap_adj, Function.Embedding.coe_subtype, figEightA_adj] at h'
      omega
    by_cases ha4 : 4 ≤ a.1.1
    · have hb4 : 4 ≤ b.1.1 := by have := (hconn a b hab).not; omega
      have hc4 : 4 ≤ c.1.1 := by have := (hconn b c hbc).not; omega
      have hd4 : 4 ≤ d.1.1 := by have := (hconn c d hcd).not; omega
      exact false_of_p4_right_del_56 hw5 hw6 (fun x y hx hy ↦ by simp; omega)
        ha4 hb4 hc4 hd4 hab hbc hcd hnac hnad
    · have := (hconn a b hab).mp (by omega); have := (hconn b c hbc).mp (by omega)
      have := (hconn c d hcd).mp (by omega)
      have := Fin.val_ne_of_ne a.2; have := Fin.val_ne_of_ne b.2
      have := Fin.val_ne_of_ne c.2; have := Fin.val_ne_of_ne d.2
      simp only [ne_eq, Subtype.ext_iff, Fin.ext_iff] at hnab hnbc hncd hnac' hnad' hnbd'
      omega
  by_cases hv : v.1 < 4
  · exact hlt v hv
  · refine (isEdgeApexCograph_iso_iff (induceComplIsoOfIso figEightAFlip v)).mpr (hlt _ ?_)
    change (if h : v.1 < 4 then (⟨v.1 + 4, by omega⟩ : Fin 8) else ⟨v.1 - 4, by omega⟩).1 < 4
    split_ifs; dsimp; omega

private lemma isEdgeApexCograph_figEightB_induce_zero_one {v : Fin 8} (hv : v = 0 ∨ v = 1) :
    IsEdgeApexCograph (figEightB.induce {v}ᶜ) := by
  have hv5 : (5 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8)) := fun h ↦ by
    rcases hv with rfl | rfl <;> revert h <;> decide
  have hv6 : (6 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8)) := fun h ↦ by
    rcases hv with rfl | rfl <;> revert h <;> decide
  rw [isEdgeApexCograph_iff_or_exists_adj]
  refine Or.inr ⟨⟨5, hv5⟩, ⟨6, hv6⟩, by simp, isCograph_iff_forall_four.mpr fun a b c d h ↦ ?_⟩
  rcases h with ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hge4 : 4 ≤ a.1.1 → 4 ≤ b.1.1 → 4 ≤ c.1.1 → 4 ≤ d.1.1 → False := fun ha4 hb4 hc4 hd4 ↦
    false_of_p4_right_del_56 hv5 hv6 (fun x y hx hy ↦ by simp; omega)
      ha4 hb4 hc4 hd4 hab hbc hcd hnac hnad
  have hne : ∀ x : ({v}ᶜ : Set (Fin 8)), x.1.1 ≠ v.1 := fun x ↦ Fin.val_ne_of_ne x.2
  have hdel (x y : ({v}ᶜ : Set (Fin 8))) (h56 : ¬ (x.1.1 = 5 ∧ y.1.1 = 6 ∨ x.1.1 = 6 ∧ y.1.1 = 5))
      (hadj : figEightB.Adj x.1 y.1) :
      ((figEightB.induce {v}ᶜ).deleteEdges {s(⟨5, hv5⟩, ⟨6, hv6⟩)}).Adj x y := by
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hadj, fun h ↦ h56 ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rcases hv with rfl | rfl
  · have hne0 : ∀ x : ({(0 : Fin 8)}ᶜ : Set (Fin 8)), x.1.1 ≠ 0 := hne
    obtain ⟨ha2, hb2, hc2, hd2⟩ := ne_p4_of_univ hab hcd hnac hnad hnbd
      2 (by decide) (fun _ ↦ True) trivial trivial trivial fun y _ hy ↦
        hdel ⟨2, by decide⟩ y
          (by change ¬ (2 = 5 ∧ y.1.1 = 6 ∨ 2 = 6 ∧ y.1.1 = 5); omega)
          (by
            have h2 : y.1.1 ≠ 2 := Fin.val_ne_of_ne (Subtype.coe_ne_coe.mpr hy)
            have h0 := hne0 y; simp; omega)
    obtain ⟨ha3, hb3, hc3, hd3⟩ := ne_p4_of_iso hab hbc hcd
      3 (by decide) (fun y ↦ y.1.1 ≠ 2) hb2 hc2 hd2 fun y hy h ↦ by
        have h' := h.1; simp only [comap_adj, Function.Embedding.coe_subtype, figEightB_adj] at h'
        dsimp at h'; have := hne0 y; omega
    obtain ⟨ha1, hb1, hc1, hd1⟩ := ne_p4_of_univ hab hcd hnac hnad hnbd
      1 (by decide) (fun y ↦ y.1.1 ≠ 2 ∧ y.1.1 ≠ 3)
      ⟨ha2, ha3⟩ ⟨hc2, hc3⟩ ⟨hd2, hd3⟩ fun y hy hy1 ↦
        hdel ⟨1, by decide⟩ y
          (by change ¬ (1 = 5 ∧ y.1.1 = 6 ∨ 1 = 6 ∧ y.1.1 = 5); omega)
          (by
            have h1 : y.1.1 ≠ 1 := Fin.val_ne_of_ne (Subtype.coe_ne_coe.mpr hy1)
            have h0 := hne0 y; simp; omega)
    have := hne0 a; have := hne0 b; have := hne0 c; have := hne0 d
    exact hge4 (by omega) (by omega) (by omega) (by omega)
  · have hne1 : ∀ x : ({(1 : Fin 8)}ᶜ : Set (Fin 8)), x.1.1 ≠ 1 := hne
    obtain ⟨ha0, hb0, hc0, hd0⟩ := ne_p4_of_iso hab hbc hcd
      0 (by decide) (fun _ ↦ True) trivial trivial trivial fun y _ h ↦ by
        have h' := h.1; simp only [comap_adj, Function.Embedding.coe_subtype, figEightB_adj] at h'
        dsimp at h'; have := hne1 y; omega
    obtain ⟨ha2, hb2, hc2, hd2⟩ := ne_p4_of_univ hab hcd hnac hnad hnbd
      2 (by decide) (fun y ↦ y.1.1 ≠ 0) ha0 hc0 hd0 fun y hy hy2 ↦
        hdel ⟨2, by decide⟩ y
          (by change ¬ (2 = 5 ∧ y.1.1 = 6 ∨ 2 = 6 ∧ y.1.1 = 5); omega)
          (by
            have h2 : y.1.1 ≠ 2 := Fin.val_ne_of_ne (Subtype.coe_ne_coe.mpr hy2)
            have h1 := hne1 y; simp; omega)
    obtain ⟨ha3, hb3, hc3, hd3⟩ := ne_p4_of_iso hab hbc hcd
      3 (by decide) (fun y ↦ y.1.1 ≠ 2) hb2 hc2 hd2 fun y hy h ↦ by
        have h' := h.1; simp only [comap_adj, Function.Embedding.coe_subtype, figEightB_adj] at h'
        dsimp at h'; have := hne1 y; omega
    have := hne1 a; have := hne1 b; have := hne1 c; have := hne1 d
    exact hge4 (by omega) (by omega) (by omega) (by omega)

private lemma figEightB_induce_cograph_of_ge {v : Fin 8} (hv : ¬ v.1 < 4)
    (hv0 : (0 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8))) (hv1 : (1 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8))) :
    ((figEightB.induce {v}ᶜ).deleteEdges {s(⟨0, hv0⟩, ⟨1, hv1⟩)}).IsCograph := by
  refine isCograph_iff_forall_four.mpr fun a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩ ↦ ?_
  obtain ⟨hnab, hnbc, hncd, hnac', hnad', hnbd'⟩ := p4_pairwise_ne hab hbc hcd hnac hnad
  have h2 : (2 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8)) := fun h ↦ by
    simp only [Set.mem_singleton_iff, Fin.ext_iff] at h; omega
  have h3 : (3 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8)) := fun h ↦ by
    simp only [Set.mem_singleton_iff, Fin.ext_iff] at h; omega
  obtain ⟨ha0, hb0, hc0, hd0⟩ := ne_p4_of_iso hab hbc hcd
    0 hv0 (fun _ ↦ True) trivial trivial trivial fun y _ h ↦ by
      rw [deleteEdges_adj, Set.mem_singleton_iff] at h
      have hy1 : y ≠ ⟨1, hv1⟩ := fun hy ↦ h.2 (by rw [hy])
      have h' := h.1; simp only [comap_adj, Function.Embedding.coe_subtype, figEightB_adj] at h'
      dsimp at h'; simp only [ne_eq, Subtype.ext_iff, Fin.ext_iff] at hy1; omega
  obtain ⟨ha2, hb2, hc2, hd2⟩ := ne_p4_of_univ hab hcd hnac hnad hnbd
    2 h2 (fun y ↦ y.1.1 ≠ 0) ha0 hc0 hd0 fun y hy0 hne ↦ by
      rw [deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ?_⟩
      · have h2ne : y.1.1 ≠ 2 := Fin.val_ne_of_ne (Subtype.coe_ne_coe.mpr hne)
        simp; omega
      · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩ <;>
          exact absurd (congrArg (fun z : ({v}ᶜ : Set (Fin 8)) ↦ z.1.1) h') (by simp)
  obtain ⟨ha3, hb3, hc3, hd3⟩ := ne_p4_of_iso hab hbc hcd
    3 h3 (fun y ↦ y.1.1 ≠ 2) hb2 hc2 hd2 fun y hy2 h ↦ by
      have h' := h.1; simp only [comap_adj, Function.Embedding.coe_subtype, figEightB_adj] at h'
      dsimp at h'; omega
  obtain ⟨ha1, hb1, hc1, hd1⟩ := ne_p4_of_univ hab hcd hnac hnad hnbd
    1 hv1 (fun y ↦ y.1.1 ≠ 0 ∧ y.1.1 ≠ 2 ∧ y.1.1 ≠ 3)
    ⟨ha0, ha2, ha3⟩ ⟨hc0, hc2, hc3⟩ ⟨hd0, hd2, hd3⟩ fun y hy hne ↦ by
      rw [deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ?_⟩
      · have h1ne : y.1.1 ≠ 1 := Fin.val_ne_of_ne (Subtype.coe_ne_coe.mpr hne)
        simp; omega
      · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact absurd (congrArg (fun z : ({v}ᶜ : Set (Fin 8)) ↦ z.1.1) h') (by simp)
        · exact hy.1 (congrArg (fun z : ({v}ᶜ : Set (Fin 8)) ↦ z.1.1) h')
  have := Fin.val_ne_of_ne a.2; have := Fin.val_ne_of_ne b.2
  have := Fin.val_ne_of_ne c.2; have := Fin.val_ne_of_ne d.2
  simp only [ne_eq, Subtype.ext_iff, Fin.ext_iff] at hnab hnbc hncd hnac' hnad' hnbd'
  omega

/-- `figEightB` is a minimal forbidden induced subgraph for edge-apex cographs. -/
theorem isForbiddenInducedSubgraph_figEightB :
    IsForbiddenInducedSubgraph (EdgeApexClass CographClass) figEightB := by
  refine isForbiddenInducedSubgraph_figEight_aux (fun i j hi hj ↦ by simp; omega)
    (fun i j hi hj ↦ by simp; omega) fun v ↦ ?_
  by_cases hv : v.1 < 4
  · fin_cases v
    · exact isEdgeApexCograph_figEightB_induce_zero_one (Or.inl rfl)
    · exact isEdgeApexCograph_figEightB_induce_zero_one (Or.inr rfl)
    · exact (isEdgeApexCograph_iso_iff (induceComplIsoOfIso figEightBFlipLeft 2)).mpr
        (isEdgeApexCograph_figEightB_induce_zero_one (Or.inr rfl))
    · exact (isEdgeApexCograph_iso_iff (induceComplIsoOfIso figEightBFlipLeft 3)).mpr
        (isEdgeApexCograph_figEightB_induce_zero_one (Or.inl rfl))
    all_goals exact absurd hv (by decide)
  · have hv0 : (0 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8)) := fun h ↦ by
      simp only [Set.mem_singleton_iff, Fin.ext_iff] at h; omega
    have hv1 : (1 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8)) := fun h ↦ by
      simp only [Set.mem_singleton_iff, Fin.ext_iff] at h; omega
    rw [isEdgeApexCograph_iff_or_exists_adj]
    exact Or.inr ⟨⟨0, hv0⟩, ⟨1, hv1⟩, by simp, figEightB_induce_cograph_of_ge hv hv0 hv1⟩

private lemma isEdgeApexCograph_figEightC_induce_of_lt {v : Fin 8} (hv : v.1 < 4) :
    IsEdgeApexCograph (figEightC.induce {v}ᶜ) := by
  have hv5 : (5 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8)) := fun h ↦ by
    simp only [Set.mem_singleton_iff, Fin.ext_iff] at h; omega
  have hv6 : (6 : Fin 8) ∈ ({v}ᶜ : Set (Fin 8)) := fun h ↦ by
    simp only [Set.mem_singleton_iff, Fin.ext_iff] at h; omega
  rw [isEdgeApexCograph_iff_or_exists_adj]
  refine Or.inr ⟨⟨5, hv5⟩, ⟨6, hv6⟩, by simp, ?_⟩
  let H := (figEightC.induce {v}ᶜ).deleteEdges {s(⟨5, hv5⟩, ⟨6, hv6⟩)}
  let A : Set ({v}ᶜ : Set (Fin 8)) := {x | x.1.1 < 4}
  have hall : ∀ ⦃x y : ({v}ᶜ : Set (Fin 8))⦄, x ∈ A → y ∉ A → H.Adj x y := by
    intro x y hx hy; change x.1.1 < 4 at hx; change ¬ (y.1.1 < 4) at hy
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨by simp; omega, fun h ↦ ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h' := congrArg (fun z : ({v}ᶜ : Set (Fin 8)) ↦ z.1.1) h1
      change x.1.1 = 5 at h'; omega
    · have h' := congrArg (fun z : ({v}ᶜ : Set (Fin 8)) ↦ z.1.1) h1
      change x.1.1 = 6 at h'; omega
  rw [← (induceComplJoinIso H A hall).isCograph_iff]
  refine IsCograph.join (isCograph_of_ncard_le_three ?_) ?_
  · have hinj : Function.Injective (fun x : A ↦
        (⟨⟨x.1.1.1, x.2⟩, fun h ↦ x.1.2 (Fin.ext (congrArg (Fin.val (n := 4)) h))⟩ :
          {z : Fin 4 // z ≠ ⟨v.1, hv⟩})) := fun x y h ↦
      Subtype.ext (Subtype.ext (Fin.ext
        (congrArg (fun z : {z : Fin 4 // z ≠ ⟨v.1, hv⟩} ↦ z.1.1) h)))
    have hcard : Nat.card {z : Fin 4 // z ≠ ⟨v.1, hv⟩} = 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique]
    exact hcard ▸ Nat.card_le_card_of_injective _ hinj
  · let B : Set ↥(Aᶜ) := {x | x.1.1.1 ≤ 5}
    have hno : ∀ ⦃x y : ↥(Aᶜ)⦄, x ∈ B → y ∉ B → ¬ (H.induce Aᶜ).Adj x y := by
      intro x y hx hy hxy
      change x.1.1.1 ≤ 5 at hx; change ¬ (y.1.1.1 ≤ 5) at hy
      have hx4 : 4 ≤ x.1.1.1 := by have : ¬ (x.1.1.1 < 4) := x.2; omega
      have hy4 : 4 ≤ y.1.1.1 := by have : ¬ (y.1.1.1 < 4) := y.2; omega
      rw [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj, Set.mem_singleton_iff] at hxy
      have h1 := hxy.1; simp only [comap_adj, Function.Embedding.coe_subtype, figEightC_adj] at h1
      have hne56 : ¬ (x.1.1.1 = 5 ∧ y.1.1.1 = 6) := fun ⟨h5, h6⟩ ↦ hxy.2 (by
        rw [show x.1 = ⟨5, hv5⟩ by ext; exact h5, show y.1 = ⟨6, hv6⟩ by ext; exact h6])
      omega
    rw [← (induceComplSumIso (H.induce Aᶜ) B hno).isCograph_iff]
    refine IsCograph.sum (isCograph_of_ncard_le_three ?_) (isCograph_of_ncard_le_three ?_)
    · let g : B → Fin 2 := fun x ↦
        ⟨x.1.1.1.1 - 4, by have : x.1.1.1.1 ≤ 5 := x.2; have : ¬ (x.1.1.1.1 < 4) := x.1.2; omega⟩
      have hinj : Function.Injective g := fun x y h ↦ by
        have hx1 : x.1.1.1.1 ≤ 5 := x.2; have hx2 : ¬ (x.1.1.1.1 < 4) := x.1.2
        have hy1 : y.1.1.1.1 ≤ 5 := y.2; have hy2 : ¬ (y.1.1.1.1 < 4) := y.1.2
        have h' := congrArg Fin.val h; dsimp [g] at h'
        exact Subtype.ext (Subtype.ext (Subtype.ext (Fin.ext (by omega))))
      exact (Nat.card_le_card_of_injective g hinj).trans (by simp)
    · let g : ↥(Bᶜ) → Fin 2 := fun x ↦
        ⟨x.1.1.1.1 - 6, by have : ¬ (x.1.1.1.1 ≤ 5) := x.2; omega⟩
      have hinj : Function.Injective g := fun x y h ↦ by
        have hx : ¬ (x.1.1.1.1 ≤ 5) := x.2; have hy : ¬ (y.1.1.1.1 ≤ 5) := y.2
        have h' := congrArg Fin.val h; dsimp [g] at h'
        exact Subtype.ext (Subtype.ext (Subtype.ext (Fin.ext (by omega))))
      exact (Nat.card_le_card_of_injective g hinj).trans (by simp)

/-- `figEightC` is a minimal forbidden induced subgraph for edge-apex cographs. -/
theorem isForbiddenInducedSubgraph_figEightC :
    IsForbiddenInducedSubgraph (EdgeApexClass CographClass) figEightC := by
  refine isForbiddenInducedSubgraph_figEight_aux (fun i j hi hj ↦ by simp; omega)
    (fun i j hi hj ↦ by simp; omega) fun v ↦ ?_
  by_cases hv : v.1 < 4
  · exact isEdgeApexCograph_figEightC_induce_of_lt hv
  · refine (isEdgeApexCograph_iso_iff (induceComplIsoOfIso figEightCFlip v)).mpr
      (isEdgeApexCograph_figEightC_induce_of_lt ?_)
    change (if h : v.1 < 4 then (⟨v.1 + 4, by omega⟩ : Fin 8) else ⟨v.1 - 4, by omega⟩).1 < 4
    split_ifs; dsimp; omega

/-- `figEightA` and `figEightB` are non-isomorphic. -/
theorem isEmpty_iso_figEightA_figEightB : IsEmpty (figEightA ≃g figEightB) := by
  refine ⟨fun e ↦ ?_⟩
  have hA0 := e.symm.map_rel_iff.mpr (by simp : figEightB.Adj 1 0)
  have hA2 := e.symm.map_rel_iff.mpr (by simp : figEightB.Adj 1 2)
  have hA4 := e.symm.map_rel_iff.mpr (by simp : figEightB.Adj 1 4)
  simp only [figEightA_adj] at hA0 hA2 hA4
  have hne02 : (e.symm 0).1 ≠ (e.symm 2).1 := Fin.val_ne_of_ne (e.symm.injective.ne (by decide))
  have hne04 : (e.symm 0).1 ≠ (e.symm 4).1 := Fin.val_ne_of_ne (e.symm.injective.ne (by decide))
  have hne24 : (e.symm 2).1 ≠ (e.symm 4).1 := Fin.val_ne_of_ne (e.symm.injective.ne (by decide))
  omega

/-- `figEightA` and `figEightC` are non-isomorphic. -/
theorem isEmpty_iso_figEightA_figEightC : IsEmpty (figEightA ≃g figEightC) := by
  refine ⟨fun e ↦ ?_⟩
  have hA1 := e.symm.map_rel_iff.mpr (by simp : figEightC.Adj 0 1)
  have hA4 := e.symm.map_rel_iff.mpr (by simp : figEightC.Adj 0 4)
  have hA5 := e.symm.map_rel_iff.mpr (by simp : figEightC.Adj 0 5)
  simp only [figEightA_adj] at hA1 hA4 hA5
  have hne14 : (e.symm 1).1 ≠ (e.symm 4).1 := Fin.val_ne_of_ne (e.symm.injective.ne (by decide))
  have hne15 : (e.symm 1).1 ≠ (e.symm 5).1 := Fin.val_ne_of_ne (e.symm.injective.ne (by decide))
  have hne45 : (e.symm 4).1 ≠ (e.symm 5).1 := Fin.val_ne_of_ne (e.symm.injective.ne (by decide))
  omega

/-- `figEightB` and `figEightC` are non-isomorphic. -/
theorem isEmpty_iso_figEightB_figEightC : IsEmpty (figEightB ≃g figEightC) := by
  refine ⟨fun e ↦ ?_⟩
  have hex : ∃ u v : Fin 8, u ≠ v ∧ figEightC.Adj (e 0) u ∧ figEightC.Adj (e 0) v := by
    by_cases h : (e 0).1 < 4
    · exact ⟨4, 5, by decide, by simp [h], by simp [h]⟩
    · exact ⟨0, 1, by decide, by simp; omega, by simp; omega⟩
  obtain ⟨u, v, huv, hCu, hCv⟩ := hex
  have hBu := e.symm.map_rel_iff.mpr hCu
  have hBv := e.symm.map_rel_iff.mpr hCv
  rw [e.symm_apply_apply] at hBu hBv
  simp only [figEightB_adj] at hBu hBv
  have hne : (e.symm u).1 ≠ (e.symm v).1 := Fin.val_ne_of_ne (e.symm.injective.ne huv)
  omega

end FigEightWitnesses

/-! ### 3. Small Obstructions $C_5 + e$ and $K_3 \circ K_2$ -/

section SmallObstructions

/-- The 5-vertex graph $C_5 + e$: the 5-cycle `0-1-2-3-4-0` together with the chord `1-4`. -/
def c5PlusEdgeGraph : SimpleGraph (Fin 5) where
  Adj i j :=
    i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ (i.1 = 0 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

theorem c5PlusEdgeGraph_def : c5PlusEdgeGraph.Adj = fun i j : Fin 5 ↦
    i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ (i.1 = 0 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1) := by rfl

@[simp, grind =] theorem c5PlusEdgeGraph_adj (i j : Fin 5) : c5PlusEdgeGraph.Adj i j ↔
    i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ (i.1 = 0 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1) := by rfl

instance instDecidableRelC5PlusEdgeAdj : DecidableRel c5PlusEdgeGraph.Adj := fun i j ↦
  decidable_of_iff _ (c5PlusEdgeGraph_adj i j).symm

/-- $C_5 + e$ is not an edge-apex cograph. -/
theorem not_isEdgeApexCograph_c5PlusEdge : ¬ IsEdgeApexCograph c5PlusEdgeGraph := by
  rw [isEdgeApexCograph_iff_or_exists_adj]
  rintro (hG | ⟨u, v, _, hdel⟩)
  · exact not_isCograph_of_vertices (a := (0 : Fin 5)) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hG
  · by_cases h1 : s(u, v) ≠ s(0, 1) ∧ s(u, v) ≠ s(1, 2) ∧ s(u, v) ≠ s(2, 3)
    · exact not_isCograph_of_vertices (G := c5PlusEdgeGraph.deleteEdges {s(u, v)})
        (a := (0 : Fin 5)) (b := 1) (c := 2) (d := 3)
        (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h1.1 h.symm⟩)
        (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h1.2.1 h.symm⟩)
        (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h1.2.2 h.symm⟩)
        (fun h ↦ absurd h.1 (by decide)) (fun h ↦ absurd h.1 (by decide))
        (fun h ↦ absurd h.1 (by decide)) hdel
    · by_cases h2 : s(u, v) ≠ s(2, 3) ∧ s(u, v) ≠ s(3, 4) ∧ s(u, v) ≠ s(4, 0)
      · exact not_isCograph_of_vertices (G := c5PlusEdgeGraph.deleteEdges {s(u, v)})
          (a := (2 : Fin 5)) (b := 3) (c := 4) (d := 0)
          (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h2.1 h.symm⟩)
          (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h2.2.1 h.symm⟩)
          (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h2.2.2 h.symm⟩)
          (fun h ↦ absurd h.1 (by decide)) (fun h ↦ absurd h.1 (by decide))
          (fun h ↦ absurd h.1 (by decide)) hdel
      · have huv : s(u, v) = s(2, 3) := by
          rcases not_and_or.mp h1 with h11 | h123
          · rw [not_not.mp h11] at h2; exfalso; exact h2 ⟨by decide, by decide, by decide⟩
          · rcases not_and_or.mp h123 with h12 | h13
            · rw [not_not.mp h12] at h2; exfalso; exact h2 ⟨by decide, by decide, by decide⟩
            · exact not_not.mp h13
        rw [huv] at hdel
        exact not_isCograph_of_vertices (G := c5PlusEdgeGraph.deleteEdges {s(2, 3)})
          (a := (3 : Fin 5)) (b := 4) (c := 1) (d := 2)
          (deleteEdges_adj.mpr ⟨by decide, by decide⟩)
          (deleteEdges_adj.mpr ⟨by decide, by decide⟩)
          (deleteEdges_adj.mpr ⟨by decide, by decide⟩)
          (fun h ↦ absurd h.1 (by decide))
          (fun h ↦ absurd ((deleteEdges_adj.mp h).2 (by simp [Sym2.eq_swap])) id)
          (fun h ↦ absurd h.1 (by decide)) hdel

/-- The 6-vertex graph $K_3 \circ K_2$: a triangle `{0, 1, 2}` with private leaves `3, 4, 5`
attached to `0, 1, 2` respectively. -/
def k3CoronaK2Graph : SimpleGraph (Fin 6) where
  Adj i j := (i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) ∨ i.1 + 3 = j.1 ∨ j.1 + 3 = i.1
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

theorem k3CoronaK2Graph_def : k3CoronaK2Graph.Adj = fun i j : Fin 6 ↦
    (i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) ∨ i.1 + 3 = j.1 ∨ j.1 + 3 = i.1 := by rfl

@[simp, grind =] theorem k3CoronaK2Graph_adj (i j : Fin 6) : k3CoronaK2Graph.Adj i j ↔
    (i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) ∨ i.1 + 3 = j.1 ∨ j.1 + 3 = i.1 := by rfl

instance instDecidableRelK3CoronaK2Adj : DecidableRel k3CoronaK2Graph.Adj := fun i j ↦
  decidable_of_iff _ (k3CoronaK2Graph_adj i j).symm

/-- $K_3 \circ K_2$ is not an edge-apex cograph. -/
theorem not_isEdgeApexCograph_k3CoronaK2 : ¬ IsEdgeApexCograph k3CoronaK2Graph := by
  rw [isEdgeApexCograph_iff_or_exists_adj]
  rintro (hG | ⟨u, v, _, hdel⟩)
  · exact not_isCograph_of_vertices (a := (3 : Fin 6)) (b := 0) (c := 1) (d := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hG
  · by_cases h1 : s(u, v) ≠ s(3, 0) ∧ s(u, v) ≠ s(0, 1) ∧ s(u, v) ≠ s(1, 4)
    · exact not_isCograph_of_vertices (G := k3CoronaK2Graph.deleteEdges {s(u, v)})
        (a := (3 : Fin 6)) (b := 0) (c := 1) (d := 4)
        (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h1.1 h.symm⟩)
        (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h1.2.1 h.symm⟩)
        (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h1.2.2 h.symm⟩)
        (fun h ↦ absurd h.1 (by decide)) (fun h ↦ absurd h.1 (by decide))
        (fun h ↦ absurd h.1 (by decide)) hdel
    · by_cases h2 : s(u, v) ≠ s(3, 0) ∧ s(u, v) ≠ s(0, 2) ∧ s(u, v) ≠ s(2, 5)
      · exact not_isCograph_of_vertices (G := k3CoronaK2Graph.deleteEdges {s(u, v)})
          (a := (3 : Fin 6)) (b := 0) (c := 2) (d := 5)
          (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h2.1 h.symm⟩)
          (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h2.2.1 h.symm⟩)
          (deleteEdges_adj.mpr ⟨by decide, fun h ↦ h2.2.2 h.symm⟩)
          (fun h ↦ absurd h.1 (by decide)) (fun h ↦ absurd h.1 (by decide))
          (fun h ↦ absurd h.1 (by decide)) hdel
      · have huv : s(u, v) = s(3, 0) := by
          rcases not_and_or.mp h1 with h11 | h123
          · exact not_not.mp h11
          · rcases not_and_or.mp h123 with h12 | h13
            · rw [not_not.mp h12] at h2; exfalso; exact h2 ⟨by decide, by decide, by decide⟩
            · rw [not_not.mp h13] at h2; exfalso; exact h2 ⟨by decide, by decide, by decide⟩
        rw [huv] at hdel
        exact not_isCograph_of_vertices (G := k3CoronaK2Graph.deleteEdges {s(3, 0)})
          (a := (4 : Fin 6)) (b := 1) (c := 2) (d := 5)
          (deleteEdges_adj.mpr ⟨by decide, by decide⟩)
          (deleteEdges_adj.mpr ⟨by decide, by decide⟩)
          (deleteEdges_adj.mpr ⟨by decide, by decide⟩)
          (fun h ↦ absurd h.1 (by decide)) (fun h ↦ absurd h.1 (by decide))
          (fun h ↦ absurd h.1 (by decide)) hdel

private lemma isEmpty_embedding_of_not_isEdgeApexCograph_of_lt {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    (hH : ¬ IsEdgeApexCograph H) (hlt : Nat.card W < Nat.card V) : IsEmpty (H ↪g G) :=
  ⟨fun f ↦ by
    have hne : Set.range f ≠ Set.univ := fun huniv ↦ by
      have heq : Nat.card W = Nat.card V :=
        Nat.card_congr (Equiv.ofBijective f ⟨f.injective, Set.range_eq_univ.mp huniv⟩)
      omega
    exact hH ((isEdgeApexCograph_iso_iff f.isoInduceRange).mpr
      ((edgeApexClass_cographClass_iff _).mp (hG.induce_of_ne_univ hne)))⟩

private def embeddingOfFinLt {n : ℕ} {V : Type} {G : SimpleGraph V} {H : SimpleGraph (Fin n)}
    (f : Fin n → V)
    (htwin : ∀ i j : Fin n, i ≠ j → ∃ k : Fin n, ¬ (H.Adj i k ↔ H.Adj j k))
    (hmap_lt : ∀ i j : Fin n, i < j → (G.Adj (f i) (f j) ↔ H.Adj i j)) : H ↪g G :=
  have hmap : ∀ i j : Fin n, G.Adj (f i) (f j) ↔ H.Adj i j := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hmap_lt i j hij
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ (H.loopless.irrefl _ h).elim⟩
    · rw [G.adj_comm, H.adj_comm]; exact hmap_lt j i hij
  { toFun := f
    inj' := fun i j hij ↦ by
      by_contra hne
      obtain ⟨k, hk⟩ := htwin i j hne
      exact hk (by rw [← hmap i k, ← hmap j k, hij])
    map_rel_iff' := fun {i j} ↦ hmap i j }

private lemma false_of_c5PlusEdge_vertices {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) (hcard : Nat.card V = 8)
    {x₀ x₁ x₂ x₃ x₄ : V}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃)
    (h34 : G.Adj x₃ x₄) (h40 : G.Adj x₄ x₀) (h14 : G.Adj x₁ x₄)
    (hn02 : ¬ G.Adj x₀ x₂) (hn03 : ¬ G.Adj x₀ x₃)
    (hn13 : ¬ G.Adj x₁ x₃) (hn24 : ¬ G.Adj x₂ x₄) : False := by
  let f : Fin 5 → V := fun | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄
  have htwin : ∀ i j : Fin 5, i ≠ j →
      ∃ k : Fin 5, ¬ (c5PlusEdgeGraph.Adj i k ↔ c5PlusEdgeGraph.Adj j k) := by decide
  let emb := embeddingOfFinLt f htwin fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact iff_of_true h01 (by decide) | exact iff_of_true h12 (by decide)
      | exact iff_of_true h23 (by decide) | exact iff_of_true h34 (by decide)
      | exact iff_of_true h40.symm (by decide) | exact iff_of_true h14 (by decide)
      | exact iff_of_false hn02 (by decide) | exact iff_of_false hn03 (by decide)
      | exact iff_of_false hn13 (by decide) | exact iff_of_false hn24 (by decide)
  exact (isEmpty_embedding_of_not_isEdgeApexCograph_of_lt hG
    not_isEdgeApexCograph_c5PlusEdge (by rw [hcard]; simp)).false emb

private lemma false_of_k3CoronaK2_vertices {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) (hcard : Nat.card V = 8)
    {x₀ x₁ x₂ x₃ x₄ x₅ : V}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h02 : G.Adj x₀ x₂)
    (h03 : G.Adj x₀ x₃) (h14 : G.Adj x₁ x₄) (h25 : G.Adj x₂ x₅)
    (hn31 : ¬ G.Adj x₃ x₁) (hn32 : ¬ G.Adj x₃ x₂) (hn34 : ¬ G.Adj x₃ x₄)
    (hn35 : ¬ G.Adj x₃ x₅) (hn40 : ¬ G.Adj x₄ x₀) (hn42 : ¬ G.Adj x₄ x₂)
    (hn45 : ¬ G.Adj x₄ x₅) (hn50 : ¬ G.Adj x₅ x₀) (hn51 : ¬ G.Adj x₅ x₁) : False := by
  let f : Fin 6 → V := fun | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ | 5 => x₅
  have htwin : ∀ i j : Fin 6, i ≠ j →
      ∃ k : Fin 6, ¬ (k3CoronaK2Graph.Adj i k ↔ k3CoronaK2Graph.Adj j k) := by decide
  let emb := embeddingOfFinLt f htwin fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact iff_of_true h01 (by decide) | exact iff_of_true h02 (by decide)
      | exact iff_of_true h03 (by decide) | exact iff_of_true h12 (by decide)
      | exact iff_of_true h14 (by decide) | exact iff_of_true h25 (by decide)
      | exact iff_of_false (mt Adj.symm hn40) (by decide)
      | exact iff_of_false (mt Adj.symm hn50) (by decide)
      | exact iff_of_false (mt Adj.symm hn31) (by decide)
      | exact iff_of_false (mt Adj.symm hn51) (by decide)
      | exact iff_of_false (mt Adj.symm hn32) (by decide)
      | exact iff_of_false (mt Adj.symm hn42) (by decide)
      | exact iff_of_false hn34 (by decide) | exact iff_of_false hn35 (by decide)
      | exact iff_of_false hn45 (by decide)
  exact (isEmpty_embedding_of_not_isEdgeApexCograph_of_lt hG
    not_isEdgeApexCograph_k3CoronaK2 (by rw [hcard]; simp)).false emb

end SmallObstructions

/-! ### 4. Proposition `\ref{8_vtx}` and Sublemmas 1–5 -/

section EightVertexClassification

private lemma disjoint_inducedEdges_of_disjoint_range {V : Type*} {G : SimpleGraph V}
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q)) :
    Disjoint (G.inducedEdges (Set.range p)) (G.inducedEdges (Set.range q)) := by
  refine Set.disjoint_left.mpr fun e hep heq ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    obtain ⟨_, hu, _⟩ := (G.mk_mem_inducedEdges_iff (Set.range p) u v).mp hep
    obtain ⟨_, hu', _⟩ := (G.mk_mem_inducedEdges_iff (Set.range q) u v).mp heq
    exact Set.disjoint_left.mp hdisj hu hu'

private lemma finite_of_disjoint_p4 {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q)) : Finite V :=
  Set.finite_univ_iff.mp ((range_union_range_eq_univ_of_disjoint_inducedEdges hG
    (disjoint_inducedEdges_of_disjoint_range hdisj)) ▸
      (Set.finite_range p).union (Set.finite_range q))

private lemma natCard_eq_eight_of_disjoint_p4 {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q)) :
    Nat.card V = 8 := by
  have : Finite V := finite_of_disjoint_p4 hG hdisj
  have huniv := range_union_range_eq_univ_of_disjoint_inducedEdges hG
    (disjoint_inducedEdges_of_disjoint_range hdisj)
  have hcard (f : pathGraph 4 ↪g G) : (Set.range f).ncard = 4 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ f.injective, Set.ncard_univ]; simp
  rw [← Set.ncard_univ, ← huniv, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hcard p, hcard q]

private lemma false_of_p4_disjoint_edges {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    {r : pathGraph 4 ↪g G} (hne : (Set.range r ∩ Set.range p).Nonempty)
    (hno : ∀ i j : Fin 4, r i ∈ Set.range p → r j ∈ Set.range p → ¬ G.Adj (r i) (r j)) : False := by
  have : Finite V := finite_of_disjoint_p4 hG hdisj
  have hdisj_e : Disjoint (G.inducedEdges (Set.range r)) (G.inducedEdges (Set.range p)) := by
    refine Set.disjoint_left.mpr fun e her hep ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      obtain ⟨hadj, ⟨i, rfl⟩, ⟨j, rfl⟩⟩ := (G.mk_mem_inducedEdges_iff (Set.range r) u v).mp her
      obtain ⟨_, hu, hv⟩ := (G.mk_mem_inducedEdges_iff (Set.range p) (r i) (r j)).mp hep
      exact hno i j hu hv hadj
  have huniv := range_union_range_eq_univ_of_disjoint_inducedEdges hG hdisj_e
  have hcard (f : pathGraph 4 ↪g G) : (Set.range f).ncard = 4 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ f.injective, Set.ncard_univ]; simp
  have hadd := Set.ncard_union_add_ncard_inter (Set.range r) (Set.range p)
  have hpos : 1 ≤ (Set.range r ∩ Set.range p).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr hne
  have hV := natCard_eq_eight_of_disjoint_p4 hG hdisj
  rw [huniv, Set.ncard_univ, hV, hcard r, hcard p] at hadd; omega

private lemma not_mem_range_of_mem_other {V : Type*} {G : SimpleGraph V}
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q)) (j : Fin 4) :
    q j ∉ Set.range p := fun h ↦ Set.disjoint_left.mp hdisj h ⟨j, rfl⟩

private lemma false_of_p4_one_hit {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    {i₀ j₁ j₂ j₃ : Fin 4}
    (h01 : G.Adj (p i₀) (q j₁)) (h12 : G.Adj (q j₁) (q j₂)) (h23 : G.Adj (q j₂) (q j₃))
    (hn02 : ¬ G.Adj (p i₀) (q j₂)) (hn03 : ¬ G.Adj (p i₀) (q j₃))
    (hn13 : ¬ G.Adj (q j₁) (q j₃)) : False := by
  let r := pathGraphFourEmbedding h01 h12 h23 hn02 hn03 hn13
  refine false_of_p4_disjoint_edges hG hdisj (r := r)
    ⟨p i₀, ⟨0, pathGraphFourEmbedding_zero _ _ _ _ _ _⟩, ⟨i₀, rfl⟩⟩
    fun a b ha hb hadj ↦ ?_
  have only0 : ∀ x : Fin 4, r x ∈ Set.range p → x = 0 := fun x hx ↦ by
    fin_cases x
    · exact rfl
    all_goals exact absurd hx (not_mem_range_of_mem_other hdisj _)
  rw [only0 a ha, only0 b hb] at hadj; exact G.loopless.irrefl _ hadj

private lemma false_of_p4_one_hit_mid {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    {i₀ j₀ j₁ j₃ : Fin 4}
    (h01 : G.Adj (q j₀) (q j₁)) (h12 : G.Adj (q j₁) (p i₀)) (h23 : G.Adj (p i₀) (q j₃))
    (hn02 : ¬ G.Adj (q j₀) (p i₀)) (hn03 : ¬ G.Adj (q j₀) (q j₃))
    (hn13 : ¬ G.Adj (q j₁) (q j₃)) : False := by
  let r := pathGraphFourEmbedding h01 h12 h23 hn02 hn03 hn13
  refine false_of_p4_disjoint_edges hG hdisj (r := r)
    ⟨p i₀, ⟨2, pathGraphFourEmbedding_two _ _ _ _ _ _⟩, ⟨i₀, rfl⟩⟩
    fun a b ha hb hadj ↦ ?_
  have only2 : ∀ x : Fin 4, r x ∈ Set.range p → x = 2 := fun x hx ↦ by
    fin_cases x
    · exact absurd hx (not_mem_range_of_mem_other hdisj _)
    · exact absurd hx (not_mem_range_of_mem_other hdisj _)
    · exact rfl
    · exact absurd hx (not_mem_range_of_mem_other hdisj _)
  rw [only2 a ha, only2 b hb] at hadj; exact G.loopless.irrefl _ hadj

private def revEmbedding {V : Type*} {G : SimpleGraph V} (p : pathGraph 4 ↪g G) :
    pathGraph 4 ↪g G :=
  p.comp (TauCeti.pathGraphRevIso 4).toEmbedding

@[simp] private lemma revEmbedding_zero {V : Type*} {G : SimpleGraph V} (p : pathGraph 4 ↪g G) :
    revEmbedding p 0 = p 3 := by simp [revEmbedding, TauCeti.pathGraphRevIso_apply]
@[simp] private lemma revEmbedding_one {V : Type*} {G : SimpleGraph V} (p : pathGraph 4 ↪g G) :
    revEmbedding p 1 = p 2 := by simp [revEmbedding, TauCeti.pathGraphRevIso_apply]
@[simp] private lemma revEmbedding_two {V : Type*} {G : SimpleGraph V} (p : pathGraph 4 ↪g G) :
    revEmbedding p 2 = p 1 := by simp [revEmbedding, TauCeti.pathGraphRevIso_apply]
@[simp] private lemma revEmbedding_three {V : Type*} {G : SimpleGraph V} (p : pathGraph 4 ↪g G) :
    revEmbedding p 3 = p 0 := by simp [revEmbedding, TauCeti.pathGraphRevIso_apply]

@[simp] private lemma range_revEmbedding {V : Type*} {G : SimpleGraph V} (p : pathGraph 4 ↪g G) :
    Set.range (revEmbedding p) = Set.range p := by
  ext x; simp only [Set.mem_range]; constructor <;> rintro ⟨i, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨(TauCeti.pathGraphRevIso 4).symm i, by simp [revEmbedding]⟩

/-- **Sublemma 1**: If `p 0` is adjacent to `q 0`, then `p 0` is adjacent to
every vertex of `q`. -/
theorem adj_all_of_adj_endpoint {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    (ha1 : G.Adj (p 0) (q 0)) :
    G.Adj (p 0) (q 0) ∧ G.Adj (p 0) (q 1) ∧ G.Adj (p 0) (q 2) ∧ G.Adj (p 0) (q 3) := by
  have : Finite V := finite_of_disjoint_p4 hG hdisj
  have hcard := natCard_eq_eight_of_disjoint_p4 hG hdisj
  have hq01 : G.Adj (q 0) (q 1) := q.map_adj_iff.mpr (by decide)
  have hq12 : G.Adj (q 1) (q 2) := q.map_adj_iff.mpr (by decide)
  have hq23 : G.Adj (q 2) (q 3) := q.map_adj_iff.mpr (by decide)
  have hnq02 : ¬ G.Adj (q 0) (q 2) := mt q.map_adj_iff.mp (by decide)
  have hnq03 : ¬ G.Adj (q 0) (q 3) := mt q.map_adj_iff.mp (by decide)
  have hnq13 : ¬ G.Adj (q 1) (q 3) := mt q.map_adj_iff.mp (by decide)
  have ha2 : G.Adj (p 0) (q 1) := by
    by_contra hna2; by_cases ha3 : G.Adj (p 0) (q 2)
    · by_cases ha4 : G.Adj (p 0) (q 3)
      · exact false_of_c5PlusEdge_vertices hG hcard ha4.symm ha1 hq01 hq12 hq23 ha3
          (mt Adj.symm hnq03) (mt Adj.symm hnq13) hna2 hnq02
      · exact false_of_p4_one_hit_mid hG hdisj hq23.symm ha3.symm ha1
          (mt Adj.symm ha4) (mt Adj.symm hnq03) (mt Adj.symm hnq02)
    · exact false_of_p4_one_hit hG hdisj ha1 hq01 hq12 hna2 ha3 hnq02
  have ha4 : G.Adj (p 0) (q 3) := by
    by_contra hna4; by_cases ha3 : G.Adj (p 0) (q 2)
    · exact false_of_p4_one_hit_mid hG hdisj hq23.symm ha3.symm ha1
        (mt Adj.symm hna4) (mt Adj.symm hnq03) (mt Adj.symm hnq02)
    · exact false_of_p4_one_hit hG hdisj ha2 hq12 hq23 ha3 hna4 hnq13
  have ha3 : G.Adj (p 0) (q 2) := by
    by_contra hna3
    exact false_of_c5PlusEdge_vertices hG hcard ha1.symm ha4 hq23.symm hq12.symm hq01.symm ha2
      hnq03 hnq02 hna3 (mt Adj.symm hnq13)
  exact ⟨ha1, ha2, ha3, ha4⟩

/-- **Sublemma 2**: If `p 1` is adjacent to both endpoints `q 0` and `q 3`
of `q`, then `p 1` is adjacent to `q 1` and `q 2`. -/
theorem adj_mid_of_adj_all {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    (hb1 : G.Adj (p 1) (q 0)) (hb4 : G.Adj (p 1) (q 3)) :
    G.Adj (p 1) (q 1) ∧ G.Adj (p 1) (q 2) := by
  have : Finite V := finite_of_disjoint_p4 hG hdisj
  have hcard := natCard_eq_eight_of_disjoint_p4 hG hdisj
  have hq01 : G.Adj (q 0) (q 1) := q.map_adj_iff.mpr (by decide)
  have hq12 : G.Adj (q 1) (q 2) := q.map_adj_iff.mpr (by decide)
  have hq23 : G.Adj (q 2) (q 3) := q.map_adj_iff.mpr (by decide)
  have hnq02 : ¬ G.Adj (q 0) (q 2) := mt q.map_adj_iff.mp (by decide)
  have hnq03 : ¬ G.Adj (q 0) (q 3) := mt q.map_adj_iff.mp (by decide)
  have hnq13 : ¬ G.Adj (q 1) (q 3) := mt q.map_adj_iff.mp (by decide)
  have h23 : G.Adj (p 1) (q 1) ∨ G.Adj (p 1) (q 2) := by
    by_contra hnone; rw [not_or] at hnone
    exact false_of_p4_one_hit hG hdisj hb1 hq01 hq12 hnone.1 hnone.2 hnq02
  have hb3 : G.Adj (p 1) (q 2) := by
    by_contra hnb3
    exact false_of_c5PlusEdge_vertices hG hcard hb1.symm hb4 hq23.symm hq12.symm hq01.symm
      (h23.resolve_right hnb3) hnq03 hnq02 hnb3 (mt Adj.symm hnq13)
  have hb2 : G.Adj (p 1) (q 1) := by
    by_contra hnb2
    exact false_of_c5PlusEdge_vertices hG hcard hb4.symm hb1 hq01 hq12 hq23 hb3
      (mt Adj.symm hnq03) (mt Adj.symm hnq13) hnb2 hnq02
  exact ⟨hb2, hb3⟩

private lemma adj_mid_of_not_adj_corners {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    (hna1 : ¬ G.Adj (p 0) (q 0)) (hna4 : ¬ G.Adj (p 0) (q 3))
    (hnotleaf : ¬ ∀ j : Fin 4, ¬ G.Adj (p 0) (q j)) :
    G.Adj (p 0) (q 1) ∧ G.Adj (p 0) (q 2) := by
  have hq01 : G.Adj (q 0) (q 1) := q.map_adj_iff.mpr (by decide)
  have hq12 : G.Adj (q 1) (q 2) := q.map_adj_iff.mpr (by decide)
  have hq23 : G.Adj (q 2) (q 3) := q.map_adj_iff.mpr (by decide)
  have hnq02 : ¬ G.Adj (q 0) (q 2) := mt q.map_adj_iff.mp (by decide)
  have hnq13 : ¬ G.Adj (q 1) (q 3) := mt q.map_adj_iff.mp (by decide)
  push Not at hnotleaf; obtain ⟨j, hj⟩ := hnotleaf
  have h23 : G.Adj (p 0) (q 1) ∨ G.Adj (p 0) (q 2) := by
    fin_cases j
    · exact absurd hj hna1
    · exact Or.inl hj
    · exact Or.inr hj
    · exact absurd hj hna4
  refine ⟨?_, ?_⟩
  · by_contra hna2
    exact false_of_p4_one_hit hG hdisj (h23.resolve_left hna2) hq12.symm hq01.symm
      hna2 hna1 (mt Adj.symm hnq02)
  · by_contra hna3
    exact false_of_p4_one_hit hG hdisj (h23.resolve_right hna3) hq12 hq23 hna3 hna4 hnq13

private lemma no_opposite_adj_of_no_corner_adj {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    (hna1 : ¬ G.Adj (p 0) (q 0)) (hna4 : ¬ G.Adj (p 0) (q 3))
    (hnd1 : ¬ G.Adj (p 3) (q 0)) (hnd4 : ¬ G.Adj (p 3) (q 3)) :
    (∀ j : Fin 4, ¬ G.Adj (p 0) (q j)) ∨ (∀ j : Fin 4, ¬ G.Adj (p 3) (q j)) ∨
      (∀ i : Fin 4, ¬ G.Adj (q 0) (p i)) ∨ (∀ i : Fin 4, ¬ G.Adj (q 3) (p i)) := by
  by_contra hnone; simp only [not_or] at hnone
  obtain ⟨hnal, hndl, hn1l, hn4l⟩ := hnone
  obtain ⟨ha2, _⟩ := adj_mid_of_not_adj_corners hG hdisj hna1 hna4 hnal
  have hrev_p : Disjoint (Set.range (revEmbedding p)) (Set.range q) := by simpa
  have hrev_q : Disjoint (Set.range (revEmbedding q)) (Set.range p) := by simpa using hdisj.symm
  obtain ⟨_, _⟩ := adj_mid_of_not_adj_corners hG hrev_p (by simpa using hnd1) (by simpa using hnd4)
    (by simpa using hndl)
  obtain ⟨_, h1c⟩ := adj_mid_of_not_adj_corners hG hdisj.symm
    (mt Adj.symm hna1) (mt Adj.symm hnd1) hn1l
  obtain ⟨_, h4c⟩ := adj_mid_of_not_adj_corners hG hrev_q
    (by simpa using mt Adj.symm hna4) (by simpa using mt Adj.symm hnd4) (by simpa using hn4l)
  simp only [revEmbedding_zero] at h4c
  have hq01 : G.Adj (q 0) (q 1) := q.map_adj_iff.mpr (by decide)
  have hnq13 : ¬ G.Adj (q 1) (q 3) := mt q.map_adj_iff.mp (by decide)
  have hnac : ¬ G.Adj (p 0) (p 2) := mt p.map_adj_iff.mp (by decide)
  by_cases hc2 : G.Adj (p 2) (q 1)
  · let r := pathGraphFourEmbedding h4c hc2 ha2.symm
      (mt Adj.symm hnq13) (mt Adj.symm hna4) (mt Adj.symm hnac)
    refine false_of_p4_disjoint_edges hG hdisj (r := r)
      ⟨p 2, ⟨1, pathGraphFourEmbedding_one _ _ _ _ _ _⟩, ⟨2, rfl⟩⟩ fun x y hx hy hadj ↦ ?_
    have h13 : ∀ z : Fin 4, r z ∈ Set.range p → z = 1 ∨ z = 3 := fun z hz ↦ by
      fin_cases z
      · exact absurd hz (not_mem_range_of_mem_other hdisj _)
      · exact Or.inl rfl
      · exact absurd hz (not_mem_range_of_mem_other hdisj _)
      · exact Or.inr rfl
    rcases h13 x hx with rfl | rfl <;> rcases h13 y hy with rfl | rfl <;>
      dsimp [r] at hadj
    · exact G.loopless.irrefl _ hadj
    · exact hnac hadj.symm
    · exact hnac hadj
    · exact G.loopless.irrefl _ hadj
  · let r := pathGraphFourEmbedding ha2 hq01.symm h1c hna1 hnac (mt Adj.symm hc2)
    refine false_of_p4_disjoint_edges hG hdisj (r := r)
      ⟨p 0, ⟨0, pathGraphFourEmbedding_zero _ _ _ _ _ _⟩, ⟨0, rfl⟩⟩ fun x y hx hy hadj ↦ ?_
    have h03 : ∀ z : Fin 4, r z ∈ Set.range p → z = 0 ∨ z = 3 := fun z hz ↦ by
      fin_cases z
      · exact Or.inl rfl
      · exact absurd hz (not_mem_range_of_mem_other hdisj _)
      · exact absurd hz (not_mem_range_of_mem_other hdisj _)
      · exact Or.inr rfl
    rcases h03 x hx with rfl | rfl <;> rcases h03 y hy with rfl | rfl <;>
      dsimp [r] at hadj
    · exact G.loopless.irrefl _ hadj
    · exact hnac hadj
    · exact hnac hadj.symm
    · exact G.loopless.irrefl _ hadj

private lemma degree_p0_eq_one_iff {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q)) :
    G.degree (p 0) = 1 ↔ ∀ j : Fin 4, ¬ G.Adj (p 0) (q j) := by
  have huniv := range_union_range_eq_univ_of_disjoint_inducedEdges hG
    (disjoint_inducedEdges_of_disjoint_range hdisj)
  have hp01 : G.Adj (p 0) (p 1) := p.map_adj_iff.mpr (by decide)
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨fun ⟨w, _, hw⟩ j hj ↦ ?_, fun hno ↦ ⟨p 1, hp01, fun y hy ↦ ?_⟩⟩
  · exact not_mem_range_of_mem_other hdisj j
      (((hw (q j) hj).trans (hw (p 1) hp01).symm) ▸ ⟨1, rfl⟩)
  · rcases (huniv ▸ Set.mem_univ y : y ∈ Set.range p ∪ Set.range q) with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [p.map_adj_iff] at hy
      have hi : i = 1 := by
        fin_cases i
        · exact absurd hy (by decide)
        · rfl
        · exact absurd hy (by decide)
        · exact absurd hy (by decide)
      subst hi; rfl
    · exact absurd hy (hno j)

/-- **Sublemma 3**: If none of `(p 0, q 0), (p 0, q 3), (p 3, q 0),`
`(p 3, q 3)` is an edge of `G`, then at least one of `{p 0, p 3, q 0, q 3}` has degree `1`. -/
theorem exists_deg_one_endpoint_of_no_corner_adj {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    (hna1 : ¬ G.Adj (p 0) (q 0)) (hna4 : ¬ G.Adj (p 0) (q 3))
    (hnd1 : ¬ G.Adj (p 3) (q 0)) (hnd4 : ¬ G.Adj (p 3) (q 3)) :
    G.degree (p 0) = 1 ∨ G.degree (p 3) = 1 ∨ G.degree (q 0) = 1 ∨ G.degree (q 3) = 1 := by
  have hrev_p : Disjoint (Set.range (revEmbedding p)) (Set.range q) := by simpa
  have hrev_q : Disjoint (Set.range (revEmbedding q)) (Set.range p) := by simpa using hdisj.symm
  rw [degree_p0_eq_one_iff hG hdisj, ← revEmbedding_zero p, degree_p0_eq_one_iff hG hrev_p,
    degree_p0_eq_one_iff hG hdisj.symm, ← revEmbedding_zero q, degree_p0_eq_one_iff hG hrev_q]
  simpa only [revEmbedding_zero] using no_opposite_adj_of_no_corner_adj hG hdisj hna1 hna4 hnd1 hnd4

/-- **Sublemma 4**: Under no corner edges from `p 3`, if `p 0` has no
neighbors in `q`, then `p 3` also has no neighbors in `q`. -/
theorem other_endpoint_leaf_of_leaf {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    (hnd1 : ¬ G.Adj (p 3) (q 0)) (hnd4 : ¬ G.Adj (p 3) (q 3))
    (ha_leaf : ∀ j : Fin 4, ¬ G.Adj (p 0) (q j)) :
    ∀ j : Fin 4, ¬ G.Adj (p 3) (q j) := by
  by_contra hnot
  have hrev_p : Disjoint (Set.range (revEmbedding p)) (Set.range q) := by simpa
  obtain ⟨hd2, hd3⟩ := adj_mid_of_not_adj_corners hG hrev_p
    (by simpa using hnd1) (by simpa using hnd4) (by simpa using hnot)
  simp only [revEmbedding_zero] at hd2 hd3
  have hp01 : G.Adj (p 0) (p 1) := p.map_adj_iff.mpr (by decide)
  have hp12 : G.Adj (p 1) (p 2) := p.map_adj_iff.mpr (by decide)
  have hp23 : G.Adj (p 2) (p 3) := p.map_adj_iff.mpr (by decide)
  have hnp02 : ¬ G.Adj (p 0) (p 2) := mt p.map_adj_iff.mp (by decide)
  have hnp03 : ¬ G.Adj (p 0) (p 3) := mt p.map_adj_iff.mp (by decide)
  have hnp13 : ¬ G.Adj (p 1) (p 3) := mt p.map_adj_iff.mp (by decide)
  have hq01 : G.Adj (q 0) (q 1) := q.map_adj_iff.mpr (by decide)
  have hq12 : G.Adj (q 1) (q 2) := q.map_adj_iff.mpr (by decide)
  have hq23 : G.Adj (q 2) (q 3) := q.map_adj_iff.mpr (by decide)
  have hnq02 : ¬ G.Adj (q 0) (q 2) := mt q.map_adj_iff.mp (by decide)
  have hnq13 : ¬ G.Adj (q 1) (q 3) := mt q.map_adj_iff.mp (by decide)
  have hnb3 : ¬ G.Adj (p 1) (q 2) := fun hb3 ↦
    false_of_p4_one_hit_mid hG hdisj.symm hp01 hb3 hd3.symm (ha_leaf 2) hnp03 hnp13
  have hnb2 : ¬ G.Adj (p 1) (q 1) := fun hb2 ↦
    false_of_p4_one_hit_mid hG hdisj.symm hp01 hb2 hd2.symm (ha_leaf 1) hnp03 hnp13
  have hnb4 : ¬ G.Adj (p 1) (q 3) := fun hb4 ↦
    false_of_p4_one_hit hG hdisj hb4 hq23.symm hq12.symm hnb3 hnb2 (mt Adj.symm hnq13)
  have hnb1 : ¬ G.Adj (p 1) (q 0) := fun hb1 ↦
    false_of_p4_one_hit hG hdisj hb1 hq01 hq12 hnb2 hnb3 hnq02
  have hb_no : ∀ j : Fin 4, ¬ G.Adj (p 1) (q j) := fun j ↦ by fin_cases j <;> assumption
  have hc_no : ∀ j : Fin 4, ¬ G.Adj (p 2) (q j) := fun j hcj ↦
    false_of_p4_one_hit hG hdisj.symm hcj.symm hp12.symm hp01.symm
      (mt Adj.symm (hb_no j)) (mt Adj.symm (ha_leaf j)) (mt Adj.symm hnp02)
  exact false_of_p4_one_hit hG hdisj.symm hd2.symm hp23.symm hp12.symm
    (mt Adj.symm (hc_no 1)) (mt Adj.symm (hb_no 1)) (mt Adj.symm hnp13)

private lemma adj_mid_iff_of_endpoints_leaf {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    (ha_leaf : ∀ j : Fin 4, ¬ G.Adj (p 0) (q j))
    (hd_leaf : ∀ j : Fin 4, ¬ G.Adj (p 3) (q j)) (j : Fin 4) :
    G.Adj (p 1) (q j) ↔ G.Adj (p 2) (q j) := by
  have hp01 : G.Adj (p 0) (p 1) := p.map_adj_iff.mpr (by decide)
  have hp12 : G.Adj (p 1) (p 2) := p.map_adj_iff.mpr (by decide)
  have hp23 : G.Adj (p 2) (p 3) := p.map_adj_iff.mpr (by decide)
  have hnp02 : ¬ G.Adj (p 0) (p 2) := mt p.map_adj_iff.mp (by decide)
  have hnp13 : ¬ G.Adj (p 1) (p 3) := mt p.map_adj_iff.mp (by decide)
  refine ⟨fun hbj ↦ ?_, fun hcj ↦ ?_⟩
  · by_contra hncj
    exact false_of_p4_one_hit hG hdisj.symm hbj.symm hp12 hp23
      (mt Adj.symm hncj) (mt Adj.symm (hd_leaf j)) hnp13
  · by_contra hnbj
    exact false_of_p4_one_hit hG hdisj.symm hcj.symm hp12.symm hp01.symm
      (mt Adj.symm hnbj) (mt Adj.symm (ha_leaf j)) (mt Adj.symm hnp02)

/-- **Sublemma 5**: If `p 0` and `p 3` have no neighbors in `q` and `q j` is
adjacent to `p 1` and `p 2`, then every neighbor `q k` of `q j` in `q` is also adjacent to `p 1`
and `p 2`. -/
theorem adj_mid_of_adj_mid_in_q {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    (ha_leaf : ∀ j : Fin 4, ¬ G.Adj (p 0) (q j))
    (hd_leaf : ∀ j : Fin 4, ¬ G.Adj (p 3) (q j))
    {j k : Fin 4} (hjk : (pathGraph 4).Adj j k)
    (hbj : G.Adj (p 1) (q j)) (hcj : G.Adj (p 2) (q j)) :
    G.Adj (p 1) (q k) ∧ G.Adj (p 2) (q k) := by
  have : Finite V := finite_of_disjoint_p4 hG hdisj
  have hcard := natCard_eq_eight_of_disjoint_p4 hG hdisj
  have heqv := adj_mid_iff_of_endpoints_leaf hG hdisj ha_leaf hd_leaf k
  by_contra hnot
  have hnbk : ¬ G.Adj (p 1) (q k) := fun h ↦ hnot ⟨h, heqv.mp h⟩
  have hnck : ¬ G.Adj (p 2) (q k) := fun h ↦ hnbk (heqv.mpr h)
  have hp01 : G.Adj (p 0) (p 1) := p.map_adj_iff.mpr (by decide)
  have hp12 : G.Adj (p 1) (p 2) := p.map_adj_iff.mpr (by decide)
  have hp23 : G.Adj (p 2) (p 3) := p.map_adj_iff.mpr (by decide)
  have hnp02 : ¬ G.Adj (p 0) (p 2) := mt p.map_adj_iff.mp (by decide)
  have hnp03 : ¬ G.Adj (p 0) (p 3) := mt p.map_adj_iff.mp (by decide)
  have hnp13 : ¬ G.Adj (p 1) (p 3) := mt p.map_adj_iff.mp (by decide)
  exact false_of_k3CoronaK2_vertices hG hcard hp12 hcj hbj hp01.symm hp23
    (q.map_adj_iff.mpr hjk) hnp02 (ha_leaf j) hnp03 (ha_leaf k)
    (mt Adj.symm hnp13) (hd_leaf j) (hd_leaf k) (mt Adj.symm hnbk) (mt Adj.symm hnck)

private lemma nonempty_iso_of_disjoint_p4 {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    {H : SimpleGraph (Fin 8)}
    (hL : ∀ i j : Fin 8, i.1 < 4 → j.1 < 4 → (H.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))
    (hR : ∀ i j : Fin 8, 4 ≤ i.1 → 4 ≤ j.1 → (H.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))
    (hLR : ∀ i j : Fin 4,
      G.Adj (p i) (q j) ↔ H.Adj ⟨i.1, by omega⟩ ⟨j.1 + 4, by omega⟩) :
    Nonempty (G ≃g H) := by
  have huniv := range_union_range_eq_univ_of_disjoint_inducedEdges hG
    (disjoint_inducedEdges_of_disjoint_range hdisj)
  let f : Fin 8 → V := fun i ↦ if h : i.1 < 4 then p ⟨i.1, h⟩ else q ⟨i.1 - 4, by omega⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    dsimp only [f] at hij
    by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4 <;> simp only [hi, hj, ↓reduceDIte] at hij
    · have h := congrArg (Fin.val (n := 4)) (p.injective hij); dsimp at h; exact Fin.ext h
    · exact absurd hij (Set.disjoint_iff_forall_ne.mp hdisj ⟨⟨i.1, hi⟩, rfl⟩
        ⟨⟨j.1 - 4, by omega⟩, rfl⟩)
    · exact absurd hij.symm (Set.disjoint_iff_forall_ne.mp hdisj ⟨⟨j.1, hj⟩, rfl⟩
        ⟨⟨i.1 - 4, by omega⟩, rfl⟩)
    · have h := congrArg (Fin.val (n := 4)) (q.injective hij); dsimp at h; exact Fin.ext (by omega)
  have hsurj : Function.Surjective f := fun v ↦ by
    rcases (huniv ▸ Set.mem_univ v : v ∈ Set.range p ∪ Set.range q) with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨⟨i.1, by omega⟩, ?_⟩; dsimp only [f]; simp [i.2]
    · refine ⟨⟨j.1 + 4, by omega⟩, ?_⟩; dsimp only [f]
      have h : ¬ (j.1 + 4 < 4) := by omega
      simp only [h, ↓reduceDIte]; congr 1
  have hmap : ∀ {i j : Fin 8}, G.Adj (f i) (f j) ↔ H.Adj i j := fun {i j} ↦ by
    dsimp only [f]
    by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4 <;> simp only [hi, hj, ↓reduceDIte]
    · simp only [p.map_adj_iff, pathGraph_adj, hL i j hi hj]
    · have hie : (⟨i.1, by omega⟩ : Fin 8) = i := rfl
      have hje : (⟨(j.1 - 4) + 4, by omega⟩ : Fin 8) = j := Fin.ext (by dsimp; omega)
      simpa [hie, hje] using hLR ⟨i.1, hi⟩ ⟨j.1 - 4, by omega⟩
    · have hie : (⟨(i.1 - 4) + 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
      have hje : (⟨j.1, by omega⟩ : Fin 8) = j := rfl
      rw [G.adj_comm, H.adj_comm]
      simpa [hje, hie] using hLR ⟨j.1, hj⟩ ⟨i.1 - 4, by omega⟩
    · simp only [q.map_adj_iff, pathGraph_adj, hR i j (by omega) (by omega)]; omega
  exact ⟨(⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {i j} ↦ hmap⟩ : H ≃g G).symm⟩

private lemma iso_figEightC_of_corner_adj {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    (ha1 : G.Adj (p 0) (q 0)) : Nonempty (G ≃g figEightC) := by
  have ha := adj_all_of_adj_endpoint hG hdisj ha1
  have h1 := adj_all_of_adj_endpoint hG hdisj.symm ha1.symm
  have hrev_p : Disjoint (Set.range (revEmbedding p)) (Set.range q) := by simpa
  have hrev_q : Disjoint (Set.range (revEmbedding q)) (Set.range p) := by simpa using hdisj.symm
  have hd := adj_all_of_adj_endpoint hG hrev_p (by simpa using h1.2.2.2.symm)
  have h4 := adj_all_of_adj_endpoint hG hrev_q (by simpa using ha.2.2.2.symm)
  simp only [revEmbedding_zero] at hd h4
  have hb := adj_mid_of_adj_all hG hdisj h1.2.1.symm h4.2.1.symm
  have hc := adj_mid_of_adj_all hG hrev_p (by simpa using h1.2.2.1.symm)
    (by simpa using h4.2.2.1.symm)
  simp only [revEmbedding_one] at hc
  refine nonempty_iso_of_disjoint_p4 hG hdisj (fun i j hi hj ↦ by simp; omega)
    (fun i j hi hj ↦ by simp; omega) fun i j ↦ iff_of_true ?_ (by simp)
  fin_cases i <;> fin_cases j <;> first
    | exact ha.1 | exact ha.2.1 | exact ha.2.2.1 | exact ha.2.2.2
    | exact h1.2.1.symm | exact hb.1 | exact hb.2 | exact h4.2.1.symm
    | exact h1.2.2.1.symm | exact hc.1 | exact hc.2 | exact h4.2.2.1.symm
    | exact hd.1 | exact hd.2.1 | exact hd.2.2.1 | exact hd.2.2.2

private lemma iso_figEightA_or_B_of_leaf {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G)
    {p q : pathGraph 4 ↪g G} (hdisj : Disjoint (Set.range p) (Set.range q))
    (hnd1 : ¬ G.Adj (p 3) (q 0)) (hnd4 : ¬ G.Adj (p 3) (q 3))
    (ha_leaf : ∀ j : Fin 4, ¬ G.Adj (p 0) (q j)) :
    Nonempty (G ≃g figEightA) ∨ Nonempty (G ≃g figEightB) := by
  have hd_leaf := other_endpoint_leaf_of_leaf hG hdisj hnd1 hnd4 ha_leaf
  by_cases hmid : ∃ j : Fin 4, G.Adj (p 1) (q j) ∨ G.Adj (p 2) (q j)
  · right
    obtain ⟨j₀, hj₀⟩ := hmid
    have heqv := adj_mid_iff_of_endpoints_leaf hG hdisj ha_leaf hd_leaf
    have h0 : G.Adj (p 1) (q j₀) ∧ G.Adj (p 2) (q j₀) :=
      hj₀.elim (fun h ↦ ⟨h, (heqv j₀).mp h⟩) (fun h ↦ ⟨(heqv j₀).mpr h, h⟩)
    have hprop : ∀ {u v : Fin 4}, (pathGraph 4).Walk u v →
        (G.Adj (p 1) (q u) ∧ G.Adj (p 2) (q u)) →
        (G.Adj (p 1) (q v) ∧ G.Adj (p 2) (q v)) := fun w hstart ↦ by
      induction w with
      | nil => exact hstart
      | cons huv _ ih =>
        exact ih (adj_mid_of_adj_mid_in_q hG hdisj ha_leaf hd_leaf huv hstart.1 hstart.2)
    have hall : ∀ j : Fin 4, G.Adj (p 1) (q j) ∧ G.Adj (p 2) (q j) := fun j ↦
      hprop (preconnected_pathGraph 4 j₀ j).some h0
    refine nonempty_iso_of_disjoint_p4 hG hdisj (fun i j hi hj ↦ by simp; omega)
      (fun i j hi hj ↦ by simp; omega) fun i j ↦ ?_
    fin_cases i
    · exact iff_of_false (ha_leaf j) (by simp)
    · exact iff_of_true (hall j).1 (by simp)
    · exact iff_of_true (hall j).2 (by simp)
    · exact iff_of_false (hd_leaf j) (by simp)
  · left
    push Not at hmid
    refine nonempty_iso_of_disjoint_p4 hG hdisj (fun i j hi hj ↦ by simp; omega)
      (fun i j hi hj ↦ by simp; omega) fun i j ↦ iff_of_false ?_ (by simp)
    fin_cases i
    · exact ha_leaf j
    · exact (hmid j).1
    · exact (hmid j).2
    · exact hd_leaf j

/-- **Proposition `\ref{8_vtx}`**: Every minimal forbidden induced subgraph `G` for the class of
edge-apex cographs containing two vertex-disjoint induced `P₄`s is isomorphic to one of the three
eight-vertex graphs `figEightA`, `figEightB`, or `figEightC` of Figure `\ref{cograph_8_3}`. -/
theorem iso_figEight_of_disjoint_p4 {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) :
    (∃ p q : pathGraph 4 ↪g G, Disjoint (Set.range p) (Set.range q)) →
      Nonempty (G ≃g figEightA) ∨ Nonempty (G ≃g figEightB) ∨ Nonempty (G ≃g figEightC) := by
  rintro ⟨p, q, hdisj⟩
  have hrev_p : Disjoint (Set.range (revEmbedding p)) (Set.range q) := by simpa
  have hrev_q : Disjoint (Set.range (revEmbedding q)) (Set.range p) := by simpa using hdisj.symm
  have hrev_pq : Disjoint (Set.range (revEmbedding p)) (Set.range (revEmbedding q)) := by simpa
  by_cases ha1 : G.Adj (p 0) (q 0)
  · exact Or.inr (Or.inr (iso_figEightC_of_corner_adj hG hdisj ha1))
  · by_cases ha4 : G.Adj (p 0) (q 3)
    · exact Or.inr (Or.inr (iso_figEightC_of_corner_adj hG hrev_q.symm (by simpa using ha4)))
    · by_cases hd1 : G.Adj (p 3) (q 0)
      · exact Or.inr (Or.inr (iso_figEightC_of_corner_adj hG hrev_p (by simpa using hd1)))
      · by_cases hd4 : G.Adj (p 3) (q 3)
        · exact Or.inr (Or.inr (iso_figEightC_of_corner_adj hG hrev_pq (by simpa using hd4)))
        · rcases no_opposite_adj_of_no_corner_adj hG hdisj ha1 ha4 hd1 hd4 with
            ha_l | hd_l | h1_l | h4_l
          · rcases iso_figEightA_or_B_of_leaf hG hdisj hd1 hd4 ha_l with hA | hB
            · exact Or.inl hA
            · exact Or.inr (Or.inl hB)
          · rcases iso_figEightA_or_B_of_leaf hG hrev_p
              (by simpa using ha1) (by simpa using ha4) (by simpa using hd_l) with hA | hB
            · exact Or.inl hA
            · exact Or.inr (Or.inl hB)
          · rcases iso_figEightA_or_B_of_leaf hG hdisj.symm
              (mt Adj.symm ha4) (mt Adj.symm hd4) h1_l with hA | hB
            · exact Or.inl hA
            · exact Or.inr (Or.inl hB)
          · rcases iso_figEightA_or_B_of_leaf hG hrev_q
              (by simpa using mt Adj.symm ha1) (by simpa using mt Adj.symm hd1)
              (by simpa using h4_l) with hA | hB
            · exact Or.inl hA
            · exact Or.inr (Or.inl hB)

end EightVertexClassification

end Papers.arxiv_2403_09456
