module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Pilsniak, Mariusz Wozniak, "A note
   on edge colorings distinguishing all triangles in a graph", arXiv:2407.19050,
   https://arxiv.org/abs/2407.19050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Finset.Sym
import Mathlib.Data.Set.Card

/-!
# Triangle Palettes Under Edge Colorings

This module defines the edge finset of a clique and the multiset and set palettes of a triangle
under an edge labeling of a simple graph, together with functoriality under color relabeling,
graph pullbacks, and subgraph restriction, plus the rainbow property for proper edge colorings.

## Main declarations

- `cliqueEdgeFinset`, `mem_cliqueEdgeFinset_iff`, `cliqueEdgeFinset_triple`,
  `card_cliqueEdgeFinset_of_isNClique_three`.
- `triangleMultisetPalette`, `card_triangleMultisetPalette`, `triangleMultisetPalette_triple`,
  `triangleMultisetPalette_compRight`, `triangleMultisetPalette_pullback`,
  `triangleMultisetPalette_pullback_mono`, `nodup_triangleMultisetPalette_of_isProper`.
- `triangleSetPalette`, `mem_triangleSetPalette_iff`, `triangleSetPalette_triple`,
  `triangleSetPalette_compRight`, `triangleSetPalette_pullback`,
  `triangleSetPalette_pullback_mono`, `triangleMultisetPalette_eq_iff_set_eq_of_isProper`,
  `ncard_triangleSetPalette_of_isProper`.

## Source correspondence

- `main.tex` (`arXiv:2407.19050`), Section 1 (definition of
  multiset and set palettes of triangles) and Section 2 (rainbow palettes under proper colorings).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19050

open SimpleGraph

/-! ### Edges of a clique and triangle palettes -/

section Palettes

variable {V W K K' : Type*}

/-- The finite set of edges of `G` whose endpoints both lie in a clique `T`. -/
noncomputable def cliqueEdgeFinset (G : SimpleGraph V) (T : Finset V)
    (hT : G.IsClique (T : Set V)) : Finset G.edgeSet :=
  let _ : DecidablePred (fun e : Sym2 V ↦ ¬ e.IsDiag) := Classical.decPred _
  (T.sym2.filter (fun e ↦ ¬ e.IsDiag)).attach.map
    ⟨fun e ↦ ⟨e.1, by
      obtain ⟨hmem, hnd⟩ := Finset.mem_filter.mp e.2
      induction h1 : e.1 using Sym2.ind with
      | _ u v =>
        rw [h1, Finset.mk_mem_sym2_iff] at hmem
        rw [h1, Sym2.mk_isDiag_iff] at hnd
        exact hT hmem.1 hmem.2 hnd⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

@[simp, grind =]
theorem mem_cliqueEdgeFinset_iff {G : SimpleGraph V} {T : Finset V}
    {hT : G.IsClique (T : Set V)} {e : G.edgeSet} :
    e ∈ cliqueEdgeFinset G T hT ↔ ∀ v ∈ (e : Sym2 V), v ∈ T := by
  let _ : DecidablePred (fun x : Sym2 V ↦ ¬ x.IsDiag) := Classical.decPred _
  constructor
  · intro he
    rw [cliqueEdgeFinset, Finset.mem_map] at he
    obtain ⟨⟨x, hx⟩, _, hxe⟩ := he
    have hval : x = e.1 := Subtype.mk.inj hxe
    rw [← hval]
    exact Finset.mem_sym2_iff.mp (Finset.mem_filter.mp hx).1
  · intro hmem
    rw [cliqueEdgeFinset, Finset.mem_map]
    refine ⟨⟨e.1, Finset.mem_filter.mpr
      ⟨Finset.mem_sym2_iff.mpr hmem, G.not_isDiag_of_mem_edgeSet e.2⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩

/-- Membership in `cliqueEdgeFinset` for an explicit edge `s(u, v)`. -/
theorem mem_cliqueEdgeFinset_mk_iff {G : SimpleGraph V} {T : Finset V}
    {hT : G.IsClique (T : Set V)} {u v : V} (huv : G.Adj u v) :
    (⟨s(u, v), huv⟩ : G.edgeSet) ∈ cliqueEdgeFinset G T hT ↔ u ∈ T ∧ v ∈ T := by
  simp only [mem_cliqueEdgeFinset_iff, Sym2.mem_iff]
  exact ⟨fun h ↦ ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
    fun ⟨hu, hv⟩ w hw ↦ hw.elim (· ▸ hu) (· ▸ hv)⟩

/-- For a triangle `{u, v, w}`, `cliqueEdgeFinset` consists of the three edges between `u, v, w`. -/
theorem cliqueEdgeFinset_triple [DecidableEq V] {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hT : G.IsClique (({u, v, w} : Finset V) : Set V)) :
    cliqueEdgeFinset G {u, v, w} hT =
      {⟨s(u, v), huv⟩, ⟨s(v, w), hvw⟩, ⟨s(u, w), huw⟩} := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := G.ne_of_adj he
    rw [mem_cliqueEdgeFinset_mk_iff he]
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨hx, hy⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact absurd rfl hxy
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
      · exact absurd rfl hxy
    · rintro (h | h | h)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩

/-- Every triangle in `G` has exactly 3 edges. -/
theorem card_cliqueEdgeFinset_of_isNClique_three {G : SimpleGraph V} {T : Finset V}
    (hT : G.IsNClique 3 T) : (cliqueEdgeFinset G T hT.isClique).card = 3 := by
  classical
  obtain ⟨u, v, w, huv_ne, huw_ne, hvw_ne, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
  have huv : G.Adj u v := hT.isClique (by simp) (by simp) huv_ne
  have hvw : G.Adj v w := hT.isClique (by simp) (by simp) hvw_ne
  have huw : G.Adj u w := hT.isClique (by simp) (by simp) huw_ne
  rw [cliqueEdgeFinset_triple huv hvw huw hT.isClique]
  have h1 : (⟨s(v, w), hvw⟩ : G.edgeSet) ∉ ({⟨s(u, w), huw⟩} : Finset G.edgeSet) := by
    intro hm
    have hval : s(v, w) = s(u, w) := congrArg Subtype.val (Finset.mem_singleton.mp hm)
    rcases Sym2.eq_iff.mp hval with ⟨hvu, _⟩ | ⟨hvw', _⟩
    · exact huv_ne hvu.symm
    · exact hvw_ne hvw'
  have h2 : (⟨s(u, v), huv⟩ : G.edgeSet) ∉
      ({⟨s(v, w), hvw⟩, ⟨s(u, w), huw⟩} : Finset G.edgeSet) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · have hval : s(u, v) = s(v, w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hval with ⟨huv', _⟩ | ⟨huw', _⟩
      · exact huv_ne huv'
      · exact huw_ne huw'
    · have hval : s(u, v) = s(u, w) := congrArg Subtype.val (Finset.mem_singleton.mp h)
      rcases Sym2.eq_iff.mp hval with ⟨_, hvw'⟩ | ⟨_, hvu⟩
      · exact hvw_ne hvw'
      · exact huv_ne hvu.symm
  rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]

/-- The multiset of colors appearing on the three edges of a triangle `T` under `c`. -/
noncomputable def triangleMultisetPalette {G : SimpleGraph V} (c : G.EdgeLabeling K)
    (T : Finset V) (hT : G.IsNClique 3 T) : Multiset K :=
  (cliqueEdgeFinset G T hT.isClique).val.map (fun e ↦ c e)

lemma triangleMultisetPalette_def {G : SimpleGraph V} (c : G.EdgeLabeling K)
    (T : Finset V) (hT : G.IsNClique 3 T) :
    triangleMultisetPalette c T hT = (cliqueEdgeFinset G T hT.isClique).val.map (fun e ↦ c e) := by
  rfl

/-- Every triangle multiset palette has cardinality 3. -/
@[simp]
theorem card_triangleMultisetPalette {G : SimpleGraph V} (c : G.EdgeLabeling K)
    {T : Finset V} (hT : G.IsNClique 3 T) :
    (triangleMultisetPalette c T hT).card = 3 := by
  rw [triangleMultisetPalette_def, Multiset.card_map]
  exact card_cliqueEdgeFinset_of_isNClique_three hT

/-- Membership characterization of `triangleMultisetPalette` in terms of `cliqueEdgeFinset`. -/
theorem mem_triangleMultisetPalette_iff {G : SimpleGraph V} (c : G.EdgeLabeling K)
    {T : Finset V} (hT : G.IsNClique 3 T) {a : K} :
    a ∈ triangleMultisetPalette c T hT ↔
      ∃ e ∈ cliqueEdgeFinset G T hT.isClique, c e = a := by
  rw [triangleMultisetPalette_def, Multiset.mem_map]
  rfl

/-- Membership characterization of `triangleMultisetPalette` in terms of adjacent vertices in
`T`. -/
theorem mem_triangleMultisetPalette_iff_exists_adj {G : SimpleGraph V} (c : G.EdgeLabeling K)
    {T : Finset V} (hT : G.IsNClique 3 T) {a : K} :
    a ∈ triangleMultisetPalette c T hT ↔
      ∃ u ∈ T, ∃ v ∈ T, ∃ h : G.Adj u v, c.get u v h = a := by
  rw [mem_triangleMultisetPalette_iff]
  constructor
  · rintro ⟨⟨e, he⟩, hmem, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv⟩ := (mem_cliqueEdgeFinset_mk_iff he).mp hmem
      exact ⟨u, hu, v, hv, he, rfl⟩
  · rintro ⟨u, hu, v, hv, h, rfl⟩
    exact ⟨⟨s(u, v), h⟩, (mem_cliqueEdgeFinset_mk_iff h).mpr ⟨hu, hv⟩, rfl⟩

/-- Explicit multiset palette of a triangle `{u, v, w}`. -/
theorem triangleMultisetPalette_triple [DecidableEq V] {G : SimpleGraph V}
    (c : G.EdgeLabeling K) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hT : G.IsNClique 3 ({u, v, w} : Finset V)) :
    triangleMultisetPalette c {u, v, w} hT =
      {c.get u v huv, c.get v w hvw, c.get u w huw} := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have huw_ne : u ≠ w := G.ne_of_adj huw
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  have h1 : (⟨s(v, w), hvw⟩ : G.edgeSet) ∉ ({⟨s(u, w), huw⟩} : Finset G.edgeSet) := by
    intro hm
    have hval : s(v, w) = s(u, w) := congrArg Subtype.val (Finset.mem_singleton.mp hm)
    rcases Sym2.eq_iff.mp hval with ⟨hvu, _⟩ | ⟨hvw', _⟩
    · exact huv_ne hvu.symm
    · exact hvw_ne hvw'
  have h2 : (⟨s(u, v), huv⟩ : G.edgeSet) ∉
      ({⟨s(v, w), hvw⟩, ⟨s(u, w), huw⟩} : Finset G.edgeSet) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · have hval : s(u, v) = s(v, w) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hval with ⟨huv', _⟩ | ⟨huw', _⟩
      · exact huv_ne huv'
      · exact huw_ne huw'
    · have hval : s(u, v) = s(u, w) := congrArg Subtype.val (Finset.mem_singleton.mp h)
      rcases Sym2.eq_iff.mp hval with ⟨_, hvw'⟩ | ⟨_, hvu⟩
      · exact hvw_ne hvw'
      · exact huv_ne hvu.symm
  rw [triangleMultisetPalette_def, cliqueEdgeFinset_triple huv hvw huw hT.isClique]
  rw [Finset.insert_val_of_notMem h2, Finset.insert_val_of_notMem h1, Finset.singleton_val]
  simp [EdgeLabeling.get_eq]

/-- Post-composing an edge labeling with `g` maps multiset palettes by `Multiset.map g`. -/
theorem triangleMultisetPalette_compRight {G : SimpleGraph V} (c : G.EdgeLabeling K)
    (g : K → K') {T : Finset V} (hT : G.IsNClique 3 T) :
    triangleMultisetPalette (c.compRight g) T hT =
      (triangleMultisetPalette c T hT).map g := by
  rw [triangleMultisetPalette_def, triangleMultisetPalette_def, Multiset.map_map]
  rfl

/-- Pulling back a triangle along an injective graph homomorphism preserves `IsNClique`. -/
theorem isNClique_map_of_injective {G' : SimpleGraph W} {G : SimpleGraph V}
    (f : G' →g G) (hf : Function.Injective f) {n : ℕ} {T : Finset W} (hT : G'.IsNClique n T) :
    G.IsNClique n (T.map ⟨f, hf⟩) := by
  refine ⟨?_, by rw [Finset.card_map, hT.card_eq]⟩
  intro x hx y hy hxy
  rw [Finset.coe_map, Set.mem_image] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact f.map_rel (hT.isClique hu hv (fun huv ↦ hxy (congrArg f huv)))

/-- Pulling back an edge labeling along an injective graph homomorphism preserves multiset
palettes. -/
theorem triangleMultisetPalette_pullback {G' : SimpleGraph W} {G : SimpleGraph V}
    (c : G.EdgeLabeling K) (f : G' →g G) (hf : Function.Injective f) {T : Finset W}
    (hT : G'.IsNClique 3 T) :
    triangleMultisetPalette (c.pullback f) T hT =
      triangleMultisetPalette c (T.map ⟨f, hf⟩) (isNClique_map_of_injective f hf hT) := by
  classical
  obtain ⟨u, v, w, huv_ne, huw_ne, hvw_ne, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
  have huv : G'.Adj u v := hT.isClique (by simp) (by simp) huv_ne
  have hvw : G'.Adj v w := hT.isClique (by simp) (by simp) hvw_ne
  have huw : G'.Adj u w := hT.isClique (by simp) (by simp) huw_ne
  have hmap : ({u, v, w} : Finset W).map ⟨f, hf⟩ = {f u, f v, f w} := by
    ext x
    simp
  have hT' : G.IsNClique 3 ({f u, f v, f w} : Finset V) :=
    hmap ▸ isNClique_map_of_injective f hf hT
  have h1 := triangleMultisetPalette_triple (c.pullback f) huv hvw huw hT
  have h2 := triangleMultisetPalette_triple c (f.map_rel huv) (f.map_rel hvw) (f.map_rel huw) hT'
  have hEq : triangleMultisetPalette c (({u, v, w} : Finset W).map ⟨f, hf⟩)
      (isNClique_map_of_injective f hf hT) = triangleMultisetPalette c {f u, f v, f w} hT' := by
    congr 1
  rw [hEq, h1, h2]
  rfl

/-- Restricting an edge labeling to a subgraph `H ≤ G` preserves multiset palettes. -/
theorem triangleMultisetPalette_pullback_mono {G H : SimpleGraph V} (h : H ≤ G)
    (c : G.EdgeLabeling K) {T : Finset V} (hT : H.IsNClique 3 T) :
    triangleMultisetPalette (c.pullback (Hom.ofLE h)) T hT =
      triangleMultisetPalette c T (hT.mono h) := by
  have hmap := triangleMultisetPalette_pullback c (Hom.ofLE h) Function.injective_id hT
  have hT_eq : T.map ⟨Hom.ofLE h, Function.injective_id⟩ = T := by
    ext x; simp
  rw [hmap]
  congr 1

/-- Under a proper edge coloring, every triangle is rainbow (its multiset palette has no
duplicates). -/
theorem nodup_triangleMultisetPalette_of_isProper {G : SimpleGraph V} {c : G.EdgeLabeling K}
    (hc : G.IsProperEdgeColoring c) {T : Finset V} (hT : G.IsNClique 3 T) :
    (triangleMultisetPalette c T hT).Nodup := by
  classical
  obtain ⟨u, v, w, huv_ne, huw_ne, hvw_ne, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
  have huv : G.Adj u v := hT.isClique (by simp) (by simp) huv_ne
  have hvw : G.Adj v w := hT.isClique (by simp) (by simp) hvw_ne
  have huw : G.Adj u w := hT.isClique (by simp) (by simp) huw_ne
  rw [triangleMultisetPalette_triple c huv hvw huw hT]
  rw [isProperEdgeColoring_iff_forall_adj] at hc
  have h1 : c.get u v huv ≠ c.get v w hvw := by
    intro h
    rw [EdgeLabeling.get_comm v u huv] at h
    exact huw_ne (hc v u w huv.symm hvw h)
  have h2 : c.get u v huv ≠ c.get u w huw := fun h ↦ hvw_ne (hc u v w huv huw h)
  have h3 : c.get v w hvw ≠ c.get u w huw := by
    intro h
    rw [EdgeLabeling.get_comm w v hvw, EdgeLabeling.get_comm w u huw] at h
    exact huv_ne.symm (hc w v u hvw.symm huw.symm h)
  simp [h1, h2, h3]

/-- The set of colors appearing on the edges of a triangle `T` under `c`. -/
def triangleSetPalette {G : SimpleGraph V} (c : G.EdgeLabeling K)
    (T : Finset V) (hT : G.IsNClique 3 T) : Set K :=
  {a : K | a ∈ triangleMultisetPalette c T hT}

lemma triangleSetPalette_def {G : SimpleGraph V} (c : G.EdgeLabeling K)
    (T : Finset V) (hT : G.IsNClique 3 T) :
    triangleSetPalette c T hT = {a : K | a ∈ triangleMultisetPalette c T hT} := by
  rfl

@[simp, grind =]
theorem mem_triangleSetPalette_iff {G : SimpleGraph V} (c : G.EdgeLabeling K)
    {T : Finset V} (hT : G.IsNClique 3 T) {a : K} :
    a ∈ triangleSetPalette c T hT ↔ a ∈ triangleMultisetPalette c T hT := Iff.rfl

/-- Membership characterization of `triangleSetPalette` in terms of adjacent vertices in `T`. -/
theorem mem_triangleSetPalette_iff_exists_adj {G : SimpleGraph V} (c : G.EdgeLabeling K)
    {T : Finset V} (hT : G.IsNClique 3 T) {a : K} :
    a ∈ triangleSetPalette c T hT ↔
      ∃ u ∈ T, ∃ v ∈ T, ∃ h : G.Adj u v, c.get u v h = a :=
  mem_triangleMultisetPalette_iff_exists_adj c hT

/-- Explicit set palette of a triangle `{u, v, w}`. -/
theorem triangleSetPalette_triple [DecidableEq V] {G : SimpleGraph V}
    (c : G.EdgeLabeling K) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hT : G.IsNClique 3 ({u, v, w} : Finset V)) :
    triangleSetPalette c {u, v, w} hT =
      {c.get u v huv, c.get v w hvw, c.get u w huw} := by
  ext a
  simp [mem_triangleSetPalette_iff, triangleMultisetPalette_triple c huv hvw huw hT]

/-- Post-composing an edge labeling with `g` maps set palettes by `Set.image g`. -/
theorem triangleSetPalette_compRight {G : SimpleGraph V} (c : G.EdgeLabeling K)
    (g : K → K') {T : Finset V} (hT : G.IsNClique 3 T) :
    triangleSetPalette (c.compRight g) T hT = g '' triangleSetPalette c T hT := by
  ext b
  simp [mem_triangleSetPalette_iff, triangleMultisetPalette_compRight]

/-- Pulling back an edge labeling along an injective graph homomorphism preserves set palettes. -/
theorem triangleSetPalette_pullback {G' : SimpleGraph W} {G : SimpleGraph V}
    (c : G.EdgeLabeling K) (f : G' →g G) (hf : Function.Injective f) {T : Finset W}
    (hT : G'.IsNClique 3 T) :
    triangleSetPalette (c.pullback f) T hT =
      triangleSetPalette c (T.map ⟨f, hf⟩) (isNClique_map_of_injective f hf hT) := by
  ext a
  simp [mem_triangleSetPalette_iff, triangleMultisetPalette_pullback c f hf hT]

/-- Restricting an edge labeling to a subgraph `H ≤ G` preserves set palettes. -/
theorem triangleSetPalette_pullback_mono {G H : SimpleGraph V} (h : H ≤ G)
    (c : G.EdgeLabeling K) {T : Finset V} (hT : H.IsNClique 3 T) :
    triangleSetPalette (c.pullback (Hom.ofLE h)) T hT =
      triangleSetPalette c T (hT.mono h) := by
  ext a
  simp [mem_triangleSetPalette_iff, triangleMultisetPalette_pullback_mono h c hT]

/-- Equal multiset palettes have equal underlying set palettes. -/
theorem triangleSetPalette_eq_of_multiset_eq {G : SimpleGraph V} {c : G.EdgeLabeling K}
    {T₁ T₂ : Finset V} {h₁ : G.IsNClique 3 T₁} {h₂ : G.IsNClique 3 T₂}
    (heq : triangleMultisetPalette c T₁ h₁ = triangleMultisetPalette c T₂ h₂) :
    triangleSetPalette c T₁ h₁ = triangleSetPalette c T₂ h₂ := by
  ext a
  simp [mem_triangleSetPalette_iff, heq]

/-- Under a proper edge coloring, two triangles have the same multiset palette iff they have the
same set palette. -/
theorem triangleMultisetPalette_eq_iff_set_eq_of_isProper {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : G.IsProperEdgeColoring c) {T₁ T₂ : Finset V}
    {h₁ : G.IsNClique 3 T₁} {h₂ : G.IsNClique 3 T₂} :
    triangleMultisetPalette c T₁ h₁ = triangleMultisetPalette c T₂ h₂ ↔
      triangleSetPalette c T₁ h₁ = triangleSetPalette c T₂ h₂ := by
  refine ⟨triangleSetPalette_eq_of_multiset_eq, fun hset ↦ ?_⟩
  rw [Multiset.Nodup.ext (nodup_triangleMultisetPalette_of_isProper hc h₁)
    (nodup_triangleMultisetPalette_of_isProper hc h₂)]
  intro a
  exact Set.ext_iff.mp hset a

/-- Every triangle set palette is finite. -/
theorem finite_triangleSetPalette {G : SimpleGraph V} (c : G.EdgeLabeling K)
    {T : Finset V} (hT : G.IsNClique 3 T) :
    (triangleSetPalette c T hT).Finite := by
  classical
  have hEq : triangleSetPalette c T hT = ((triangleMultisetPalette c T hT).toFinset : Set K) := by
    ext a
    simp
  rw [hEq]
  exact Finset.finite_toSet _

/-- Under a proper edge coloring, every triangle set palette has cardinality 3 (rainbow). -/
theorem ncard_triangleSetPalette_of_isProper {G : SimpleGraph V} {c : G.EdgeLabeling K}
    (hc : G.IsProperEdgeColoring c) {T : Finset V} (hT : G.IsNClique 3 T) :
    (triangleSetPalette c T hT).ncard = 3 := by
  classical
  have hEq : triangleSetPalette c T hT = ((triangleMultisetPalette c T hT).toFinset : Set K) := by
    ext a
    simp
  rw [hEq, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (nodup_triangleMultisetPalette_of_isProper hc hT),
    card_triangleMultisetPalette]

end Palettes

end Papers.arxiv_2407_19050
