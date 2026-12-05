module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Eghbal, Badri N. Vellambi, Lawrence
   Ong, Parastoo Sadeghi, "Group Complete-$\{s\}$ Pliable Index Coding", arXiv:2405.07151 (v1),
   https://arxiv.org/abs/2405.07151v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07151.Defs

/-!
# Digraph Layering, Graph Properties, Emulation Closure, and MAIS Tools

This module develops the structural digraph properties, emulation-closure invariance, and
MAIS-decoding reductions for $g$-group complete-$\{s\}$ pliable index coding
(`arXiv:2405.07151v1`, Sections III--IV and Appendix A):

1. **Layering characterization (Rules R1$'$, R2$'$, R3$'$)**: `layerStep_eq_of_ge`,
   `nodeLayer_eq_one_add_sup`, `mem_layerNodes_one_iff_isSource`, `mem_layerNodes_succ_iff`, and
   `isSink_of_mem_maxLayer`.
2. **Lemma 1 (`lem:GraphProperties`) and Corollaries 1--2**: properties P1--P6
   (`lemma1_graphProperties`), absence of intra-layer arcs (`not_adj_of_nodeLayer_eq`), and
   source/sink side-information exclusions (`corollary2_source_sink_notMem_sideInfo`).
3. **Lemma 2 (`lem:AppendDecChoice`), Remark 1, and Corollary 3 (`cor:appendmessages`)**:
   `maisSize_mono`, `maisSize_appendDecChoice`, `maisSize_emulationClosure`, and
   `maisSize_eq_of_subset_emulationClosure`.
4. **Lemmas 3 and 4 (`lem:decodetomais`, `lem:maistodecode`)**: `card_emulatedDecoded_le_maisSize`,
   `lemma3_decodeToMAIS`, and `lemma4_maisToDecode`.

## Main declarations

- `Papers.arxiv_2405_07151.layerStep_eq_of_ge`,
  `Papers.arxiv_2405_07151.nodeLayer_eq_one_add_sup`,
  `Papers.arxiv_2405_07151.mem_layerNodes_one_iff_isSource`,
  `Papers.arxiv_2405_07151.mem_layerNodes_succ_iff`,
  `Papers.arxiv_2405_07151.isSink_of_mem_maxLayer`
- `Papers.arxiv_2405_07151.lemma1_graphProperties`,
  `Papers.arxiv_2405_07151.not_adj_of_nodeLayer_eq`,
  `Papers.arxiv_2405_07151.corollary2_source_sink_notMem_sideInfo`
- `Papers.arxiv_2405_07151.maisSize_mono`,
  `Papers.arxiv_2405_07151.maisSize_appendDecChoice`,
  `Papers.arxiv_2405_07151.maisSize_emulationClosure`,
  `Papers.arxiv_2405_07151.maisSize_eq_of_subset_emulationClosure`
- `Papers.arxiv_2405_07151.card_emulatedDecoded_le_maisSize`,
  `Papers.arxiv_2405_07151.lemma3_decodeToMAIS`,
  `Papers.arxiv_2405_07151.lemma4_maisToDecode`

## Source correspondence

- `main.tex` (`arXiv:2405.07151v1`):
  - Section III (lines 205--212): Rules R1$'$--R3$'$.
  - Lemma 1 (`\label{lem:GraphProperties}`, lines 214--244) and Corollaries 1--2 (lines 246--251).
  - Lemma 2 (`\label{lem:AppendDecChoice}`, lines 255--262, Appendix lines 522--534), Remark 1
    (lines 266--269), and Corollary 3 (`\label{cor:appendmessages}`, lines 270--273).
  - Lemma 3 (`\label{lem:decodetomais}`, lines 305--318) and Lemma 4 (`\label{lem:maistodecode}`,
    lines 320--328).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Corollary 4 in `IncrementMAIS.lean`).
-/

public section

namespace Papers.arxiv_2405_07151

open Finset Function Relation

/-! ### 1. Layering characterization (Rules R1$'$, R2$'$, R3$'$) -/

/-- Strong-induction stabilization of `layerStep` along a topological ordering `σ` of `G`. -/
theorem layerStep_eq_of_topSort_le {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    (σ : G ≃ Fin (Fintype.card G))
    (hσ : ∀ ⦃u v : G⦄, ((picodDigraph D).induce (G : Set (NodeRep D))).Adj u v → σ u < σ v) :
    ∀ n : ℕ, ∀ (v : NodeRep D) (hv : v ∈ G), (σ ⟨v, hv⟩).1 = n → ∀ k : ℕ, n ≤ k →
      layerStep D G k v = layerStep D G n v := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv hn k hk; rcases n with _ | m'
    · have hfilt : (G.filter fun u ↦ (picodDigraph D).Adj u v) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
          have hadj : ((picodDigraph D).induce (G : Set (NodeRep D))).Adj
              ⟨u, (mem_filter.mp hu).1⟩ ⟨v, hv⟩ :=
            Digraph.induce_adj.mpr (mem_filter.mp hu).2
          have := Fin.lt_def.mp (hσ hadj); omega
      rcases k with _ | k'
      · rfl
      · rw [layerStep_succ, layerStep_zero, hfilt, sup_empty, Nat.bot_eq_zero, add_zero]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [layerStep_succ]; congr 1
      refine Finset.sup_congr rfl fun u hu ↦ ?_; rw [mem_filter] at hu
      have hlt : (σ ⟨u, hu.1⟩).1 < m' + 1 :=
        hn ▸ Fin.lt_def.mp (hσ (Digraph.induce_adj.mpr hu.2))
      have hle_m : (σ ⟨u, hu.1⟩).1 ≤ m' := Nat.lt_succ_iff.mp hlt
      exact (ih _ hlt u hu.1 rfl k' (hle_m.trans (Nat.le_of_succ_le_succ hk))).trans
        (ih _ hlt u hu.1 rfl m' hle_m).symm

/-- `layerStep D G k v` stabilizes to `layerStep D G G.card v` on acyclic `G` for `G.card ≤ k`. -/
theorem layerStep_eq_of_ge {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} (hG : IsDistinctLabelAcyclic D G)
    {v : NodeRep D} (hv : v ∈ G) {k : ℕ} (hk : G.card ≤ k) :
    layerStep D G k v = layerStep D G G.card v := by
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin
    (D := (picodDigraph D).induce (G : Set (NodeRep D)))).mp (isDistinctLabelAcyclic_iff.mp hG).1
  have hlt : (σ ⟨v, hv⟩).1 < G.card := Nat.lt_of_lt_of_eq (σ ⟨v, hv⟩).isLt (Fintype.card_coe G)
  exact (layerStep_eq_of_topSort_le σ hσ _ v hv rfl k (hlt.le.trans hk)).trans
    (layerStep_eq_of_topSort_le σ hσ _ v hv rfl G.card hlt.le).symm

/-- Fixed-point layer equation on acyclic `G`: `nodeLayer D G v = 1 + sup_{u → v} nodeLayer u`. -/
theorem nodeLayer_eq_one_add_sup {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} (hG : IsDistinctLabelAcyclic D G) {v : NodeRep D} (hv : v ∈ G) :
    nodeLayer D G v = 1 + (G.filter fun u ↦ (picodDigraph D).Adj u v).sup (nodeLayer D G) := by
  have hstab := (layerStep_eq_of_ge hG hv (Nat.le_succ _)).symm
  simp only [nodeLayer_def, hv, ↓reduceIte]; rw [hstab, layerStep_succ]; congr 1
  exact Finset.sup_congr rfl fun u hu ↦ by simp [nodeLayer_def, (mem_filter.mp hu).1]

/-- **Rule R1$'$**: layer $1$ of acyclic `G` consists of sources of `(picodDigraph D).induce G`. -/
theorem mem_layerNodes_one_iff_isSource {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} (hG : IsDistinctLabelAcyclic D G) {v : NodeRep D} :
    v ∈ layerNodes D G 1 ↔
      ∃ hv : v ∈ G, ((picodDigraph D).induce (G : Set (NodeRep D))).IsSource ⟨v, hv⟩ := by
  rw [mem_layerNodes_iff]; constructor
  · rintro ⟨hv, hlay⟩; refine ⟨hv, Digraph.isSource_iff.mpr fun u hadj ↦ ?_⟩
    rw [nodeLayer_eq_one_add_sup hG hv] at hlay
    have hsup : (G.filter fun w ↦ (picodDigraph D).Adj w v).sup (nodeLayer D G) = 0 := by omega
    have hle : nodeLayer D G u.1 ≤ 0 :=
      hsup ▸ Finset.le_sup (f := nodeLayer D G) (mem_filter.mpr ⟨u.2, Digraph.induce_adj.mp hadj⟩)
    have := nodeLayer_pos_of_mem u.2; omega
  · rintro ⟨hv, hsrc⟩; refine ⟨hv, ?_⟩; rw [nodeLayer_eq_one_add_sup hG hv]
    have hfilt : (G.filter fun u ↦ (picodDigraph D).Adj u v) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun u hu ↦
        hsrc ⟨u, (mem_filter.mp hu).1⟩ (Digraph.induce_adj.mpr (mem_filter.mp hu).2)
    rw [hfilt, sup_empty, Nat.bot_eq_zero, add_zero]

/-- **Rule R2$'$**: for `i ≥ 1`, layer `i + 1` of acyclic `G` consists of nodes in `G` whose
in-neighbors in `G` lie in layers `≤ i`, with at least one in-neighbor in layer `i`. -/
theorem mem_layerNodes_succ_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} (hG : IsDistinctLabelAcyclic D G) {i : ℕ} (hi : 1 ≤ i)
    {v : NodeRep D} :
    v ∈ layerNodes D G (i + 1) ↔
      v ∈ G ∧ (∀ u ∈ G, (picodDigraph D).Adj u v → nodeLayer D G u ≤ i) ∧
        ∃ u ∈ G, (picodDigraph D).Adj u v ∧ nodeLayer D G u = i := by
  rw [mem_layerNodes_iff]; constructor
  · rintro ⟨hv, hlay⟩; rw [nodeLayer_eq_one_add_sup hG hv] at hlay
    have hsup : (G.filter fun u ↦ (picodDigraph D).Adj u v).sup (nodeLayer D G) = i := by omega
    have hne : (G.filter fun u ↦ (picodDigraph D).Adj u v).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sup_empty, Nat.bot_eq_zero] at hsup; omega
    obtain ⟨u0, hu0, hmax⟩ := Finset.exists_mem_eq_sup _ hne (nodeLayer D G)
    rw [mem_filter] at hu0
    exact ⟨hv, fun u hu hadj ↦ hsup ▸ Finset.le_sup (f := nodeLayer D G)
      (mem_filter.mpr ⟨hu, hadj⟩), u0, hu0.1, hu0.2, hmax.symm.trans hsup⟩
  · rintro ⟨hv, hle, u0, hu0, hadj0, hlay0⟩; refine ⟨hv, ?_⟩
    rw [nodeLayer_eq_one_add_sup hG hv]
    have h1 : (G.filter fun u ↦ (picodDigraph D).Adj u v).sup (nodeLayer D G) ≤ i :=
      Finset.sup_le fun u hu ↦ hle u (mem_filter.mp hu).1 (mem_filter.mp hu).2
    have h2 : i ≤ (G.filter fun u ↦ (picodDigraph D).Adj u v).sup (nodeLayer D G) :=
      hlay0 ▸ Finset.le_sup (f := nodeLayer D G) (mem_filter.mpr ⟨hu0, hadj0⟩)
    omega

/-! ### 2. Lemma 1 (Properties P1–P6), Rule R3$'$, and Corollaries 1 & 2 -/

/-- **Property P1** (`lem:GraphProperties`): any arc `u → v` in `G` satisfies
`nodeLayer D G u < nodeLayer D G v`. -/
theorem nodeLayer_lt_of_adj {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} (hG : IsDistinctLabelAcyclic D G) {u v : NodeRep D}
    (hu : u ∈ G) (hv : v ∈ G) (hadj : (picodDigraph D).Adj u v) :
    nodeLayer D G u < nodeLayer D G v := by
  rw [nodeLayer_eq_one_add_sup hG hv]
  have hle : nodeLayer D G u ≤
      (G.filter fun w ↦ (picodDigraph D).Adj w v).sup (nodeLayer D G) :=
    Finset.le_sup (f := nodeLayer D G) (mem_filter.mpr ⟨hu, hadj⟩)
  omega

/-- **Rule R3$'$**: every node in `layerNodes D G (maxLayer D G)` is a sink of `induce G`. -/
theorem isSink_of_mem_maxLayer {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} (hG : IsDistinctLabelAcyclic D G) {v : NodeRep D}
    (hv : v ∈ layerNodes D G (maxLayer D G)) :
    ((picodDigraph D).induce (G : Set (NodeRep D))).IsSink ⟨v, (mem_layerNodes_iff.mp hv).1⟩ := by
  obtain ⟨hvG, hvlay⟩ := mem_layerNodes_iff.mp hv; rw [Digraph.isSink_iff]; intro w hadj
  have hlt := nodeLayer_lt_of_adj hG hvG w.2 (Digraph.induce_adj.mp hadj)
  have hle : nodeLayer D G w.1 ≤ maxLayer D G := maxLayer_def D G ▸ Finset.le_sup w.2; omega

/-- **Property P2** (`lem:GraphProperties`): `nodeLayer D G v ≤ nodeLayer D G u` implies
`v.msg ∉ sideInfoMessages g u.rcvr`. -/
theorem notMem_sideInfoMessages_of_nodeLayer_le {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    (hG : IsDistinctLabelAcyclic D G) {v u : NodeRep D} (hv : v ∈ G) (hu : u ∈ G)
    (hle : nodeLayer D G v ≤ nodeLayer D G u) :
    v.msg ∉ sideInfoMessages g u.rcvr := fun hmem ↦ by
  have := nodeLayer_lt_of_adj hG hu hv ((picodDigraph_adj u v).mpr hmem); omega

/-- **Property P3** (`lem:GraphProperties`, adjacency): equal `rcvr` gives equal out-edges. -/
theorem picodDigraph_adj_iff_of_rcvr_eq {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {u₁ u₂ : NodeRep D}
    (hrcvr : u₁.rcvr = u₂.rcvr) (w : NodeRep D) :
    (picodDigraph D).Adj u₁ w ↔ (picodDigraph D).Adj u₂ w := by simp only [picodDigraph_adj, hrcvr]

/-- **Property P3** (`lem:GraphProperties`, set): equal `rcvr` gives equal out-neighbor sets. -/
theorem outNeighborSet_eq_of_rcvr_eq {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {u₁ u₂ : NodeRep D}
    (hrcvr : u₁.rcvr = u₂.rcvr) :
    (picodDigraph D).outNeighborSet u₁ = (picodDigraph D).outNeighborSet u₂ := by
  ext w; simpa only [Digraph.mem_outNeighborSet_iff] using picodDigraph_adj_iff_of_rcvr_eq hrcvr w

/-- **Property P3** (`lem:GraphProperties`, induced): equal `rcvr` gives equal induced out-sets. -/
theorem induce_outNeighborSet_eq_of_rcvr_eq {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)} {u₁ u₂ : G}
    (hrcvr : u₁.1.rcvr = u₂.1.rcvr) :
    ((picodDigraph D).induce (G : Set (NodeRep D))).outNeighborSet u₁ =
      ((picodDigraph D).induce (G : Set (NodeRep D))).outNeighborSet u₂ := by
  ext w; simpa only [Digraph.mem_outNeighborSet_iff, Digraph.induce_adj] using
    picodDigraph_adj_iff_of_rcvr_eq hrcvr w.1

/-- **Property P4** (`lem:GraphProperties`, adjacency): equal `msgGroup` gives equal in-edges. -/
theorem picodDigraph_adj_iff_of_msgGroup_eq {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {v₁ v₂ : NodeRep D}
    (hgrp : msgGroup v₁.msg = msgGroup v₂.msg) (u : NodeRep D) :
    (picodDigraph D).Adj u v₁ ↔ (picodDigraph D).Adj u v₂ := by
  simp only [picodDigraph_adj, mem_sideInfoMessages_iff, hgrp]

/-- **Property P4** (`lem:GraphProperties`, set): equal `msgGroup` gives equal in-neighbor sets. -/
theorem inNeighborSet_eq_of_msgGroup_eq {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {v₁ v₂ : NodeRep D}
    (hgrp : msgGroup v₁.msg = msgGroup v₂.msg) :
    (picodDigraph D).inNeighborSet v₁ = (picodDigraph D).inNeighborSet v₂ := by
  ext u; simpa only [Digraph.mem_inNeighborSet_iff] using picodDigraph_adj_iff_of_msgGroup_eq hgrp u

/-- **Property P4** (`lem:GraphProperties`, induced): equal `msgGroup` gives equal induced
in-neighbor sets. -/
theorem induce_inNeighborSet_eq_of_msgGroup_eq {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)} {v₁ v₂ : G}
    (hgrp : msgGroup v₁.1.msg = msgGroup v₂.1.msg) :
    ((picodDigraph D).induce (G : Set (NodeRep D))).inNeighborSet v₁ =
      ((picodDigraph D).induce (G : Set (NodeRep D))).inNeighborSet v₂ := by
  ext u; simpa only [Digraph.mem_inNeighborSet_iff, Digraph.induce_adj] using
    picodDigraph_adj_iff_of_msgGroup_eq hgrp u.1

/-- Two nodes in `G` with the same message group lie in the same layer of `G`. -/
theorem nodeLayer_eq_of_msgGroup_eq {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} (hG : IsDistinctLabelAcyclic D G) {v₁ v₂ : NodeRep D}
    (hv₁ : v₁ ∈ G) (hv₂ : v₂ ∈ G) (hgrp : msgGroup v₁.msg = msgGroup v₂.msg) :
    nodeLayer D G v₁ = nodeLayer D G v₂ := by
  rw [nodeLayer_eq_one_add_sup hG hv₁, nodeLayer_eq_one_add_sup hG hv₂]
  congr 2; ext u; simp only [mem_filter, picodDigraph_adj, mem_sideInfoMessages_iff, hgrp]

/-- **Property P5** (`lem:GraphProperties`): group `i` is partially present in ≤ 1 layer. -/
theorem eq_of_isGroupPartiallyPresentInLayer {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    (hG : IsDistinctLabelAcyclic D G) {i : Fin m} {x y : ℕ}
    (hx : IsGroupPartiallyPresentInLayer D G i x)
    (hy : IsGroupPartiallyPresentInLayer D G i y) : x = y := by
  obtain ⟨jx, hjx⟩ := Finset.card_pos.mp (isGroupPartiallyPresentInLayer_iff.mp hx).1
  obtain ⟨jy, hjy⟩ := Finset.card_pos.mp (isGroupPartiallyPresentInLayer_iff.mp hy).1
  rw [mem_inter, mem_groupMessages_iff, mem_nodeMessages_iff] at hjx hjy
  rcases hjx with ⟨hgrpx, vx, hvx, rfl⟩; rcases hjy with ⟨hgrpy, vy, hvy, rfl⟩
  rw [mem_layerNodes_iff] at hvx hvy; rw [← hvx.2, ← hvy.2]
  exact nodeLayer_eq_of_msgGroup_eq hG hvx.1 hvy.1 (hgrpx.trans hgrpy.symm)

/-- **Property P6** (`lem:GraphProperties`): `nodeMessages G` is disjoint from every sink's side
information in `(picodDigraph D).induce G`. -/
theorem disjoint_nodeMessages_sideInfoMessages_of_isSink {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)} {v : G}
    (hv : ((picodDigraph D).induce (G : Set (NodeRep D))).IsSink v) :
    Disjoint (nodeMessages G) (sideInfoMessages g v.1.rcvr) := by
  rw [disjoint_left]; intro j hjG hjside
  obtain ⟨u, hu, rfl⟩ := mem_nodeMessages_iff.mp hjG
  exact hv ⟨u, hu⟩ (Digraph.induce_adj.mpr ((picodDigraph_adj v.1 u).mpr hjside))

/-- **Lemma 1** (`lem:GraphProperties`, `main.tex`, lines 214--244): properties P1--P6 for any
MAIS `G` of $G_{\mathcal{D}}$. -/
theorem lemma1_graphProperties {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} (hG : IsMAIS D G) :
    (∀ ⦃u v : NodeRep D⦄, u ∈ G → v ∈ G → (picodDigraph D).Adj u v →
      nodeLayer D G u < nodeLayer D G v) ∧
    (∀ ⦃v u : NodeRep D⦄, v ∈ G → u ∈ G → nodeLayer D G v ≤ nodeLayer D G u →
      v.msg ∉ sideInfoMessages g u.rcvr) ∧
    (∀ ⦃u₁ u₂ : NodeRep D⦄, u₁.rcvr = u₂.rcvr →
      (picodDigraph D).outNeighborSet u₁ = (picodDigraph D).outNeighborSet u₂) ∧
    (∀ ⦃v₁ v₂ : NodeRep D⦄, msgGroup v₁.msg = msgGroup v₂.msg →
      (picodDigraph D).inNeighborSet v₁ = (picodDigraph D).inNeighborSet v₂) ∧
    (∀ ⦃i : Fin m⦄ ⦃x y : ℕ⦄,
      IsGroupPartiallyPresentInLayer D G i x → IsGroupPartiallyPresentInLayer D G i y → x = y) ∧
    (∀ ⦃v : G⦄, ((picodDigraph D).induce (G : Set (NodeRep D))).IsSink v →
      Disjoint (nodeMessages G) (sideInfoMessages g v.1.rcvr)) :=
  have hGdla := (isMAIS_iff.mp hG).1
  ⟨fun _ _ ↦ nodeLayer_lt_of_adj hGdla, fun _ _ ↦ notMem_sideInfoMessages_of_nodeLayer_le hGdla,
   fun _ _ ↦ outNeighborSet_eq_of_rcvr_eq, fun _ _ ↦ inNeighborSet_eq_of_msgGroup_eq,
   fun _ _ _ ↦ eq_of_isGroupPartiallyPresentInLayer hGdla,
   fun _ ↦ disjoint_nodeMessages_sideInfoMessages_of_isSink⟩

/-- **Corollary 1** (`main.tex`, lines 246--248): no directed edges lie within a single layer. -/
theorem not_adj_of_nodeLayer_eq {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} (hG : IsDistinctLabelAcyclic D G) {u v : NodeRep D}
    (hu : u ∈ G) (hv : v ∈ G) (hlay : nodeLayer D G u = nodeLayer D G v) :
    ¬ (picodDigraph D).Adj u v := fun hadj ↦ by
  have := nodeLayer_lt_of_adj hG hu hv hadj; omega

/-- **Corollary 2** (`main.tex`, lines 249--251): source labels avoid all side information in
`G`, and sink side information avoids all message labels of `G`. -/
theorem corollary2_source_sink_notMem_sideInfo {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    (hG : IsDistinctLabelAcyclic D G) :
    (∀ ⦃v : G⦄, ((picodDigraph D).induce (G : Set (NodeRep D))).IsSource v →
      ∀ ⦃u : NodeRep D⦄, u ∈ G → v.1.msg ∉ sideInfoMessages g u.rcvr) ∧
    (∀ ⦃u : NodeRep D⦄, u ∈ G → ∀ ⦃v : G⦄,
      ((picodDigraph D).induce (G : Set (NodeRep D))).IsSink v →
      u.msg ∉ sideInfoMessages g v.1.rcvr) := by
  refine ⟨fun v hv u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hv1 := (mem_layerNodes_one_iff_isSource hG).mpr ⟨v.2, hv⟩
    exact notMem_sideInfoMessages_of_nodeLayer_le hG v.2 hu
      ((mem_layerNodes_iff.mp hv1).2 ▸ nodeLayer_pos_of_mem hu)
  · exact disjoint_left.mp (disjoint_nodeMessages_sideInfoMessages_of_isSink hv)
      (mem_nodeMessages_iff.mpr ⟨u, hu, rfl⟩)

/-! ### 3. Lemma 2 (`lem:AppendDecChoice`): monotonicity and appending emulated messages -/

private theorem card_le_maisSize_of_rank {m s g : ℕ}
    {α : Type*} {S : Finset α} {msg : α → Fin (m * g)} (hinj_msg : (S : Set α).InjOn msg)
    {D : Receiver m s → Finset (Fin (m * g))} (f : S → NodeRep D)
    (hf_msg : ∀ u : S, (f u).msg = msg u.1)
    (ρ : S → ℕ) (hρ : ∀ ⦃u w : S⦄, (picodDigraph D).Adj (f u) (f w) → ρ u < ρ w) :
    S.card ≤ maisSize D := by
  classical
  have hf_inj : Injective f := fun u w h ↦ Subtype.ext <|
    hinj_msg u.2 w.2 ((hf_msg u).symm.trans ((congrArg NodeRep.msg h).trans (hf_msg w)))
  let G' : Finset (NodeRep D) := S.attach.map ⟨f, hf_inj⟩
  have hinv_ex : ∀ y : G', ∃ u : S, f u = y.1 := fun y ↦ by
    have hy := y.2; simp only [G', mem_map, mem_attach, true_and] at hy; exact hy
  let inv : G' → S := fun y ↦ Classical.choose (hinv_ex y)
  have hinv : ∀ y : G', f (inv y) = y.1 := fun y ↦ Classical.choose_spec (hinv_ex y)
  let φ : ((picodDigraph D).induce (G' : Set (NodeRep D))).Hom ⟨fun a b : ℕ ↦ a < b⟩ :=
    ⟨fun y ↦ ρ (inv y), fun hadj ↦ hρ (by rw [hinv, hinv]; exact Digraph.induce_adj.mp hadj)⟩
  have hG' : IsDistinctLabelAcyclic D G' := by
    rw [isDistinctLabelAcyclic_iff]
    refine ⟨φ.isAcyclic_of_codomain
      (Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ h⟩),
      fun a ha b hb hab ↦ ?_⟩
    simp only [G', Finset.mem_coe, mem_map, mem_attach, true_and] at ha hb
    rcases ha with ⟨ua, rfl⟩; rcases hb with ⟨wb, rfl⟩
    exact congrArg f (Subtype.ext (hinj_msg ua.2 wb.2
      ((hf_msg ua).symm.trans (hab.trans (hf_msg wb)))))
  simpa [G'] using hG'.card_le_maisSize

/-- Monotonicity of `maisSize` under pointwise inclusion of decoding choice maps. -/
theorem maisSize_mono {m s g : ℕ} {D₁ D₂ : Receiver m s → Finset (Fin (m * g))}
    (hsub : ∀ x : Receiver m s, D₁ x ⊆ D₂ x) : maisSize D₁ ≤ maisSize D₂ := by
  obtain ⟨G, hG⟩ := exists_isMAIS D₁
  obtain ⟨hGdla, hcard⟩ := isMAIS_iff.mp hG
  obtain ⟨hGacyc, hGinj⟩ := isDistinctLabelAcyclic_iff.mp hGdla
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin
    (D := (picodDigraph D₁).induce (G : Set (NodeRep D₁)))).mp hGacyc
  rw [← hcard]
  exact card_le_maisSize_of_rank hGinj
    (fun u ↦ ⟨u.1.rcvr, u.1.msg, hsub u.1.rcvr u.1.mem_choice⟩) (fun _ ↦ rfl)
    (fun u ↦ (σ u).1) fun _ _ hadj ↦ by
      rw [picodDigraph_adj] at hadj
      exact Fin.lt_def.mp (hσ (Digraph.induce_adj.mpr ((picodDigraph_adj _ _).mpr hadj)))

/-- Appending a non-side-information message preserves `IsGenDecodingChoice`. -/
theorem isGenDecodingChoice_appendDecChoice {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsGenDecodingChoice m s g t D)
    {r : Receiver m s} {j : Fin (m * g)} (hj : j ∉ sideInfoMessages g r) :
    IsGenDecodingChoice m s g t (appendDecChoice D r j) := by
  have hDs := isGenDecodingChoice_iff.mp hD
  rw [isGenDecodingChoice_iff]
  intro x
  by_cases hx : x = r
  · subst hx; rw [appendDecChoice_self]
    exact ⟨disjoint_insert_left.mpr ⟨hj, (hDs x).1⟩,
      (hDs x).2.trans (card_le_card (subset_insert _ _))⟩
  · rw [appendDecChoice_of_ne D j hx]; exact hDs x

/-- **Lemma 2** (`lem:AppendDecChoice`, `main.tex`, lines 255--262, Appendix lines 522--534):
appending a message `j ∈ D r₁` emulated by `r` from `r₁` leaves `maisSize` unchanged. -/
theorem maisSize_appendDecChoice {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (hD : ∀ x : Receiver m s, Disjoint (D x) (sideInfoMessages g x))
    {r r₁ : Receiver m s} {j : Fin (m * g)}
    (hcan : CanEmulate g D r r₁) (hj₁ : j ∈ D r₁) :
    maisSize (appendDecChoice D r j) = maisSize D := by
  classical
  refine le_antisymm ?_ (maisSize_mono fun x k hk ↦ ?_)
  · let Dapp := appendDecChoice D r j
    obtain ⟨G, hG⟩ := exists_isMAIS Dapp
    obtain ⟨hGdla, hcard⟩ := isMAIS_iff.mp hG
    obtain ⟨hGacyc, hGinj⟩ := isDistinctLabelAcyclic_iff.mp hGdla
    rw [← hcard]
    by_cases hall : ∀ w ∈ G, w.msg ∈ D w.rcvr
    · obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin
        (D := (picodDigraph Dapp).induce (G : Set (NodeRep Dapp)))).mp hGacyc
      exact card_le_maisSize_of_rank hGinj (fun u ↦ ⟨u.1.rcvr, u.1.msg, hall u.1 u.2⟩)
        (fun _ ↦ rfl) (fun u ↦ (σ u).1) fun _ _ hadj ↦ by
          rw [picodDigraph_adj] at hadj
          exact Fin.lt_def.mp (hσ (Digraph.induce_adj.mpr ((picodDigraph_adj _ _).mpr hadj)))
    push Not at hall; obtain ⟨v0, hv0G, hv0_not⟩ := hall
    have hv0_rcvr : v0.rcvr = r := by_contra fun hne ↦ hv0_not <| by
      simpa [Dapp, appendDecChoice_of_ne D j hne] using v0.mem_choice
    have hv0_msg : v0.msg = j := by
      have hm := v0.mem_choice; simp only [Dapp, hv0_rcvr, appendDecChoice_self, mem_insert] at hm
      exact hm.resolve_right fun h ↦ hv0_not (hv0_rcvr ▸ h)
    have hmem_of_ne : ∀ w : NodeRep Dapp, w ≠ v0 → w.msg ∈ D w.rcvr := fun w hne ↦ by
      by_cases hrcvr : w.rcvr = r
      · have hm := w.mem_choice; simp only [Dapp, hrcvr, appendDecChoice_self, mem_insert] at hm
        exact hm.elim (fun hmsg ↦ absurd (NodeRep.ext (hrcvr.trans hv0_rcvr.symm)
          (hmsg.trans hv0_msg.symm)) hne) (fun hmsg ↦ hrcvr ▸ hmsg)
      · simpa [Dapp, appendDecChoice_of_ne D j hrcvr] using w.mem_choice
    let ℓ : ℕ := nodeLayer Dapp G v0
    let φ : G → NodeRep D := fun w ↦
      if hw : w.1 = v0 then ⟨r₁, j, hj₁⟩
      else if hcond : nodeLayer Dapp G w.1 ≤ ℓ ∧ w.1.msg ∈ sideInfoMessages g r₁ then
        ⟨r, w.1.msg, (canEmulate_def g D r r₁ ▸ hcan) (mem_sdiff.mpr ⟨hcond.2, hv0_rcvr ▸
          notMem_sideInfoMessages_of_nodeLayer_le hGdla w.2 hv0G hcond.1⟩)⟩
      else ⟨w.1.rcvr, w.1.msg, hmem_of_ne w.1 hw⟩
    have hφ_msg : ∀ w : G, (φ w).msg = w.1.msg := fun w ↦ by
      dsimp only [φ]; split_ifs <;> simp_all
    let ρ : G → ℕ := fun w ↦
      if w.1 = v0 then 2 * ℓ + 1
      else if nodeLayer Dapp G w.1 ≤ ℓ then
        if w.1.msg ∈ sideInfoMessages g r₁ then 2 * ℓ + 2 else 2 * nodeLayer Dapp G w.1
      else 2 * nodeLayer Dapp G w.1 + 2
    refine card_le_maisSize_of_rank hGinj φ hφ_msg ρ fun u w hadj ↦ ?_
    rw [picodDigraph_adj, hφ_msg] at hadj
    by_cases hu0 : u.1 = v0
    · have hφu : (φ u).rcvr = r₁ := by dsimp only [φ]; split_ifs; simp_all
      rw [hφu] at hadj
      have hw0 : w.1 ≠ v0 :=
        fun heq ↦ disjoint_left.mp (hD r₁) hj₁ (by simpa [heq, hv0_msg] using hadj)
      dsimp only [ρ]; split_ifs <;> simp_all; omega
    · by_cases hucond : nodeLayer Dapp G u.1 ≤ ℓ ∧ u.1.msg ∈ sideInfoMessages g r₁
      · have hφu : (φ u).rcvr = r := by dsimp only [φ]; split_ifs; simp_all
        rw [hφu, ← hv0_rcvr] at hadj
        have hlt := nodeLayer_lt_of_adj hGdla hv0G w.2 ((picodDigraph_adj v0 w.1).mpr hadj)
        have hw0 : w.1 ≠ v0 := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
        dsimp only [ρ]; split_ifs <;> simp_all <;> omega
      · have hφu : (φ u).rcvr = u.1.rcvr := by dsimp only [φ]; split_ifs; simp_all
        rw [hφu] at hadj
        have hlt := nodeLayer_lt_of_adj hGdla u.2 w.2 ((picodDigraph_adj u.1 w.1).mpr hadj)
        dsimp only [ρ]; split_ifs <;> simp_all <;> omega
  · by_cases hx : x = r
    · subst hx; rw [appendDecChoice_self]; exact mem_insert_of_mem hk
    · rw [appendDecChoice_of_ne D j hx]; exact hk

/-! ### 4. Emulation closure API, Remark 1, and Corollary 3 (`cor:appendmessages`) -/

private theorem subset_emulateStep_iterate {m s g : ℕ}
    (D : Receiver m s → Finset (Fin (m * g))) (K : Finset (Fin (m * g))) (k : ℕ) :
    K ⊆ (emulateStep g D)^[k] K := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_emulateStep D _)

private theorem emulateStep_iterate_le {m s g : ℕ}
    (D : Receiver m s → Finset (Fin (m * g))) (K : Finset (Fin (m * g)))
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) : (emulateStep g D)^[k₁] K ⊆ (emulateStep g D)^[k₂] K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply]; exact subset_emulateStep_iterate D _ d

/-- Receiver `r`'s initial side information is contained in `emulatedKnown g D r`. -/
theorem sideInfoMessages_subset_emulatedKnown {m s g : ℕ}
    (D : Receiver m s → Finset (Fin (m * g))) (r : Receiver m s) :
    sideInfoMessages g r ⊆ emulatedKnown g D r :=
  emulatedKnown_def g D r ▸ subset_emulateStep_iterate D (sideInfoMessages g r) (m * g)

/-- `emulatedKnown g D r` is a fixed point of `emulateStep g D`. -/
theorem emulateStep_emulatedKnown {m s g : ℕ}
    (D : Receiver m s → Finset (Fin (m * g))) (r : Receiver m s) :
    emulateStep g D (emulatedKnown g D r) = emulatedKnown g D r := by
  rw [emulatedKnown_def]
  let f : ℕ → Finset (Fin (m * g)) := fun k ↦ (emulateStep g D)^[k] (sideInfoMessages g r)
  have hsucc : ∀ n, f (n + 1) = emulateStep g D (f n) := fun n ↦ Function.iterate_succ_apply' _ _ _
  change emulateStep g D (f (m * g)) = f (m * g)
  by_cases hex : ∃ k < m * g, f (k + 1) = f k
  · obtain ⟨k, hk, hfix⟩ := hex
    have hconst : ∀ n, k ≤ n → f n = f k := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n _ ih => rw [hsucc, ih, ← hsucc, hfix]
    rw [← hsucc]; exact (hconst (m * g + 1) (by omega)).trans (hconst (m * g) hk.le).symm
  · push Not at hex
    have hcard : ∀ k ≤ m * g, k ≤ (f k).card := fun k hk ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsucc k ▸ subset_emulateStep D _, (hex k hk).symm⟩)
        have := ih (Nat.le_of_succ_le hk); omega
    have huniv : f (m * g) = univ := eq_univ_of_card (f (m * g)) <|
      le_antisymm (by simpa using card_le_univ (f (m * g))) (by simpa using hcard (m * g) le_rfl)
    rw [huniv]; exact Subset.antisymm (subset_univ _) (subset_emulateStep D _)

/-- When `D r` is disjoint from `sideInfoMessages g r`, `D r ⊆ emulatedDecoded g D r`. -/
theorem subset_emulatedDecoded {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {r : Receiver m s} (hdisj : Disjoint (D r) (sideInfoMessages g r)) :
    D r ⊆ emulatedDecoded g D r := fun _ hj ↦ by
  rw [emulatedDecoded_def, mem_sdiff]; refine ⟨?_, disjoint_left.mp hdisj hj⟩
  rw [← emulateStep_emulatedKnown D r, mem_emulateStep_iff]
  exact Or.inr ⟨r, sideInfoMessages_subset_emulatedKnown D r, hj⟩

/-- Emulation transitivity: `sideInfoMessages g r' ⊆ emulatedKnown g D r` implies
`emulatedKnown g D r' ⊆ emulatedKnown g D r`. -/
theorem emulatedKnown_subset_of_sideInfo_subset {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {r r' : Receiver m s}
    (hsub : sideInfoMessages g r' ⊆ emulatedKnown g D r) :
    emulatedKnown g D r' ⊆ emulatedKnown g D r := by
  rw [emulatedKnown_def]
  suffices h : ∀ k, (emulateStep g D)^[k] (sideInfoMessages g r') ⊆ emulatedKnown g D r from
    h (m * g)
  intro k; induction k with
  | zero => exact hsub
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← emulateStep_emulatedKnown D r]; exact emulateStep_mono D ih

/-- If `sideInfoMessages g r' ⊆ emulatedKnown g D r`, then `D r' ⊆ emulatedKnown g D r` and
`emulatedDecoded g D r' \ sideInfoMessages g r ⊆ emulatedDecoded g D r`. -/
theorem emulatedDecoded_subset_of_sideInfo_subset {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {r r' : Receiver m s}
    (hsub : sideInfoMessages g r' ⊆ emulatedKnown g D r) :
    D r' ⊆ emulatedKnown g D r ∧
      emulatedDecoded g D r' \ sideInfoMessages g r ⊆ emulatedDecoded g D r := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [← emulateStep_emulatedKnown D r, mem_emulateStep_iff]; exact Or.inr ⟨r', hsub, hj⟩
  · rcases mem_sdiff.mp hj with ⟨hj1, hj2⟩; rw [emulatedDecoded_def, mem_sdiff] at hj1 ⊢
    exact ⟨emulatedKnown_subset_of_sideInfo_subset hsub hj1.1, hj2⟩

private theorem maisSize_eq_emulationClosure_of_between {m s g : ℕ}
    {D D' : Receiver m s → Finset (Fin (m * g))}
    (hD₁ : ∀ x : Receiver m s, D x ⊆ D' x)
    (hD₂ : ∀ x : Receiver m s, D' x ⊆ emulationClosure g D x) :
    maisSize D' = maisSize (emulationClosure g D) := by
  classical
  let gap : (Receiver m s → Finset (Fin (m * g))) → ℕ :=
    fun F ↦ univ.sum fun x : Receiver m s ↦ (emulationClosure g D x \ F x).card
  obtain ⟨n, hn⟩ : ∃ n, gap D' = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing D' with
  | ind n ih =>
    by_cases hcov : ∀ x : Receiver m s, emulationClosure g D x ⊆ D' x
    · rw [show D' = emulationClosure g D from funext fun x ↦ Subset.antisymm (hD₂ x) (hcov x)]
    obtain ⟨r₀, hr₀⟩ := by push Not at hcov; exact hcov
    obtain ⟨j₀, hj₀_mem, hj₀_not⟩ := Finset.not_subset.mp hr₀
    rw [emulationClosure_apply, emulatedDecoded_def, mem_sdiff, emulatedKnown_def] at hj₀_mem
    have hex : ∃ k : ℕ, ∃ r : Receiver m s, ∃ j : Fin (m * g),
        j ∈ (emulateStep g D)^[k] (sideInfoMessages g r) ∧
          j ∉ sideInfoMessages g r ∧ j ∉ D' r :=
      ⟨m * g, r₀, j₀, hj₀_mem.1, hj₀_mem.2, hj₀_not⟩
    let k := Nat.find hex
    obtain ⟨r, j, hj_mem, hj_side, hj_D'⟩ := Nat.find_spec hex
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
      have hm : j ∈ (emulateStep g D)^[k] (sideInfoMessages g r) := hj_mem
      rw [h0, Function.iterate_zero_apply] at hm; exact hj_side hm
    have hk_le : k ≤ m * g := Nat.find_min' hex ⟨r₀, j₀, hj₀_mem.1, hj₀_mem.2, hj₀_not⟩
    have hj_prev : j ∉ (emulateStep g D)^[k - 1] (sideInfoMessages g r) := fun h ↦
      Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos) ⟨r, j, h, hj_side, hj_D'⟩
    have hstep : j ∈ (emulateStep g D)^[k] (sideInfoMessages g r) := hj_mem
    rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply', mem_emulateStep_iff] at hstep
    obtain ⟨r₁, hr₁_side, hj₁⟩ := hstep.resolve_left hj_prev
    have hcan : CanEmulate g D' r r₁ := (canEmulate_def g D' r r₁).mpr fun u hu ↦ by
      rw [mem_sdiff] at hu; by_contra hu_not
      exact Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos) ⟨r, u, hr₁_side hu.1, hu.2, hu_not⟩
    have hD'_disj : ∀ x, Disjoint (D' x) (sideInfoMessages g x) := fun x ↦
      disjoint_sdiff_self_left.mono_left fun u hu ↦ by
        have hx := hD₂ x hu; rwa [emulationClosure_apply, emulatedDecoded_def] at hx
    have hj_clos : j ∈ emulationClosure g D r := by
      rw [emulationClosure_apply, emulatedDecoded_def, mem_sdiff, emulatedKnown_def]
      exact ⟨emulateStep_iterate_le D _ hk_le hj_mem, hj_side⟩
    have hgap_lt : gap (appendDecChoice D' r j) < n := hn ▸ Finset.sum_lt_sum
      (fun x _ ↦ card_le_card (sdiff_subset_sdiff Subset.rfl fun u hu ↦ by
        by_cases hx : x = r
        · subst hx; rw [appendDecChoice_self]; exact mem_insert_of_mem hu
        · rw [appendDecChoice_of_ne D' j hx]; exact hu))
      ⟨r, mem_univ r, by
        rw [appendDecChoice_self, show emulationClosure g D r \ insert j (D' r) =
          (emulationClosure g D r \ D' r).erase j by ext; simp [mem_sdiff, mem_erase]; tauto]
        exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hj_clos, hj_D'⟩)⟩
    have hD₁' : ∀ x, D x ⊆ appendDecChoice D' r j x := fun x u hu ↦ by
      by_cases hx : x = r
      · subst hx; rw [appendDecChoice_self]; exact mem_insert_of_mem (hD₁ x hu)
      · rw [appendDecChoice_of_ne D' j hx]; exact hD₁ x hu
    have hD₂' : ∀ x, appendDecChoice D' r j x ⊆ emulationClosure g D x := fun x u hu ↦ by
      by_cases hx : x = r
      · subst hx; rw [appendDecChoice_self, mem_insert] at hu
        exact hu.elim (fun h ↦ h ▸ hj_clos) (fun h ↦ hD₂ x h)
      · rw [appendDecChoice_of_ne D' j hx] at hu; exact hD₂ x hu
    rw [← maisSize_appendDecChoice hD'_disj hcan (hD₁ r₁ hj₁)]
    exact ih _ hgap_lt hD₁' hD₂' rfl

/-- **Remark 1** (`main.tex`, lines 266--269): replacing `D` with `emulationClosure g D` preserves
`maisSize`. -/
theorem maisSize_emulationClosure {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (hD : ∀ x : Receiver m s, Disjoint (D x) (sideInfoMessages g x)) :
    maisSize (emulationClosure g D) = maisSize D :=
  (maisSize_eq_emulationClosure_of_between (fun _ ↦ Subset.rfl) fun x ↦ by
    simpa only [emulationClosure_apply] using subset_emulatedDecoded (hD x)).symm

/-- **Corollary 3** (`cor:appendmessages`, `main.tex`, lines 270--273): any intermediate `D'`
with `D x ⊆ D' x ⊆ emulationClosure g D x` has the same `maisSize` as `D` and
`emulationClosure g D`. -/
theorem maisSize_eq_of_subset_emulationClosure {m s g : ℕ}
    {D D' : Receiver m s → Finset (Fin (m * g))}
    (hD : ∀ x : Receiver m s, Disjoint (D x) (sideInfoMessages g x))
    (hD' : ∀ x : Receiver m s, D x ⊆ D' x ∧ D' x ⊆ emulationClosure g D x) :
    maisSize (emulationClosure g D) = maisSize D' ∧ maisSize D' = maisSize D := by
  have h1 := maisSize_eq_emulationClosure_of_between (fun x ↦ (hD' x).1) fun x ↦ (hD' x).2
  exact ⟨h1.symm, h1.trans (maisSize_emulationClosure hD)⟩

/-! ### 5. Lemma 3 (`lem:decodetomais`): emulated decoding implies MAIS lower bound -/

/-- Direct ordered-subgraph bound (F1--F4 in `main.tex`, lines 310--316): the number of innovative
messages a receiver `r` decodes by successive emulation is at most `maisSize D`. -/
theorem card_emulatedDecoded_le_maisSize {m s g : ℕ}
    (D : Receiver m s → Finset (Fin (m * g))) (r : Receiver m s) :
    (emulatedDecoded g D r).card ≤ maisSize D := by
  classical
  have hmem_ex : ∀ j ∈ emulatedDecoded g D r,
      ∃ k : ℕ, j ∈ (emulateStep g D)^[k] (sideInfoMessages g r) := fun j hj ↦ by
    rw [emulatedDecoded_def, mem_sdiff, emulatedKnown_def] at hj; exact ⟨m * g, hj.1⟩
  let stepOf : emulatedDecoded g D r → ℕ := fun j ↦ Nat.find (hmem_ex j.1 j.2)
  have hj_sdiff : ∀ j : emulatedDecoded g D r,
      j.1 ∈ (emulateStep g D)^[m * g] (sideInfoMessages g r) ∧ j.1 ∉ sideInfoMessages g r :=
    fun j ↦ by simpa only [emulatedDecoded_def, mem_sdiff, emulatedKnown_def] using j.2
  have hstep_pos : ∀ j : emulatedDecoded g D r, 1 ≤ stepOf j := fun j ↦
    Nat.pos_of_ne_zero fun h0 ↦ (hj_sdiff j).2 <| by
      have hm : j.1 ∈ (emulateStep g D)^[stepOf j] (sideInfoMessages g r) :=
        Nat.find_spec (hmem_ex j.1 j.2)
      rwa [h0, Function.iterate_zero_apply] at hm
  have hstep_le : ∀ j, stepOf j ≤ m * g := fun j ↦ Nat.find_min' (hmem_ex j.1 j.2) (hj_sdiff j).1
  have hrcvr_ex : ∀ j : emulatedDecoded g D r, ∃ rj : Receiver m s,
      sideInfoMessages g rj ⊆ (emulateStep g D)^[stepOf j - 1] (sideInfoMessages g r) ∧
        j.1 ∈ D rj := fun j ↦ by
    have hspec : j.1 ∈ (emulateStep g D)^[stepOf j] (sideInfoMessages g r) :=
      Nat.find_spec (hmem_ex j.1 j.2)
    have hprev : j.1 ∉ (emulateStep g D)^[stepOf j - 1] (sideInfoMessages g r) :=
      Nat.find_min (hmem_ex j.1 j.2) (Nat.sub_lt (hstep_pos j) Nat.one_pos)
    rw [show stepOf j = (stepOf j - 1) + 1 by have := hstep_pos j; omega,
      Function.iterate_succ_apply', mem_emulateStep_iff] at hspec
    exact hspec.resolve_left hprev
  let f : emulatedDecoded g D r → NodeRep D := fun j ↦
    ⟨Classical.choose (hrcvr_ex j), j.1, (Classical.choose_spec (hrcvr_ex j)).2⟩
  refine card_le_maisSize_of_rank (Set.injOn_id _) f (fun _ ↦ rfl)
    (fun j ↦ m * g - stepOf j) fun u w hadj ↦ ?_
  rw [picodDigraph_adj] at hadj
  have hw_le : stepOf w ≤ stepOf u - 1 :=
    Nat.find_min' (hmem_ex w.1 w.2) ((Classical.choose_spec (hrcvr_ex u)).1 hadj)
  have hu_pos := hstep_pos u; have hu_le := hstep_le u; omega

/-- Any integer lower bound `k ≤ (emulatedDecoded g D r).card` yields `k ≤ maisSize D`. -/
theorem le_maisSize_of_card_emulatedDecoded {m s g k : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {r : Receiver m s}
    (hk : k ≤ (emulatedDecoded g D r).card) :
    k ≤ maisSize D := hk.trans (card_emulatedDecoded_le_maisSize D r)

/-- **Lemma 3** (`lem:decodetomais`, `main.tex`, lines 305--318): if some receiver `r` decodes
at least `s + t` innovative messages by successive emulation for a decoding choice `D`, then
`s + t ≤ maisSize D`. -/
theorem lemma3_decodeToMAIS {m s g t : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (hD : IsDecodingChoice m s g t D) {r : Receiver m s}
    (hst : s + t ≤ (emulatedDecoded g D r).card) :
    s + t ≤ maisSize D := by
  rw [← maisSize_emulationClosure fun x ↦ (isDecodingChoice_iff.mp hD x).1]
  refine hst.trans (card_le_maisSize_of_rank (Set.injOn_id _)
    (fun j ↦ ⟨r, j.1, by simpa only [emulationClosure_apply] using j.2⟩)
    (fun _ ↦ rfl) (fun _ ↦ 0) fun _ w hadj ↦ ?_)
  rw [picodDigraph_adj] at hadj
  have hw' : w.1 ∈ emulatedKnown g D r \ sideInfoMessages g r := by
    rw [← emulatedDecoded_def]; exact w.2
  exact absurd hadj (mem_sdiff.mp hw').2

/-! ### 6. Lemma 4 (`lem:maistodecode`): MAIS equality implies full emulated decoding -/

/-- **Lemma 4** (`lem:maistodecode`, `main.tex`, lines 320--328): when `1 ≤ s ≤ m`,
`s + t = g * (m - s)`, and `maisSize D = s + t`, the receiver of any sink node in an MAIS of
`G_D` decodes `s + t` innovative messages via emulation. (The paper's extra hypotheses
`(g - 1) * (m - s) < t` and `IsDecodingChoice m s g t D` are not required.) -/
theorem lemma4_maisToDecode {m s g t : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    (ht2 : s + t = g * (m - s)) {D : Receiver m s → Finset (Fin (m * g))}
    (hmais : maisSize D = s + t) :
    ∃ r : Receiver m s, (emulatedDecoded g D r).card = s + t := by
  classical
  obtain ⟨G0, hG0_mais⟩ := exists_isMAIS D
  obtain ⟨hG0, hcard0⟩ := isMAIS_iff.mp hG0_mais
  obtain ⟨hG0_acyc, _⟩ := isDistinctLabelAcyclic_iff.mp hG0
  have : Nonempty G0 := (Finset.coe_nonempty.mpr (card_pos.mp (by omega))).to_subtype
  obtain ⟨vsink, hvsink⟩ := hG0_acyc.exists_isSink; let r0 : Receiver m s := vsink.1.rcvr
  have hdisj := disjoint_nodeMessages_sideInfoMessages_of_isSink hvsink
  have hunion : nodeMessages G0 ∪ sideInfoMessages g r0 = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_union_of_disjoint hdisj, hG0.card_nodeMessages, hcard0, hmais, ht2,
      card_sideInfoMessages, Fintype.card_fin]
    have hle : s * g ≤ m * g := Nat.mul_le_mul_right g hsm
    rw [Nat.mul_sub, mul_comm g m, mul_comm g s]; omega
  let H : Finset (NodeRep D) := G0.filter fun v ↦ v.msg ∉ emulatedKnown g D r0
  have hH_empty : H = ∅ := by
    by_contra hne
    have : Nonempty H := (Finset.coe_nonempty.mpr (nonempty_iff_ne_empty.mpr hne)).to_subtype
    have hH_acyc : IsDistinctLabelAcyclic D H := hG0.subset (filter_subset _ G0)
    obtain ⟨u, hu⟩ := (isDistinctLabelAcyclic_iff.mp hH_acyc).1.exists_isSink
    have hside_sub : sideInfoMessages g u.1.rcvr ⊆ emulatedKnown g D r0 := fun x hx ↦ by
      rcases mem_union.mp (hunion ▸ mem_univ x) with hxG0 | hxside
      · obtain ⟨w, hwG0, rfl⟩ := mem_nodeMessages_iff.mp hxG0
        by_contra hnot
        exact hu ⟨w, mem_filter.mpr ⟨hwG0, hnot⟩⟩
          (Digraph.induce_adj.mpr ((picodDigraph_adj u.1 w).mpr hx))
      · exact sideInfoMessages_subset_emulatedKnown D r0 hxside
    exact (mem_filter.mp u.2).2 <| by
      rw [← emulateStep_emulatedKnown D r0, mem_emulateStep_iff]
      exact Or.inr ⟨u.1.rcvr, hside_sub, u.1.mem_choice⟩
  have hG0_sub : nodeMessages G0 ⊆ emulatedDecoded g D r0 := fun j hj ↦ by
    obtain ⟨v, hvG0, rfl⟩ := mem_nodeMessages_iff.mp hj
    have hkv : v.msg ∈ emulatedKnown g D r0 :=
      by_contra fun hnot ↦ (hH_empty ▸ notMem_empty v) (mem_filter.mpr ⟨hvG0, hnot⟩)
    rw [emulatedDecoded_def, mem_sdiff]
    exact ⟨hkv, disjoint_left.mp hdisj (mem_nodeMessages_iff.mpr ⟨v, hvG0, rfl⟩)⟩
  have hle1 : s + t ≤ (emulatedDecoded g D r0).card :=
    (by rw [hG0.card_nodeMessages, hcard0, hmais] : (nodeMessages G0).card = s + t) ▸
      card_le_card hG0_sub
  have hle2 : (emulatedDecoded g D r0).card ≤ s + t := by
    have hsub : emulatedDecoded g D r0 ⊆ univ \ sideInfoMessages g r0 := fun j hj ↦ by
      rw [emulatedDecoded_def, mem_sdiff] at hj; exact mem_sdiff.mpr ⟨mem_univ j, hj.2⟩
    have hc := card_le_card hsub; rwa [card_compl_sideInfoMessages g r0, ← ht2] at hc
  exact ⟨r0, le_antisymm hle2 hle1⟩

end Papers.arxiv_2405_07151
