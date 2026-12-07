module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Caputi, Carlo Collari, Sabino Di
   Trani, "Multipath matroids, digraph colourings, and the Tutte polynomial", arXiv:2409.14528,
   https://arxiv.org/abs/2409.14528, DOI: https://doi.org/10.1016/j.disc.2026.115320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2409_14528.Classification
public import Papers.arxiv_2409_14528.MatroidsTutte

/-!
# Section 5.1: Deletion–Contraction of Multipath Matroids

This module formalizes Section 5.1 (*Deletion–Contraction of Multipath Matroids*) of Luigi
Caputi, Carlo Collari, and Sabino Di Trani, *Multipath matroids, digraph colourings, and the Tutte
polynomial* (`arXiv:2409.14528v1`, *Discrete Mathematics*, 2026):

- Figure `fig:T` (`fig:AL` and `fig:ALContracted`): explicit example of MP-contraction on a
  4-vertex linear digraph (`figAL`, `figAL_mpContract_spec`);
- Loop-stripped MP-contraction `\widetilde{\mathcal{C}}_e(G)` (`mpContractNoXLoops`) and
  `\Mult_e(G)` (`multContaining`);
- Lemma `lem:multcontraction`: order isomorphism between `\Mult_e(G)` and
  `\Mult(\widetilde{\mathcal{C}}_e(G))` (`mpContractNoXLoops_isMultipathSet_iff`,
  `mpContract_isMultipathSet_iff`, `lemMultContraction`);
- Remark `rmk:delcontr`: MP-digraphs are closed under edge deletion and non-loop MP-contraction
  (`rmk_delcontr_del`, `rmk_delcontr_contract`, `rmk_delcontr`);
- Proposition `prop:isodelcontr`: `M_{G \setminus e} = M_G \setminus e` and
  `M_{G \mpslash e} = M_G / e` (`prop_isodelcontr_del`, `prop_isodelcontr_contract`,
  `prop_isodelcontr`);
- Corollary `cor:tuttegraph`: deletion–contraction recurrences for the Tutte polynomial of a
  multipath matroid (`cor_tuttegraph_loop`, `cor_tuttegraph_coloop`, `cor_tuttegraph_ordinary`,
  `cor_tuttegraph`).

All declarations live strictly inside `namespace Papers.arxiv_2409_14528`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid
open scoped Graph Matroid

namespace MPDigraph

variable {V E : Type*}

/-! ### 1. Figure `fig:T`: Linear Digraph `A_3` and Its MP-Contraction -/

/-- The 4-vertex linear digraph of Figure `fig:AL` (`v₁ → v₀`, `v₁ → v₂`, `v₂ → v₃`). -/
def figAL : MPDigraph (Fin 4) (Fin 3) where
  toMultigraph :=
    { src := fun e ↦ match e with | 0 => 1 | 1 => 1 | 2 => 2
      tgt := fun e ↦ match e with | 0 => 0 | 1 => 2 | 2 => 3 }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.finite_univ
  edgeSet_finite := Set.finite_univ
  src_mem _ := Set.mem_univ _
  tgt_mem _ := Set.mem_univ _
  simple_nonloop := by
    intro e₁ e₂ _ _ hs ht _
    fin_cases e₁ <;> fin_cases e₂ <;> simp_all

@[simp]
theorem figAL_vertexSet : figAL.vertexSet = Set.univ := by dsimp only [figAL]

@[simp]
theorem figAL_edgeSet : figAL.edgeSet = Set.univ := by dsimp only [figAL]

@[simp]
theorem figAL_src_zero : figAL.src 0 = 1 := by dsimp only [figAL]

@[simp]
theorem figAL_tgt_zero : figAL.tgt 0 = 0 := by dsimp only [figAL]

@[simp]
theorem figAL_src_one : figAL.src 1 = 1 := by dsimp only [figAL]

@[simp]
theorem figAL_tgt_one : figAL.tgt 1 = 2 := by dsimp only [figAL]

@[simp]
theorem figAL_src_two : figAL.src 2 = 2 := by dsimp only [figAL]

@[simp]
theorem figAL_tgt_two : figAL.tgt 2 = 3 := by dsimp only [figAL]

/-- Figure `fig:ALContracted`: contracting edge `0 = (v₁, v₀)` in `figAL` yields vertices
`{x, v₂, v₃}` (with `x = none`), edges `{1, 2}`, where edge `1` becomes a loop at `x` and edge `2`
remains `(v₂, v₃)`. -/
theorem figAL_mpContract_spec :
    (figAL.mpContract 0).vertexSet = {none, some 2, some 3} ∧
    (figAL.mpContract 0).edgeSet = {1, 2} ∧
    (figAL.mpContract 0).src 1 = none ∧ (figAL.mpContract 0).tgt 1 = none ∧
    (figAL.mpContract 0).src 2 = some 2 ∧ (figAL.mpContract 0).tgt 2 = some 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [mpContract_vertexSet]
    cases x with
    | none => simp
    | some v =>
      fin_cases v <;> simp [figAL_vertexSet, figAL_src_zero, figAL_tgt_zero]
  · ext e
    rw [mpContract_edgeSet]
    fin_cases e <;> simp [figAL_edgeSet]
  · exact mpContract_src_eq_none figAL 0 1 (Or.inl rfl)
  · exact mpContract_tgt_eq_none figAL 0 1 (Or.inl rfl)
  · exact mpContract_src_eq_some figAL 0 2 (by decide) (by decide) (by decide)
  · exact mpContract_tgt_eq_some figAL 0 2 (by decide) (by decide) (by decide)

/-! ### 2. Loop-Stripped Contraction `\widetilde{\mathcal{C}}_e(G)` and `\Mult_e(G)` -/

/-- Loop-stripped MP-contraction `\widetilde{\mathcal{C}}_e(G)` obtained from `G.mpContract e` by
deleting all loops incident to the contracted vertex `none`. -/
def mpContractNoXLoops [DecidableEq V] (G : MPDigraph V E) (e : E) : MPDigraph (Option V) E :=
  (G.mpContract e).restrictEdges
    {a ∈ (G.mpContract e).edgeSet |
      ¬ ((G.mpContract e).src a = none ∧ (G.mpContract e).tgt a = none)}

@[simp]
theorem mpContractNoXLoops_vertexSet [DecidableEq V] (G : MPDigraph V E) (e : E) :
    (G.mpContractNoXLoops e).vertexSet =
      insert none (some '' (G.vertexSet \ {G.src e, G.tgt e})) := by
  dsimp only [mpContractNoXLoops]
  rw [restrictEdges_vertexSet, mpContract_vertexSet]

@[simp]
theorem mpContractNoXLoops_edgeSet [DecidableEq V] (G : MPDigraph V E) (e : E) :
    (G.mpContractNoXLoops e).edgeSet =
      {a ∈ G.edgeSet \ {e} |
        ¬ ((G.mpContract e).src a = none ∧ (G.mpContract e).tgt a = none)} := by
  dsimp only [mpContractNoXLoops]
  ext a
  rw [restrictEdges_edgeSet, mpContract_edgeSet]
  simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun h ↦ h.1

@[simp]
theorem mpContractNoXLoops_src [DecidableEq V] (G : MPDigraph V E) (e a : E) :
    (G.mpContractNoXLoops e).src a = (G.mpContract e).src a := by
  dsimp only [mpContractNoXLoops]
  exact (G.mpContract e).restrictEdges_src _ a

@[simp]
theorem mpContractNoXLoops_tgt [DecidableEq V] (G : MPDigraph V E) (e a : E) :
    (G.mpContractNoXLoops e).tgt a = (G.mpContract e).tgt a := by
  dsimp only [mpContractNoXLoops]
  exact (G.mpContract e).restrictEdges_tgt _ a

/-- Poset `\Mult_e(G)` of multipath edge sets of `G` containing `e`, ordered by inclusion. -/
abbrev multContaining (G : MPDigraph V E) (e : E) : Type _ :=
  {I : Set E // G.IsMultipathSet I ∧ e ∈ I}

/-! ### 3. Incidence Helpers and Lemma `lem:multcontraction` -/

private lemma mpContract_src_eq_none_iff [DecidableEq V] (G : MPDigraph V E) (e a : E) :
    (G.mpContract e).src a = none ↔
      G.src a = G.src e ∨ G.tgt a = G.tgt e ∨ G.src a = G.tgt e := by
  refine ⟨fun h ↦ ?_, mpContract_src_eq_none G e a⟩
  by_contra hnot; push Not at hnot
  have hs := mpContract_src_eq_some G e a hnot.1 hnot.2.2 hnot.2.1
  rw [h] at hs; cases hs

private lemma mpContract_tgt_eq_none_iff [DecidableEq V] (G : MPDigraph V E) (e a : E) :
    (G.mpContract e).tgt a = none ↔
      G.src a = G.src e ∨ G.tgt a = G.tgt e ∨ G.tgt a = G.src e := by
  refine ⟨fun h ↦ ?_, mpContract_tgt_eq_none G e a⟩
  by_contra hnot; push Not at hnot
  have ht := mpContract_tgt_eq_some G e a hnot.1 hnot.2.2 hnot.2.1
  rw [h] at ht; cases ht

private lemma mpContract_src_eq_some_iff [DecidableEq V] (G : MPDigraph V E) (e a : E) (u : V) :
    (G.mpContract e).src a = some u ↔
      G.src a ≠ G.src e ∧ G.src a ≠ G.tgt e ∧ G.tgt a ≠ G.tgt e ∧ G.src a = u := by
  constructor
  · intro h
    by_cases hc : G.src a = G.src e ∨ G.tgt a = G.tgt e ∨ G.src a = G.tgt e
    · rw [mpContract_src_eq_none G e a hc] at h; cases h
    · push Not at hc
      have hs := mpContract_src_eq_some G e a hc.1 hc.2.2 hc.2.1
      rw [h] at hs
      exact ⟨hc.1, hc.2.2, hc.2.1, (Option.some.inj hs).symm⟩
  · rintro ⟨h1, h2, h3, rfl⟩
    exact mpContract_src_eq_some G e a h1 h2 h3

private lemma mpContract_tgt_eq_some_iff [DecidableEq V] (G : MPDigraph V E) (e a : E) (u : V) :
    (G.mpContract e).tgt a = some u ↔
      G.src a ≠ G.src e ∧ G.tgt a ≠ G.src e ∧ G.tgt a ≠ G.tgt e ∧ G.tgt a = u := by
  constructor
  · intro h
    by_cases hc : G.src a = G.src e ∨ G.tgt a = G.tgt e ∨ G.tgt a = G.src e
    · rw [mpContract_tgt_eq_none G e a hc] at h; cases h
    · push Not at hc
      have ht := mpContract_tgt_eq_some G e a hc.1 hc.2.2 hc.2.1
      rw [h] at ht
      exact ⟨hc.1, hc.2.2, hc.2.1, (Option.some.inj ht).symm⟩
  · rintro ⟨h1, h2, h3, rfl⟩
    exact mpContract_tgt_eq_some G e a h1 h2 h3

private lemma mpContract_not_xloop_iff [DecidableEq V] (G : MPDigraph V E) (e a : E) :
    ¬ ((G.mpContract e).src a = none ∧ (G.mpContract e).tgt a = none) ↔
      G.src a ≠ G.src e ∧ G.tgt a ≠ G.tgt e ∧ ¬ (G.src a = G.tgt e ∧ G.tgt a = G.src e) := by
  rw [mpContract_src_eq_none_iff, mpContract_tgt_eq_none_iff]; tauto

private lemma mpContract_src_eq_tgt_iff_of_not_xloop [DecidableEq V] (G : MPDigraph V E) {e a : E}
    (hnl : G.src a ≠ G.src e ∧ G.tgt a ≠ G.tgt e ∧ ¬ (G.src a = G.tgt e ∧ G.tgt a = G.src e)) :
    (G.mpContract e).src a = (G.mpContract e).tgt a ↔ G.src a = G.tgt a := by
  by_cases hsw : G.src a = G.tgt e
  · have htv : G.tgt a ≠ G.src e := fun h ↦ hnl.2.2 ⟨hsw, h⟩
    rw [mpContract_src_eq_none G e a (Or.inr (Or.inr hsw)),
      mpContract_tgt_eq_some G e a hnl.1 htv hnl.2.1]
    exact ⟨fun h ↦ (by cases h), fun h ↦ absurd (hsw.symm.trans h) hnl.2.1.symm⟩
  · by_cases htv : G.tgt a = G.src e
    · rw [mpContract_src_eq_some G e a hnl.1 hsw hnl.2.1,
        mpContract_tgt_eq_none G e a (Or.inr (Or.inr htv))]
      exact ⟨fun h ↦ (by cases h), fun h ↦ absurd (h.trans htv) hnl.1⟩
    · rw [mpContract_src_eq_some G e a hnl.1 hsw hnl.2.1,
        mpContract_tgt_eq_some G e a hnl.1 htv hnl.2.1]
      exact (Option.some_injective V).eq_iff

private lemma coherentCycle_pair_of_opposite {G : MPDigraph V E} {e a : E}
    (he : e ∈ G.edgeSet) (ha : a ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e)
    (hs : G.src a = G.tgt e) (ht : G.tgt a = G.src e) :
    (G.edgeSpan {e, a}).IsCoherentCycleGraph := by
  set D := G.edgeSpan {e, a}
  have hE : D.edgeSet = {e, a} := by
    rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr (Set.pair_subset he ha)]
  have hV : D.vertexSet = {G.src e, G.tgt e} := by
    ext u
    rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr (Set.pair_subset he ha)]
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, x, rfl | rfl, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr hs
      · exact Or.inl ht
    · rintro (rfl | rfl)
      · exact ⟨G.src_mem he, e, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨G.tgt_mem he, e, Or.inl rfl, Or.inr rfl⟩
  have hlink : D.toGraph.IsLink e (G.src e) (G.tgt e) := by
    rw [toGraph_isLink, hE, edgeSpan_src, edgeSpan_tgt]
    exact ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨⟨G.src e, hV ▸ Or.inl rfl⟩, ?_, fun u hu ↦ ?_⟩
  · rw [connected_iff_forall_reachable]
    refine ⟨⟨G.src e, hV ▸ Or.inl rfl⟩, fun x y hx hy ↦ ?_⟩
    rw [hV] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Graph.Reachable.refl hlink.left_mem
    · exact hlink.reachable
    · exact hlink.symm.reachable
    · exact Graph.Reachable.refl hlink.right_mem
  · rw [hV] at hu
    rcases hu with rfl | rfl
    · have hout : D.outEdges (G.src e) = {e} := by
        ext x; simp only [mem_outEdges, hE, D, edgeSpan_src, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hx, h1⟩ ↦ hx.elim id fun h ↦ absurd ((h ▸ hs).symm.trans h1) hne.symm,
          fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩
      have hin : D.inEdges (G.src e) = {a} := by
        ext x; simp only [mem_inEdges, hE, D, edgeSpan_tgt, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hx, h1⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ h1).symm hne) id,
          fun h ↦ ⟨Or.inr h, h ▸ ht⟩⟩
      rw [outdeg_def, indeg_def, hout, hin, Set.ncard_singleton, Set.ncard_singleton]
      exact ⟨rfl, rfl⟩
    · have hout : D.outEdges (G.tgt e) = {a} := by
        ext x; simp only [mem_outEdges, hE, D, edgeSpan_src, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hx, h1⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ h1) hne) id,
          fun h ↦ ⟨Or.inr h, h ▸ hs⟩⟩
      have hin : D.inEdges (G.tgt e) = {e} := by
        ext x; simp only [mem_inEdges, hE, D, edgeSpan_tgt, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hx, h1⟩ ↦ hx.elim id fun h ↦ absurd ((h ▸ ht).symm.trans h1) hne,
          fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩
      rw [outdeg_def, indeg_def, hout, hin, Set.ncard_singleton, Set.ncard_singleton]
      exact ⟨rfl, rfl⟩

/-- Contracting a coherent cycle `C` in `G.restrictEdges (insert e I')` along `e` produces a
coherent cycle in `(G.mpContractNoXLoops e).restrictEdges I'`. -/
private lemma mpContractNoXLoops_cycle_of_cycle [DecidableEq V] {G : MPDigraph V E} {e : E}
    (hne : G.src e ≠ G.tgt e) {I' : Set E} (hI'sub : I' ⊆ (G.mpContractNoXLoops e).edgeSet)
    {C : MPDigraph V E} (hC : C.IsSubgraph (G.restrictEdges (insert e I')))
    (hCcyc : C.IsCoherentCycleGraph) :
    ∃ C' : MPDigraph (Option V) E,
      C'.IsSubgraph ((G.mpContractNoXLoops e).restrictEdges I') ∧ C'.IsCoherentCycleGraph := by
  set H := G.mpContractNoXLoops e
  set v := G.src e
  set w := G.tgt e
  have hmem : ∀ a ∈ I', a ∈ G.edgeSet ∧
      G.src a ≠ v ∧ G.tgt a ≠ w ∧ ¬ (G.src a = w ∧ G.tgt a = v) := fun a ha ↦ by
    have h := hI'sub ha; rw [mpContractNoXLoops_edgeSet] at h
    exact ⟨h.1.1, (mpContract_not_xloop_iff G e a).mp h.2⟩
  have hCE_sub : C.edgeSet ⊆ insert e I' := fun a ha ↦ by
    have h := hC.2.1 ha; rw [restrictEdges_edgeSet] at h; exact h.2
  have hC_st : ∀ a ∈ C.edgeSet, C.src a = G.src a ∧ C.tgt a = G.tgt a := fun a ha ↦ by
    have ⟨hs, ht⟩ := hC.2.2 a ha
    rw [restrictEdges_src] at hs; rw [restrictEdges_tgt] at ht; exact ⟨hs, ht⟩
  let proj : V → Option V := fun u ↦ if u = v ∨ u = w then none else some u
  have hproj_src : ∀ a ∈ I', H.src a = proj (G.src a) := fun a ha ↦ by
    have hnl := (hmem a ha).2; dsimp only [proj]; rw [mpContractNoXLoops_src]
    split_ifs with h
    · exact mpContract_src_eq_none G e a (h.elim Or.inl (Or.inr ∘ Or.inr))
    · push Not at h; exact mpContract_src_eq_some G e a hnl.1 h.2 hnl.2.1
  have hproj_tgt : ∀ a ∈ I', H.tgt a = proj (G.tgt a) := fun a ha ↦ by
    have hnl := (hmem a ha).2; dsimp only [proj]; rw [mpContractNoXLoops_tgt]
    split_ifs with h
    · exact mpContract_tgt_eq_none G e a (h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))
    · push Not at h; exact mpContract_tgt_eq_some G e a hnl.1 h.1 hnl.2.1
  have hCE_sdiff_sub : C.edgeSet \ {e} ⊆ I' := fun a ⟨ha, hae⟩ ↦
    (hCE_sub ha).elim (fun h ↦ absurd h hae) id
  have he_of_vw : ∀ {u}, u ∈ C.vertexSet → (u = v ∨ u = w) → e ∈ C.edgeSet := by
    intro u hu huv
    rcases huv with rfl | rfl
    · obtain ⟨a, ha, hs⟩ := (C.outdeg_pos_iff v).mp
        (by rw [(hCcyc.2.2 v hu).1]; exact Nat.zero_lt_one)
      exact (hCE_sub ha).elim (fun h ↦ h ▸ ha)
        fun h ↦ absurd ((hC_st a ha).1.symm.trans hs) (hmem a h).2.1
    · obtain ⟨a, ha, ht⟩ := (C.indeg_pos_iff w).mp
        (by rw [(hCcyc.2.2 w hu).2]; exact Nat.zero_lt_one)
      exact (hCE_sub ha).elim (fun h ↦ h ▸ ha)
        fun h ↦ absurd ((hC_st a ha).2.symm.trans ht) (hmem a h).2.2.1
  set C' := H.edgeSpan (C.edgeSet \ {e})
  have hC'E : C'.edgeSet = C.edgeSet \ {e} := by
    rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr (hCE_sdiff_sub.trans hI'sub)]
  have hC'sub : C'.IsSubgraph (H.restrictEdges I') :=
    ⟨(H.edgeSpan_isSubgraph _).1.trans (by simp),
     by rw [hC'E, restrictEdges_edgeSet]
        exact fun a ha ↦ ⟨hI'sub (hCE_sdiff_sub ha), hCE_sdiff_sub ha⟩,
     fun _ _ ↦ by simp [C']⟩
  have hC'V : C'.vertexSet = proj '' C.vertexSet := by
    ext z
    rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr (hCE_sdiff_sub.trans hI'sub)]
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨_, a, ha, rfl | rfl⟩
      · exact ⟨G.src a, (hC_st a ha.1).1 ▸ C.src_mem ha.1, (hproj_src a (hCE_sdiff_sub ha)).symm⟩
      · exact ⟨G.tgt a, (hC_st a ha.1).2 ▸ C.tgt_mem ha.1, (hproj_tgt a (hCE_sdiff_sub ha)).symm⟩
    · rintro ⟨u, hu, rfl⟩
      by_cases huv : u = v ∨ u = w
      · have hpu : proj u = none := by simp [proj, huv]
        rw [hpu]
        have heC := he_of_vw hu huv
        have hwC : w ∈ C.vertexSet := by
          rw [show w = C.tgt e from (hC_st e heC).2.symm]; exact C.tgt_mem heC
        obtain ⟨a, ha, hs⟩ := (C.outdeg_pos_iff w).mp
          (by rw [(hCcyc.2.2 w hwC).1]; exact Nat.zero_lt_one)
        have hga : G.src a = w := (hC_st a ha).1.symm.trans hs
        have hae : a ≠ e := fun h ↦ hne (by subst h; exact hga)
        refine ⟨by simp [H], a, ⟨ha, hae⟩, Or.inl ?_⟩
        rw [hproj_src a (hCE_sdiff_sub ⟨ha, hae⟩), hga]; simp [proj]
      · obtain ⟨a, ha, hs⟩ := (C.outdeg_pos_iff u).mp
          (by rw [(hCcyc.2.2 u hu).1]; exact Nat.zero_lt_one)
        have hga : G.src a = u := (hC_st a ha).1.symm.trans hs
        have hae : a ≠ e := fun h ↦ huv (Or.inl (hga.symm.trans (congrArg G.src h)))
        have haI := hCE_sdiff_sub ⟨ha, hae⟩
        refine ⟨by rw [← hga, ← hproj_src a haI]; exact H.src_mem (hI'sub haI),
          a, ⟨ha, hae⟩, Or.inl (by rw [hproj_src a haI, hga])⟩
  refine ⟨C', hC'sub, by rw [hC'V]; exact hCcyc.1.image proj, ?_, fun z hz ↦ ?_⟩
  · rw [connected_iff_forall_reachable]
    refine ⟨by rw [hC'V]; exact hCcyc.1.image proj, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
    rw [hC'V] at hz₁ hz₂
    obtain ⟨x, hx, rfl⟩ := hz₁
    obtain ⟨y, hy, rfl⟩ := hz₂
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
      (hCcyc.2.1.reachable (by simpa using hx) (by simpa using hy))
    clear hy
    revert hx
    induction p with
    | nil =>
      intro ha
      exact Graph.Reachable.refl (by rw [toGraph_vertexSet, hC'V]; exact ⟨_, ha, rfl⟩)
    | @cons a b c f hf p' ih =>
      intro _
      have hb : b ∈ C.vertexSet := by simpa using hf.right_mem
      have hstep : C'.toGraph.Reachable (proj a) (proj b) := by
        rw [toGraph_isLink] at hf
        by_cases hfe : f = e
        · subst hfe
          have hst := hC_st f hf.1
          have hab : proj a = proj b := by
            rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [proj, hst.1, hst.2, v, w]
          rw [hab]
          exact Graph.Reachable.refl (by rw [toGraph_vertexSet, hC'V]; exact ⟨b, hb, rfl⟩)
        · have hfC' : f ∈ C'.edgeSet := by rw [hC'E]; exact ⟨hf.1, hfe⟩
          have hfI := hCE_sdiff_sub ⟨hf.1, hfe⟩
          have hst := hC_st f hf.1
          have hlink : C'.toGraph.IsLink f (proj a) (proj b) := by
            rw [toGraph_isLink, edgeSpan_src, edgeSpan_tgt, hproj_src f hfI, hproj_tgt f hfI]
            refine ⟨hfC', ?_⟩
            rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨by rw [hst.1], by rw [hst.2]⟩
            · exact Or.inr ⟨by rw [hst.1], by rw [hst.2]⟩
          exact hlink.reachable
      exact hstep.trans (ih hb)
  · rw [hC'V] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    by_cases huv : u = v ∨ u = w
    · have hpu : proj u = none := by simp [proj, huv]
      rw [hpu]
      have heC := he_of_vw hu huv
      have hvC : v ∈ C.vertexSet := by
        rw [show v = C.src e from (hC_st e heC).1.symm]; exact C.src_mem heC
      have hwC : w ∈ C.vertexSet := by
        rw [show w = C.tgt e from (hC_st e heC).2.symm]; exact C.tgt_mem heC
      have hout : C'.outEdges none = C.outEdges w := by
        ext a; simp only [mem_outEdges, hC'E, C', edgeSpan_src]
        constructor
        · rintro ⟨⟨ha, hae⟩, hs⟩
          rw [hproj_src a (hCE_sdiff_sub ⟨ha, hae⟩)] at hs
          have hga : G.src a = w := by
            dsimp only [proj] at hs
            split_ifs at hs with h
            exact h.elim (fun hv ↦ absurd hv (hmem a (hCE_sdiff_sub ⟨ha, hae⟩)).2.1) id
          exact ⟨ha, (hC_st a ha).1.trans hga⟩
        · rintro ⟨ha, hs⟩
          have hga : G.src a = w := (hC_st a ha).1.symm.trans hs
          have hae : a ≠ e := fun h ↦ hne (by subst h; exact hga)
          refine ⟨⟨ha, hae⟩, ?_⟩
          rw [hproj_src a (hCE_sdiff_sub ⟨ha, hae⟩), hga]; simp [proj]
      have hin : C'.inEdges none = C.inEdges v := by
        ext a; simp only [mem_inEdges, hC'E, C', edgeSpan_tgt]
        constructor
        · rintro ⟨⟨ha, hae⟩, ht⟩
          rw [hproj_tgt a (hCE_sdiff_sub ⟨ha, hae⟩)] at ht
          have hga : G.tgt a = v := by
            dsimp only [proj] at ht
            split_ifs at ht with h
            exact h.elim id (fun hw ↦ absurd hw (hmem a (hCE_sdiff_sub ⟨ha, hae⟩)).2.2.1)
          exact ⟨ha, (hC_st a ha).2.trans hga⟩
        · rintro ⟨ha, ht⟩
          have hga : G.tgt a = v := (hC_st a ha).2.symm.trans ht
          have hae : a ≠ e := fun h ↦ hne (by subst h; exact hga.symm)
          refine ⟨⟨ha, hae⟩, ?_⟩
          rw [hproj_tgt a (hCE_sdiff_sub ⟨ha, hae⟩), hga]; simp [proj]
      rw [outdeg_def, indeg_def, hout, hin, ← outdeg_def, ← indeg_def]
      exact ⟨(hCcyc.2.2 w hwC).1, (hCcyc.2.2 v hvC).2⟩
    · have hpu : proj u = some u := by simp [proj, huv]
      rw [hpu]
      have hout : C'.outEdges (some u) = C.outEdges u := by
        ext a; simp only [mem_outEdges, hC'E, C', edgeSpan_src]
        constructor
        · rintro ⟨⟨ha, hae⟩, hs⟩
          rw [hproj_src a (hCE_sdiff_sub ⟨ha, hae⟩)] at hs
          have hga : G.src a = u := by
            dsimp only [proj] at hs
            split_ifs at hs with h
            exact Option.some.inj hs
          exact ⟨ha, (hC_st a ha).1.trans hga⟩
        · rintro ⟨ha, hs⟩
          have hga : G.src a = u := (hC_st a ha).1.symm.trans hs
          have hae : a ≠ e := fun h ↦ huv (Or.inl (hga.symm.trans (congrArg G.src h)))
          refine ⟨⟨ha, hae⟩, ?_⟩
          rw [hproj_src a (hCE_sdiff_sub ⟨ha, hae⟩), hga, hpu]
      have hin : C'.inEdges (some u) = C.inEdges u := by
        ext a; simp only [mem_inEdges, hC'E, C', edgeSpan_tgt]
        constructor
        · rintro ⟨⟨ha, hae⟩, ht⟩
          rw [hproj_tgt a (hCE_sdiff_sub ⟨ha, hae⟩)] at ht
          have hga : G.tgt a = u := by
            dsimp only [proj] at ht
            split_ifs at ht with h
            exact Option.some.inj ht
          exact ⟨ha, (hC_st a ha).2.trans hga⟩
        · rintro ⟨ha, ht⟩
          have hga : G.tgt a = u := (hC_st a ha).2.symm.trans ht
          have hae : a ≠ e := fun h ↦ huv (Or.inr (hga.symm.trans (congrArg G.tgt h)))
          refine ⟨⟨ha, hae⟩, ?_⟩
          rw [hproj_tgt a (hCE_sdiff_sub ⟨ha, hae⟩), hga, hpu]
      rw [outdeg_def, indeg_def, hout, hin, ← outdeg_def, ← indeg_def]
      exact hCcyc.2.2 u hu

/-- Expanding a coherent cycle `C` in `(G.mpContractNoXLoops e).restrictEdges I'` yields a coherent
cycle in `G.restrictEdges (insert e I')`. -/
private lemma cycle_of_mpContractNoXLoops_cycle [DecidableEq V] {G : MPDigraph V E} {e : E}
    (he : e ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e) {I' : Set E}
    (hI'G : I' ⊆ G.edgeSet)
    (hnl : ∀ a ∈ I', G.src a ≠ G.src e ∧ G.tgt a ≠ G.tgt e ∧
      ¬ (G.src a = G.tgt e ∧ G.tgt a = G.src e))
    {C : MPDigraph (Option V) E} (hC : C.IsSubgraph ((G.mpContractNoXLoops e).restrictEdges I'))
    (hCcyc : C.IsCoherentCycleGraph) :
    ∃ C' : MPDigraph V E,
      C'.IsSubgraph (G.restrictEdges (insert e I')) ∧ C'.IsCoherentCycleGraph := by
  set v := G.src e
  set w := G.tgt e
  have hCE_sub : C.edgeSet ⊆ I' := fun a ha ↦ by
    have h := hC.2.1 ha; rw [restrictEdges_edgeSet] at h; exact h.2
  have hC_st : ∀ a ∈ C.edgeSet, C.src a = (G.mpContract e).src a ∧
      C.tgt a = (G.mpContract e).tgt a := fun a ha ↦ by
    have ⟨hs, ht⟩ := hC.2.2 a ha
    rw [restrictEdges_src, mpContractNoXLoops_src] at hs
    rw [restrictEdges_tgt, mpContractNoXLoops_tgt] at ht
    exact ⟨hs, ht⟩
  have hC_no_vw : ∀ u, some u ∈ C.vertexSet → u ≠ v ∧ u ≠ w := fun u hu ↦ by
    have h := hC.1 hu
    rw [restrictEdges_vertexSet, mpContractNoXLoops_vertexSet] at h
    rcases h with h | ⟨u', ⟨_, hne'⟩, hu'⟩
    · cases h
    · obtain rfl := Option.some.inj hu'; simpa using hne'
  by_cases hnone : none ∈ C.vertexSet
  · set C' := G.edgeSpan (insert e C.edgeSet)
    have hsubE : insert e C.edgeSet ⊆ G.edgeSet :=
      Set.insert_subset he fun a ha ↦ hI'G (hCE_sub ha)
    have hC'E : C'.edgeSet = insert e C.edgeSet := by
      rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hsubE]
    have hC'sub : C'.IsSubgraph (G.restrictEdges (insert e I')) :=
      ⟨(G.edgeSpan_isSubgraph _).1.trans (by simp),
       by rw [hC'E, restrictEdges_edgeSet]
          exact fun a ha ↦ ⟨hsubE ha, ha.elim Or.inl (fun h ↦ Or.inr (hCE_sub h))⟩,
       fun _ _ ↦ by simp [C']⟩
    have hC'V : C'.vertexSet = {v, w} ∪ {u | some u ∈ C.vertexSet} := by
      ext u
      rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr hsubE]
      simp only [mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨_, a, rfl | haC, rfl | rfl⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · by_cases hsw : G.src a = w
          · exact Or.inl (Or.inr hsw)
          · refine Or.inr ?_
            have hs : C.src a = some (G.src a) := (hC_st a haC).1.trans
              (mpContract_src_eq_some G e a (hnl a (hCE_sub haC)).1 hsw (hnl a (hCE_sub haC)).2.1)
            exact hs ▸ C.src_mem haC
        · by_cases htv : G.tgt a = v
          · exact Or.inl (Or.inl htv)
          · refine Or.inr ?_
            have ht : C.tgt a = some (G.tgt a) := (hC_st a haC).2.trans
              (mpContract_tgt_eq_some G e a (hnl a (hCE_sub haC)).1 htv (hnl a (hCE_sub haC)).2.1)
            exact ht ▸ C.tgt_mem haC
      · rintro ((rfl | rfl) | huC)
        · exact ⟨G.src_mem he, e, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨G.tgt_mem he, e, Or.inl rfl, Or.inr rfl⟩
        · obtain ⟨a, haC, hs⟩ := (C.outdeg_pos_iff (some u)).mp
            (by rw [(hCcyc.2.2 _ huC).1]; exact Nat.zero_lt_one)
          have hga : G.src a = u :=
            ((mpContract_src_eq_some_iff G e a u).mp ((hC_st a haC).1.symm.trans hs)).2.2.2
          exact ⟨hga ▸ G.src_mem (hI'G (hCE_sub haC)), a, Or.inr haC, Or.inl hga⟩
    have hlink_e : C'.toGraph.IsLink e v w := by
      rw [toGraph_isLink, hC'E, edgeSpan_src, edgeSpan_tgt]
      exact ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    refine ⟨C', hC'sub, ⟨v, hC'V ▸ Or.inl (Or.inl rfl)⟩, ?_, fun u hu ↦ ?_⟩
    · rw [connected_iff_forall_reachable]
      refine ⟨⟨v, hC'V ▸ Or.inl (Or.inl rfl)⟩, fun x y hx hy ↦ ?_⟩
      have hwalk : ∀ {z₁ z₂ : Option V}, C.toGraph.Walk z₁ z₂ → z₁ ∈ C.vertexSet →
          C'.toGraph.Reachable (z₁.getD v) (z₂.getD v) := by
        intro z₁ z₂ p
        induction p with
        | @nil z₀ =>
          intro hz₀
          refine Graph.Reachable.refl (by rw [toGraph_vertexSet, hC'V]; cases z₀ with
            | none => exact Or.inl (Or.inl rfl)
            | some u => exact Or.inr hz₀)
        | @cons z₁ z₂ z₃ f hf p' ih =>
          intro _
          have hz₂ : z₂ ∈ C.vertexSet := by simpa using hf.right_mem
          rw [toGraph_isLink] at hf
          have hfa_link : C'.toGraph.IsLink f (G.src f) (G.tgt f) := by
            rw [toGraph_isLink, hC'E, edgeSpan_src, edgeSpan_tgt]
            exact ⟨Or.inr hf.1, Or.inl ⟨rfl, rfl⟩⟩
          have hsrc_r : C'.toGraph.Reachable ((C.src f).getD v) (G.src f) := by
            cases hsf : C.src f with
            | none =>
              have h1 := (mpContract_src_eq_none_iff G e f).mp ((hC_st f hf.1).1.symm.trans hsf)
              have hgw : G.src f = w := h1.elim (fun h ↦ absurd h (hnl f (hCE_sub hf.1)).1)
                (fun h ↦ h.elim (fun h' ↦ absurd h' (hnl f (hCE_sub hf.1)).2.1) id)
              rw [Option.getD_none, hgw]; exact hlink_e.reachable
            | some u =>
              have h1 := ((mpContract_src_eq_some_iff G e f u).mp
                ((hC_st f hf.1).1.symm.trans hsf)).2.2.2
              rw [Option.getD_some, ← h1]; exact Graph.Reachable.refl hfa_link.left_mem
          have htgt_r : C'.toGraph.Reachable (G.tgt f) ((C.tgt f).getD v) := by
            cases htf : C.tgt f with
            | none =>
              have h1 := (mpContract_tgt_eq_none_iff G e f).mp ((hC_st f hf.1).2.symm.trans htf)
              have hgv : G.tgt f = v := h1.elim (fun h ↦ absurd h (hnl f (hCE_sub hf.1)).1)
                (fun h ↦ h.elim (fun h' ↦ absurd h' (hnl f (hCE_sub hf.1)).2.1) id)
              rw [Option.getD_none, hgv]; exact Graph.Reachable.refl hlink_e.left_mem
            | some u =>
              have h1 := ((mpContract_tgt_eq_some_iff G e f u).mp
                ((hC_st f hf.1).2.symm.trans htf)).2.2.2
              rw [Option.getD_some, ← h1]; exact Graph.Reachable.refl hfa_link.right_mem
          have hstep : C'.toGraph.Reachable (z₁.getD v) (z₂.getD v) := by
            rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hsrc_r.trans (hfa_link.reachable.trans htgt_r)
            · exact (hsrc_r.trans (hfa_link.reachable.trans htgt_r)).symm
          exact hstep.trans (ih hz₂)
      have hfrom_v : ∀ x ∈ C'.vertexSet, C'.toGraph.Reachable v x := fun x hx' ↦ by
        rw [hC'V] at hx'
        rcases hx' with (rfl | rfl) | hxC
        · exact Graph.Reachable.refl hlink_e.left_mem
        · exact hlink_e.reachable
        · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
            (hCcyc.2.1.reachable (by simpa using hnone) (by simpa using hxC))
          exact hwalk p hnone
      exact (hfrom_v x hx).symm.trans (hfrom_v y hy)
    · rw [hC'V] at hu
      rcases hu with (rfl | rfl) | huC
      · have hout : C'.outEdges v = {e} := by
          ext a; simp only [mem_outEdges, hC'E, C', edgeSpan_src, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨ha, hs⟩ ↦ ha.elim id fun haC ↦ absurd hs (hnl a (hCE_sub haC)).1,
            fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩
        have hin : C'.inEdges v = C.inEdges none := by
          ext a; simp only [mem_inEdges, hC'E, C', edgeSpan_tgt, mem_insert_iff]
          constructor
          · rintro ⟨rfl | haC, ht⟩
            · exact absurd ht.symm hne
            · exact ⟨haC, (hC_st a haC).2.trans
                (mpContract_tgt_eq_none G e a (Or.inr (Or.inr ht)))⟩
          · rintro ⟨haC, ht⟩
            have h1 := (mpContract_tgt_eq_none_iff G e a).mp ((hC_st a haC).2.symm.trans ht)
            have hgv : G.tgt a = v := h1.elim (fun h ↦ absurd h (hnl a (hCE_sub haC)).1)
              (fun h ↦ h.elim (fun h' ↦ absurd h' (hnl a (hCE_sub haC)).2.1) id)
            exact ⟨Or.inr haC, hgv⟩
        rw [outdeg_def, indeg_def, hout, hin, Set.ncard_singleton, ← indeg_def]
        exact ⟨rfl, (hCcyc.2.2 none hnone).2⟩
      · have hin : C'.inEdges w = {e} := by
          ext a; simp only [mem_inEdges, hC'E, C', edgeSpan_tgt, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨ha, ht⟩ ↦ ha.elim id fun haC ↦ absurd ht (hnl a (hCE_sub haC)).2.1,
            fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩
        have hout : C'.outEdges w = C.outEdges none := by
          ext a; simp only [mem_outEdges, hC'E, C', edgeSpan_src, mem_insert_iff]
          constructor
          · rintro ⟨rfl | haC, hs⟩
            · exact absurd hs hne
            · exact ⟨haC, (hC_st a haC).1.trans
                (mpContract_src_eq_none G e a (Or.inr (Or.inr hs)))⟩
          · rintro ⟨haC, hs⟩
            have h1 := (mpContract_src_eq_none_iff G e a).mp ((hC_st a haC).1.symm.trans hs)
            have hgw : G.src a = w := h1.elim (fun h ↦ absurd h (hnl a (hCE_sub haC)).1)
              (fun h ↦ h.elim (fun h' ↦ absurd h' (hnl a (hCE_sub haC)).2.1) id)
            exact ⟨Or.inr haC, hgw⟩
        rw [outdeg_def, indeg_def, hout, hin, Set.ncard_singleton, ← outdeg_def]
        exact ⟨(hCcyc.2.2 none hnone).1, rfl⟩
      · obtain ⟨huv, huw⟩ := hC_no_vw u huC
        have hout : C'.outEdges u = C.outEdges (some u) := by
          ext a; simp only [mem_outEdges, hC'E, C', edgeSpan_src, mem_insert_iff]
          constructor
          · rintro ⟨rfl | haC, hs⟩
            · exact absurd hs.symm huv
            · exact ⟨haC, (hC_st a haC).1.trans (hs ▸
                mpContract_src_eq_some G e a (hnl a (hCE_sub haC)).1
                  (hs.symm ▸ huw) (hnl a (hCE_sub haC)).2.1)⟩
          · rintro ⟨haC, hs⟩
            exact ⟨Or.inr haC,
              ((mpContract_src_eq_some_iff G e a u).mp ((hC_st a haC).1.symm.trans hs)).2.2.2⟩
        have hin : C'.inEdges u = C.inEdges (some u) := by
          ext a; simp only [mem_inEdges, hC'E, C', edgeSpan_tgt, mem_insert_iff]
          constructor
          · rintro ⟨rfl | haC, ht⟩
            · exact absurd ht.symm huw
            · exact ⟨haC, (hC_st a haC).2.trans (ht ▸
                mpContract_tgt_eq_some G e a (hnl a (hCE_sub haC)).1
                  (ht.symm ▸ huv) (hnl a (hCE_sub haC)).2.1)⟩
          · rintro ⟨haC, ht⟩
            exact ⟨Or.inr haC,
              ((mpContract_tgt_eq_some_iff G e a u).mp ((hC_st a haC).2.symm.trans ht)).2.2.2⟩
        rw [outdeg_def, indeg_def, hout, hin, ← outdeg_def, ← indeg_def]
        exact hCcyc.2.2 (some u) huC
  · set C' := G.edgeSpan C.edgeSet
    have hsubE : C.edgeSet ⊆ G.edgeSet := fun a ha ↦ hI'G (hCE_sub ha)
    have hC'E : C'.edgeSet = C.edgeSet := by
      rw [edgeSpan_edgeSet, Set.inter_eq_right.mpr hsubE]
    have hC'sub : C'.IsSubgraph (G.restrictEdges (insert e I')) :=
      ⟨(G.edgeSpan_isSubgraph _).1.trans (by simp),
       by rw [hC'E, restrictEdges_edgeSet]
          exact fun a ha ↦ ⟨hsubE ha, Or.inr (hCE_sub ha)⟩,
       fun _ _ ↦ by simp [C']⟩
    have hC_some : ∀ a ∈ C.edgeSet, C.src a = some (G.src a) ∧ C.tgt a = some (G.tgt a) := by
      intro a ha
      cases hsf : C.src a with
      | none => exact absurd (hsf ▸ C.src_mem ha) hnone
      | some u =>
        cases htf : C.tgt a with
        | none => exact absurd (htf ▸ C.tgt_mem ha) hnone
        | some u' =>
          have hgu := ((mpContract_src_eq_some_iff G e a u).mp
            ((hC_st a ha).1.symm.trans hsf)).2.2.2
          have hgu' := ((mpContract_tgt_eq_some_iff G e a u').mp
            ((hC_st a ha).2.symm.trans htf)).2.2.2
          exact ⟨by rw [hgu], by rw [hgu']⟩
    have hC'V : C'.vertexSet = {u | some u ∈ C.vertexSet} := by
      ext u
      rw [edgeSpan_vertexSet, Set.inter_eq_right.mpr hsubE]
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨_, a, haC, rfl | rfl⟩
        · exact (hC_some a haC).1 ▸ C.src_mem haC
        · exact (hC_some a haC).2 ▸ C.tgt_mem haC
      · intro huC
        obtain ⟨a, haC, hs⟩ := (C.outdeg_pos_iff (some u)).mp
          (by rw [(hCcyc.2.2 _ huC).1]; exact Nat.zero_lt_one)
        have hga : G.src a = u := Option.some.inj ((hC_some a haC).1.symm.trans hs)
        exact ⟨hga ▸ G.src_mem (hsubE haC), a, haC, Or.inl hga⟩
    have hC'ne : C'.vertexSet.Nonempty := by
      obtain ⟨z, hz⟩ := hCcyc.1
      cases z with
      | none => exact absurd hz hnone
      | some u => exact ⟨u, hC'V ▸ hz⟩
    refine ⟨C', hC'sub, hC'ne, ?_, fun u hu ↦ ?_⟩
    · rw [connected_iff_forall_reachable]
      refine ⟨hC'ne, fun x y hx hy ↦ ?_⟩
      rw [hC'V] at hx hy
      obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
        (hCcyc.2.1.reachable (by simpa using hx) (by simpa using hy))
      have hwalk : ∀ {z₁ z₂ : Option V}, C.toGraph.Walk z₁ z₂ → z₁ ∈ C.vertexSet →
          ∀ {a b : V}, z₁ = some a → z₂ = some b → C'.toGraph.Reachable a b := by
        intro z₁ z₂ p
        induction p with
        | @nil z₀ =>
          intro hz₀ a b ha hb
          obtain rfl := Option.some.inj (ha.symm.trans hb)
          exact Graph.Reachable.refl (by rw [toGraph_vertexSet, hC'V]; subst ha; exact hz₀)
        | @cons z₁ z₂ z₃ f hf p' ih =>
          intro _ a b ha hb
          have hz₂ : z₂ ∈ C.vertexSet := by simpa using hf.right_mem
          cases z₂ with
          | none => exact absurd hz₂ hnone
          | some m =>
            rw [toGraph_isLink] at hf
            have hlink : C'.toGraph.IsLink f a m := by
              rw [toGraph_isLink, hC'E, edgeSpan_src, edgeSpan_tgt]
              refine ⟨hf.1, ?_⟩
              obtain ⟨hsf, htf⟩ := hC_some f hf.1
              rcases hf.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Option.some.inj (hsf.symm.trans (h1.trans ha)),
                  Option.some.inj (htf.symm.trans h2)⟩
              · exact Or.inr ⟨Option.some.inj (hsf.symm.trans h1),
                  Option.some.inj (htf.symm.trans (h2.trans ha))⟩
            exact hlink.reachable.trans (ih hz₂ rfl hb)
      exact hwalk p hx rfl rfl
    · rw [hC'V] at hu
      have hout : C'.outEdges u = C.outEdges (some u) := by
        ext a; simp only [mem_outEdges, hC'E, C', edgeSpan_src]
        exact ⟨fun ⟨ha, hs⟩ ↦ ⟨ha, (hC_some a ha).1.trans (congrArg some hs)⟩,
          fun ⟨ha, hs⟩ ↦ ⟨ha, Option.some.inj ((hC_some a ha).1.symm.trans hs)⟩⟩
      have hin : C'.inEdges u = C.inEdges (some u) := by
        ext a; simp only [mem_inEdges, hC'E, C', edgeSpan_tgt]
        exact ⟨fun ⟨ha, ht⟩ ↦ ⟨ha, (hC_some a ha).2.trans (congrArg some ht)⟩,
          fun ⟨ha, ht⟩ ↦ ⟨ha, Option.some.inj ((hC_some a ha).2.symm.trans ht)⟩⟩
      rw [outdeg_def, indeg_def, hout, hin, ← outdeg_def, ← indeg_def]
      exact hCcyc.2.2 (some u) hu

/-- Characterization of multipaths in the loop-stripped MP-contraction
`\widetilde{\mathcal{C}}_e(G)`: `I'` is a multipath in `G.mpContractNoXLoops e` iff `e ∉ I'` and
`insert e I'` is a multipath in `G`. -/
theorem mpContractNoXLoops_isMultipathSet_iff [DecidableEq V] (G : MPDigraph V E) {e : E}
    (he : e ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e) (I' : Set E) :
    (G.mpContractNoXLoops e).IsMultipathSet I' ↔ e ∉ I' ∧ G.IsMultipathSet (insert e I') := by
  set H := G.mpContractNoXLoops e
  set v := G.src e
  set w := G.tgt e
  constructor
  · intro hI'
    have hI'sub : I' ⊆ H.edgeSet := hI'.1
    have henot : e ∉ I' := fun heI ↦ by
      have h := hI'sub heI; rw [mpContractNoXLoops_edgeSet] at h; exact h.1.2 rfl
    have hmem : ∀ a ∈ I', a ∈ G.edgeSet ∧
        G.src a ≠ v ∧ G.tgt a ≠ w ∧ ¬ (G.src a = w ∧ G.tgt a = v) := fun a ha ↦ by
      have h := hI'sub ha; rw [mpContractNoXLoops_edgeSet] at h
      exact ⟨h.1.1, (mpContract_not_xloop_iff G e a).mp h.2⟩
    refine ⟨henot, Set.insert_subset he fun a ha ↦ (hmem a ha).1, ?_, ?_, ?_⟩
    · intro a ha
      rw [restrictEdges_edgeSet] at ha
      rw [restrictEdges_src, restrictEdges_tgt]
      rcases ha.2 with rfl | haI
      · exact hne
      · have hnl := (hmem a haI).2
        rw [ne_eq, ← mpContract_src_eq_tgt_iff_of_not_xloop G hnl,
          ← mpContractNoXLoops_src G e a, ← mpContractNoXLoops_tgt G e a]
        have haH : a ∈ (H.restrictEdges I').edgeSet := by
          rw [restrictEdges_edgeSet]; exact ⟨hI'sub haI, haI⟩
        simpa [H] using hI'.2.1 a haH
    · intro u _
      constructor
      · rw [outdeg_le_one_iff]
        intro a₁ ha₁ a₂ ha₂ hs₁ hs₂
        rw [restrictEdges_edgeSet] at ha₁ ha₂
        rw [restrictEdges_src] at hs₁ hs₂
        by_cases huv : u = v
        · subst huv
          exact (ha₁.2.elim id fun h ↦ absurd hs₁ (hmem a₁ h).2.1).trans
            (ha₂.2.elim id fun h ↦ absurd hs₂ (hmem a₂ h).2.1).symm
        · have ha₁I : a₁ ∈ I' := ha₁.2.elim (fun h ↦ absurd (h ▸ hs₁).symm huv) id
          have ha₂I : a₂ ∈ I' := ha₂.2.elim (fun h ↦ absurd (h ▸ hs₂).symm huv) id
          have ha₁H : a₁ ∈ (H.restrictEdges I').edgeSet := by
            rw [restrictEdges_edgeSet]; exact ⟨hI'sub ha₁I, ha₁I⟩
          have ha₂H : a₂ ∈ (H.restrictEdges I').edgeSet := by
            rw [restrictEdges_edgeSet]; exact ⟨hI'sub ha₂I, ha₂I⟩
          by_cases huw : u = w
          · subst huw
            have hdeg := (hI'.2.2.1 none (by simp [H])).1
            refine (outdeg_le_one_iff _ _).mp hdeg a₁ ha₁H a₂ ha₂H ?_ ?_
            · rw [restrictEdges_src, mpContractNoXLoops_src]
              exact mpContract_src_eq_none G e a₁ (Or.inr (Or.inr hs₁))
            · rw [restrictEdges_src, mpContractNoXLoops_src]
              exact mpContract_src_eq_none G e a₂ (Or.inr (Or.inr hs₂))
          · have hdeg := (hI'.2.2.1 (some u) (by
              rw [restrictEdges_vertexSet, mpContractNoXLoops_vertexSet]
              exact mem_insert_of_mem none (mem_image_of_mem some
                ⟨hs₁ ▸ G.src_mem ha₁.1, by
                  simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨huv, huw⟩⟩))).1
            refine (outdeg_le_one_iff _ _).mp hdeg a₁ ha₁H a₂ ha₂H ?_ ?_
            · rw [restrictEdges_src, mpContractNoXLoops_src, ← hs₁]
              exact mpContract_src_eq_some G e a₁ (hmem a₁ ha₁I).2.1
                (hs₁.symm ▸ huw) (hmem a₁ ha₁I).2.2.1
            · rw [restrictEdges_src, mpContractNoXLoops_src, ← hs₂]
              exact mpContract_src_eq_some G e a₂ (hmem a₂ ha₂I).2.1
                (hs₂.symm ▸ huw) (hmem a₂ ha₂I).2.2.1
      · rw [indeg_le_one_iff]
        intro a₁ ha₁ a₂ ha₂ ht₁ ht₂
        rw [restrictEdges_edgeSet] at ha₁ ha₂
        rw [restrictEdges_tgt] at ht₁ ht₂
        by_cases huw : u = w
        · subst huw
          exact (ha₁.2.elim id fun h ↦ absurd ht₁ (hmem a₁ h).2.2.1).trans
            (ha₂.2.elim id fun h ↦ absurd ht₂ (hmem a₂ h).2.2.1).symm
        · have ha₁I : a₁ ∈ I' := ha₁.2.elim (fun h ↦ absurd (h ▸ ht₁).symm huw) id
          have ha₂I : a₂ ∈ I' := ha₂.2.elim (fun h ↦ absurd (h ▸ ht₂).symm huw) id
          have ha₁H : a₁ ∈ (H.restrictEdges I').edgeSet := by
            rw [restrictEdges_edgeSet]; exact ⟨hI'sub ha₁I, ha₁I⟩
          have ha₂H : a₂ ∈ (H.restrictEdges I').edgeSet := by
            rw [restrictEdges_edgeSet]; exact ⟨hI'sub ha₂I, ha₂I⟩
          by_cases huv : u = v
          · subst huv
            have hdeg := (hI'.2.2.1 none (by simp [H])).2
            refine (indeg_le_one_iff _ _).mp hdeg a₁ ha₁H a₂ ha₂H ?_ ?_
            · rw [restrictEdges_tgt, mpContractNoXLoops_tgt]
              exact mpContract_tgt_eq_none G e a₁ (Or.inr (Or.inr ht₁))
            · rw [restrictEdges_tgt, mpContractNoXLoops_tgt]
              exact mpContract_tgt_eq_none G e a₂ (Or.inr (Or.inr ht₂))
          · have hdeg := (hI'.2.2.1 (some u) (by
              rw [restrictEdges_vertexSet, mpContractNoXLoops_vertexSet]
              exact mem_insert_of_mem none (mem_image_of_mem some
                ⟨ht₁ ▸ G.tgt_mem ha₁.1, by
                  simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨huv, huw⟩⟩))).2
            refine (indeg_le_one_iff _ _).mp hdeg a₁ ha₁H a₂ ha₂H ?_ ?_
            · rw [restrictEdges_tgt, mpContractNoXLoops_tgt, ← ht₁]
              exact mpContract_tgt_eq_some G e a₁ (hmem a₁ ha₁I).2.1
                (ht₁.symm ▸ huv) (hmem a₁ ha₁I).2.2.1
            · rw [restrictEdges_tgt, mpContractNoXLoops_tgt, ← ht₂]
              exact mpContract_tgt_eq_some G e a₂ (hmem a₂ ha₂I).2.1
                (ht₂.symm ▸ huv) (hmem a₂ ha₂I).2.2.1
    · intro C hC hCcyc
      obtain ⟨C', hC'sub, hC'cyc⟩ := mpContractNoXLoops_cycle_of_cycle hne hI'sub hC hCcyc
      exact hI'.2.2.2 C' hC'sub hC'cyc
  · rintro ⟨henot, hI⟩
    have heR : e ∈ (G.restrictEdges (insert e I')).edgeSet := by
      rw [restrictEdges_edgeSet]; exact ⟨he, Or.inl rfl⟩
    have hnl : ∀ a ∈ I', G.src a ≠ v ∧ G.tgt a ≠ w ∧ ¬ (G.src a = w ∧ G.tgt a = v) := by
      intro a ha
      have haG : a ∈ G.edgeSet := hI.1 (Or.inr ha)
      have haR : a ∈ (G.restrictEdges (insert e I')).edgeSet := by
        rw [restrictEdges_edgeSet]; exact ⟨haG, Or.inr ha⟩
      have hae : a ≠ e := fun h ↦ henot (h ▸ ha)
      refine ⟨fun hs ↦ hae ?_, fun ht ↦ hae ?_, fun ⟨hs, ht⟩ ↦ ?_⟩
      · have hdeg := (hI.2.2.1 v (by rw [restrictEdges_vertexSet]; exact G.src_mem he)).1
        exact (outdeg_le_one_iff _ _).mp hdeg a haR e heR (by simpa using hs) (by simp [v])
      · have hdeg := (hI.2.2.1 w (by rw [restrictEdges_vertexSet]; exact G.tgt_mem he)).2
        exact (indeg_le_one_iff _ _).mp hdeg a haR e heR (by simpa using ht) (by simp [w])
      · have hDsub : (G.edgeSpan {e, a}).IsSubgraph (G.restrictEdges (insert e I')) :=
          ⟨(G.edgeSpan_isSubgraph _).1.trans (by simp),
           by rw [edgeSpan_edgeSet, restrictEdges_edgeSet]
              exact fun x hx ↦ ⟨hx.1, hx.2.elim Or.inl (fun h ↦ Or.inr (h ▸ ha))⟩,
           fun _ _ ↦ by simp⟩
        exact hI.2.2.2 (G.edgeSpan {e, a}) hDsub (coherentCycle_pair_of_opposite he haG hne hs ht)
    have hI'sub : I' ⊆ H.edgeSet := fun a ha ↦ by
      rw [mpContractNoXLoops_edgeSet]
      exact ⟨⟨hI.1 (Or.inr ha), fun h ↦ henot (h ▸ ha)⟩,
        (mpContract_not_xloop_iff G e a).mpr (hnl a ha)⟩
    refine ⟨hI'sub, ?_, ?_, ?_⟩
    · intro a ha
      rw [restrictEdges_edgeSet] at ha
      rw [restrictEdges_src, restrictEdges_tgt, mpContractNoXLoops_src, mpContractNoXLoops_tgt,
        ne_eq, mpContract_src_eq_tgt_iff_of_not_xloop G (hnl a ha.2)]
      have haR : a ∈ (G.restrictEdges (insert e I')).edgeSet := by
        rw [restrictEdges_edgeSet]; exact ⟨hI.1 (Or.inr ha.2), Or.inr ha.2⟩
      simpa using hI.2.1 a haR
    · intro z _
      cases z with
      | none =>
        constructor
        · rw [outdeg_le_one_iff]
          intro a₁ ha₁ a₂ ha₂ hs₁ hs₂
          rw [restrictEdges_edgeSet] at ha₁ ha₂
          rw [restrictEdges_src, mpContractNoXLoops_src, mpContract_src_eq_none_iff] at hs₁ hs₂
          have h1 : G.src a₁ = w := hs₁.elim (fun h ↦ absurd h (hnl a₁ ha₁.2).1)
            (fun h ↦ h.elim (fun h' ↦ absurd h' (hnl a₁ ha₁.2).2.1) id)
          have h2 : G.src a₂ = w := hs₂.elim (fun h ↦ absurd h (hnl a₂ ha₂.2).1)
            (fun h ↦ h.elim (fun h' ↦ absurd h' (hnl a₂ ha₂.2).2.1) id)
          have hdeg := (hI.2.2.1 w (by rw [restrictEdges_vertexSet]; exact G.tgt_mem he)).1
          exact (outdeg_le_one_iff _ _).mp hdeg a₁
            (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 (Or.inr ha₁.2), Or.inr ha₁.2⟩) a₂
            (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 (Or.inr ha₂.2), Or.inr ha₂.2⟩)
            (by simpa using h1) (by simpa using h2)
        · rw [indeg_le_one_iff]
          intro a₁ ha₁ a₂ ha₂ ht₁ ht₂
          rw [restrictEdges_edgeSet] at ha₁ ha₂
          rw [restrictEdges_tgt, mpContractNoXLoops_tgt, mpContract_tgt_eq_none_iff] at ht₁ ht₂
          have h1 : G.tgt a₁ = v := ht₁.elim (fun h ↦ absurd h (hnl a₁ ha₁.2).1)
            (fun h ↦ h.elim (fun h' ↦ absurd h' (hnl a₁ ha₁.2).2.1) id)
          have h2 : G.tgt a₂ = v := ht₂.elim (fun h ↦ absurd h (hnl a₂ ha₂.2).1)
            (fun h ↦ h.elim (fun h' ↦ absurd h' (hnl a₂ ha₂.2).2.1) id)
          have hdeg := (hI.2.2.1 v (by rw [restrictEdges_vertexSet]; exact G.src_mem he)).2
          exact (indeg_le_one_iff _ _).mp hdeg a₁
            (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 (Or.inr ha₁.2), Or.inr ha₁.2⟩) a₂
            (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 (Or.inr ha₂.2), Or.inr ha₂.2⟩)
            (by simpa using h1) (by simpa using h2)
      | some u =>
        constructor
        · rw [outdeg_le_one_iff]
          intro a₁ ha₁ a₂ ha₂ hs₁ hs₂
          rw [restrictEdges_edgeSet] at ha₁ ha₂
          rw [restrictEdges_src, mpContractNoXLoops_src, mpContract_src_eq_some_iff] at hs₁ hs₂
          have hdeg := (hI.2.2.1 u (by
            rw [restrictEdges_vertexSet]; exact hs₁.2.2.2 ▸ G.src_mem (hI.1 (Or.inr ha₁.2)))).1
          exact (outdeg_le_one_iff _ _).mp hdeg a₁
            (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 (Or.inr ha₁.2), Or.inr ha₁.2⟩) a₂
            (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 (Or.inr ha₂.2), Or.inr ha₂.2⟩)
            (by simpa using hs₁.2.2.2) (by simpa using hs₂.2.2.2)
        · rw [indeg_le_one_iff]
          intro a₁ ha₁ a₂ ha₂ ht₁ ht₂
          rw [restrictEdges_edgeSet] at ha₁ ha₂
          rw [restrictEdges_tgt, mpContractNoXLoops_tgt, mpContract_tgt_eq_some_iff] at ht₁ ht₂
          have hdeg := (hI.2.2.1 u (by
            rw [restrictEdges_vertexSet]; exact ht₁.2.2.2 ▸ G.tgt_mem (hI.1 (Or.inr ha₁.2)))).2
          exact (indeg_le_one_iff _ _).mp hdeg a₁
            (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 (Or.inr ha₁.2), Or.inr ha₁.2⟩) a₂
            (by rw [restrictEdges_edgeSet]; exact ⟨hI.1 (Or.inr ha₂.2), Or.inr ha₂.2⟩)
            (by simpa using ht₁.2.2.2) (by simpa using ht₂.2.2.2)
    · intro C hC hCcyc
      obtain ⟨C', hC'sub, hC'cyc⟩ :=
        cycle_of_mpContractNoXLoops_cycle he hne (fun a ha ↦ hI.1 (Or.inr ha)) hnl hC hCcyc
      exact hI.2.2.2 C' hC'sub hC'cyc

/-- Multipaths of `G.mpContract e` coincide with those of `G.mpContractNoXLoops e`, hence
`I'` is a multipath of `G.mpContract e` iff `e ∉ I'` and `insert e I'` is a multipath of `G`. -/
theorem mpContract_isMultipathSet_iff [DecidableEq V] (G : MPDigraph V E) {e : E}
    (he : e ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e) (I' : Set E) :
    (G.mpContract e).IsMultipathSet I' ↔ e ∉ I' ∧ G.IsMultipathSet (insert e I') := by
  have hsub : (G.mpContractNoXLoops e).IsSubgraph (G.mpContract e) :=
    ⟨by simp,
     fun a ha ↦ by rw [mpContractNoXLoops_edgeSet] at ha; rw [mpContract_edgeSet]; exact ha.1,
     fun _ _ ↦ by simp⟩
  rw [← mpContractNoXLoops_isMultipathSet_iff G he hne I']
  constructor
  · intro hI'
    have hI'sub : I' ⊆ (G.mpContractNoXLoops e).edgeSet := by
      intro a ha
      rw [mpContractNoXLoops_edgeSet]
      refine ⟨(mpContract_edgeSet G e) ▸ hI'.1 ha, fun ⟨hs, ht⟩ ↦ ?_⟩
      have haR : a ∈ ((G.mpContract e).restrictEdges I').edgeSet := by
        rw [restrictEdges_edgeSet]; exact ⟨hI'.1 ha, ha⟩
      exact hI'.2.1 a haR (by rw [restrictEdges_src, restrictEdges_tgt, hs, ht])
    exact (hsub.isMultipathSet_iff hI'sub).mpr hI'
  · intro hI'
    exact (hsub.isMultipathSet_iff hI'.1).mp hI'

/-- Lemma `lem:multcontraction`: for any non-loop edge `e ∈ E(G)`, MP-contraction induces a poset
isomorphism `\mathcal{C}_e : \Mult_e(G) ≃o \Mult(\widetilde{\mathcal{C}}_e(G))`. -/
noncomputable def lemMultContraction [DecidableEq V] (G : MPDigraph V E) {e : E}
    (he : e ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e) :
    G.multContaining e ≃o (G.mpContractNoXLoops e).PathPoset where
  toFun I :=
    ⟨I.1 \ {e},
      (mpContractNoXLoops_isMultipathSet_iff G he hne (I.1 \ {e})).mpr
        ⟨by simp, by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem I.2.2]; exact I.2.1⟩⟩
  invFun I' :=
    ⟨insert e I'.1, ((mpContractNoXLoops_isMultipathSet_iff G he hne I'.1).mp I'.2).2,
      Set.mem_insert e I'.1⟩
  left_inv I := Subtype.ext (by
    dsimp only
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem I.2.2])
  right_inv I' := Subtype.ext (by
    dsimp only
    exact Set.insert_sdiff_self_of_notMem
      ((mpContractNoXLoops_isMultipathSet_iff G he hne I'.1).mp I'.2).1)
  map_rel_iff' {I₁ I₂} := by
    change I₁.1 \ {e} ⊆ I₂.1 \ {e} ↔ I₁.1 ⊆ I₂.1
    constructor
    · intro h x hx
      by_cases hxe : x = e
      · exact hxe ▸ I₂.2.2
      · exact (h ⟨hx, hxe⟩).1
    · exact Set.sdiff_subset_sdiff_left

@[simp]
theorem lem_multcontraction_apply_val [DecidableEq V] (G : MPDigraph V E) {e : E}
    (he : e ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e) (I : G.multContaining e) :
    (G.lemMultContraction he hne I).1 = I.1 \ {e} := by
  cases G; dsimp only [lemMultContraction]; rfl

@[simp]
theorem lem_multcontraction_symm_apply_val [DecidableEq V] (G : MPDigraph V E) {e : E}
    (he : e ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e) (I' : (G.mpContractNoXLoops e).PathPoset) :
    ((G.lemMultContraction he hne).symm I').1 = insert e I'.1 := by
  cases G; dsimp only [lemMultContraction]; rfl

/-! ### 4. Remark `rmk:delcontr` and Proposition `prop:isodelcontr` -/

/-- Multipath edge sets of `G \ e` are precisely multipath edge sets of `G` avoiding `e`. -/
theorem delEdge_isMultipathSet_iff (G : MPDigraph V E) (e : E) (I : Set E) :
    (G.delEdge e).IsMultipathSet I ↔ e ∉ I ∧ G.IsMultipathSet I := by
  have hsub : (G.delEdge e).IsSubgraph G :=
    ⟨by simp, by rw [delEdge_edgeSet]; exact Set.sdiff_subset, fun _ _ ↦ by simp⟩
  constructor
  · intro hI
    have hIsub := hI.1
    rw [delEdge_edgeSet] at hIsub
    exact ⟨fun he ↦ (hIsub he).2 rfl, (hsub.isMultipathSet_iff hI.1).mp hI⟩
  · rintro ⟨he, hI⟩
    have hIsub : I ⊆ (G.delEdge e).edgeSet := by
      rw [delEdge_edgeSet]
      exact fun x hx ↦ ⟨hI.1 hx, fun h ↦ he (h ▸ hx)⟩
    exact (hsub.isMultipathSet_iff hIsub).mpr hI

/-- Remark `rmk:delcontr` (deletion part): deleting any edge preserves the MP-digraph property. -/
theorem rmk_delcontr_del {G : MPDigraph V E} (hG : G.IsMPDigraph) (e : E) :
    (G.delEdge e).IsMPDigraph := by
  rw [← thm_boom]
  refine ⟨(G.multipathMatroid hG) ＼ {e}, by simp, fun I ↦ ?_⟩
  rw [Matroid.delete_indep_iff, multipathMatroid_indep_iff, delEdge_isMultipathSet_iff,
    Set.disjoint_singleton_right, and_comm]

/-- Remark `rmk:delcontr` (contraction part): MP-contracting any non-loop edge preserves the
MP-digraph property. -/
theorem rmk_delcontr_contract [DecidableEq V] {G : MPDigraph V E} (hG : G.IsMPDigraph) {e : E}
    (he : e ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e) :
    (G.mpContract e).IsMPDigraph := by
  rw [← thm_boom]
  have hIe : (G.multipathMatroid hG).Indep {e} :=
    (multipathMatroid_indep_iff G hG {e}).mpr ((isMultipathSet_singleton_iff G e).mpr ⟨he, hne⟩)
  refine ⟨(G.multipathMatroid hG) ／ {e}, by simp, fun I ↦ ?_⟩
  rw [hIe.contract_indep_iff, multipathMatroid_indep_iff, Set.union_singleton,
    Set.disjoint_singleton_right, mpContract_isMultipathSet_iff G he hne, and_comm]

/-- Remark `rmk:delcontr`: if `G` is an MP-digraph and `e` is a non-loop edge, then both
`G \ e` and `G \mpslash e` are MP-digraphs. -/
theorem rmk_delcontr [DecidableEq V] {G : MPDigraph V E} (hG : G.IsMPDigraph) {e : E}
    (he : e ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e) :
    (G.delEdge e).IsMPDigraph ∧ (G.mpContract e).IsMPDigraph :=
  ⟨rmk_delcontr_del hG e, rmk_delcontr_contract hG he hne⟩

/-- Proposition `prop:isodelcontr` (deletion part): `M_{G \setminus e} = M_G \setminus e`. -/
theorem prop_isodelcontr_del {G : MPDigraph V E} (hG : G.IsMPDigraph) (e : E) :
    (G.delEdge e).multipathMatroid (rmk_delcontr_del hG e) = (G.multipathMatroid hG) ＼ {e} :=
  (multipathMatroid_eq (rmk_delcontr_del hG e) (by simp) fun I ↦ by
    rw [Matroid.delete_indep_iff, multipathMatroid_indep_iff, delEdge_isMultipathSet_iff,
      Set.disjoint_singleton_right, and_comm]).symm

/-- Proposition `prop:isodelcontr` (contraction part): for any non-loop edge `e ∈ E(G)`,
`M_{G \mpslash e} = M_G / e`. -/
theorem prop_isodelcontr_contract [DecidableEq V] {G : MPDigraph V E} (hG : G.IsMPDigraph) {e : E}
    (he : e ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e) :
    (G.mpContract e).multipathMatroid (rmk_delcontr_contract hG he hne) =
      (G.multipathMatroid hG) ／ {e} := by
  have hIe : (G.multipathMatroid hG).Indep {e} :=
    (multipathMatroid_indep_iff G hG {e}).mpr ((isMultipathSet_singleton_iff G e).mpr ⟨he, hne⟩)
  exact (multipathMatroid_eq (rmk_delcontr_contract hG he hne) (by simp) fun I ↦ by
    rw [hIe.contract_indep_iff, multipathMatroid_indep_iff, Set.union_singleton,
      Set.disjoint_singleton_right, mpContract_isMultipathSet_iff G he hne, and_comm]).symm

/-- Proposition `prop:isodelcontr`: for an MP-digraph `G` and non-loop edge `e ∈ E(G)`,
`M_{G \setminus e} = M_G \setminus e` and `M_{G \mpslash e} = M_G / e`. -/
theorem prop_isodelcontr [DecidableEq V] {G : MPDigraph V E} (hG : G.IsMPDigraph) {e : E}
    (he : e ∈ G.edgeSet) (hne : G.src e ≠ G.tgt e) :
    (G.delEdge e).multipathMatroid (rmk_delcontr_del hG e) = (G.multipathMatroid hG) ＼ {e} ∧
    (G.mpContract e).multipathMatroid (rmk_delcontr_contract hG he hne) =
      (G.multipathMatroid hG) ／ {e} :=
  ⟨prop_isodelcontr_del hG e, prop_isodelcontr_contract hG he hne⟩

/-- Matroid loops of `M_G` coincide with digraph loops of `G`. -/
theorem multipathMatroid_isLoop_iff {G : MPDigraph V E} (hG : G.IsMPDigraph) {e : E} :
    (G.multipathMatroid hG).IsLoop e ↔ G.IsLoopEdge e :=
  rmk_loopsareloops (G.multipathMatroid_ground hG) (G.multipathMatroid_indep_iff hG) e

/-- Every coloop of `M_G` belongs to `E(G)`. -/
theorem mem_edgeSet_of_isColoop {G : MPDigraph V E} {hG : G.IsMPDigraph} {e : E}
    (hcol : (G.multipathMatroid hG).IsColoop e) : e ∈ G.edgeSet :=
  G.multipathMatroid_ground hG ▸ hcol.mem_ground

/-- Every edge of `G` that is not a loop of `M_G` has distinct source and target in `G`. -/
theorem src_ne_tgt_of_not_isLoop {G : MPDigraph V E} {hG : G.IsMPDigraph} {e : E}
    (he : e ∈ G.edgeSet) (hnl : ¬ (G.multipathMatroid hG).IsLoop e) :
    G.src e ≠ G.tgt e :=
  fun hst ↦ hnl ((multipathMatroid_isLoop_iff hG).mpr ⟨he, hst⟩)

/-- Every coloop of `M_G` is a non-loop edge of `G`. -/
theorem src_ne_tgt_of_isColoop {G : MPDigraph V E} {hG : G.IsMPDigraph} {e : E}
    (hcol : (G.multipathMatroid hG).IsColoop e) : G.src e ≠ G.tgt e :=
  src_ne_tgt_of_not_isLoop (mem_edgeSet_of_isColoop hcol) hcol.isNonloop.not_isLoop

/-! ### 5. Corollary `cor:tuttegraph`: Tutte Polynomial Recurrences for MP-Digraphs -/

/-- Corollary `cor:tuttegraph` (loop case): if `e` is a loop in `M_G`, then
`T_{M_G}(x, y) = y * T_{M_{G \setminus e}}(x, y)`. -/
theorem cor_tuttegraph_loop {G : MPDigraph V E} (hG : G.IsMPDigraph) {e : E}
    (hloop : (G.multipathMatroid hG).IsLoop e) :
    (G.multipathMatroid hG).tuttePoly =
      MvPolynomial.X 1 * ((G.delEdge e).multipathMatroid (rmk_delcontr_del hG e)).tuttePoly := by
  have : (G.multipathMatroid hG).Finite := G.multipathMatroid_finite hG
  rw [prop_isodelcontr_del hG e]
  exact thm_tuttePoly_of_isLoop hloop

/-- Corollary `cor:tuttegraph` (coloop case): if `e` is a coloop in `M_G`, then
`T_{M_G}(x, y) = x * T_{M_{G \mpslash e}}(x, y)`. -/
theorem cor_tuttegraph_coloop [DecidableEq V] {G : MPDigraph V E} (hG : G.IsMPDigraph) {e : E}
    (hcol : (G.multipathMatroid hG).IsColoop e) :
    (G.multipathMatroid hG).tuttePoly =
      MvPolynomial.X 0 *
        ((G.mpContract e).multipathMatroid
          (rmk_delcontr_contract hG (mem_edgeSet_of_isColoop hcol)
            (src_ne_tgt_of_isColoop hcol))).tuttePoly := by
  have : (G.multipathMatroid hG).Finite := G.multipathMatroid_finite hG
  rw [prop_isodelcontr_contract hG (mem_edgeSet_of_isColoop hcol) (src_ne_tgt_of_isColoop hcol)]
  exact thm_tuttePoly_of_isColoop hcol

/-- Corollary `cor:tuttegraph` (ordinary edge case): if `e ∈ E(G)` is neither a loop nor a coloop
of `M_G`, then `T_{M_G}(x, y) = T_{M_{G \setminus e}}(x, y) + T_{M_{G \mpslash e}}(x, y)`. -/
theorem cor_tuttegraph_ordinary [DecidableEq V] {G : MPDigraph V E} (hG : G.IsMPDigraph) {e : E}
    (he : e ∈ G.edgeSet) (hnl : ¬ (G.multipathMatroid hG).IsLoop e)
    (hnc : ¬ (G.multipathMatroid hG).IsColoop e) :
    (G.multipathMatroid hG).tuttePoly =
      ((G.delEdge e).multipathMatroid (rmk_delcontr_del hG e)).tuttePoly +
        ((G.mpContract e).multipathMatroid
          (rmk_delcontr_contract hG he (src_ne_tgt_of_not_isLoop he hnl))).tuttePoly := by
  have : (G.multipathMatroid hG).Finite := G.multipathMatroid_finite hG
  rw [prop_isodelcontr_del hG e,
    prop_isodelcontr_contract hG he (src_ne_tgt_of_not_isLoop he hnl)]
  exact thm_tuttePoly_of_not_isLoop_not_isColoop (G.multipathMatroid_ground hG ▸ he) hnl hnc

/-- Corollary `cor:tuttegraph` (bundled): deletion–contraction recurrences for the Tutte
polynomial of the multipath matroid `M_G` along any edge `e` of an MP-digraph `G`. -/
theorem cor_tuttegraph [DecidableEq V] {G : MPDigraph V E} (hG : G.IsMPDigraph) (e : E) :
    ((G.multipathMatroid hG).IsLoop e →
      (G.multipathMatroid hG).tuttePoly =
        MvPolynomial.X 1 * ((G.delEdge e).multipathMatroid (rmk_delcontr_del hG e)).tuttePoly) ∧
    (∀ hcol : (G.multipathMatroid hG).IsColoop e,
      (G.multipathMatroid hG).tuttePoly =
        MvPolynomial.X 0 *
          ((G.mpContract e).multipathMatroid
            (rmk_delcontr_contract hG (mem_edgeSet_of_isColoop hcol)
              (src_ne_tgt_of_isColoop hcol))).tuttePoly) ∧
    (∀ (he : e ∈ G.edgeSet) (hnl : ¬ (G.multipathMatroid hG).IsLoop e),
      ¬ (G.multipathMatroid hG).IsColoop e →
      (G.multipathMatroid hG).tuttePoly =
        ((G.delEdge e).multipathMatroid (rmk_delcontr_del hG e)).tuttePoly +
          ((G.mpContract e).multipathMatroid
            (rmk_delcontr_contract hG he (src_ne_tgt_of_not_isLoop he hnl))).tuttePoly) :=
  ⟨cor_tuttegraph_loop hG, cor_tuttegraph_coloop hG, cor_tuttegraph_ordinary hG⟩

end MPDigraph

end Papers.arxiv_2409_14528
