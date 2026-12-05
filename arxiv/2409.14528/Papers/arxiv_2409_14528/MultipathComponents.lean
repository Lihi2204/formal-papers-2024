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

public import Papers.arxiv_2409_14528.MultipathBasics

/-!
# Equivalence of Multipath Characterizations (Definition 3.2)

This module proves that the degree/cycle-free characterization `MPDigraph.IsMultipathGraph`
is equivalent to the literal Definition `def:multipaths` (`MPDigraph.IsMultipathComponents`),
stating that every connected component is either an isolated vertex or a simple coherently
oriented path.

All declarations live strictly inside `namespace Papers.«arxiv-2409.14528»`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set
open scoped Graph

namespace MPDigraph

variable {V E : Type*}

private lemma simplePath_src_at {G : MPDigraph V E} (p : G.SimplePath)
    {a : E} {l : List E} (he : p.edges = a :: l) {k : ℕ} (hk : k < (a :: l).length) :
    G.src ((a :: l)[k]) = (G.src a :: (a :: l).map G.tgt)[k]'(by simp; simp at hk; omega) := by
  have hch := p.chain
  rw [he] at hch
  cases k with
  | zero => rfl
  | succ k' =>
    simp only [List.getElem_cons_succ, List.getElem_map]
    exact (List.isChain_iff_getElem.mp hch k' (by simp at hk ⊢; omega)).symm

private lemma simplePath_src_inj {G : MPDigraph V E} (p : G.SimplePath) :
    ∀ {e₁ e₂}, e₁ ∈ p.edges → e₂ ∈ p.edges → G.src e₁ = G.src e₂ → e₁ = e₂ := by
  cases he : p.edges with
  | nil => exact absurd he p.nonempty
  | cons a l =>
    have hnd := p.nodup_vertices
    rw [he] at hnd
    intro e₁ e₂ h₁ h₂ hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
    have h1 := simplePath_src_at p he hi
    have h2 := simplePath_src_at p he hj
    have hij : i = j :=
      (List.Nodup.getElem_inj_iff hnd (i := i) (j := j)
        (hi := by simp; simp at hi; omega) (hj := by simp; simp at hj; omega)).mp
        (h1.symm.trans (hs.trans h2))
    subst hij; rfl

private lemma simplePath_tgt_inj {G : MPDigraph V E} (p : G.SimplePath) :
    ∀ {e₁ e₂}, e₁ ∈ p.edges → e₂ ∈ p.edges → G.tgt e₁ = G.tgt e₂ → e₁ = e₂ := by
  cases he : p.edges with
  | nil => exact absurd he p.nonempty
  | cons a l =>
    have hnd := p.nodup_vertices
    rw [he] at hnd
    have hnd_tgt : ((a :: l).map G.tgt).Nodup := (List.nodup_cons.mp hnd).2
    intro e₁ e₂ h₁ h₂ ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
    have hij : i = j :=
      (List.Nodup.getElem_inj_iff hnd_tgt (i := i) (j := j)
        (hi := by rw [List.length_map]; exact hi)
        (hj := by rw [List.length_map]; exact hj)).mp
        (by rw [List.getElem_map, List.getElem_map]; exact ht)
    subst hij; rfl

/-- Helper: in a finite loopless digraph with `outdeg ≤ 1`, `indeg ≤ 1`, and no coherent cycle,
every nonempty-edge digraph contains a vertex of in-degree `0` and out-degree `1`. -/
private lemma exists_start_vertex_of_multipath {K : MPDigraph V E}
    (hK : K.IsMultipathGraph) (hE : K.edgeSet.Nonempty) :
    ∃ v ∈ K.vertexSet, K.indeg v = 0 ∧ K.outdeg v = 1 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨e₀, he₀⟩ := hE
  have hout_src : ∀ e ∈ K.edgeSet, K.outdeg (K.src e) = 1 := by
    intro e he
    have h1 : 0 < K.outdeg (K.src e) := (K.outdeg_pos_iff _).mpr ⟨e, he, rfl⟩
    have h2 : K.outdeg (K.src e) ≤ 1 := (hK.2.1 _ (K.src_mem he)).1
    omega
  have hstep : ∀ v ∈ K.vertexSet, K.outdeg v = 1 →
      ∃ e ∈ K.edgeSet, K.tgt e = v ∧ K.outdeg (K.src e) = 1 := by
    intro v hv hout
    have hne0 : K.indeg v ≠ 0 := fun h0 ↦ hno v hv h0 hout
    obtain ⟨e, he, ht⟩ := (K.indeg_pos_iff v).mp (Nat.pos_of_ne_zero hne0)
    exact ⟨e, he, ht, hout_src e he⟩
  let nextE : {e : E // e ∈ K.edgeSet} → {e : E // e ∈ K.edgeSet} := fun x ↦
    let h := hstep (K.src x.1) (K.src_mem x.2) (hout_src x.1 x.2)
    ⟨h.choose, h.choose_spec.1⟩
  let seq : ℕ → {e : E // e ∈ K.edgeSet} := fun n ↦ nextE^[n] ⟨e₀, he₀⟩
  have hseq_tgt : ∀ n, K.tgt (seq (n + 1)).1 = K.src (seq n).1 := by
    intro n
    simp only [seq, Function.iterate_succ_apply']
    exact (hstep (K.src (seq n).1) (K.src_mem (seq n).2)
      (hout_src (seq n).1 (seq n).2)).choose_spec.2.1
  have : Finite {e : E // e ∈ K.edgeSet} := K.edgeSet_finite.to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hexp : ∃ p, 0 < p ∧ seq (i + p) = seq i :=
    ⟨j - i, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact heq.symm⟩
  let p := Nat.find hexp
  have hp_pos : 0 < p := (Nat.find_spec hexp).1
  have hp_eq : seq (i + p) = seq i := (Nat.find_spec hexp).2
  let Es : Set E := {e | ∃ k < p, (seq (i + k)).1 = e}
  let Vs : Set V := {v | ∃ k < p, K.src (seq (i + k)).1 = v}
  have hEs_sub : Es ⊆ K.edgeSet := by rintro e ⟨k, _, rfl⟩; exact (seq (i + k)).2
  have hVs_sub : Vs ⊆ K.vertexSet := by rintro v ⟨k, _, rfl⟩; exact K.src_mem (seq (i + k)).2
  have h_tgt_in_Vs : ∀ k < p, K.tgt (seq (i + k)).1 ∈ Vs := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨p - 1, by omega, ?_⟩
      have h1 := hseq_tgt (i + (p - 1))
      rw [show i + (p - 1) + 1 = i + p by omega, hp_eq] at h1
      exact h1.symm
    · refine ⟨k - 1, by omega, ?_⟩
      have h1 := hseq_tgt (i + (k - 1))
      rw [show i + (k - 1) + 1 = i + k by omega] at h1
      exact h1.symm
  let C : MPDigraph V E :=
    { toMultigraph := K.toMultigraph
      vertexSet := Vs
      edgeSet := Es
      vertexSet_finite := K.vertexSet_finite.subset hVs_sub
      edgeSet_finite := K.edgeSet_finite.subset hEs_sub
      src_mem := by rintro e ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
      tgt_mem := by rintro e ⟨k, hk, rfl⟩; exact h_tgt_in_Vs k hk
      simple_nonloop := fun h₁ h₂ ↦ K.simple_nonloop (hEs_sub h₁) (hEs_sub h₂) }
  have hCsub : C.IsSubgraph K := ⟨hVs_sub, hEs_sub, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hCcyc : C.IsCoherentCycleGraph := by
    refine ⟨⟨K.src (seq i).1, 0, hp_pos, rfl⟩, ?_, ?_⟩
    · rw [connected_iff_forall_reachable]
      refine ⟨⟨K.src (seq i).1, 0, hp_pos, rfl⟩, fun x y hx hy ↦ ?_⟩
      have hreach0 : ∀ k < p,
          C.toGraph.Reachable (K.src (seq (i + k)).1) (K.src (seq i).1) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact Graph.Reachable.refl (by rw [toGraph_vertexSet]; exact ⟨0, hp_pos, rfl⟩)
        | succ k ih =>
          intro hk
          have hstepG : C.toGraph.IsLink (seq (i + (k + 1))).1
              (K.src (seq (i + (k + 1))).1) (K.src (seq (i + k)).1) := by
            rw [toGraph_isLink]
            exact ⟨⟨k + 1, hk, rfl⟩, Or.inl ⟨rfl, hseq_tgt (i + k)⟩⟩
          exact hstepG.reachable.trans (ih (by omega))
      obtain ⟨kx, hkx, rfl⟩ := hx
      obtain ⟨ky, hky, rfl⟩ := hy
      exact (hreach0 kx hkx).trans (hreach0 ky hky).symm
    · intro v ⟨k, hk, hkv⟩
      subst hkv
      have hout_pos : 0 < C.outdeg (K.src (seq (i + k)).1) :=
        (C.outdeg_pos_iff _).mpr ⟨(seq (i + k)).1, ⟨k, hk, rfl⟩, rfl⟩
      have hout_le : C.outdeg (K.src (seq (i + k)).1) ≤ 1 :=
        (hCsub.outdeg_le _).trans (hK.2.1 _ (K.src_mem (seq (i + k)).2)).1
      have hin_pos : 0 < C.indeg (K.src (seq (i + k)).1) := by
        rw [indeg_pos_iff]
        by_cases hkp : k + 1 < p
        · exact ⟨(seq (i + (k + 1))).1, ⟨k + 1, hkp, rfl⟩, hseq_tgt (i + k)⟩
        · refine ⟨(seq i).1, ⟨0, hp_pos, rfl⟩, ?_⟩
          have h1 := hseq_tgt (i + k)
          rwa [show i + k + 1 = i + p by omega, hp_eq] at h1
      have hin_le : C.indeg (K.src (seq (i + k)).1) ≤ 1 :=
        (hCsub.indeg_le _).trans (hK.2.1 _ (K.src_mem (seq (i + k)).2)).2
      exact ⟨by omega, by omega⟩
  exact hK.2.2 C hCsub hCcyc

/-- Every vertex of a finite digraph lies in a connected component subgraph. -/
theorem exists_connectedComponent (H : MPDigraph V E) {v₀ : V} (hv₀ : v₀ ∈ H.vertexSet) :
    ∃ K : MPDigraph V E, K.IsConnectedComponentOf H ∧ v₀ ∈ K.vertexSet := by
  let Vs : Set V := {v ∈ H.vertexSet | H.toGraph.Reachable v₀ v}
  let Es : Set E := {e ∈ H.edgeSet | H.src e ∈ Vs}
  have hsrc_tgt : ∀ e ∈ H.edgeSet, H.src e ∈ Vs ↔ H.tgt e ∈ Vs := by
    intro e he
    have hlink : H.toGraph.IsLink e (H.src e) (H.tgt e) :=
      (H.toGraph_isLink e _ _).mpr ⟨he, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨fun h ↦ ⟨H.tgt_mem he, h.2.trans hlink.reachable⟩,
      fun h ↦ ⟨H.src_mem he, h.2.trans hlink.symm.reachable⟩⟩
  let K : MPDigraph V E :=
    { toMultigraph := H.toMultigraph
      vertexSet := Vs
      edgeSet := Es
      vertexSet_finite := H.vertexSet_finite.subset fun _ h ↦ h.1
      edgeSet_finite := H.edgeSet_finite.subset fun _ h ↦ h.1
      src_mem := fun h ↦ h.2
      tgt_mem := fun h ↦ (hsrc_tgt _ h.1).mp h.2
      simple_nonloop := fun h₁ h₂ ↦ H.simple_nonloop h₁.1 h₂.1 }
  have hKsub : K.IsSubgraph H := ⟨fun _ h ↦ h.1, fun _ h ↦ h.1, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hv₀_ref : H.toGraph.Reachable v₀ v₀ :=
    Graph.Reachable.refl (by rw [toGraph_vertexSet]; exact hv₀)
  have hKconn : K.Connected := by
    have hreach0 : ∀ v ∈ Vs, K.toGraph.Reachable v₀ v := by
      intro v ⟨_, hr⟩
      obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
      clear hr
      have hlift : ∀ {a b} (w : H.toGraph.Walk a b), a ∈ Vs → K.toGraph.Reachable a b := by
        intro a b w
        induction w with
        | nil => intro ha; exact Graph.Reachable.refl (by rw [toGraph_vertexSet]; exact ha)
        | @cons a b c f hf w' ih =>
          intro ha
          rw [toGraph_isLink] at hf
          have hfK : f ∈ K.edgeSet := by
            rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hf.1, ha⟩
            · exact ⟨hf.1, (hsrc_tgt f hf.1).mpr ha⟩
          have hb : b ∈ Vs := by
            rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hsrc_tgt f hf.1).mp ha
            · exact (hsrc_tgt f hf.1).mpr ha
          have hstep : K.toGraph.IsLink f a b := (K.toGraph_isLink f a b).mpr ⟨hfK, hf.2⟩
          exact hstep.reachable.trans (ih hb)
      exact hlift w ⟨hv₀, hv₀_ref⟩
    rw [connected_iff_forall_reachable]
    exact ⟨⟨v₀, ⟨hv₀, hv₀_ref⟩⟩, fun x y hx hy ↦ (hreach0 x hx).symm.trans (hreach0 y hy)⟩
  refine ⟨K, ⟨hKsub, hKconn, fun e he hinc ↦ ?_⟩, hv₀, hv₀_ref⟩
  rcases hinc with hs | ht
  · exact ⟨he, hs⟩
  · exact ⟨he, (hsrc_tgt e he).mpr ht⟩

/-- Equivalence between our degree/cycle-free characterization `IsMultipathGraph` and literal
Definition `def:multipaths` (`IsMultipathComponents`). -/
theorem isMultipathGraph_iff_isMultipathComponents (H : MPDigraph V E) :
    H.IsMultipathGraph ↔ H.IsMultipathComponents := by
  classical
  constructor
  · intro hH K hKcomp
    have hKmp : K.IsMultipathGraph := hH.mono_subgraph hKcomp.1
    by_cases hE : K.edgeSet = ∅
    · left
      refine ⟨hE, ?_⟩
      obtain ⟨v₀, hv₀⟩ := hKcomp.2.1.nonempty
      rw [toGraph_vertexSet] at hv₀
      refine ⟨v₀, Subset.antisymm (fun v hv ↦ ?_) (Set.singleton_subset_iff.mpr hv₀)⟩
      have hr : K.toGraph.Reachable v₀ v :=
        hKcomp.2.1.reachable (by rw [toGraph_vertexSet]; exact hv₀)
          (by rw [toGraph_vertexSet]; exact hv)
      obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
      cases w with
      | nil => rfl
      | cons _ hf _ =>
        rw [toGraph_isLink] at hf
        exact absurd (hE ▸ hf.1) (Set.notMem_empty _)
    · right
      have hEne : K.edgeSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hE
      obtain ⟨v₀, hv₀, hin₀, hout₀⟩ := exists_start_vertex_of_multipath hKmp hEne
      have h_ext : ∃ p : K.SimplePath,
          (match p.edges with | [] => v₀ | e :: _ => K.src e) = v₀ ∧
          K.outdeg (K.tgt (p.edges.getLast p.nonempty)) = 0 := by
        obtain ⟨e₁, he₁, hs₁⟩ := (K.outdeg_pos_iff v₀).mp (by omega)
        let p₀ : K.SimplePath :=
          { edges := [e₁]
            nonempty := List.cons_ne_nil _ _
            edges_mem := fun e h ↦ by simp only [List.mem_singleton] at h; exact h ▸ he₁
            loopless := fun e h ↦ by simp only [List.mem_singleton] at h; exact h ▸ hKmp.1 e₁ he₁
            chain := List.isChain_singleton e₁
            nodup_vertices := by simp [hKmp.1 e₁ he₁] }
        have hlen_bound : ∀ p : K.SimplePath, p.edges.length ≤ K.edgeSet.ncard := by
          intro p
          have hnd : p.edges.Nodup := by
            cases hp : p.edges with
            | nil => exact List.nodup_nil
            | cons a l =>
              have hndv := p.nodup_vertices; rw [hp] at hndv
              rw [List.nodup_iff_injective_getElem]
              intro i j hij
              have h1 := simplePath_src_at p hp i.2
              have h2 := simplePath_src_at p hp j.2
              have hidx : i.1 = j.1 :=
                (List.Nodup.getElem_inj_iff hndv (i := i.1) (j := j.1)
                  (hi := by
                    simp only [List.length_cons, List.length_map]; exact Nat.lt_succ_of_lt i.2)
                  (hj := by
                    simp only [List.length_cons, List.length_map]; exact Nat.lt_succ_of_lt j.2)).mp
                  (h1.symm.trans ((congrArg K.src hij).trans h2))
              exact Fin.ext hidx
          have hsub : {e | e ∈ p.edges} ⊆ K.edgeSet := fun e he ↦ p.edges_mem e he
          have hcard : ({e | e ∈ p.edges} : Set E).ncard = p.edges.length := by
            rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
          rw [← hcard]
          exact Set.ncard_le_ncard hsub K.edgeSet_finite
        have hex_max : ∃ m, (∃ p : K.SimplePath,
            (match p.edges with | [] => v₀ | e :: _ => K.src e) = v₀ ∧ p.edges.length = m) ∧
            ∀ p : K.SimplePath, (match p.edges with | [] => v₀ | e :: _ => K.src e) = v₀ →
              p.edges.length ≤ m := by
          let S : Finset ℕ := (Finset.range (K.edgeSet.ncard + 1)).filter fun m ↦
            ∃ p : K.SimplePath,
              (match p.edges with | [] => v₀ | e :: _ => K.src e) = v₀ ∧ p.edges.length = m
          have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (Nat.lt_succ_of_le (by simpa [p₀] using hlen_bound p₀)), p₀, hs₁, rfl⟩⟩
          obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S id hS
          refine ⟨m, (Finset.mem_filter.mp hmS).2, fun p hp ↦ ?_⟩
          exact hmax p.edges.length (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_bound p)), p, hp, rfl⟩)
        obtain ⟨m, ⟨p, hp0, hpm⟩, hmax⟩ := hex_max
        refine ⟨p, hp0, ?_⟩
        by_contra hout_ne
        obtain ⟨enext, henext, hsnext⟩ := (K.outdeg_pos_iff _).mp (Nat.pos_of_ne_zero hout_ne)
        have hnotmem : K.tgt enext ∉
            (match p.edges with | [] => [] | e :: _ => K.src e :: p.edges.map K.tgt) := by
          cases hpe : p.edges with
          | nil => exact absurd hpe p.nonempty
          | cons a l =>
            rw [hpe] at hp0
            rw [List.mem_cons, List.mem_map]
            rintro (h | ⟨e, he, hte⟩)
            · have hin_pos : 0 < K.indeg v₀ :=
                (K.indeg_pos_iff v₀).mpr ⟨enext, henext, h.trans hp0⟩
              omega
            · have heq := (K.indeg_le_one_iff (K.tgt e)).mp
                (hKmp.2.1 _ (K.tgt_mem (p.edges_mem e (hpe ▸ he)))).2
                enext henext e (p.edges_mem e (hpe ▸ he)) hte.symm rfl
              subst heq
              have hlast_eq : K.tgt ((a :: l).getLast (by simp)) = K.src enext := by
                simpa [hpe] using hsnext.symm
              obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp he
              have hnd := p.nodup_vertices; rw [hpe] at hnd
              have hsrc_at_k := simplePath_src_at p hpe hk
              have hlast_at : K.tgt ((a :: l).getLast (by simp)) =
                  (K.src a :: (a :: l).map K.tgt)[l.length + 1]'(by simp) := by
                simp only [List.getLast_eq_getElem, List.length_cons, Nat.add_sub_cancel,
                  List.getElem_cons_succ, List.getElem_map]
              have hk_eq : k = l.length + 1 :=
                (List.Nodup.getElem_inj_iff hnd (i := k) (j := l.length + 1)
                  (hi := by simp; simp at hk; omega) (hj := by simp)).mp
                  (by rw [← hsrc_at_k, hke, ← hlast_eq, hlast_at])
              simp at hk; omega
        let p' : K.SimplePath :=
          { edges := p.edges ++ [enext]
            nonempty := by simp
            edges_mem := fun e h ↦ by
              rcases List.mem_append.mp h with h1 | h2
              · exact p.edges_mem e h1
              · simp only [List.mem_singleton] at h2; exact h2 ▸ henext
            loopless := fun e h ↦ by
              rcases List.mem_append.mp h with h1 | h2
              · exact p.loopless e h1
              · simp only [List.mem_singleton] at h2; exact h2 ▸ hKmp.1 enext henext
            chain := by
              refine List.isChain_append.mpr
                ⟨p.chain, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
              have hxl : x = p.edges.getLast p.nonempty := by
                rw [List.getLast?_eq_some_getLast p.nonempty] at hx
                exact (Option.some.inj hx).symm
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              rw [hxl, ← hy]; exact hsnext.symm
            nodup_vertices := by
              cases hpe : p.edges with
              | nil => exact absurd hpe p.nonempty
              | cons a l =>
                have hnd := p.nodup_vertices
                rw [hpe] at hnd hnotmem
                simp only [List.cons_append, List.map_append, List.map_cons, List.map_nil]
                rw [show K.src a :: K.tgt a :: (List.map K.tgt l ++ [K.tgt enext]) =
                    (K.src a :: List.map K.tgt (a :: l)) ++ [K.tgt enext] by rfl]
                refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
                simp only [List.mem_singleton] at hy
                exact hnotmem (by rw [← hy, ← hxy]; exact hx) }
        have hp'0 : (match p'.edges with | [] => v₀ | e :: _ => K.src e) = v₀ := by
          cases hpe : p.edges with
          | nil => exact absurd hpe p.nonempty
          | cons a l => simpa [p', hpe] using hp0
        have hle := hmax p' hp'0
        simp [p', hpm] at hle
      obtain ⟨p, hp0, hplast⟩ := h_ext
      let Vp : Set V := {v | ∃ e ∈ p.edges, K.src e = v ∨ K.tgt e = v}
      let Ep : Set E := {e | e ∈ p.edges}
      have hclosed : ∀ e ∈ K.edgeSet, (K.src e ∈ Vp ∨ K.tgt e ∈ Vp) → e ∈ Ep := by
        intro e he hinc
        rcases hinc with ⟨f, hf, hsf | htf⟩ | ⟨f, hf, hsf | htf⟩
        · have heq := (K.outdeg_le_one_iff (K.src e)).mp (hKmp.2.1 _ (K.src_mem he)).1
            e he f (p.edges_mem f hf) rfl hsf
          exact heq ▸ hf
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
          by_cases hlast : k + 1 < p.edges.length
          · have hch := List.isChain_iff_getElem.mp p.chain k hlast
            have heq := (K.outdeg_le_one_iff (K.src e)).mp (hKmp.2.1 _ (K.src_mem he)).1
              e he (p.edges[k + 1]) (p.edges_mem _ (List.getElem_mem hlast)) rfl
              (hch.symm.trans htf)
            exact heq ▸ List.getElem_mem hlast
          · have hk_last : p.edges[k] = p.edges.getLast p.nonempty := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            have hout_pos : 0 < K.outdeg (K.tgt (p.edges.getLast p.nonempty)) :=
              (K.outdeg_pos_iff _).mpr ⟨e, he, htf.symm.trans (congrArg K.tgt hk_last)⟩
            omega
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
          cases k with
          | zero =>
            obtain ⟨a, l, hpe⟩ := List.exists_cons_of_ne_nil p.nonempty
            have hs0 : K.src (p.edges[0]) = v₀ := by
              rw [hpe] at hp0; simp only [hpe, List.getElem_cons_zero]; exact hp0
            have hin_pos : 0 < K.indeg v₀ :=
              (K.indeg_pos_iff v₀).mpr ⟨e, he, hsf.symm.trans hs0⟩
            omega
          | succ k' =>
            have hch := List.isChain_iff_getElem.mp p.chain k' hk
            have heq := (K.indeg_le_one_iff (K.tgt e)).mp (hKmp.2.1 _ (K.tgt_mem he)).2
              e he (p.edges[k']) (p.edges_mem _ (List.getElem_mem (by omega))) rfl
              (hch.trans hsf)
            exact heq ▸ List.getElem_mem (by omega)
        · have heq := (K.indeg_le_one_iff (K.tgt e)).mp (hKmp.2.1 _ (K.tgt_mem he)).2
            e he f (p.edges_mem f hf) rfl htf
          exact heq ▸ hf
      have hVp_eq : K.vertexSet = Vp := by
        refine Subset.antisymm (fun v hv ↦ ?_) ?_
        · obtain ⟨e₁, he₁⟩ := List.exists_mem_of_ne_nil p.edges p.nonempty
          have h1 : K.src e₁ ∈ Vp := ⟨e₁, he₁, Or.inl rfl⟩
          have hr : K.toGraph.Reachable (K.src e₁) v :=
            hKcomp.2.1.reachable (by rw [toGraph_vertexSet]; exact K.src_mem (p.edges_mem e₁ he₁))
              (by rw [toGraph_vertexSet]; exact hv)
          obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
          have hwalk : ∀ {a b}, K.toGraph.Walk a b → a ∈ Vp → b ∈ Vp := by
            intro a b w
            induction w with
            | nil => intro ha; exact ha
            | @cons a b c f hf w' ih =>
              intro ha
              apply ih
              rw [toGraph_isLink] at hf
              rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨f, hclosed f hf.1 (Or.inl ha), Or.inr rfl⟩
              · exact ⟨f, hclosed f hf.1 (Or.inr ha), Or.inl rfl⟩
          exact hwalk w h1
        · rintro v ⟨e, he, rfl | rfl⟩
          · exact K.src_mem (p.edges_mem e he)
          · exact K.tgt_mem (p.edges_mem e he)
      have hEp_eq : K.edgeSet = Ep :=
        Subset.antisymm (fun e he ↦ hclosed e he (Or.inl (hVp_eq ▸ K.src_mem he)))
          fun e he ↦ p.edges_mem e he
      exact ⟨p, hEp_eq, hVp_eq⟩
  · intro hcomp
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨K, hKcomp, hv⟩ := H.exists_connectedComponent (H.src_mem he)
      have heK : e ∈ K.edgeSet := hKcomp.2.2 e he (Or.inl hv)
      rcases hcomp K hKcomp with ⟨hE0, _⟩ | ⟨p, hEp, _⟩
      · exact absurd (hE0 ▸ heK) (Set.notMem_empty _)
      · have he_p : e ∈ p.edges := (Set.ext_iff.mp hEp e).mp heK
        have ⟨hs, ht⟩ := hKcomp.1.2.2 e heK
        rw [← hs, ← ht]; exact p.loopless e he_p
    · intro v hv
      obtain ⟨K, hKcomp, hvK⟩ := H.exists_connectedComponent hv
      have hout_eq : H.outEdges v = K.outEdges v := by
        ext e; constructor
        · rintro ⟨he, hs⟩
          have heK := hKcomp.2.2 e he (Or.inl (hs.symm ▸ hvK))
          exact ⟨heK, (hKcomp.1.2.2 e heK).1.trans hs⟩
        · rintro ⟨heK, hs⟩
          exact ⟨hKcomp.1.2.1 heK, (hKcomp.1.2.2 e heK).1.symm.trans hs⟩
      have hin_eq : H.inEdges v = K.inEdges v := by
        ext e; constructor
        · rintro ⟨he, ht⟩
          have heK := hKcomp.2.2 e he (Or.inr (ht.symm ▸ hvK))
          exact ⟨heK, (hKcomp.1.2.2 e heK).2.trans ht⟩
        · rintro ⟨heK, ht⟩
          exact ⟨hKcomp.1.2.1 heK, (hKcomp.1.2.2 e heK).2.symm.trans ht⟩
      rw [outdeg_def, indeg_def, hout_eq, hin_eq, ← outdeg_def, ← indeg_def]
      rcases hcomp K hKcomp with ⟨hE0, _⟩ | ⟨p, hEp, _⟩
      · have h0 : K.outdeg v = 0 :=
          (K.outdeg_eq_zero_iff v).mpr fun e he ↦ absurd (hE0 ▸ he) (Set.notMem_empty _)
        have h1 : K.indeg v = 0 :=
          (K.indeg_eq_zero_iff v).mpr fun e he ↦ absurd (hE0 ▸ he) (Set.notMem_empty _)
        omega
      · constructor
        · rw [outdeg_le_one_iff]; intro e₁ he₁ e₂ he₂ hs₁ hs₂
          exact simplePath_src_inj p ((Set.ext_iff.mp hEp e₁).mp he₁)
            ((Set.ext_iff.mp hEp e₂).mp he₂) (hs₁.trans hs₂.symm)
        · rw [indeg_le_one_iff]; intro e₁ he₁ e₂ he₂ ht₁ ht₂
          exact simplePath_tgt_inj p ((Set.ext_iff.mp hEp e₁).mp he₁)
            ((Set.ext_iff.mp hEp e₂).mp he₂) (ht₁.trans ht₂.symm)
    · intro C hC hCcyc
      obtain ⟨v₀, hv₀⟩ := hCcyc.1
      obtain ⟨K, hKcomp, hv₀K⟩ := H.exists_connectedComponent (hC.1 hv₀)
      have hCVK : C.vertexSet ⊆ K.vertexSet := by
        intro v hv
        have hr : C.toGraph.Reachable v₀ v :=
          hCcyc.2.1.reachable (by rw [toGraph_vertexSet]; exact hv₀)
            (by rw [toGraph_vertexSet]; exact hv)
        obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
        have hwalk : ∀ {a b}, C.toGraph.Walk a b → a ∈ K.vertexSet → b ∈ K.vertexSet := by
          intro a b w
          induction w with
          | nil => intro ha; exact ha
          | @cons a b c f hf w' ih =>
            intro ha
            apply ih
            rw [toGraph_isLink] at hf
            have hfH := hC.2.1 hf.1
            have ⟨hs, ht⟩ := hC.2.2 f hf.1
            rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hfK := hKcomp.2.2 f hfH (Or.inl (hs ▸ ha))
              have ⟨_, htK⟩ := hKcomp.1.2.2 f hfK
              rw [ht, ← htK]; exact K.tgt_mem hfK
            · have hfK := hKcomp.2.2 f hfH (Or.inr (ht ▸ ha))
              have ⟨hsK, _⟩ := hKcomp.1.2.2 f hfK
              rw [hs, ← hsK]; exact K.src_mem hfK
        exact hwalk w hv₀K
      have hCEK : C.edgeSet ⊆ K.edgeSet := fun e he ↦
        hKcomp.2.2 e (hC.2.1 he) (Or.inl ((hC.2.2 e he).1 ▸ hCVK (C.src_mem he)))
      rcases hcomp K hKcomp with ⟨hE0, _⟩ | ⟨p, hEp, _⟩
      · obtain ⟨e, he⟩ := hCcyc.edgeSet_nonempty
        exact absurd (hE0 ▸ hCEK he) (Set.notMem_empty _)
      · have hexk : ∃ k, ∃ (hk : k < p.edges.length), p.edges[k] ∈ C.edgeSet := by
          obtain ⟨e, he⟩ := hCcyc.edgeSet_nonempty
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((Set.ext_iff.mp hEp e).mp (hCEK he))
          exact ⟨k, hk, he⟩
        let kmin := Nat.find hexk
        have hkmin_lt : kmin < p.edges.length := (Nat.find_spec hexk).1
        have hkmin_mem : p.edges[kmin] ∈ C.edgeSet := (Nat.find_spec hexk).2
        let emin := p.edges[kmin]
        have hin_pos : 0 < C.indeg (C.src emin) := by
          rw [(hCcyc.2.2 _ (C.src_mem hkmin_mem)).2]; exact Nat.zero_lt_one
        obtain ⟨eprev, heprev, htprev⟩ := (C.indeg_pos_iff _).mp hin_pos
        obtain ⟨j, hj, hj_eq⟩ :=
          List.mem_iff_getElem.mp ((Set.ext_iff.mp hEp eprev).mp (hCEK heprev))
        have hkeq : K.tgt (p.edges[j]) = K.src (p.edges[kmin]) := by
          have h1 := (hKcomp.1.2.2 eprev (hCEK heprev)).2
          have h2 := (hC.2.2 eprev heprev).2
          have h3 := (hC.2.2 emin hkmin_mem).1
          have h4 := (hKcomp.1.2.2 emin (hCEK hkmin_mem)).1
          rw [hj_eq, h1, ← h2, htprev, h3, ← h4]
        cases hpe : p.edges with
        | nil => exact absurd hpe p.nonempty
        | cons a l =>
          have hnd := p.nodup_vertices
          rw [hpe] at hnd
          have hj' : j < (a :: l).length := by simpa [hpe] using hj
          have hk' : kmin < (a :: l).length := by simpa [hpe] using hkmin_lt
          have hsrc_k := simplePath_src_at p hpe hk'
          have htgt_j : K.tgt ((a :: l)[j]) =
              (K.src a :: (a :: l).map K.tgt)[j + 1]'(by simp; simp at hj'; omega) := by
            simp only [List.getElem_cons_succ, List.getElem_map]
          have hkeq' : K.tgt ((a :: l)[j]) = K.src ((a :: l)[kmin]) := by
            simpa [hpe] using hkeq
          have hjk : j + 1 = kmin :=
            (List.Nodup.getElem_inj_iff hnd (i := j + 1) (j := kmin)
              (hi := by simp; simp at hj'; omega) (hj := by simp; simp at hk'; omega)).mp
              (by rw [← htgt_j, ← hsrc_k, hkeq'])
          exact Nat.find_min hexk (m := j) (by omega) ⟨hj, hj_eq.symm ▸ heprev⟩

end MPDigraph

end Papers.arxiv_2409_14528
