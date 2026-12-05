module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. A. Alochukwu, Audace A. V.
   Dossou-Olory, Fadekemi J. Osaye, Valisoa R. M. Rakotonarivo, Shashank Ravichandran, Sarah J.
   Selkirk, Hua Wang, Hays Whitlatch, "Characterization of Trees with Maximum Security",
   arXiv:2411.19188, https://arxiv.org/abs/2411.19188, DOI:
   https://doi.org/10.46298/dmtcs.14872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2411_19188.TreeOperations

/-!
# Extremal Root Protection in General, Starlike, and `k`-ary Trees

Section 4 (`sec:most-protected`, `fig:ex1`, `fig:ex3`, `fig:ex3'`, `fig:com`, `prop:path1`,
`prop:starlike1`, `prop:prop1'`, `prop:kary1`, `prop:proPPP`, Remark after `prop:starlike1`, and
complete `k`-ary tree definition) of Alochukwu et al., *Characterization of Trees with Maximum
Security* (`arXiv:2411.19188`, DMTCS vol. 28:2, 2026), formalized under standard Lean axioms.
Errata: None.
-/

public section
namespace Papers.arxiv_2411_19188
open SimpleGraph
universe u
variable {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
/-! ### 1. Spider Graph, Path Rank, and Non-Root Maximum Rank (Figure 12) -/
/-- Protection number of `none` in `(spiderGraph arms, none)` when all arms have length `≥ 1`. -/
theorem protectionNumber_spiderGraph_none {ι : Type*} [Fintype ι] {arms : ι → ℕ}
    (hne : (Finset.univ : Finset ι).Nonempty) (hpos : ∀ i : ι, 1 ≤ arms i) :
    protectionNumber (isTree_spiderGraph arms) none none = Finset.univ.inf' hne arms := by
  classical
  let hT := isTree_spiderGraph arms
  have hl (i) (k : Fin (arms i)) : IsRootedLeaf hT none (some ⟨i, k⟩) ↔ k.val + 1 = arms i := by
    rw [isRootedLeaf_iff_degree_eq_one_of_ne_root hT (by simp), degree_spiderGraph_some]
    split_ifs <;> omega
  refine le_antisymm ?_ ((le_protectionNumber_iff hT).mpr fun u hu ↦ ?_)
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne arms; have := hpos i₀
    let u₀ : Option (Σ i, Fin (arms i)) := some ⟨i₀, ⟨arms i₀ - 1, by omega⟩⟩
    have h := protectionNumber_le_dist hT ((mem_leafDescendants_iff hT).mpr
      ⟨hT.isAncestor_root none u₀, (hl i₀ _).mpr (by dsimp; omega)⟩)
    rw [dist_spiderGraph_some_none] at h; dsimp only [u₀] at h; omega
  · rw [mem_leafDescendants_iff] at hu; rcases u with _ | ⟨i, k⟩
    · obtain ⟨i₀, -⟩ := hne; exact ((isRootedLeaf_iff hT).mp hu.2 (some ⟨i₀, ⟨0, hpos i₀⟩⟩)
        (hT.isChild_iff_adj_and_dist_eq.mpr <| by
          simp [spiderGraph_adj_none_some, dist_spiderGraph_none_some])).elim
    · rw [dist_spiderGraph_some_none, (hl i k).mp hu.2]
      exact Finset.inf'_le arms (Finset.mem_univ _)
/-- Every vertex in a finite rooted tree has protection number at most `|V| - 1`. -/
theorem protectionNumber_le_card_sub_one [Fintype V] (hT : T.IsTree) (r v : V) :
    protectionNumber hT r v ≤ Fintype.card V - 1 := by
  obtain ⟨u, -, hdist⟩ := exists_leaf_dist_eq_protectionNumber hT r v
  have hlen := (hT.uniquePath_isPath u v).support_nodup.length_le_card
  rw [Walk.length_support, hT.uniquePath_length_eq_dist, hdist] at hlen; omega
/-- Protection number of `pathGraph n` (`1 ≤ n`) rooted at vertex `0` is `n - 1`. -/
theorem protectionNumber_pathGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    protectionNumber (isTree_pathGraph.mpr (by omega)) ⟨0, hn⟩ ⟨0, hn⟩ = n - 1 := by
  let hT := isTree_pathGraph.mpr (show n ≠ 0 by omega)
  have hp (k) (hk : k < n) : ∃ p : (pathGraph n).Walk ⟨k, hk⟩ ⟨0, hn⟩,
      p.IsPath ∧ p.length = k ∧ ∀ x ∈ p.support, x.val ≤ k := by
    induction k with | zero => exact ⟨.nil, .nil, rfl, by simp⟩ | succ k ih =>
      rcases ih (by omega) with ⟨p, hp', hl, hs⟩
      exact ⟨.cons (pathGraph_adj.mpr (Or.inr rfl)) p, .cons hp' fun m ↦ by
        have := hs _ m; dsimp at this; omega, by simp [hl], fun x hx ↦
        (List.mem_cons.mp hx).elim (by rintro rfl; rfl) fun m ↦ (hs x m).trans k.le_succ⟩
  have hd (u : Fin n) : (pathGraph n).dist ⟨0, hn⟩ u = u.val := by
    obtain ⟨p, hp', hl, -⟩ := hp u.val u.isLt
    rw [SimpleGraph.dist_comm, hT.dist_eq_length_of_isPath hp', hl]
  refine le_antisymm ((protectionNumber_le_card_sub_one hT _ _).trans (by simp))
    ((le_protectionNumber_iff hT).mpr fun u hu ↦ ?_)
  rw [mem_leafDescendants_iff] at hu; rw [SimpleGraph.dist_comm, hd u]; by_contra _
  exact (isRootedLeaf_iff hT).mp hu.2 ⟨u.val + 1, by have := u.isLt; omega⟩
    (hT.isChild_iff_adj_and_dist_eq.mpr ⟨pathGraph_adj.mpr (Or.inl rfl), by rw [hd, hd]⟩)
/-- Rooted tree on `Fin (m + 3)` (`1 < m`) with root protection number `1` and non-root vertex
protection number `m`. -/
theorem exists_tree_root_protectionNumber_one_and_vertex_eq {m : ℕ} (hm : 1 < m) :
    ∃ (T : SimpleGraph (Fin (m + 3))) (hT : T.IsTree) (r v : Fin (m + 3)),
      protectionNumber hT r r = 1 ∧ protectionNumber hT r v = m ∧
        protectionNumber hT r r < protectionNumber hT r v := by
  have h₁ := isTree_pathGraph.mpr (Nat.succ_ne_zero m); have h₂ := isTree_pathGraph.mpr one_ne_zero
  let hG := isTree_graftRoot h₁ h₂ ⟨0, by omega⟩ ⟨0, by omega⟩
  let e := Iso.map (Fintype.equivFinOfCardEq (α := Option (Fin (m + 1) ⊕ Fin 1)) (n := m + 3)
    (by simp)) (graftRoot (pathGraph (m + 1)) (pathGraph 1) ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hr : protectionNumber (e.isTree_iff.mp hG) (e none) (e none) = 1 := by
    rw [iso_protectionNumber_eq e hG, protectionNumber_graftRoot_none h₁ h₂,
      protectionNumber_pathGraph_zero (by omega), protectionNumber_pathGraph_zero (by omega)]; simp
  have hv : protectionNumber (e.isTree_iff.mp hG) (e none) (e (some (.inl ⟨0, by omega⟩))) = m := by
    rw [iso_protectionNumber_eq e hG, protectionNumber_graftRoot_inl h₁ h₂,
      protectionNumber_pathGraph_zero (by omega)]; rfl
  exact ⟨_, _, _, _, hr, hv, hr.symm ▸ hv.symm ▸ hm⟩
/-! ### 2. Outdegree Sequence and Root-Rerooting Surgeries -/
/-- Multiset of vertex outdegrees `(hT.children r u).ncard` of a finite rooted tree `(T, r)`. -/
noncomputable def outdegreeMultiset [Fintype V] (hT : T.IsTree) (r : V) : Multiset ℕ :=
  Finset.univ.val.map fun u ↦ (hT.children r u).ncard
theorem outdegreeMultiset_def [Fintype V] (hT : T.IsTree) (r : V) :
    outdegreeMultiset hT r = Finset.univ.val.map fun u ↦ (hT.children r u).ncard := by rfl
/-- When `T` is locally finite, `outdegreeMultiset` maps `(hT.childrenFinset r u).card`. -/
theorem outdegreeMultiset_eq_map_card_childrenFinset [Fintype V] [T.LocallyFinite]
    (hT : T.IsTree) (r : V) :
    outdegreeMultiset hT r = Finset.univ.val.map fun u ↦ (hT.childrenFinset r u).card := by
  rw [outdegreeMultiset_def]; exact Multiset.map_congr rfl fun u _ ↦ by
    rw [← hT.coe_childrenFinset r u, Set.ncard_coe_finset]
/-- Graph isomorphisms preserve `outdegreeMultiset`. -/
theorem iso_outdegreeMultiset_eq [Fintype V] [Fintype W] (e : T ≃g T') (hT : T.IsTree) (r : V) :
    outdegreeMultiset (e.isTree_iff.mp hT) (e r) = outdegreeMultiset hT r := by
  have heq : (Finset.univ : Finset W).val = Finset.univ.val.map e.toEquiv :=
    congrArg Finset.val (Finset.map_univ_equiv e.toEquiv).symm
  rw [outdegreeMultiset_def, outdegreeMultiset_def, heq, Multiset.map_map]
  exact Multiset.map_congr rfl fun u _ ↦ by
    simp [e.children_image hT r u, Set.ncard_image_of_injective _ e.injective]
/-- The cardinality of `outdegreeMultiset hT r` equals `Fintype.card V`. -/
@[simp, grind =] theorem card_outdegreeMultiset [Fintype V] (hT : T.IsTree) (r : V) :
    (outdegreeMultiset hT r).card = Fintype.card V := by simp [outdegreeMultiset_def]
/-- The sum of outdegrees in a finite rooted tree plus `1` equals `Fintype.card V`. -/
theorem sum_outdegreeMultiset [Fintype V] (hT : T.IsTree) (r : V) :
    (outdegreeMultiset hT r).sum + 1 = Fintype.card V := by
  classical
  have hs : (outdegreeMultiset hT r).sum = ∑ u : V, (hT.childrenFinset r u).card := by
    rw [outdegreeMultiset_eq_map_card_childrenFinset]; rfl
  have hdeg : ∑ u : V, T.degree u = (Fintype.card V - 1) + ∑ u, (hT.childrenFinset r u).card := by
    rw [Finset.sum_congr rfl fun u _ ↦ (show T.degree u = (if u ≠ r then 1 else 0) +
      (hT.childrenFinset r u).card from if hu : u = r then hu ▸ by
        simp [degree_root_eq_card_childrenFinset hT]
      else by simp [hu, degree_eq_one_add_card_childrenFinset hT hu]), Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_boole, Nat.cast_id, show (Finset.univ.filter fun u : V ↦ u ≠ r) =
      Finset.univ.erase r by ext; simp, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ]
  have := T.sum_degrees_eq_twice_card_edges; have := hT.card_edgeFinset
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩; omega
/-- A finite rooted tree is `k`-ary iff every entry of `outdegreeMultiset` is at most `k`. -/
theorem isRootedKaryTree_iff_forall_mem_outdegreeMultiset [Fintype V] (hT : T.IsTree)
    {r : V} {k : ℕ} : T.IsRootedKaryTree r k ↔ ∀ d ∈ outdegreeMultiset hT r, d ≤ k := by
  rw [isRootedKaryTree_iff, outdegreeMultiset_def]; simp only [Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun ⟨_, h⟩ u ↦ (h u).2, fun h ↦ ⟨hT, fun u ↦ ⟨Set.toFinite _, h u⟩⟩⟩
/-- A finite rooted tree is full `k`-ary iff every entry of `outdegreeMultiset` is `0` or `k`. -/
theorem isRootedFullKaryTree_iff_forall_mem_outdegreeMultiset [Fintype V] (hT : T.IsTree) {r : V}
    {k : ℕ} : T.IsRootedFullKaryTree r k ↔ ∀ d ∈ outdegreeMultiset hT r, d = 0 ∨ d = k := by
  rw [isRootedFullKaryTree_iff, outdegreeMultiset_def]; simp only [Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun ⟨_, h⟩ u ↦ (h u).elim (fun he ↦ Or.inl (by simp [he])) (fun hc ↦ Or.inr hc.2),
    fun h ↦ ⟨hT, fun u ↦ (h u).elim (fun h0 ↦ Or.inl ((Set.ncard_eq_zero (Set.toFinite _)).mp h0))
      (fun hk ↦ Or.inr ⟨Set.toFinite _, hk⟩)⟩⟩
private theorem mem_sector_support (hT : T.IsTree) {r v y z : V} (hy : y ∈ hT.sector r v)
    (hz : z ∈ (hT.uniquePath v y).support) : z ∈ hT.sector r v := by
  have := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
  have := hT.isAncestor_iff_dist_add_dist_eq.mp hy
  have := hT.dist_add_dist_eq_of_mem_uniquePath_support
    (hT.uniquePath_append_of_mem_support hy ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inr hz))
  exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
private theorem exists_reroot_aux [Fintype V] (hT : T.IsTree) (r v : V) :
    ∃ (T' : SimpleGraph V) (hT' : T'.IsTree) (r' : V),
      outdegreeMultiset hT' r' = outdegreeMultiset hT r ∧
      protectionNumber hT r v ≤ protectionNumber hT' r' r' := by
  by_cases hv : v = r; · subst hv; exact ⟨T, hT, v, rfl, le_rfl⟩
  by_cases hnl : IsRootedLeaf hT r v
  · exact ⟨T, hT, r, rfl, by rw [(protectionNumber_eq_zero_iff hT).mpr hnl]; exact Nat.zero_le _⟩
  classical
  obtain ⟨w, hwm⟩ := leafDescendants_nonempty hT r v
  obtain ⟨hws, hwl⟩ := (mem_leafDescendants_iff hT).mp hwm
  let S₂ : Set V := hT.sector r v; let S₁ : Set V := S₂ᶜ ∪ {v}
  have hrn : r ∉ S₂ := fun h ↦ hv (hT.isAncestor_root_iff.mp h)
  have hdS₂ {z : V} (hz : z ∈ S₂) := hT.isAncestor_iff_dist_add_dist_eq.mp hz
  let r₁ : S₁ := ⟨r, Or.inl hrn⟩; let v₁ : S₁ := ⟨v, Or.inr rfl⟩
  let r₂ : S₂ := ⟨v, hT.self_mem_sector r v⟩; let w₂ : S₂ := ⟨w, hws⟩
  have hpS₁ (x : S₁) (z) (hz : z ∈ (hT.uniquePath r x.1).support) : z ∈ S₁ :=
    if hz₂ : z ∈ S₂ then x.2.elim
      (fun h ↦ (h (hT.isAncestor_trans hz₂ ((hT.isAncestor_def r z x.1).mpr hz))).elim)
      (fun heq ↦ Or.inr (hT.isAncestor_antisymm (heq ▸ (hT.isAncestor_def r z x.1).mpr hz) hz₂))
    else Or.inl hz₂
  let G₁ := T.induce S₁; let G₂ := T.induce S₂; let h₂ : G₂.IsTree := isTree_induce_sector hT r v
  have h₁ : G₁.IsTree := ⟨(connected_iff G₁).mpr ⟨fun x y ↦
    ⟨((hT.uniquePath r x.1).induce S₁ (hpS₁ x)).reverse.append
      ((hT.uniquePath r y.1).induce S₁ (hpS₁ y))⟩, ⟨r₁⟩⟩, hT.isAcyclic.induce S₁⟩
  have hlen {a b : V} (q : T.Walk a b) (hq) : (q.induce S₁ hq).length = q.length := by
    induction q with | nil => rfl | cons _ _ ih => simp [ih]
  have hd₁ (x : S₁) : G₁.dist r₁ x = T.dist r x.1 := le_antisymm
    ((hlen _ (hpS₁ x) |>.trans (hT.uniquePath_length_eq_dist r x.1)) ▸ dist_le _)
    (let ⟨q, hq⟩ := h₁.connected.exists_walk_length_eq_dist r₁ x
     hq ▸ q.length_map (Embedding.induce (G := T) S₁).toHom ▸ dist_le _)
  let f₁ : S₁ ↪ V := (Function.Embedding.subtype _).trans
    ((Equiv.swap r v).trans (Equiv.swap v w)).toEmbedding
  let f₂ : S₂ ↪ V := Function.Embedding.subtype _; let G' : SimpleGraph V := G₁.map f₁ ⊔ G₂.map f₂
  have hfeq₁ (x : S₁) : f₁ x = if x.1 = r then w else if x.1 = v then r else x.1 := by
    dsimp [f₁]; split_ifs with hxr hxv; · rw [hxr]; simp
    · rw [hxv]; simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hv) (fun h ↦ hrn (h ▸ hws))]
    · rw [Equiv.swap_apply_of_ne_of_ne hxr hxv,
        Equiv.swap_apply_of_ne_of_ne hxv (fun h ↦ x.2.resolve_right hxv (h ▸ hws))]
  have hfS₂ (x : S₁) : f₁ x ∈ S₂ ↔ x = r₁ := by
    rw [hfeq₁, Subtype.ext_iff]; split_ifs with hxr hxv
    exacts [⟨fun _ ↦ hxr, fun _ ↦ hws⟩, ⟨fun h ↦ (hrn h).elim, fun h ↦ (hxr h).elim⟩,
      ⟨fun h ↦ (x.2.resolve_right hxv h).elim, fun h ↦ (hxr h).elim⟩]
  let hom₁ : G₁ →g G' := ⟨f₁, fun h ↦ Or.inl (map_adj_apply.mpr h)⟩
  let hom₂ : G₂ →g G' := ⟨Subtype.val, fun h ↦ Or.inr (map_adj_apply (f := f₂).mpr h)⟩
  have hp₂ (y : S₂) : ∃ p : G'.Walk v y.1, p.IsPath ∧ p.length = T.dist v y.1 :=
    ⟨(h₂.uniquePath r₂ y).map hom₂, (h₂.uniquePath_isPath r₂ y).map Subtype.val_injective,
      by rw [Walk.length_map, h₂.uniquePath_length_eq_dist, dist_induce_sector]⟩
  have hp₁ (x : S₁) : ∃ p : G'.Walk v (f₁ x), p.IsPath ∧ p.length = T.dist v w + T.dist r x.1 := by
    have hfw : hom₁ r₁ = w := by change f₁ r₁ = w; rw [hfeq₁]; simp [r₁]
    let q₁ : G'.Walk w (f₁ x) := ((h₁.uniquePath r₁ x).map hom₁).copy hfw rfl
    refine ⟨((h₂.uniquePath r₂ w₂).map hom₂).append q₁, ?_, by
      rw [Walk.length_append, Walk.length_copy, Walk.length_map, Walk.length_map,
        h₁.uniquePath_length_eq_dist, h₂.uniquePath_length_eq_dist, hd₁, dist_induce_sector]⟩
    rw [Walk.isPath_def, Walk.support_append]; refine List.nodup_append.mpr
      ⟨((h₂.uniquePath_isPath r₂ w₂).map Subtype.val_injective).support_nodup,
        by rw [Walk.support_copy]; exact ((h₁.uniquePath_isPath r₁ x).map
          f₁.injective).support_nodup.tail, fun a ha b hb h ↦ ?_⟩
    subst h; rw [Walk.support_map, List.mem_map] at ha; obtain ⟨y, -, rfl⟩ := ha
    have hnd := (h₁.uniquePath_isPath r₁ x).support_nodup
    rw [Walk.support_copy, Walk.support_map] at hb
    cases hls : (h₁.uniquePath r₁ x).support with | nil => simp [hls] at hb | cons hd tl =>
      have hhd : hd = r₁ := by simpa [hls] using Walk.head_support (h₁.uniquePath r₁ x)
      rw [hhd] at hls; rw [hls, List.map_cons, List.tail_cons, List.mem_map] at hb
      rcases hb with ⟨z, hztl, hzeq⟩
      exact (List.nodup_cons.mp (hls ▸ hnd)).1 ((hfS₂ z).mp (hzeq.symm ▸ y.2) ▸ hztl)
  have hcov (z : V) : z ∈ S₂ ∨ ∃ x : S₁, f₁ x = z :=
    if hz₂ : z ∈ S₂ then Or.inl hz₂
    else if hzr : z = r then Or.inr ⟨v₁, by rw [hfeq₁]; simp [v₁, hv, hzr]⟩
    else Or.inr ⟨⟨z, Or.inl hz₂⟩, by
      rw [hfeq₁]; simp [hzr, show z ≠ v from fun h ↦ hz₂ (h ▸ hT.self_mem_sector r v)]⟩
  have hG' : G'.IsTree := by
    have hrv (z : V) : G'.Reachable v z := (hcov z).elim (fun hz₂ ↦ ⟨(hp₂ ⟨z, hz₂⟩).choose⟩)
      fun ⟨x, hfx⟩ ↦ hfx ▸ ⟨(hp₁ x).choose⟩
    have hdisj : Disjoint (G₁.map f₁).edgeSet (G₂.map f₂).edgeSet := Set.disjoint_left.mpr
      fun e he₁ he₂ ↦ by induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeSet, map_adj] at he₁ he₂
        obtain ⟨x₁, y₁, hxy₁, rfl, rfl⟩ := he₁; obtain ⟨x₂, y₂, -, hx₂, hy₂⟩ := he₂
        rw [(hfS₂ x₁).mp (hx₂ ▸ x₂.2), (hfS₂ y₁).mp (hy₂ ▸ y₂.2)] at hxy₁
        exact G₁.loopless.irrefl r₁ hxy₁
    have hcmap {S : Set V} [Fintype S] {H : SimpleGraph S} [DecidableRel H.Adj]
        (hH : H.IsTree) (f : S ↪ V) : (H.map f).edgeSet.ncard + 1 = Fintype.card S := by
      rw [edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective, ← coe_edgeFinset H,
        Set.ncard_coe_finset]; exact hH.card_edgeFinset
    have hcs₁ : Fintype.card S₁ = (S₂.toFinsetᶜ).card + 1 := by
      rw [← Set.toFinset_card, show S₁.toFinset = S₂.toFinsetᶜ ∪ {v} by ext z; simp [S₁],
        Finset.card_union_of_disjoint (by simp [S₂, hT.self_mem_sector]), Finset.card_singleton]
    have hcs₂ := Nat.sub_add_cancel (Finset.card_le_univ S₂.toFinset)
    rw [← Finset.card_compl, Set.toFinset_card] at hcs₂
    rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, edgeSet_sup, Set.ncard_union_eq hdisj,
      Nat.card_eq_fintype_card]; have := hcmap h₁ f₁; have := hcmap h₂ f₂
    exact ⟨(connected_iff G').mpr ⟨fun a b ↦ (hrv a).symm.trans (hrv b), ⟨v⟩⟩, by omega⟩
  have hd₂ {z : V} (hz : z ∈ S₂) : G'.dist v z = T.dist v z :=
    let ⟨_, hp, hlen⟩ := hp₂ ⟨_, hz⟩; (hG'.dist_eq_length_of_isPath hp).trans hlen
  have hdf₁ (x : S₁) : G'.dist v (f₁ x) = T.dist v w + T.dist r x.1 :=
    let ⟨_, hp, hlen⟩ := hp₁ x; (hG'.dist_eq_length_of_isPath hp).trans hlen
  have hchS₁ {a c : V} (ha : a ∉ S₂) (hac : hT.IsChild r a c) : c ∈ S₁ :=
    if hc₂ : c ∈ S₂ then Or.inr <| by_contra fun hcv ↦ ha <| hT.isAncestor_treeParent_of_isChild
      hac ▸ ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hac.ne_root).mp hc₂).resolve_left
        (Ne.symm hcv) else Or.inl hc₂
  have hchG' (a b : V) : hG'.IsChild v a b ↔
      (∃ x y : S₁, hT.IsChild r x.1 y.1 ∧ f₁ x = a ∧ f₁ y = b) ∨ (a ∈ S₂ ∧ hT.IsChild r a b) := by
    rw [hG'.isChild_iff_adj_and_dist_eq, sup_adj, map_adj, map_adj]; refine ⟨fun ⟨ha, hd⟩ ↦ ?_, ?_⟩
    · rcases ha with ⟨x, y, hxy, rfl, rfl⟩ | ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, rfl, rfl⟩
      · rw [hdf₁ y, hdf₁ x] at hd
        exact Or.inl ⟨x, y, hT.isChild_iff_adj_and_dist_eq.mpr ⟨hxy, by omega⟩, rfl, rfl⟩
      · change G'.dist v y = G'.dist v x + 1 at hd; change _ ∨ x ∈ S₂ ∧ hT.IsChild r x y
        rw [hd₂ hy, hd₂ hx] at hd; have := hdS₂ hx; have := hdS₂ hy
        exact Or.inr ⟨hx, hT.isChild_iff_adj_and_dist_eq.mpr ⟨hxy, by omega⟩⟩
    · rintro (⟨x, y, hxy, rfl, rfl⟩ | ⟨ha, hab⟩)
      · have hd := (hT.isChild_iff_adj_and_dist_eq.mp hxy).2
        exact ⟨Or.inl ⟨x, y, hxy.adj, rfl, rfl⟩, by rw [hdf₁ y, hdf₁ x, hd]; omega⟩
      · have hb : b ∈ S₂ := hT.isAncestor_trans ha hab.isAncestor; have := hdS₂ ha; have := hdS₂ hb
        have := (hT.isChild_iff_adj_and_dist_eq.mp hab).2
        exact ⟨Or.inr ⟨⟨a, ha⟩, ⟨b, hb⟩, hab.adj, rfl, rfl⟩, by rw [hd₂ hb, hd₂ ha]; omega⟩
  have hout_r : (hG'.children v r).ncard = (hT.children r w).ncard := by
    have hrf₁ : f₁ v₁ = r := by rw [hfeq₁]; simp [v₁, hv]
    have hem : hG'.children v r = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦
      ((hchG' r b).mp hb).elim (fun ⟨x, y, hxy, hfx, _⟩ ↦ by
        obtain rfl := f₁.injective (hfx.trans hrf₁.symm)
        exact y.2.elim (fun h ↦ h hxy.isAncestor) (fun h ↦ hxy.ne h.symm)) fun ⟨hr₂, _⟩ ↦ hrn hr₂
    rw [hem, (isRootedLeaf_def hT r w).mp hwl]
  have hout₂ {y} (hy₂ : y ∈ S₂) (hyw : y ≠ w) : hG'.children v y = hT.children r y := by
    ext b; rw [IsTree.mem_children_iff, IsTree.mem_children_iff, hchG']
    refine ⟨?_, fun hyb ↦ Or.inr ⟨hy₂, hyb⟩⟩; rintro (⟨x, -, -, rfl, -⟩ | ⟨-, hyb⟩)
    exacts [(hyw (by rw [(hfS₂ x).mp hy₂, hfeq₁]; simp [r₁])).elim, hyb]
  have hout₁ {a : V} (ha : a ∉ S₂) :
      (hG'.children v (f₁ ⟨a, Or.inl ha⟩)).ncard = (hT.children r a).ncard := by
    let xa : S₁ := ⟨a, Or.inl ha⟩; let C : Set S₁ := {y : S₁ | hT.IsChild r a y.1}
    have himg₁ : Subtype.val '' C = hT.children r a := Set.ext fun c ↦
      ⟨fun ⟨y, hy, hyc⟩ ↦ hyc ▸ hy, fun hac ↦ ⟨⟨c, hchS₁ ha hac⟩, hac, rfl⟩⟩
    have himg₂ : f₁ '' C = hG'.children v (f₁ xa) := Set.ext fun b ↦ by
      rw [Set.mem_image, IsTree.mem_children_iff, hchG']
      refine ⟨fun ⟨y, hay, hfy⟩ ↦ Or.inl ⟨xa, y, hay, rfl, hfy⟩, ?_⟩
      rintro (⟨x, y, hxy, hfx, rfl⟩ | ⟨hfxa, hwb⟩)
      · obtain rfl := f₁.injective hfx; exact ⟨y, hxy, rfl⟩
      · exact ((isRootedLeaf_iff hT).mp hwl b
          ((by rw [(hfS₂ xa).mp hfxa, hfeq₁]; simp [r₁] : f₁ xa = w) ▸ hwb)).elim
    rw [← himg₂, Set.ncard_image_of_injective _ f₁.injective, ← himg₁,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨G', hG', v, ?_, (le_protectionNumber_iff hG').mpr fun z hz ↦ ?_⟩
  · have hswap : (Finset.univ : Finset V).val = Finset.univ.val.map (Equiv.swap r w) :=
      congrArg Finset.val (Finset.map_univ_equiv (Equiv.swap r w)).symm
    rw [outdegreeMultiset_def, outdegreeMultiset_def]; conv_lhs => rw [hswap, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ ↦ ?_; simp only [Function.comp_apply]
    by_cases hz₂ : z ∈ S₂
    · rcases eq_or_ne z w with rfl | hzw; · simpa using hout_r
      rw [Equiv.swap_apply_of_ne_of_ne (fun h : z = r ↦ hrn (h ▸ hz₂)) hzw, hout₂ hz₂ hzw]
    · rw [show Equiv.swap r w z = f₁ ⟨z, Or.inl hz₂⟩ by
        rw [hfeq₁]; rcases eq_or_ne z r with rfl | hzr; · simp
        simp [Equiv.swap_apply_of_ne_of_ne hzr (fun h ↦ hz₂ (h ▸ hws)), hzr,
          show z ≠ v from fun h ↦ hz₂ (h ▸ hT.self_mem_sector r v)]]; exact hout₁ hz₂
  · rw [mem_leafDescendants_iff] at hz; rcases hcov z with hz₂ | ⟨x, rfl⟩
    · rw [SimpleGraph.dist_comm, hd₂ hz₂, SimpleGraph.dist_comm]
      exact if hzw : z = w then hzw ▸ protectionNumber_le_dist hT hwm
        else protectionNumber_le_dist hT ((mem_leafDescendants_iff hT).mpr
          ⟨hz₂, (isRootedLeaf_def hT r z).mpr (hout₂ hz₂ hzw ▸ (isRootedLeaf_def hG' v z).mp hz.2)⟩)
    · rw [SimpleGraph.dist_comm, hdf₁ x]
      have hvw := protectionNumber_le_dist hT hwm; rw [SimpleGraph.dist_comm] at hvw; omega
/-- Rerooting transformation preserving `outdegreeMultiset` and weakly increasing protection
number at the new root. -/
theorem exists_reroot_outdegreeMultiset_eq_and_le_protectionNumber [Fintype V] (hT : T.IsTree)
    (r v : V) : ∃ (T' : SimpleGraph V) (hT' : T'.IsTree) (r' : V),
      outdegreeMultiset hT' r' = outdegreeMultiset hT r ∧
      protectionNumber hT r v ≤ protectionNumber hT' r' r' ∧
      (∀ k : ℕ, T.IsRootedKaryTree r k → T'.IsRootedKaryTree r' k) ∧
      (∀ k : ℕ, T.IsRootedFullKaryTree r k → T'.IsRootedFullKaryTree r' k) := by
  obtain ⟨T', hT', r', hout, hle⟩ := exists_reroot_aux hT r v
  exact ⟨T', hT', r', hout, hle, fun k hk ↦ (isRootedKaryTree_iff_forall_mem_outdegreeMultiset
    hT').mpr (hout ▸ (isRootedKaryTree_iff_forall_mem_outdegreeMultiset hT).mp hk),
    fun k hk ↦ (isRootedFullKaryTree_iff_forall_mem_outdegreeMultiset hT').mpr
      (hout ▸ (isRootedFullKaryTree_iff_forall_mem_outdegreeMultiset hT).mp hk)⟩
/-- Edge rewiring `T - uv + rw` making a non-root vertex `v` the new root with weakly larger
protection number. -/
theorem isTree_rewireEdges_parent_leaf_and_le_protectionNumber [Fintype V]
    (hT : T.IsTree) {r v w : V} (hv : v ≠ r) (hw : w ∈ leafDescendants hT r v) :
    let T₁ := rewireEdges T {s(hT.treeParent r v, v)} {s(r, w)}
    ∃ hT₁ : T₁.IsTree, protectionNumber hT r v ≤ protectionNumber hT₁ v v := by
  classical
  dsimp only; let u := hT.treeParent r v; let T₁ := rewireEdges T {s(u, v)} {s(r, w)}
  let S₂ : Set V := hT.sector r v; obtain ⟨hws, _⟩ := (mem_leafDescendants_iff hT).mp hw
  have hdS {y} (hy : y ∈ S₂) := hT.isAncestor_iff_dist_add_dist_eq.mp hy
  have huv := hT.isChild_treeParent hv; have hun : u ∉ S₂ := hT.notMem_sector_of_isChild huv
  have hrn : r ∉ S₂ := mt hT.isAncestor_root_iff.mp hv; have hrw : r ≠ w := fun h ↦ hrn (h ▸ hws)
  have htr {a b : V} (q : T.Walk a b) (hno : (∀ z ∈ q.support, z ≠ u) ∨ ∀ z ∈ q.support, z ≠ v)
      (e) (he : e ∈ q.edges) : e ∈ T₁.edgeSet := by
    induction e using Sym2.ind with | _ a b =>
    refine (mem_edgeSet T₁).mpr ((rewireEdges_adj T _ _).mpr
      (Or.inl ⟨q.adj_of_mem_edges he, fun heq ↦ ?_⟩))
    have ha := q.fst_mem_support_of_mem_edges he; have hb := q.snd_mem_support_of_mem_edges he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
    exacts [hno.elim (fun h ↦ h a ha hau) (fun h ↦ h b hb hbv),
      hno.elim (fun h ↦ h b hb hbu) (fun h ↦ h a ha hav)]
  have hts {y : V} (hy : y ∈ S₂) :=
    htr (hT.uniquePath v y) (Or.inl fun z hz hzu ↦ hun (hzu ▸ mem_sector_support hT hy hz))
  have htc {x : V} (hx : x ∉ S₂) := htr (hT.uniquePath r x) (Or.inr fun z hz hzv ↦ hx <|
    hT.isAncestor_trans (hzv.symm ▸ hT.self_mem_sector r v) ((hT.isAncestor_def r z x).mpr hz))
  have hpc {x : V} (hx : x ∉ S₂) :
      ∃ p : T₁.Walk v x, p.IsPath ∧ p.length = T.dist v w + 1 + T.dist r x := by
    let pw := (hT.uniquePath v w).transfer T₁ (hts hws)
    let qx := (hT.uniquePath r x).transfer T₁ (htc hx)
    have hadj_wr : T₁.Adj w r :=
      (rewireEdges_adj T _ _).mpr (Or.inr ⟨Set.mem_singleton_iff.mpr Sym2.eq_swap, hrw.symm⟩)
    refine ⟨pw.append (.cons hadj_wr qx), ?_, by
      simp only [pw, qx, Walk.length_append, Walk.length_cons, Walk.length_transfer,
        hT.uniquePath_length_eq_dist]; omega⟩
    rw [Walk.isPath_def, Walk.support_append]; refine List.nodup_append.mpr
      ⟨((Walk.isPath_transfer _).mpr (hT.uniquePath_isPath v w)).support_nodup,
        by simpa using ((Walk.isPath_transfer _).mpr (hT.uniquePath_isPath r x)).support_nodup,
        fun a ha b hb h ↦ ?_⟩
    subst h; simp only [Walk.support_cons, List.tail_cons, qx, pw, Walk.support_transfer] at ha hb
    exact hx (hT.isAncestor_trans (mem_sector_support hT hws ha) ((hT.isAncestor_def r a x).mpr hb))
  have hrv (z : V) : T₁.Reachable v z :=
    if hz : z ∈ S₂ then ⟨(hT.uniquePath v z).transfer T₁ (hts hz)⟩ else ⟨(hpc hz).choose⟩
  have hda : Disjoint ({s(r, w)} : Set (Sym2 V)) (T.edgeSet \ {s(u, v)}) := by
    rw [Set.disjoint_singleton_left]; rintro ⟨hrw_adj, hrw_ne⟩; rw [mem_edgeSet] at hrw_adj
    have := SimpleGraph.dist_eq_one_iff_adj.mpr hrw_adj; have := hdS hws
    have := hT.vertexLength_pos_of_ne hv
    obtain rfl : v = w := hT.connected.dist_eq_zero_iff.mp (by rw [vertexLength_def] at *; omega)
    exact hrw_ne (Set.mem_singleton_iff.mpr
      (hT.isAncestor_treeParent_of_isChild ⟨hrw_adj, hT.isAncestor_root r v⟩ ▸ rfl))
  have hT₁ : T₁.IsTree := isTree_rewireEdges_of_connected hT (Set.singleton_subset_iff.mpr huv.adj)
    hda (by rw [Set.disjoint_singleton_left]; simp [hrw]) (Set.finite_singleton _)
    (Set.finite_singleton _) (by simp)
    ((connected_iff T₁).mpr ⟨fun a b ↦ (hrv a).symm.trans (hrv b), ⟨v⟩⟩)
  have hds {y : V} (hy : y ∈ S₂) : T₁.dist v y = T.dist v y := by
    rw [hT₁.dist_eq_length_of_isPath ((Walk.isPath_transfer (hts hy)).mpr
      (hT.uniquePath_isPath v y)), Walk.length_transfer, hT.uniquePath_length_eq_dist]
  refine ⟨hT₁, (le_protectionNumber_iff hT₁).mpr fun z hz ↦ ?_⟩
  rw [mem_leafDescendants_iff] at hz; by_cases hzs : z ∈ S₂
  · rw [SimpleGraph.dist_comm, hds hzs, SimpleGraph.dist_comm]
    refine protectionNumber_le_dist hT ((mem_leafDescendants_iff hT).mpr
      ⟨hzs, (isRootedLeaf_iff hT).mpr fun c hzc ↦ ?_⟩)
    have hcs : c ∈ S₂ := hT.isAncestor_trans hzs hzc.isAncestor
    have hadj : T₁.Adj z c := (rewireEdges_adj T _ _).mpr <| Or.inl ⟨hzc.adj, fun heq ↦ by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨ha, _⟩ | ⟨_, hb⟩
      exacts [hun (ha ▸ hzs), hun (hb ▸ hcs)]⟩
    have := hdS hzs; have := hdS hcs; have := (hT.isChild_iff_adj_and_dist_eq.mp hzc).2
    exact (isRootedLeaf_iff hT₁).mp hz.2 c
      (hT₁.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by rw [hds hcs, hds hzs]; omega⟩)
  · obtain ⟨pz, hpz, hlz⟩ := hpc hzs
    rw [SimpleGraph.dist_comm, hT₁.dist_eq_length_of_isPath hpz, hlz]
    have hvw := protectionNumber_le_dist hT hw; rw [SimpleGraph.dist_comm] at hvw; omega
private theorem exists_max_nat {α : Type*} (f : α → ℕ) {n : ℕ} (hb : ∀ a, f a ≤ n) (a₀ : α) :
    ∃ a : α, ∀ x : α, f x ≤ f a := by
  have hf : (Set.range f).Finite := (Set.finite_Iic n).subset fun _ ⟨a, ha⟩ ↦ ha ▸ hb a
  obtain ⟨_, hm, hmax⟩ := hf.toFinset.exists_max_image id ⟨f a₀, hf.mem_toFinset.mpr ⟨a₀, rfl⟩⟩
  obtain ⟨a, rfl⟩ := hf.mem_toFinset.mp hm
  exact ⟨a, fun x ↦ hmax (f x) (hf.mem_toFinset.mpr ⟨x, rfl⟩)⟩
/-- Root attainment of maximum protection number for trees with fixed `outdegreeMultiset`. -/
theorem exists_root_max_protectionNumber_of_outdegreeMultiset {S : Multiset ℕ}
    (hS : ∃ (T₀ : SimpleGraph (Fin S.card)) (hT₀ : T₀.IsTree) (r₀ : Fin S.card),
      outdegreeMultiset hT₀ r₀ = S) :
    ∃ (T : SimpleGraph (Fin S.card)) (hT : T.IsTree) (r : Fin S.card),
      outdegreeMultiset hT r = S ∧
      ∀ {W : Type u} [Fintype W] (T' : SimpleGraph W) (hT' : T'.IsTree) (r' v : W),
        outdegreeMultiset hT' r' = S → protectionNumber hT' r' v ≤ protectionNumber hT r r := by
  obtain ⟨T₀, hT₀, r₀, hS₀⟩ := hS
  obtain ⟨⟨T, ⟨hT⟩, r, ⟨hout⟩⟩, hmax⟩ := exists_max_nat (n := S.card)
    (fun x : Σ (T : SimpleGraph (Fin S.card)) (h : PLift T.IsTree) (r : Fin S.card),
      PLift (outdegreeMultiset h.down r = S) ↦ protectionNumber x.2.1.down x.2.2.1 x.2.2.1)
    (fun x ↦ (protectionNumber_le_card_sub_one x.2.1.down _ _).trans (by simp))
    ⟨T₀, ⟨hT₀⟩, r₀, ⟨hS₀⟩⟩
  refine ⟨T, hT, r, hout, fun {W} _ T' hT' r' v hout' ↦ ?_⟩
  obtain ⟨T'', hT'', r'', hout'', hle⟩ := exists_reroot_aux hT' r' v
  let e := Iso.map (Fintype.equivFinOfCardEq ((card_outdegreeMultiset hT' r').symm.trans
    (congrArg Multiset.card hout'))) T''
  exact hle.trans ((iso_protectionNumber_eq e hT'' r'' r'').symm.le.trans <| hmax
    ⟨_, ⟨e.isTree_iff.mp hT''⟩, e r'', ⟨by rw [iso_outdegreeMultiset_eq e hT'', hout'', hout']⟩⟩)
/-- Root attainment of maximum protection number among `k`-ary trees of order `n`. -/
theorem exists_root_max_protectionNumber_karyTree {n k : ℕ} (hn : 1 ≤ n) (hk : n = 1 ∨ 1 ≤ k) :
    ∃ (T : SimpleGraph (Fin n)) (r : Fin n) (hT : T.IsRootedKaryTree r k),
      ∀ {W : Type u} [Fintype W] (T' : SimpleGraph W) (r' v : W) (hT' : T'.IsRootedKaryTree r' k),
        Fintype.card W = n → protectionNumber hT'.isTree r' v ≤ protectionNumber hT.isTree r r := by
  obtain ⟨T₀, r₀, hT₀⟩ : ∃ (T₀ : SimpleGraph (Fin n)) (r₀ : Fin n), T₀.IsRootedKaryTree r₀ k :=
    hk.elim (fun h ↦ h ▸ let ⟨r₀, h₀⟩ := (isFullKaryTree_bot_fin_one k).isKaryTree; ⟨⊥, r₀, h₀⟩)
      fun hk₁ ↦ ⟨completeKaryTree k n, ⟨0, hn⟩, isRootedKaryTree_completeKaryTree hk₁ hn⟩
  obtain ⟨⟨⟨T, r⟩, hT⟩, hmax⟩ := exists_max_nat (n := n)
    (fun x : {p : SimpleGraph (Fin n) × Fin n // p.1.IsRootedKaryTree p.2 k} ↦
      protectionNumber x.2.isTree x.1.2 x.1.2)
    (fun x ↦ (protectionNumber_le_card_sub_one x.2.isTree _ _).trans (by simp)) ⟨(T₀, r₀), hT₀⟩
  refine ⟨T, r, hT, fun {W} _ T' r' v hT' hcard ↦ ?_⟩
  obtain ⟨T'', _, r'', -, hle, hkary, -⟩ :=
    exists_reroot_outdegreeMultiset_eq_and_le_protectionNumber hT'.isTree r' v
  have hT''k := hkary k hT'; let e := Iso.map (Fintype.equivFinOfCardEq hcard) T''
  exact hle.trans ((iso_protectionNumber_eq e hT''k.isTree r'' r'').symm.le.trans <|
    hmax ⟨(_, e r''), e.isRootedKaryTree_iff.mp hT''k⟩)
/-! ### 3. General Trees and Path Characterization -/
/-- Root protection number equals `|V| - 1` iff the tree is a path rooted at an endpoint. -/
theorem protectionNumber_root_eq_card_sub_one_iff [Fintype V] (hT : T.IsTree) (r : V) :
    protectionNumber hT r r = Fintype.card V - 1 ↔
      ∃ e : T ≃g pathGraph (Fintype.card V), (e r).val = 0 ∨ (e r).val = Fintype.card V - 1 := by
  classical
  have hpos := Fintype.card_pos_iff.mpr ⟨r⟩; refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨u, -, hdist⟩ := exists_leaf_dist_eq_protectionNumber hT r r
    have hcs : (hT.uniquePath r u).support.toFinset.card = Fintype.card V := by
      rw [List.toFinset_card_of_nodup (hT.uniquePath_isPath r u).support_nodup,
        Walk.length_support, hT.uniquePath_length_eq_dist, SimpleGraph.dist_comm, hdist]; omega
    have huniv (w : V) : u ∈ hT.sector r w := (hT.isAncestor_def r w u).mpr <|
      List.mem_toFinset.mp <| Finset.eq_univ_of_card _ hcs ▸ Finset.mem_univ w
    have hch (v : V) : (hT.childrenFinset r v).card ≤ 1 := Finset.card_le_one.mpr fun c₁ hc₁ c₂
      hc₂ ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
        (hT.mem_childrenFinset_iff.mp hc₁) (hT.mem_childrenFinset_iff.mp hc₂) hne)
        (huniv c₁) (huniv c₂)
    have hdeg_r : T.degree r ≤ 1 := (degree_root_eq_card_childrenFinset hT r).trans_le (hch r)
    have hdeg_all (v : V) : T.degree v ≤ 2 := if hvr : v = r then hvr ▸ by omega
      else by rw [degree_eq_one_add_card_childrenFinset hT hvr]; have := hch v; omega
    obtain ⟨φ, hφ⟩ := hT.exists_iso_pathGraph_start_zero hdeg_all hdeg_r; exact ⟨φ, Or.inl hφ⟩
  · rintro ⟨e, h0 | hlast⟩
    · simpa [← iso_protectionNumber_eq e hT r r, show e r = ⟨0, hpos⟩ from Fin.ext h0] using
        protectionNumber_pathGraph_zero hpos
    · let rev := TauCeti.pathGraphRevIso (Fintype.card V)
      have hrev : rev (e r) = ⟨0, hpos⟩ := Fin.ext (by
        rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev]; dsimp; omega)
      simpa [← iso_protectionNumber_eq e hT r r, ← iso_protectionNumber_eq rev (e.isTree_iff.mp hT)
        (e r) (e r), hrev] using protectionNumber_pathGraph_zero hpos
/-- For `2 ≤ |V|`, root protection number equals `|V| - 1` iff the tree is a path and
`T.degree r = 1`. -/
theorem protectionNumber_root_eq_card_sub_one_iff_pathGraph_and_degree_eq_one [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) (hcard : 2 ≤ Fintype.card V) :
    protectionNumber hT r r = Fintype.card V - 1 ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) ∧ T.degree r = 1 := by
  refine ⟨fun heq ↦ ?_, fun ⟨⟨e₀⟩, hdeg_r⟩ ↦ ?_⟩
  · obtain ⟨e, her⟩ := (protectionNumber_root_eq_card_sub_one_iff hT r).mp heq
    refine ⟨⟨e⟩, le_antisymm ?_ ?_⟩
    · rw [← e.degree_eq r, ← card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext ?_
      rw [mem_neighborFinset, pathGraph_adj] at ha hb; have := a.isLt; have := b.isLt; omega
    · obtain ⟨w, -, hw⟩ := Finset.exists_mem_ne (s := Finset.univ) (by simp; omega) r
      obtain ⟨c, ⟨hrc, -⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r)
        (v := w)).mp ⟨hT.isAncestor_root r w, hw⟩
      rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨c, by simpa using hrc.adj⟩
  · have hdeg_all (v : V) : T.degree v ≤ 2 := by
      rw [← e₀.degree_eq v, ← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card (t := {⟨(e₀ v).val - 1, by omega⟩,
        ⟨min ((e₀ v).val + 1) (Fintype.card V - 1), by omega⟩}) fun x hx ↦ ?_).trans
        (Finset.card_insert_le _ _)
      rw [mem_neighborFinset, pathGraph_adj] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; have := x.isLt; omega
    obtain ⟨φ, hφ⟩ := hT.exists_iso_pathGraph_start_zero hdeg_all hdeg_r.le
    exact (protectionNumber_root_eq_card_sub_one_iff hT r).mpr ⟨φ, Or.inl hφ⟩
/-- Maximum protection number `n - 1` over trees of order `n` is attained by `pathGraph n` rooted
at vertex `0`. -/
theorem exists_root_max_protectionNumber_tree {n : ℕ} (hn : 1 ≤ n) :
    ∃ (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n), protectionNumber hT r r = n - 1 ∧
      ∀ {W : Type u} [Fintype W] (T' : SimpleGraph W) (hT' : T'.IsTree) (r' v : W),
        Fintype.card W = n → protectionNumber hT' r' v ≤ protectionNumber hT r r :=
  ⟨pathGraph n, isTree_pathGraph.mpr (by omega), ⟨0, hn⟩, protectionNumber_pathGraph_zero hn,
    fun {_} _ _ hT' r' v hc ↦ (protectionNumber_le_card_sub_one hT' r' v).trans_eq
      (by rw [hc, protectionNumber_pathGraph_zero hn])⟩
/-! ### 4. Starlike Trees with Fixed Root Degree -/
/-- Upper bound `protectionNumber hT r r ≤ (|V| - 1) / k` when `T.degree r = k ≥ 1`. -/
theorem protectionNumber_root_le_div_degree [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (r : V) {k : ℕ} (hdeg : T.degree r = k) (hk : 1 ≤ k) :
    protectionNumber hT r r ≤ (Fintype.card V - 1) / k := by
  classical
  have hch : (hT.childrenFinset r r).card = k :=
    (degree_root_eq_card_childrenFinset hT r).symm.trans hdeg
  have hne : (hT.childrenFinset r r).Nonempty := Finset.card_pos.mp (by omega)
  let sec (c : V) : Finset V := Finset.univ.filter (· ∈ hT.sector r c)
  have hpart : (hT.childrenFinset r r).biUnion sec = Finset.univ.erase r := by
    ext w; simp only [Finset.mem_biUnion, IsTree.mem_childrenFinset_iff, sec, Finset.mem_filter,
      Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun ⟨c, hrc, hwc⟩ hwr ↦ hT.notMem_sector_of_isChild hrc (hwr ▸ hwc), fun hwr ↦
      let ⟨c, ⟨hrc, hwc⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r)
        (v := w)).mp ⟨hT.isAncestor_root r w, hwr⟩; ⟨c, hrc, hwc⟩⟩
  have hdisj : (hT.childrenFinset r r : Set V).PairwiseDisjoint sec := fun _ hc₁ _ hc₂ hne' ↦
    Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne (hT.mem_childrenFinset_iff.mp hc₁)
        (hT.mem_childrenFinset_iff.mp hc₂) hne')
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  obtain ⟨c₀, hc₀, hc₀_min⟩ := (hT.childrenFinset r r).exists_min_image (fun c ↦ (sec c).card) hne
  have hm_le : (sec c₀).card ≤ (Fintype.card V - 1) / k := (Nat.le_div_iff_mul_le hk).mpr <| by
    have hns := Finset.card_nsmul_le_sum (hT.childrenFinset r r) _ _ hc₀_min
    rwa [smul_eq_mul, hch, ← Finset.card_biUnion hdisj, hpart,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, mul_comm] at hns
  have : 1 ≤ (sec c₀).card := Finset.card_pos.mpr ⟨c₀, by simp [sec]⟩
  have hpc₀ : protectionNumber hT r c₀ ≤ (sec c₀).card - 1 := by
    rw [← protectionNumber_induce_sector hT r c₀ ⟨c₀, hT.self_mem_sector r c₀⟩]
    exact (protectionNumber_le_card_sub_one _ _ _).trans_eq (by rw [Fintype.card_subtype])
  rw [protectionNumber_eq_one_add_inf'_children hT hne]
  have := Finset.inf'_le (fun c ↦ protectionNumber hT r c) hc₀; omega
/-- Exact root protection number of `spiderGraph ℓ` when `3 ≤ k` and `∀ i, 1 ≤ ℓ i`. -/
theorem spiderGraph_starlike_root_protectionNumber {k : ℕ} (hk : 3 ≤ k) {ℓ : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ ℓ i) :
    let hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    (spiderGraph ℓ).IsStarlike ∧ (∀ v, (spiderGraph ℓ).IsBranchVertex v ↔ v = none) ∧
    (spiderGraph ℓ).degree none = k ∧
    protectionNumber (isTree_spiderGraph ℓ) none none = Finset.univ.inf' hne ℓ ∧
    (Finset.univ.inf' hne ℓ = (Fintype.card (Option (Σ i : Fin k, Fin (ℓ i))) - 1) / k →
      protectionNumber (isTree_spiderGraph ℓ) none none =
        (Fintype.card (Option (Σ i : Fin k, Fin (ℓ i))) - 1) / k) := by
  dsimp only; have hdeg : (spiderGraph ℓ).degree none = k := by
    rw [degree_spiderGraph_none (fun i ↦ hpos i), Fintype.card_fin]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hprot := protectionNumber_spiderGraph_none hne hpos
  refine ⟨isStarlike_spiderGraph ℓ, fun v ↦ ?_, hdeg, hprot, fun heq ↦ hprot.trans heq⟩
  rcases v with _ | p
  · exact ⟨fun _ ↦ rfl, fun _ ↦ isBranchVertex_iff_three_le_degree.mpr (hdeg.symm ▸ hk)⟩
  · simp only [reduceCtorEq, iff_false]; exact not_isBranchVertex_spiderGraph_some ℓ p
/-- Balanced arm lengths `ℓ_i ∈ {⌊(n - 1) / k⌋, ⌈(n - 1) / k⌉}` summing to `n - 1`. -/
def balancedSpiderArms (n k : ℕ) (i : Fin k) := (n - 1) / k + if i.val < (n - 1) % k then 1 else 0
theorem balancedSpiderArms_def (n k : ℕ) (i : Fin k) :
    balancedSpiderArms n k i = (n - 1) / k + if i.val < (n - 1) % k then 1 else 0 := by rfl
@[simp, grind =] theorem balancedSpiderArms_apply (n k : ℕ) (i : Fin k) :
    balancedSpiderArms n k i = (n - 1) / k + if i.val < (n - 1) % k then 1 else 0 := by rfl
/-- Balanced `spiderGraph` of order `n` with root degree `k ≥ 3` attaining root rank
`(n - 1) / k`. -/
theorem exists_balanced_spiderGraph_protectionNumber_eq_div {n k : ℕ} (hk : 3 ≤ k) (hkn : k < n) :
    let ℓ := balancedSpiderArms n k
    (∀ i : Fin k, 1 ≤ ℓ i) ∧ (∀ i j : Fin k, ((ℓ i : ℤ) - ℓ j).natAbs ≤ 1) ∧
    Fintype.card (Option (Σ i : Fin k, Fin (ℓ i))) = n ∧
    protectionNumber (isTree_spiderGraph ℓ) none none = (n - 1) / k := by
  dsimp only; let ℓ := balancedSpiderArms n k; have hmod := Nat.mod_lt (n - 1) (by omega : 0 < k)
  have : 1 ≤ (n - 1) / k := Nat.div_pos (Nat.le_sub_one_of_lt hkn) (by omega)
  have hpos (i : Fin k) : 1 ≤ ℓ i := by simp only [ℓ, balancedSpiderArms_apply]; omega
  have hflt : (Finset.univ.filter fun i : Fin k ↦ i.val < (n - 1) % k).card = (n - 1) % k := by
    conv_rhs => rw [← Finset.card_range ((n - 1) % k)]
    exact Finset.card_bij (fun i _ ↦ i.val)
      (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2) (fun _ _ _ _ ↦ Fin.ext)
      fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans hmod⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
  have hsum : ∑ i : Fin k, ℓ i = n - 1 := by
    simp only [ℓ, balancedSpiderArms_apply]; rw [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, Finset.sum_boole, Nat.cast_id, hflt]
    have := Nat.div_add_mod (n - 1) k; omega
  refine ⟨hpos, fun i j ↦ by simp only [balancedSpiderArms_apply]; split_ifs <;> omega,
    by rw [Fintype.card_option, Fintype.card_sigma]; simp only [Fintype.card_fin]; rw [hsum]; omega,
    (spiderGraph_starlike_root_protectionNumber hk hpos).2.2.2.1.trans (le_antisymm ?_
      (Finset.le_inf' _ ℓ fun i _ ↦ by simp [ℓ, balancedSpiderArms_apply]))⟩
  have hlast : ℓ ⟨k - 1, by omega⟩ = (n - 1) / k := by simp [ℓ, balancedSpiderArms_apply]; omega
  exact hlast ▸ Finset.inf'_le ℓ (Finset.mem_univ ⟨k - 1, by omega⟩)
/-! ### 5. Rooted Complete `k`-ary Trees -/
/-- A rooted complete `k`-ary tree is a full `k`-ary tree whose leaves lie on at most two
consecutive levels with at most one vertex having both leaf and non-leaf children. -/
def IsRootedCompleteKaryTree (T : SimpleGraph V) (r : V) (k : ℕ) : Prop :=
  ∃ hf : T.IsRootedFullKaryTree r k,
    (∃ d, ∀ u, IsRootedLeaf hf.isTree r u → T.dist r u = d ∨ T.dist r u = d + 1) ∧
    {v | (∃ c ∈ hf.isTree.children r v, IsRootedLeaf hf.isTree r c) ∧
      ∃ c ∈ hf.isTree.children r v, ¬IsRootedLeaf hf.isTree r c}.Subsingleton
theorem isRootedCompleteKaryTree_def (T : SimpleGraph V) (r : V) (k : ℕ) :
    IsRootedCompleteKaryTree T r k = (∃ hf : T.IsRootedFullKaryTree r k,
      (∃ d, ∀ u, IsRootedLeaf hf.isTree r u → T.dist r u = d ∨ T.dist r u = d + 1) ∧
      {v | (∃ c ∈ hf.isTree.children r v, IsRootedLeaf hf.isTree r c) ∧
        ∃ c ∈ hf.isTree.children r v, ¬IsRootedLeaf hf.isTree r c}.Subsingleton) := by rfl
@[simp, grind =] theorem isRootedCompleteKaryTree_iff {T : SimpleGraph V} {r : V} {k : ℕ} :
    IsRootedCompleteKaryTree T r k ↔ ∃ hf : T.IsRootedFullKaryTree r k,
      (∃ d, ∀ u, IsRootedLeaf hf.isTree r u → T.dist r u = d ∨ T.dist r u = d + 1) ∧
      {v | (∃ c ∈ hf.isTree.children r v, IsRootedLeaf hf.isTree r c) ∧
        ∃ c ∈ hf.isTree.children r v, ¬IsRootedLeaf hf.isTree r c}.Subsingleton := by rfl
/-- Every rooted complete `k`-ary tree is a rooted full `k`-ary tree. -/
theorem IsRootedCompleteKaryTree.isRootedFullKaryTree {r : V} {k : ℕ}
    (h : IsRootedCompleteKaryTree T r k) : T.IsRootedFullKaryTree r k := h.1
/-- Every rooted complete `k`-ary tree is a tree. -/
theorem IsRootedCompleteKaryTree.isTree {r : V} {k : ℕ}
    (h : IsRootedCompleteKaryTree T r k) : T.IsTree := h.isRootedFullKaryTree.isTree
private def HasMixedChildren (hT : T.IsTree) (r v : V) : Prop :=
  (∃ c ∈ hT.children r v, IsRootedLeaf hT r c) ∧ ∃ c ∈ hT.children r v, ¬IsRootedLeaf hT r c
private theorem iso_completeKary_imp (e : T ≃g T') {r : V} {k : ℕ}
    (h : IsRootedCompleteKaryTree T r k) : IsRootedCompleteKaryTree T' (e r) k := by
  obtain ⟨hf, ⟨d, hd⟩, hsub⟩ := h; let hf' := e.isRootedFullKaryTree_iff.mp hf
  have hp {u} (hm : HasMixedChildren hf'.isTree (e r) (e u)) : HasMixedChildren hf.isTree r u := by
    rcases hm with ⟨h1, h2⟩; rw [e.children_image hf.isTree r _] at h1 h2
    rcases h1 with ⟨_, ⟨c₁, hc₁, rfl⟩, hl₁⟩; rcases h2 with ⟨_, ⟨c₂, hc₂, rfl⟩, hnl₂⟩
    exact ⟨⟨c₁, hc₁, (iso_isRootedLeaf_iff e hf.isTree).mp hl₁⟩,
      ⟨c₂, hc₂, mt (iso_isRootedLeaf_iff e hf.isTree).mpr hnl₂⟩⟩
  refine ⟨hf', ⟨d, fun w hw ↦ ?_⟩, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective w
    exact e.dist_eq r u ▸ hd u ((iso_isRootedLeaf_iff e hf.isTree).mp hw)
  · obtain ⟨u₁, rfl⟩ := e.surjective w₁; obtain ⟨u₂, rfl⟩ := e.surjective w₂
    exact congrArg e (hsub (hp hw₁) (hp hw₂))
/-- Graph isomorphisms preserve and reflect `IsRootedCompleteKaryTree`. -/
theorem iso_isRootedCompleteKaryTree_iff (e : T ≃g T') {r : V} {k : ℕ} :
    IsRootedCompleteKaryTree T r k ↔ IsRootedCompleteKaryTree T' (e r) k :=
  ⟨iso_completeKary_imp e, fun h ↦ by simpa using iso_completeKary_imp e.symm h⟩
private def geomSum (k d : ℕ) : ℕ := ∑ j ∈ Finset.range d, k ^ j
private theorem geomSum_succ (k d : ℕ) : geomSum k (d + 1) = k * geomSum k d + 1 := by
  simp only [geomSum, Finset.sum_range_succ', pow_zero, Finset.mul_sum, pow_succ']
private theorem geomSum_mul {k : ℕ} (hk : 1 ≤ k) (d : ℕ) : geomSum k d * (k - 1) + 1 = k ^ d := by
  induction d with | zero => simp [geomSum] | succ d ih =>
    rw [geomSum_succ, pow_succ', ← ih, add_mul, one_mul, mul_assoc, mul_add, mul_one]; omega
private theorem log_geomSum {k x d : ℕ} (hk : 2 ≤ k) :
    Nat.log k (x * (k - 1) + 1) = d ↔ geomSum k d ≤ x ∧ x < geomSum k (d + 1) := by
  have hk1 : 1 ≤ k := by omega
  have hm {a b : ℕ} (h : a < b) : a * (k - 1) + (k - 1) ≤ b * (k - 1) := by
    simpa [add_mul, one_mul] using Nat.mul_le_mul_right (k - 1) (Nat.succ_le_of_lt h)
  rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩), ← geomSum_mul hk1 d, ← geomSum_mul hk1 (d + 1)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_not_gt fun h ↦ by have := hm h; omega,
    lt_of_not_ge fun h ↦ by have := Nat.mul_le_mul_right (k - 1) h; omega⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by have := Nat.mul_le_mul_right (k - 1) h1; omega, by have := hm h2; omega⟩⟩
/-- Canonical instantiation: `completeKaryTree k (1 + k * m)` rooted at `0` (`k ≥ 2`). -/
theorem isRootedCompleteKaryTree_completeKaryTree {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    IsRootedCompleteKaryTree (completeKaryTree k (1 + k * m)) ⟨0, by omega⟩ k := by
  let n := 1 + k * m; have hn : 1 ≤ n := (by omega); have hk1 : 1 ≤ k := by omega
  let r₀ : Fin n := ⟨0, hn⟩; let hTree := isTree_completeKaryTree hk1 hn
  have hkm {a b : ℕ} (h : a < b) : k * a + k ≤ k * b := by
    simpa [mul_add] using Nat.mul_le_mul_left k (Nat.add_one_le_iff.mpr h)
  have hdiv {y c : ℕ} : y / k = c ↔ k * c ≤ y ∧ y < k * (c + 1) := by
    rw [mul_comm k c, mul_comm k (c + 1), ← Nat.le_div_iff_mul_le hk1,
      ← Nat.div_lt_iff_lt_mul hk1]; omega
  have hem (u : Fin n) (hu : m ≤ u.val) : hTree.children r₀ u = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      rw [IsTree.mem_children_iff, isChild_completeKaryTree_iff hk1 hn, hdiv] at hv
      have := Nat.mul_le_mul_left k hu; have : v.val < 1 + k * m := v.isLt; omega
  have hcc (u : Fin n) (hu : u.val < m) : (hTree.children r₀ u).ncard = k := by
    have himg : Fin.val '' hTree.children r₀ u = Set.Ico (k * u.val + 1) (k * (u.val + 1) + 1) :=
      Set.ext fun x ↦ ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ by
        rw [IsTree.mem_children_iff, isChild_completeKaryTree_iff hk1 hn, hdiv] at hv
        exact ⟨by omega, by omega⟩, fun ⟨hx_lo, hx_hi⟩ ↦ by
        have hx_lt : x < n := by have := hkm hu; rw [mul_add, mul_one] at hx_hi; dsimp [n]; omega
        exact ⟨⟨x, hx_lt⟩, (isChild_completeKaryTree_iff hk1 hn u ⟨x, hx_lt⟩).mpr
          ⟨by dsimp; omega, hdiv.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Fin.val_injective, himg, ← Finset.coe_Ico,
      Set.ncard_coe_finset, Nat.card_Ico, mul_add, mul_one]; omega
  have hfull : (completeKaryTree k n).IsRootedFullKaryTree r₀ k := ⟨hTree, fun u ↦
    if hu : u.val < m then Or.inr ⟨Set.toFinite _, hcc u hu⟩ else Or.inl (hem u (by omega))⟩
  have hliff (u : Fin n) : IsRootedLeaf hfull.isTree r₀ u ↔ m ≤ u.val :=
    ⟨fun he ↦ le_of_not_gt fun hlt ↦ by
      have := hcc u hlt; rw [(isRootedLeaf_def _ _ _).mp he, Set.ncard_empty] at this; omega,
      fun hge ↦ (isRootedLeaf_def _ _ _).mpr (hem u hge)⟩
  have hdist (u : Fin n) : (completeKaryTree k n).dist r₀ u = Nat.log k (u.val * (k - 1) + 1) := by
    rcases u with ⟨val, hval⟩; induction val using Nat.strong_induction_on with | ind j ih =>
    dsimp only; rcases eq_or_ne j 0 with rfl | hj0
    · change (completeKaryTree k n).dist r₀ r₀ = _; simp [Nat.log_one_right]
    · have hjpos := Nat.pos_of_ne_zero hj0; let q := (j - 1) / k
      have hq_lt : q < j := lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hjpos Nat.one_pos)
      rw [(hTree.isChild_iff_adj_and_dist_eq.mp ((isChild_completeKaryTree_iff hk1 hn
        ⟨q, hq_lt.trans hval⟩ ⟨j, hval⟩).mpr ⟨hjpos, rfl⟩)).2, ih q hq_lt (hq_lt.trans hval)]
      let d := Nat.log k (q * (k - 1) + 1); change d + 1 = _
      obtain ⟨hg, hh⟩ := (log_geomSum hk).mp (rfl : d = _); obtain ⟨_, hj⟩ := hdiv.mp (rfl : q = _)
      exact ((log_geomSum hk).mpr ⟨by rw [geomSum_succ]; have := Nat.mul_le_mul_left k hg; omega,
        by rw [geomSum_succ]; rw [mul_add, mul_one] at hj; have := hkm hh; omega⟩).symm
  refine ⟨hfull, ?_, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  · let dm := Nat.log k (m * (k - 1) + 1); obtain ⟨hlo, hhi⟩ := (log_geomSum hk).mp (rfl : dm = _)
    refine ⟨dm, fun u hu ↦ ?_⟩; have hmu : m ≤ u.val := (hliff u).mp hu
    have hu_lt : u.val < geomSum k (dm + 2) := by
      rw [geomSum_succ]; have := hkm hhi; have : u.val < 1 + k * m := u.isLt; omega
    rw [hdist u]; exact (lt_or_ge u.val (geomSum k (dm + 1))).imp
      (fun h ↦ (log_geomSum hk).mpr ⟨hlo.trans hmu, h⟩) (fun h ↦ (log_geomSum hk).mpr ⟨h, hu_lt⟩)
  · have hbnd {v : Fin n} (h : HasMixedChildren hfull.isTree r₀ v) :
        k * v.val < m ∧ m ≤ k * (v.val + 1) := by
      rcases h with ⟨⟨c₁, hc₁, hl₁⟩, ⟨c₂, hc₂, hnl₂⟩⟩
      rw [IsTree.mem_children_iff, isChild_completeKaryTree_iff hk1 hn, hdiv] at hc₁ hc₂
      rw [hliff] at hl₁ hnl₂; exact ⟨by omega, by omega⟩
    obtain ⟨_, h₁⟩ := hbnd hv₁; obtain ⟨_, h₂⟩ := hbnd hv₂; rw [mul_add, mul_one] at h₁ h₂
    exact Fin.ext (le_antisymm (le_of_not_gt fun h ↦ by have := hkm h; omega)
      (le_of_not_gt fun h ↦ by have := hkm h; omega))
private theorem lvl_succ [Fintype V] (hT : T.IsTree) [T.LocallyFinite] (r : V) (j : ℕ) :
    (Finset.univ.filter fun v : V ↦ T.dist r v = j + 1).card =
      ∑ u ∈ Finset.univ.filter (fun u : V ↦ T.dist r u = j), (hT.childrenFinset r u).card := by
  classical
  have hbi : (Finset.univ.filter fun v : V ↦ T.dist r v = j + 1) =
      (Finset.univ.filter fun u : V ↦ T.dist r u = j).biUnion (hT.childrenFinset r) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      IsTree.mem_childrenFinset_iff]
    refine ⟨fun hd ↦ ?_, fun ⟨u, hu, huv⟩ ↦ by rw [(hT.isChild_iff_adj_and_dist_eq.mp huv).2, hu]⟩
    have hvr : v ≠ r := fun h ↦ by subst h; simp [SimpleGraph.dist_self] at hd
    have := hT.vertexLength_treeParent_add_one hvr; rw [vertexLength_def, vertexLength_def] at this
    exact ⟨hT.treeParent r v, by omega, hT.isChild_treeParent hvr⟩
  rw [hbi, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne <|
    (hT.mem_childrenFinset_iff.mp hv₁).unique_parent (hT.mem_childrenFinset_iff.mp hv₂)]
/-- Level-counting formula: for `j ≤ h ≤ protectionNumber hT.isTree r r`, level `j` has
cardinality `k ^ j`. -/
theorem card_level_eq_pow_of_le_protectionNumber [Fintype V] {r : V} {k h : ℕ}
    (hT : T.IsRootedFullKaryTree r k) (hh : h ≤ protectionNumber hT.isTree r r) {j : ℕ}
    (hj : j ≤ h) : (Finset.univ.filter fun v : V ↦ T.dist r v = j).card = k ^ j := by
  classical
  let hTree := hT.isTree; induction j with
  | zero => rw [pow_zero, show (Finset.univ.filter fun v : V ↦ T.dist r v = 0) = {r} by
      ext v; simp [hTree.connected.dist_eq_zero_iff, eq_comm], Finset.card_singleton]
  | succ j ih =>
    have hj_lt : j < protectionNumber hTree r r := lt_of_lt_of_le (Nat.lt_of_succ_le hj) hh
    have hch_k (u) (hu : u ∈ Finset.univ.filter fun u : V ↦ T.dist r u = j) :
        (hTree.childrenFinset r u).card = k := by
      have hnl : ¬IsRootedLeaf hTree r u := fun hleaf ↦ by
        have hle := protectionNumber_le_dist hTree
          ((mem_leafDescendants_iff hTree).mpr ⟨hTree.isAncestor_root r u, hleaf⟩)
        rw [SimpleGraph.dist_comm, (Finset.mem_filter.mp hu).2] at hle; omega
      rw [← Set.ncard_coe_finset, hTree.coe_childrenFinset r u]
      exact ((hT.2 u).resolve_left (mt (isRootedLeaf_def hTree r u).mpr hnl)).2
    rw [lvl_succ hTree r j, Finset.sum_congr rfl hch_k, Finset.sum_const, ih (Nat.le_of_succ_le hj),
      smul_eq_mul, pow_succ]
private theorem card_biUnion_lvl [Fintype V] (T : SimpleGraph V) [DecidableEq V] (r : V) (m : ℕ) :
    ((Finset.range m).biUnion fun j ↦ Finset.univ.filter (T.dist r · = j)).card =
      ∑ j ∈ Finset.range m, (Finset.univ.filter (T.dist r · = j)).card :=
  Finset.card_biUnion fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hij (((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2)
private theorem geomSum_le_card [Fintype V] {r : V} {k : ℕ} (hT : T.IsRootedFullKaryTree r k) :
    geomSum k (protectionNumber hT.isTree r r + 1) ≤ Fintype.card V := by
  classical
  rw [geomSum, ← Finset.sum_congr rfl fun j hj ↦ card_level_eq_pow_of_le_protectionNumber hT
    le_rfl (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), ← card_biUnion_lvl T r]
  exact Finset.card_le_univ _
/-- Logarithmic upper bound on root protection number for finite rooted full `k`-ary trees
(`1 < k`). -/
theorem protectionNumber_root_le_log_of_isRootedFullKaryTree [Fintype V] {r : V} {k : ℕ}
    (hT : T.IsRootedFullKaryTree r k) (hk : 1 < k) :
    protectionNumber hT.isTree r r ≤ Nat.log k (Fintype.card V * (k - 1) + 1) - 1 := by
  refine Nat.le_sub_one_of_lt (Nat.lt_of_succ_le (Nat.le_log_of_pow_le hk ?_))
  rw [Nat.succ_eq_add_one, ← geomSum_mul (by omega)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right (k - 1) (geomSum_le_card hT)) 1
/-- Tightness of the logarithmic root protection bound for finite rooted complete `k`-ary trees
(`1 < k`). -/
theorem protectionNumber_root_eq_log_of_isRootedCompleteKaryTree [Fintype V] {r : V} {k : ℕ}
    (hcomp : IsRootedCompleteKaryTree T r k) (hk : 1 < k) :
    protectionNumber hcomp.isRootedFullKaryTree.isTree r r =
      Nat.log k (Fintype.card V * (k - 1) + 1) - 1 := by
  classical
  obtain ⟨hfull, ⟨d, hd_leaves⟩, -⟩ := hcomp; let hTree := hfull.isTree
  let m := protectionNumber hTree r r
  obtain ⟨u₀, hm₀, hd₀⟩ := exists_leaf_dist_eq_protectionNumber hTree r r
  rw [SimpleGraph.dist_comm] at hd₀; have hl₀ := ((mem_leafDescendants_iff hTree).mp hm₀).2
  have : d ≤ m := by rcases hd_leaves u₀ hl₀ with h | h <;> omega
  have hall (v : V) : T.dist r v < m + 2 := by
    obtain ⟨u, hus, hul⟩ := exists_isRootedLeaf_descendant hTree r v
    have hvu := hTree.vertexLength_le_of_isAncestor hus
    rw [vertexLength_def, vertexLength_def] at hvu; rcases hd_leaves u hul with h | h <;> omega
  have hlvl_lt : (Finset.univ.filter (T.dist r · = m + 1)).card < k ^ (m + 1) := by
    rw [lvl_succ hTree r m, pow_succ, ← card_level_eq_pow_of_le_protectionNumber hfull le_rfl
      le_rfl, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩, ?_⟩
    · rw [← Set.ncard_coe_finset, hTree.coe_childrenFinset r u]
      exact (hfull.2 u).elim (fun h ↦ by simp [h]) fun ⟨_, h⟩ ↦ h.le
    · rw [← Set.ncard_coe_finset, hTree.coe_childrenFinset r u₀,
        (isRootedLeaf_def hTree r u₀).mp hl₀, Set.ncard_empty]; omega
  have hcard_lt : Fintype.card V < geomSum k (m + 2) := by
    rw [← Finset.card_univ, ← show ((Finset.range (m + 2)).biUnion fun j ↦
      Finset.univ.filter (T.dist r · = j)) = Finset.univ by ext v; simp [hall v],
      card_biUnion_lvl T r, geomSum, Finset.sum_range_succ, Finset.sum_range_succ _ (m + 1)]
    exact Nat.add_lt_add_of_le_of_lt (le_of_eq (Finset.sum_congr rfl fun j hj ↦
      card_level_eq_pow_of_le_protectionNumber hfull le_rfl
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) hlvl_lt
  have := (log_geomSum hk).mpr ⟨geomSum_le_card hfull, hcard_lt⟩; change m = _; omega
end Papers.arxiv_2411_19188
