module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, "Solution to an open problem on
   Laplacian ratio", arXiv:2402.15669, https://arxiv.org/abs/2402.15669. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15669.CaterpillarReduction

/-!
# Proof of Theorem 1.1 (Minimum Laplacian Ratio of Trees with Diameter at Least `k`)

Formalizes Section 3 (`lines 677-685`) and Theorem 1.1 (`lines 107-112`) of T. Wu, X. Dong,
H.-J. Lai, and X. Zeng, *Solution to an open problem on Laplacian ratio* (`arXiv:2402.15669v1`,
CC BY 4.0):

1. **Spine extraction (`exists_spine_of_isTree_diam`)**: every finite tree `G` of diameter `d ≥ 1`
   contains an induced path spine `ι : Fin (d + 1) ↪ W` whose endpoints `ι 0` and `ι d` have no
   neighbors outside `Set.range ι`.
2. **Spine-and-branch compression (`laplacianRatio_ge_broomGraph_of_diam_eq`)**: given any tree `G`
   on `n` vertices of diameter `d ≥ 2`, inducting on the number of off-spine vertices not
   adjacent to the spine:
   * if there is an off-spine vertex not adjacent to the spine, detaching its off-spine connected
     component `V₂` (`|V₂| ≥ 2`) at its unique spine attachment vertex `ι i_C` (`0 < i_C < d`) and
     replacing `V₂` by `|V₂|` pendant leaves at `ι i_C` strictly decreases `π` by Lemma 2.8 (iii)
     (`laplacianRatio_graftTree_gt_attachLeaves`) while preserving `n` and diameter `d`;
   * once every off-spine vertex is adjacent to the spine, `G` is a caterpillar `T₀` with spine
     `P_{d+1}`, so Lemma 2.9 (`caterpillarLeaves_singleLeaf_le`) merges all pendant leaves onto a
     single internal spine vertex `s` (`T₁`), and Lemma 2.10
     (`broomGraph_le_caterpillarLeaves_singleLeaf`) gives `π(B(n, d)) ≤ π(T₁)` with equality iff
     `T₁ ≃g B(n, d)`.
3. **Theorem 1.1 (`laplacianRatio_ge_thm1LowerBound` & `laplacianRatio_eq_thm1LowerBound_iff`)**:
   combining fixed-diameter minimization with broom diameter monotonicity
   (`laplacianRatio_broomGraph_le_of_le`, Lemma 2.8 (ii)) and Lemma 2.11
   (`laplacianRatio_broomGraph`) yields `π(T) ≥ thm1LowerBound n k` for every tree `T` on `n`
   vertices with diameter `≥ k ≥ 2`, with equality iff `T ≃g B(n, k)`.
-/

namespace Papers.arxiv_2402_15669

universe u

open SimpleGraph Finset

section SpineAndBranchReduction

private def walkOfEdgesNotMem {V : Type*} {G : SimpleGraph V} {E : Set (Sym2 V)} :
    ∀ {a b : V} (p : G.Walk a b),
      (∀ e ∈ p.edges, e ∉ E) → (G.deleteEdges E).Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons h p, hp =>
    .cons (by rw [deleteEdges_adj]; exact ⟨h, hp _ List.mem_cons_self⟩)
      (walkOfEdgesNotMem p fun e he ↦ hp e (List.mem_cons_of_mem _ he))

private lemma walk_eq_of_length_zero {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : w.length = 0) : a = b := by
  cases w with
  | nil => rfl
  | cons _ _ => simp at hw

private lemma walk_exists_cons_of_length_pos {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : 0 < w.length) :
    ∃ (z : V) (e : G.Adj a z) (r : G.Walk z b), w = Walk.cons e r := by
  cases w with
  | nil => simp at hw
  | cons e r => exact ⟨_, e, r, rfl⟩

private lemma isAcyclic_induce {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (U : Set V) :
    (G.induce U).IsAcyclic := by
  intro x c hc
  rw [Walk.isCycle_def] at hc
  let f : G.induce U →g G := (Embedding.induce U).toRelHom
  have hf_inj : Function.Injective f := Subtype.val_injective
  have hcyc : (c.map f).IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨hc.1.map hf_inj, ?_, ?_⟩
    · cases c with
      | nil => exact absurd rfl hc.2.1
      | cons _ _ => simp
    · cases c with
      | nil => exact absurd rfl hc.2.1
      | cons _ _ => simpa using hc.2.2.map hf_inj
  exact hG _ hcyc

private lemma exists_spine_of_isTree_diam {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.IsTree) {d : ℕ} (hdiam : G.diam = d) :
    ∃ ι : Fin (d + 1) ↪ W,
      (∀ i j : Fin (d + 1), G.Adj (ι i) (ι j) ↔ (pathGraph (d + 1)).Adj i j) ∧
      (∀ w : W, w ∉ Set.range ι → ¬ G.Adj w (ι 0) ∧ ¬ G.Adj w (ι ⟨d, by omega⟩)) ∧
      d + 1 ≤ Fintype.card W := by
  classical
  have : Nonempty W := hG.nonempty
  obtain ⟨u₀, v₀, hdist⟩ := G.exists_dist_eq_diam
  rw [hdiam] at hdist
  let p := hG.uniquePath u₀ v₀
  have hp : p.IsPath := hG.uniquePath_isPath u₀ v₀
  have hp_len : p.length = d := by
    rw [hG.uniquePath_length_eq_dist]
    exact hdist
  let f : Fin (d + 1) → W := fun i ↦ p.getVert i.1
  have hf_inj : Function.Injective f := by
    suffices h : ∀ i j : Fin (d + 1), i.1 ≤ j.1 → f i = f j → i = j by
      intro i j hij
      rcases le_total i.1 j.1 with hle | hle
      · exact h i j hle hij
      · exact (h j i hle hij.symm).symm
    intro i j hij heq
    by_contra hne
    have hlt : i.1 < j.1 := Nat.lt_of_le_of_ne hij (fun h ↦ hne (Fin.ext h))
    have hle_take : i.1 ≤ p.length := by omega
    have hle_drop : j.1 ≤ p.length := by omega
    let w : G.Walk u₀ v₀ :=
      (p.take i.1).append (Walk.copy (p.drop j.1) heq.symm rfl)
    have hlen : w.length = i.1 + (p.length - j.1) := by
      simp [w, Walk.take_length, Walk.drop_length, Nat.min_eq_left hle_take]
    have hdl := SimpleGraph.dist_le w
    omega
  let ι : Fin (d + 1) ↪ W := ⟨f, hf_inj⟩
  have hspine : ∀ i j : Fin (d + 1), G.Adj (ι i) (ι j) ↔ (pathGraph (d + 1)).Adj i j := by
    intro i j
    constructor
    · intro hadj
      have hij_ne : i ≠ j := fun h ↦ G.loopless.irrefl (ι i) (h ▸ hadj)
      suffices hordered : ∀ a b : Fin (d + 1), a.1 < b.1 → G.Adj (ι a) (ι b) → a.1 + 1 = b.1 by
        simp only [pathGraph_adj]
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · exact Or.inl (hordered i j hlt hadj)
        · exact absurd (Fin.ext heq) hij_ne
        · exact Or.inr (hordered j i hgt hadj.symm)
      intro a b hab hadj_ab
      by_contra hstep
      have hle_take : a.1 ≤ p.length := by omega
      let w : G.Walk u₀ v₀ :=
        (p.take a.1).append (Walk.cons hadj_ab (p.drop b.1))
      have hlen : w.length = a.1 + 1 + (p.length - b.1) := by
        simp [w, Walk.take_length, Walk.drop_length, Nat.min_eq_left hle_take]
        omega
      have hdl := SimpleGraph.dist_le w
      omega
    · simp only [pathGraph_adj]
      rintro (h1 | h2)
      · have hlt : i.1 < p.length := by omega
        have hadj := p.adj_getVert_succ hlt
        have hj : (⟨i.1 + 1, by omega⟩ : Fin (d + 1)) = j := Fin.ext h1
        rw [← hj]
        exact hadj
      · have hlt : j.1 < p.length := by omega
        have hadj := p.adj_getVert_succ hlt
        have hi : (⟨j.1 + 1, by omega⟩ : Fin (d + 1)) = i := Fin.ext h2
        rw [← hi]
        exact hadj.symm
  have hend : ∀ w : W, w ∉ Set.range ι → ¬ G.Adj w (ι 0) ∧ ¬ G.Adj w (ι ⟨d, by omega⟩) := by
    intro w hw
    have hnot_supp : w ∉ p.support := by
      intro hmem
      obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
      exact hw ⟨⟨k, by omega⟩, hk_eq⟩
    have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hG.connected
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · have hi0 : ι 0 = u₀ := p.getVert_zero
      rw [hi0] at hadj
      have hpath : (Walk.cons hadj p).IsPath := hp.cons hnot_supp
      have hd_le := SimpleGraph.dist_le_diam hed (u := w) (v := v₀)
      have heq_u := hG.uniquePath_eq_of_isPath hpath
      rw [← hG.uniquePath_length_eq_dist, ← heq_u, Walk.length_cons, hp_len, hdiam] at hd_le
      omega
    · have hid : ι ⟨d, by omega⟩ = v₀ := by
        change p.getVert d = v₀
        rw [← hp_len]
        exact p.getVert_length
      rw [hid] at hadj
      have hnot_rev : w ∉ p.reverse.support := by
        simpa [Walk.support_reverse] using hnot_supp
      have hpath : (Walk.cons hadj p.reverse).IsPath := hp.reverse.cons hnot_rev
      have hd_le := SimpleGraph.dist_le_diam hed (u := w) (v := u₀)
      have heq_u := hG.uniquePath_eq_of_isPath hpath
      rw [← hG.uniquePath_length_eq_dist, ← heq_u, Walk.length_cons,
        Walk.length_reverse, hp_len, hdiam] at hd_le
      omega
  have hcard : d + 1 ≤ Fintype.card W := by
    simpa using Fintype.card_le_of_injective ι ι.injective
  exact ⟨ι, hspine, hend, hcard⟩

private lemma exists_boundary_edge_walk {W : Type*} {G : SimpleGraph W} (V₂ : Set W)
    {a b : W} (w : G.Walk a b) (ha : a ∈ V₂) (hb : b ∉ V₂) :
    ∃ (r z : W) (w'' : G.Walk z b), r ∈ V₂ ∧ z ∉ V₂ ∧ G.Adj r z ∧ w''.length < w.length := by
  induction w with
  | nil => exact absurd ha hb
  | @cons x y z hadj w' ih =>
    by_cases hy : y ∈ V₂
    · obtain ⟨r, z', w'', hr, hz, hadj', hlt⟩ := ih hy hb
      exact ⟨r, z', w'', hr, hz, hadj', by simp; omega⟩
    · exact ⟨x, y, w', ha, hy, hadj, by simp⟩

private lemma exists_branch_decomp {W : Type*}
    {G : SimpleGraph W} (hG : G.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (ι : Fin (d + 1) ↪ W)
    (hspine : ∀ i j : Fin (d + 1), G.Adj (ι i) (ι j) ↔ (pathGraph (d + 1)).Adj i j)
    (hend : ∀ w : W, w ∉ Set.range ι → ¬ G.Adj w (ι 0) ∧ ¬ G.Adj w (ι ⟨d, by omega⟩))
    {w₀ : W} (hw₀ : w₀ ∉ Set.range ι) (hw₀_nadj : ∀ i : Fin (d + 1), ¬ G.Adj w₀ (ι i)) :
    ∃ (V₁ V₂ : Set W) (i_C : Fin (d + 1)) (r_C : W)
      (hi_in : ι i_C ∈ V₁) (hr_in : r_C ∈ V₂),
      0 < i_C.1 ∧ i_C.1 < d ∧
      V₂ = V₁ᶜ ∧
      (∀ i : Fin (d + 1), ι i ∈ V₁) ∧
      w₀ ∈ V₂ ∧ w₀ ≠ r_C ∧
      (G.induce V₁).IsTree ∧ (G.induce V₂).IsTree ∧
      Nonempty (G ≃g graftTree (G.induce V₁) (G.induce V₂) ⟨ι i_C, hi_in⟩ ⟨r_C, hr_in⟩) := by
  classical
  let S : Set W := Set.range ι
  let V₂ : Set W := {x : W | ∃ hx : x ∉ S, (G.induce Sᶜ).Reachable ⟨w₀, hw₀⟩ ⟨x, hx⟩}
  let V₁ : Set W := V₂ᶜ
  have hw₀_V₂ : w₀ ∈ V₂ := ⟨hw₀, Reachable.refl _⟩
  have hS_V₁ : ∀ i : Fin (d + 1), ι i ∈ V₁ := by
    intro i hmem
    exact hmem.1 ⟨i, rfl⟩
  have hq0_not : ι 0 ∉ V₂ := hS_V₁ 0
  obtain ⟨r_C, z_C, _, hr_V₂, hz_not_V₂, hadj_rz, _⟩ :=
    exists_boundary_edge_walk V₂ (hG.uniquePath w₀ (ι 0)) hw₀_V₂ hq0_not
  have hz_S : z_C ∈ S := by
    by_contra hz_not_S
    obtain ⟨hr_not_S, hreach⟩ := hr_V₂
    have hadj_sc : (G.induce Sᶜ).Adj ⟨r_C, hr_not_S⟩ ⟨z_C, hz_not_S⟩ := hadj_rz
    exact hz_not_V₂ ⟨hz_not_S, hreach.trans hadj_sc.reachable⟩
  obtain ⟨i_C, rfl⟩ := hz_S
  have hi_bounds : 0 < i_C.1 ∧ i_C.1 < d := by
    obtain ⟨hn0, hnd⟩ := hend r_C hr_V₂.1
    refine ⟨Nat.pos_of_ne_zero fun h ↦ hn0 ((Fin.ext h : i_C = 0) ▸ hadj_rz), ?_⟩
    have := i_C.2
    have hne_d : i_C.1 ≠ d := fun h ↦ hnd ((Fin.ext h : i_C = ⟨d, by omega⟩) ▸ hadj_rz)
    omega
  have hw₀_ne_rC : w₀ ≠ r_C := fun h ↦ hw₀_nadj i_C (h ▸ hadj_rz)
  have hV₂_conn : (G.induce V₂).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨w₀, hw₀_V₂⟩, ?_⟩
    rintro ⟨x, hx_not_S, hreach⟩
    suffices hwalk : ∀ {a b : ↑Sᶜ} (w : (G.induce Sᶜ).Walk a b)
        (ha : (G.induce Sᶜ).Reachable ⟨w₀, hw₀⟩ a),
        (G.induce V₂).Reachable ⟨a.1, ⟨a.2, ha⟩⟩ ⟨b.1, ⟨b.2, ha.trans w.reachable⟩⟩ by
      obtain ⟨w⟩ := hreach
      exact hwalk w (Reachable.refl _)
    intro a b w
    induction w with
    | nil => intro ha; exact Reachable.refl _
    | @cons u v c huv q' ih =>
      intro ha
      have hu_V₂ : u.1 ∈ V₂ := ⟨u.2, ha⟩
      have hv_V₂ : v.1 ∈ V₂ := ⟨v.2, ha.trans huv.reachable⟩
      have hadj_V₂ : (G.induce V₂).Adj ⟨u.1, hu_V₂⟩ ⟨v.1, hv_V₂⟩ := huv
      exact hadj_V₂.reachable.trans (ih (ha.trans huv.reachable))
  have hadj_unique : ∀ {x y : W}, x ∈ V₂ → y ∈ V₁ → G.Adj x y → x = r_C ∧ y = ι i_C := by
    intro x y hx hy hadj_xy
    have hy_S : y ∈ S := by
      by_contra hy_not_S
      obtain ⟨hx_not_S, hreach⟩ := hx
      have hadj_sc : (G.induce Sᶜ).Adj ⟨x, hx_not_S⟩ ⟨y, hy_not_S⟩ := hadj_xy
      exact hy ⟨hy_not_S, hreach.trans hadj_sc.reachable⟩
    obtain ⟨j, rfl⟩ := hy_S
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hadj_rz
    have hs_eq : s(x, ι j) = s(r_C, ι i_C) := by
      by_contra hs_ne
      apply isBridge_iff.mp hbr
      obtain ⟨qw⟩ := hV₂_conn ⟨r_C, hr_V₂⟩ ⟨x, hx⟩
      have hq_not_e : ∀ e ∈ (qw.map (Embedding.induce V₂).toRelHom).edges,
          e ∉ ({s(r_C, ι i_C)} : Set (Sym2 W)) := by
        intro e he hmem
        rw [Set.mem_singleton_iff] at hmem
        subst hmem
        have hmem_supp : ι i_C ∈ (qw.map (Embedding.induce V₂).toRelHom).support :=
          Walk.snd_mem_support_of_mem_edges _ he
        rw [Walk.support_map, List.mem_map] at hmem_supp
        rcases hmem_supp with ⟨z, _, hz_eq⟩
        exact hS_V₁ i_C (hz_eq ▸ z.2)
      have hpath_tree : (pathGraph (d + 1)).IsTree := isTree_pathGraph.mpr (by omega)
      let sp := hpath_tree.uniquePath j i_C
      let f_sp : pathGraph (d + 1) →g G :=
        { toFun := ι, map_rel' := fun h ↦ (hspine _ _).mpr h }
      have hsp_not_e : ∀ e ∈ (sp.map f_sp).edges,
          e ∉ ({s(r_C, ι i_C)} : Set (Sym2 W)) := by
        intro e he hmem
        rw [Set.mem_singleton_iff] at hmem
        subst hmem
        have hmem_supp : r_C ∈ (sp.map f_sp).support :=
          Walk.fst_mem_support_of_mem_edges _ he
        rw [Walk.support_map, List.mem_map] at hmem_supp
        rcases hmem_supp with ⟨z, _, hz_eq⟩
        exact hS_V₁ z (hz_eq ▸ hr_V₂)
      have hadj_del : (G.deleteEdges {s(r_C, ι i_C)}).Adj x (ι j) :=
        deleteEdges_adj.mpr ⟨hadj_xy, hs_ne⟩
      exact ((walkOfEdgesNotMem (qw.map (Embedding.induce V₂).toRelHom) hq_not_e).reachable.trans
        hadj_del.reachable).trans
        (walkOfEdgesNotMem (sp.map f_sp) hsp_not_e).reachable
    rw [Sym2.eq_iff] at hs_eq
    rcases hs_eq with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact ⟨rfl, h2⟩
    · exact absurd hx (hS_V₁ i_C)
  have hV₁_conn : (G.induce V₁).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨ι i_C, hS_V₁ i_C⟩, ?_⟩
    rintro ⟨b, hb⟩
    suffices hlen : ∀ (n : ℕ) {a c : W} (w : G.Walk a c) (hw : w.length ≤ n)
        (ha : a ∈ V₁) (hc : c ∈ V₁), (G.induce V₁).Reachable ⟨a, ha⟩ ⟨c, hc⟩ by
      obtain ⟨w⟩ := hG.connected (ι i_C) b
      exact hlen w.length w le_rfl (hS_V₁ i_C) hb
    intro n
    induction n with
    | zero =>
      intro a c w hle ha hc
      cases w with
      | nil => exact Reachable.refl _
      | cons _ _ => simp at hle
    | succ n ih =>
      intro a c w hle ha hc
      cases w with
      | nil => exact Reachable.refl _
      | @cons _ y _ hadj w' =>
        by_cases hy : y ∈ V₁
        · have hadj₁ : (G.induce V₁).Adj ⟨a, ha⟩ ⟨y, hy⟩ := hadj
          exact hadj₁.reachable.trans (ih w' (by simp at hle; omega) hy hc)
        · have hy₂ : y ∈ V₂ := by simpa [V₁] using hy
          obtain ⟨rfl, rfl⟩ := hadj_unique hy₂ ha hadj.symm
          obtain ⟨r', z', w'', hr', hz', hadj', hlt⟩ :=
            exists_boundary_edge_walk V₂ w' hy₂ hc
          obtain ⟨rfl, rfl⟩ := hadj_unique hr' hz' hadj'
          have hz₁ : ι i_C ∈ V₁ := hz'
          have heq_sub : (⟨ι i_C, ha⟩ : V₁) = ⟨ι i_C, hz₁⟩ := Subtype.ext rfl
          rw [heq_sub]
          exact ih w'' (by simp at hle; omega) hz₁ hc
  let u₁ : V₁ := ⟨ι i_C, hS_V₁ i_C⟩
  let v₂ : V₂ := ⟨r_C, hr_V₂⟩
  let e : W ≃ V₁ ⊕ V₂ :=
    { toFun := fun x ↦ if hx : x ∈ V₁ then .inl ⟨x, hx⟩ else .inr ⟨x, by simpa [V₁] using hx⟩
      invFun := fun
        | .inl a => a.1
        | .inr b => b.1
      left_inv := fun x ↦ by by_cases hx : x ∈ V₁ <;> simp [hx]
      right_inv := fun
        | .inl a => by simp [a.2]
        | .inr b => by
          have hb : b.1 ∉ V₁ := by simp [V₁]
          simp [hb] }
  refine ⟨V₁, V₂, i_C, r_C, hS_V₁ i_C, hr_V₂, hi_bounds.1, hi_bounds.2,
    (compl_compl V₂).symm, hS_V₁, hw₀_V₂, hw₀_ne_rC,
    ⟨hV₁_conn, isAcyclic_induce hG.isAcyclic V₁⟩,
    ⟨hV₂_conn, isAcyclic_induce hG.isAcyclic V₂⟩,
    ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
  intro x y
  by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁
  · simp [e, hx, hy]
  · have hy₂ : y ∈ V₂ := by simpa [V₁] using hy
    simp only [Equiv.coe_fn_mk, e, hx, hy, ↓reduceDIte, graftTree_adj_inl_inr, Subtype.mk.injEq]
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro ⟨rfl, rfl⟩
      exact hadj_rz.symm
    · obtain ⟨rfl, rfl⟩ := hadj_unique hy₂ hx hadj.symm
      exact ⟨rfl, rfl⟩
  · have hx₂ : x ∈ V₂ := by simpa [V₁] using hx
    simp only [Equiv.coe_fn_mk, e, hx, hy, ↓reduceDIte, graftTree_adj_inr_inl, Subtype.mk.injEq]
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro ⟨rfl, rfl⟩
      exact hadj_rz
    · obtain ⟨rfl, rfl⟩ := hadj_unique hx₂ hy hadj
      exact ⟨rfl, rfl⟩
  · simp [e, hx, hy]

private lemma diam_attachLeaves_spine_eq {U : Type*} [Finite U]
    {H : SimpleGraph U} (hH : H.IsTree) {d : ℕ} (hd : 2 ≤ d) (hdiam : H.diam = d)
    (ι₁ : Fin (d + 1) ↪ U)
    (hspine₁ : ∀ i j : Fin (d + 1), H.Adj (ι₁ i) (ι₁ j) ↔ (pathGraph (d + 1)).Adj i j)
    {i_C : Fin (d + 1)} (hi0 : 0 < i_C.1) (hid : i_C.1 < d) {r : ℕ} :
    (attachLeaves H (ι₁ i_C) r).diam = d := by
  classical
  let H' := attachLeaves H (ι₁ i_C) r
  have hH'_tree : H'.IsTree := isTree_attachLeaves hH (ι₁ i_C) r
  have : Nonempty U := hH.nonempty
  have : Nonempty (U ⊕ Fin r) := hH'_tree.nonempty
  have hed' : H'.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hH'_tree.connected
  have hed : H.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hH.connected
  have hpath_tree : (pathGraph (d + 1)).IsTree := isTree_pathGraph.mpr (by omega)
  let f_sp : pathGraph (d + 1) ↪g H := ⟨ι₁, fun {_ _} ↦ hspine₁ _ _⟩
  have hlow : d ≤ H'.diam := by
    let f_in : pathGraph (d + 1) ↪g H' :=
      ⟨⟨fun i ↦ .inl (ι₁ i), fun i j h ↦ ι₁.injective (Sum.inl.inj h)⟩,
        fun {_ _} ↦ hspine₁ _ _⟩
    let p0 := (hpath_tree.uniquePath 0 ⟨d, by omega⟩).map f_in.toRelHom
    have hp0 : p0.IsPath := (hpath_tree.uniquePath_isPath 0 ⟨d, by omega⟩).map f_in.injective
    have hd_le := SimpleGraph.dist_le_diam hed'
      (u := (RelEmbedding.toRelHom f_in) 0)
      (v := (RelEmbedding.toRelHom f_in) ⟨d, by omega⟩)
    rw [← hH'_tree.uniquePath_length_eq_dist, ← hH'_tree.uniquePath_eq_of_isPath hp0,
      Walk.length_map, hpath_tree.uniquePath_length_eq_dist, SimpleGraph.dist_pathGraph] at hd_le
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_sub, Int.natAbs_neg,
      Int.natAbs_natCast] at hd_le
    exact hd_le
  have hpath_concat : ∀ {a b c : U} (p₁ : H.Walk a b) (p₂ : H.Walk b c),
      p₁.IsPath → p₂.IsPath → (∀ z ∈ p₁.support, z ∈ p₂.support → z = b) →
      H.dist a c = p₁.length + p₂.length := by
    intro a b c p₁ p₂ hp₁ hp₂ hdisj
    have hcat_path : (p₁.append p₂).IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      refine List.nodup_append.mpr ⟨hp₁.support_nodup, hp₂.support_nodup.tail, ?_⟩
      intro z hz1 z' hz2 rfl
      cases p₂ with
      | nil => simp at hz2
      | cons e r =>
        simp only [Walk.support_cons, List.tail_cons] at hz2
        have hzb : z = b := hdisj z hz1 (List.mem_cons_of_mem _ hz2)
        subst hzb
        have hnod := hp₂.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnod
        exact hnod.1 hz2
    rw [← hH.uniquePath_length_eq_dist, ← hH.uniquePath_eq_of_isPath hcat_path,
      Walk.length_append]
  have hdist_iC : ∀ x : U, H.dist x (ι₁ i_C) + 1 ≤ d := by
    intro x
    let p := hH.uniquePath x (ι₁ i_C)
    have hp : p.IsPath := hH.uniquePath_isPath x (ι₁ i_C)
    have hp_len : p.length = H.dist x (ι₁ i_C) := hH.uniquePath_length_eq_dist x (ι₁ i_C)
    let uL := hpath_tree.uniquePath i_C 0
    let uR := hpath_tree.uniquePath i_C ⟨d, by omega⟩
    let qL := uL.map f_sp.toRelHom
    let qR := uR.map f_sp.toRelHom
    have hqL : qL.IsPath := (hpath_tree.uniquePath_isPath i_C 0).map f_sp.injective
    have hqR : qR.IsPath := (hpath_tree.uniquePath_isPath i_C ⟨d, by omega⟩).map f_sp.injective
    have hqL_len : qL.length = i_C.1 := by
      rw [Walk.length_map, hpath_tree.uniquePath_length_eq_dist, SimpleGraph.dist_pathGraph]
      simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero, Int.natAbs_natCast]
    have hqR_len : qR.length = d - i_C.1 := by
      rw [Walk.length_map, hpath_tree.uniquePath_length_eq_dist, SimpleGraph.dist_pathGraph]
      simp only
      omega
    by_cases hL : ∀ z ∈ p.support, z ∈ qL.support → z = ι₁ i_C
    · have hle := SimpleGraph.dist_le_diam hed (u := x) (v := ι₁ 0)
      have hcatL := hpath_concat p qL hp hqL hL
      change H.dist x (ι₁ 0) = p.length + qL.length at hcatL
      rw [hcatL, hp_len, hqL_len, hdiam] at hle
      omega
    · push Not at hL
      obtain ⟨z, hz_p, hz_qL, hz_ne⟩ := hL
      have hR : ∀ w ∈ p.support, w ∈ qR.support → w = ι₁ i_C := by
        intro w hw_p hw_qR
        by_contra hw_ne
        rw [Walk.support_map, List.mem_map] at hz_qL hw_qR
        obtain ⟨j, hj_uL, rfl⟩ := hz_qL
        obtain ⟨k, hk_uR, rfl⟩ := hw_qR
        have hj_ne : j ≠ i_C := fun h ↦ hz_ne (congrArg ι₁ h)
        have hk_ne : k ≠ i_C := fun h ↦ hw_ne (congrArg ι₁ h)
        have hj_lt : j.1 < i_C.1 := by
          have hsum := hpath_tree.uniquePath_length_eq_dist i_C 0
          have h1 := hpath_tree.uniquePath_eq_of_isPath
            ((hpath_tree.uniquePath_isPath i_C 0).takeUntil hj_uL)
          have h2 := hpath_tree.uniquePath_eq_of_isPath
            ((hpath_tree.uniquePath_isPath i_C 0).dropUntil hj_uL)
          rw [← Walk.take_spec (hpath_tree.uniquePath i_C 0) hj_uL, Walk.length_append,
            congrArg Walk.length h1, congrArg Walk.length h2,
            hpath_tree.uniquePath_length_eq_dist, hpath_tree.uniquePath_length_eq_dist,
            SimpleGraph.dist_pathGraph, SimpleGraph.dist_pathGraph,
            SimpleGraph.dist_pathGraph] at hsum
          simp only [Fin.val_zero, CharP.cast_eq_zero] at hsum
          have : j.1 ≠ i_C.1 := fun h ↦ hj_ne (Fin.ext h)
          omega
        have hk_gt : i_C.1 < k.1 := by
          have hsum := hpath_tree.uniquePath_length_eq_dist i_C ⟨d, by omega⟩
          have h1 := hpath_tree.uniquePath_eq_of_isPath
            ((hpath_tree.uniquePath_isPath i_C ⟨d, by omega⟩).takeUntil hk_uR)
          have h2 := hpath_tree.uniquePath_eq_of_isPath
            ((hpath_tree.uniquePath_isPath i_C ⟨d, by omega⟩).dropUntil hk_uR)
          rw [← Walk.take_spec (hpath_tree.uniquePath i_C ⟨d, by omega⟩) hk_uR, Walk.length_append,
            congrArg Walk.length h1, congrArg Walk.length h2,
            hpath_tree.uniquePath_length_eq_dist, hpath_tree.uniquePath_length_eq_dist,
            SimpleGraph.dist_pathGraph, SimpleGraph.dist_pathGraph,
            SimpleGraph.dist_pathGraph] at hsum
          simp only at hsum
          have : k.1 ≠ i_C.1 := fun h ↦ hk_ne (Fin.ext h)
          omega
        have hiC_on_jk : i_C ∈ (hpath_tree.uniquePath j k).support := by
          by_contra hnot
          suffices hlt_walk : ∀ {a b : Fin (d + 1)} (qw : (pathGraph (d + 1)).Walk a b),
              a.1 < i_C.1 → i_C ∉ qw.support → b.1 < i_C.1 by
            have := hlt_walk (hpath_tree.uniquePath j k) hj_lt hnot
            omega
          intro a b qw ha hqw
          induction qw with
          | nil => exact ha
          | @cons u v _ huv qw' ih' =>
            have hv_ne : v ≠ i_C := fun h ↦ hqw (by subst h; simp)
            have hv_ne' : v.1 ≠ i_C.1 := fun h ↦ hv_ne (Fin.ext h)
            simp only [pathGraph_adj] at huv
            have hv_lt : v.1 < i_C.1 := by omega
            exact ih' hv_lt fun h ↦ hqw (List.mem_cons_of_mem _ h)
        have h_no_early : ∀ {a : U} (q : H.Walk a (ι₁ i_C)),
            q.IsPath → ι₁ j ∈ q.support → ι₁ k ∈ q.support → False := by
          intro a q hq hj_q hk_q
          have hord : ι₁ k ∈ (q.dropUntil (ι₁ j) hj_q).support ∨
              ι₁ j ∈ (q.dropUntil (ι₁ k) hk_q).support := by
            have hsupp : q.support =
                (q.takeUntil (ι₁ j) hj_q).support ++ (q.dropUntil (ι₁ j) hj_q).support.tail := by
              rw [← Walk.support_append, Walk.take_spec]
            rw [hsupp, List.mem_append] at hk_q
            rcases hk_q with hk1 | hk2
            · right
              have hsupp_k : q.support =
                  (q.takeUntil (ι₁ k) hk_q).support ++
                    (q.dropUntil (ι₁ k) hk_q).support.tail := by
                rw [← Walk.support_append, Walk.take_spec]
              have hj_all := hj_q
              rw [hsupp_k, List.mem_append] at hj_all
              rcases hj_all with hj_tk | hj_dk
              · exfalso
                have heq_t1 : ((q.takeUntil (ι₁ j) hj_q).takeUntil (ι₁ k) hk1) =
                    q.takeUntil (ι₁ k) hk_q :=
                  (hH.uniquePath_eq_of_isPath ((hq.takeUntil hj_q).takeUntil hk1)).trans
                    (hH.uniquePath_eq_of_isPath (hq.takeUntil hk_q)).symm
                have hlen_le1 :
                    (q.takeUntil (ι₁ k) hk_q).length ≤ (q.takeUntil (ι₁ j) hj_q).length := by
                  rw [← heq_t1]
                  exact Walk.length_takeUntil_le_length _ hk1
                have heq_t2 : ((q.takeUntil (ι₁ k) hk_q).takeUntil (ι₁ j) hj_tk) =
                    q.takeUntil (ι₁ j) hj_q :=
                  (hH.uniquePath_eq_of_isPath ((hq.takeUntil hk_q).takeUntil hj_tk)).trans
                    (hH.uniquePath_eq_of_isPath (hq.takeUntil hj_q)).symm
                have hlen_le2 :
                    (q.takeUntil (ι₁ j) hj_q).length ≤ (q.takeUntil (ι₁ k) hk_q).length := by
                  rw [← heq_t2]
                  exact Walk.length_takeUntil_le_length _ hj_tk
                have hdrop_len :
                    ((q.takeUntil (ι₁ j) hj_q).dropUntil (ι₁ k) hk1).length = 0 := by
                  have hsp := Walk.take_spec (q.takeUntil (ι₁ j) hj_q) hk1
                  have hl := congrArg Walk.length hsp
                  rw [Walk.length_append, heq_t1] at hl
                  omega
                have hk_end : ι₁ k = ι₁ j := walk_eq_of_length_zero _ hdrop_len
                exact absurd (ι₁.injective hk_end) (by intro h; subst h; omega)
              · exact List.mem_of_mem_tail hj_dk
            · left; exact List.mem_of_mem_tail hk2
          have hcheck : ∀ {u v : Fin (d + 1)} (hv_ne : v ≠ i_C)
              (q' : H.Walk (f_sp.toRelHom u) (f_sp.toRelHom i_C)),
              q'.IsPath → f_sp.toRelHom v ∈ q'.support →
              f_sp.toRelHom i_C ∈ ((hpath_tree.uniquePath u v).map f_sp.toRelHom).support →
              False := by
            intro u v hv_ne q' hq' hv_q' hi_uv
            let sub := hH.uniquePath_eq_of_isPath (hq'.takeUntil hv_q')
            have hsub_eq : q'.takeUntil (f_sp.toRelHom v) hv_q' =
                (hpath_tree.uniquePath u v).map f_sp.toRelHom :=
              sub.trans
                (hH.uniquePath_eq_of_isPath
                  ((hpath_tree.uniquePath_isPath u v).map f_sp.injective)).symm
            have hi_in_take :
                f_sp.toRelHom i_C ∈ (q'.takeUntil (f_sp.toRelHom v) hv_q').support := by
              rw [hsub_eq]; exact hi_uv
            have hsupp' : q'.support =
                (q'.takeUntil (f_sp.toRelHom v) hv_q').support ++
                  (q'.dropUntil (f_sp.toRelHom v) hv_q').support.tail := by
              rw [← Walk.support_append, Walk.take_spec]
            have hnod' := hq'.support_nodup
            rw [hsupp', List.nodup_append] at hnod'
            have hi_in_drop : f_sp.toRelHom i_C ∈ (q'.dropUntil (f_sp.toRelHom v) hv_q').support :=
              Walk.end_mem_support _
            have hdrop_ne : f_sp.toRelHom v ≠ f_sp.toRelHom i_C := fun h ↦ hv_ne (ι₁.injective h)
            have hdrop_pos : 0 < (q'.dropUntil (f_sp.toRelHom v) hv_q').length :=
              Nat.pos_of_ne_zero fun h0 ↦ hdrop_ne (walk_eq_of_length_zero _ h0)
            obtain ⟨z_d, hadj_d, r_d, hdw⟩ := walk_exists_cons_of_length_pos _ hdrop_pos
            rw [hdw, Walk.support_cons, List.mem_cons] at hi_in_drop
            rcases hi_in_drop with heq_vi | hi_tail
            · exact hdrop_ne heq_vi.symm
            · rw [hdw, Walk.support_cons, List.tail_cons] at hnod'
              exact hnod'.2.2 _ hi_in_take _ hi_tail rfl
          rcases hord with hk_d | hj_d
          · refine hcheck hk_ne (q.dropUntil (ι₁ j) hj_q) (hq.dropUntil hj_q) hk_d ?_
            rw [Walk.support_map, List.mem_map]
            exact ⟨i_C, hiC_on_jk, rfl⟩
          · refine hcheck hj_ne (q.dropUntil (ι₁ k) hk_q) (hq.dropUntil hk_q) hj_d ?_
            rw [Walk.support_map, List.mem_map]
            have hiC_on_kj : i_C ∈ (hpath_tree.uniquePath k j).support := by
              have hrev : (hpath_tree.uniquePath j k).reverse = hpath_tree.uniquePath k j :=
                hpath_tree.uniquePath_eq_of_isPath (hpath_tree.uniquePath_isPath j k).reverse
              rw [← hrev, Walk.support_reverse, List.mem_reverse]
              exact hiC_on_jk
            exact ⟨i_C, hiC_on_kj, rfl⟩
        exact h_no_early p hp hz_p hw_p
      have hle := SimpleGraph.dist_le_diam hed (u := x) (v := ι₁ ⟨d, by omega⟩)
      have hcatR := hpath_concat p qR hp hqR hR
      change H.dist x (ι₁ ⟨d, by omega⟩) = p.length + qR.length at hcatR
      rw [hcatR, hp_len, hqR_len, hdiam] at hle
      omega
  have hup : H'.diam ≤ d := by
    rw [SimpleGraph.diam]
    refine ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_of_edist_le fun a b ↦ ?_)
    have h_inl_iC : ∀ x : U, H'.edist (.inl x) (.inl (ι₁ i_C)) ≤ H.dist x (ι₁ i_C) := by
      intro x
      calc H'.edist (.inl x) (.inl (ι₁ i_C))
          ≤ H.edist x (ι₁ i_C) :=
            SimpleGraph.Hom.edist_le (⟨Sum.inl, fun {_ _} h ↦ h⟩ : H →g H') _ _
        _ = (H.dist x (ι₁ i_C) : ℕ∞) := ((hH.connected x (ι₁ i_C)).coe_dist_eq_edist).symm
    have h_inr_iC : ∀ l : Fin r, H'.edist (.inr l) (.inl (ι₁ i_C)) ≤ 1 := fun _ ↦
      edist_le_one_iff_adj_or_eq.mpr (Or.inl rfl)
    rcases a with x | k <;> rcases b with y | l
    · calc H'.edist (.inl x) (.inl y)
          ≤ H.edist x y := SimpleGraph.Hom.edist_le (⟨Sum.inl, fun {_ _} h ↦ h⟩ : H →g H') x y
        _ = (H.dist x y : ℕ∞) := ((hH.connected x y).coe_dist_eq_edist).symm
        _ ≤ d := by
          rw [Nat.cast_le, ← hdiam]
          exact SimpleGraph.dist_le_diam hed
    · calc H'.edist (.inl x) (.inr l)
          ≤ H'.edist (.inl x) (.inl (ι₁ i_C)) + H'.edist (.inl (ι₁ i_C)) (.inr l) :=
            SimpleGraph.edist_triangle
        _ ≤ (H.dist x (ι₁ i_C) : ℕ∞) + 1 := add_le_add (h_inl_iC x)
            (by rw [SimpleGraph.edist_comm]; exact h_inr_iC l)
        _ ≤ d := by norm_cast; exact hdist_iC x
    · calc H'.edist (.inr k) (.inl y)
          ≤ H'.edist (.inr k) (.inl (ι₁ i_C)) + H'.edist (.inl (ι₁ i_C)) (.inl y) :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + (H.dist y (ι₁ i_C) : ℕ∞) := add_le_add (h_inr_iC k)
            (by rw [SimpleGraph.edist_comm]; exact h_inl_iC y)
        _ ≤ d := by norm_cast; have := hdist_iC y; omega
    · calc H'.edist (.inr k) (.inr l)
          ≤ H'.edist (.inr k) (.inl (ι₁ i_C)) + H'.edist (.inl (ι₁ i_C)) (.inr l) :=
            SimpleGraph.edist_triangle
        _ ≤ (1 : ℕ∞) + 1 := add_le_add (h_inr_iC k)
            (by rw [SimpleGraph.edist_comm]; exact h_inr_iC l)
        _ ≤ d := by norm_cast
  exact le_antisymm hup hlow

private lemma caterpillar_iso_of_all_adj_spine {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (ι : Fin (d + 1) ↪ W)
    (hspine : ∀ i j : Fin (d + 1), G.Adj (ι i) (ι j) ↔ (pathGraph (d + 1)).Adj i j)
    (hend : ∀ w : W, w ∉ Set.range ι → ¬ G.Adj w (ι 0) ∧ ¬ G.Adj w (ι ⟨d, by omega⟩))
    (hall : ∀ w : W, w ∉ Set.range ι → ∃ i : Fin (d + 1), G.Adj w (ι i)) :
    laplacianRatio (broomGraph (Fintype.card W) d) ≤ laplacianRatio G ∧
      (laplacianRatio G = laplacianRatio (broomGraph (Fintype.card W) d) →
        Nonempty (G ≃g broomGraph (Fintype.card W) d)) := by
  classical
  have hpath_tree : (pathGraph (d + 1)).IsTree := isTree_pathGraph.mpr (by omega)
  let f_sp : pathGraph (d + 1) ↪g G := ⟨ι, fun {_ _} ↦ hspine _ _⟩
  have huniq_adj : ∀ {w : W} {i j : Fin (d + 1)},
      w ∉ Set.range ι → G.Adj w (ι i) → G.Adj w (ι j) → i = j := by
    intro w i j hw hadj_i hadj_j
    by_contra hij
    let p₁ := (hpath_tree.uniquePath i j).map f_sp.toRelHom
    have hp₁ : p₁.IsPath := (hpath_tree.uniquePath_isPath i j).map f_sp.injective
    have hwi_ne : ι i ≠ w := fun h ↦ hw ⟨i, h⟩
    have hwj_ne : w ≠ ι j := fun h ↦ hw ⟨j, h.symm⟩
    have hij_ne : ι i ≠ ι j := fun h ↦ hij (ι.injective h)
    let p₂ : G.Walk (ι i) (ι j) := Walk.cons hadj_i.symm (Walk.cons hadj_j Walk.nil)
    have hp₂ : p₂.IsPath := by
      simp [p₂, Walk.isPath_def, hwi_ne, hwj_ne, hij_ne]
    have heq := (hG.uniquePath_eq_of_isPath hp₁).trans (hG.uniquePath_eq_of_isPath hp₂).symm
    have hw_mem : w ∈ p₂.support := by simp [p₂]
    rw [← heq, Walk.support_map, List.mem_map] at hw_mem
    rcases hw_mem with ⟨k, _, rfl⟩
    exact hw ⟨k, rfl⟩
  let fiber : Fin (d + 1) → Finset W := fun i ↦
    Finset.univ.filter fun w : W ↦ w ∉ Set.range ι ∧ G.Adj w (ι i)
  let a : Fin (d + 1) → ℕ := fun i ↦ (fiber i).card
  have ha0 : a 0 = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ ⟨hw, hadj⟩
    exact (hend w hw).1 hadj
  have had : a ⟨d, by omega⟩ = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ ⟨hw, hadj⟩
    exact (hend w hw).2 hadj
  let eFib : ∀ i : Fin (d + 1), {w : W // w ∈ fiber i} ≃ Fin (a i) := fun i ↦
    Fintype.equivFinOfCardEq (Fintype.card_coe (fiber i))
  let eFun : W → Fin (d + 1) ⊕ Σ i : Fin (d + 1), Fin (a i) := fun x ↦
    if hx : x ∈ Set.range ι then .inl (Classical.choose hx)
    else .inr ⟨Classical.choose (hall x hx), eFib _ ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, hx, Classical.choose_spec (hall x hx)⟩⟩⟩
  have he_inl : ∀ i : Fin (d + 1), eFun (ι i) = .inl i := by
    intro i
    have h1 : ι i ∈ Set.range ι := ⟨i, rfl⟩
    change (if hx : ι i ∈ Set.range ι then Sum.inl (Classical.choose hx) else _) = Sum.inl i
    rw [dite_eq_left_of_eq_true (eq_true h1)]
    exact congrArg Sum.inl (ι.injective (Classical.choose_spec h1))
  have he_inr : ∀ (x : W) (hx : x ∉ Set.range ι),
      eFun x = .inr ⟨Classical.choose (hall x hx), eFib _ ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hx, Classical.choose_spec (hall x hx)⟩⟩⟩ := by
    intro x hx
    change (if hx' : x ∈ Set.range ι then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false hx)]
  let e : W ≃ Fin (d + 1) ⊕ Σ i : Fin (d + 1), Fin (a i) :=
    { toFun := eFun
      invFun := fun
        | .inl i => ι i
        | .inr ⟨i, l⟩ => ((eFib i).symm l).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ Set.range ι
        · obtain ⟨i, rfl⟩ := hx
          rw [he_inl]
        · rw [he_inr x hx]
          simp
      right_inv := fun
        | .inl i => by rw [he_inl]
        | .inr ⟨i, l⟩ => by
          have hw_mem := ((eFib i).symm l).2
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
          obtain ⟨hw_not, hw_adj⟩ := hw_mem
          rw [he_inr ((eFib i).symm l).1 hw_not]
          have hi_eq : Classical.choose (hall ((eFib i).symm l).1 hw_not) = i :=
            huniq_adj hw_not (Classical.choose_spec (hall ((eFib i).symm l).1 hw_not)) hw_adj
          have hpair : ∀ (j : Fin (d + 1)) (hj : j = i) (hw_adj' : G.Adj ((eFib i).symm l).1 (ι j)),
              (⟨j, eFib j ⟨((eFib i).symm l).1,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_not, hw_adj'⟩⟩⟩ :
                Σ k : Fin (d + 1), Fin (a k)) = ⟨i, l⟩ := by
            rintro j rfl hw_adj'
            simp
          exact congrArg Sum.inr
            (hpair _ hi_eq (Classical.choose_spec (hall ((eFib i).symm l).1 hw_not))) }
  have eG : G ≃g caterpillarLeaves d a :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        change (caterpillarLeaves d a).Adj (eFun x) (eFun y) ↔ G.Adj x y
        by_cases hx : x ∈ Set.range ι <;> by_cases hy : y ∈ Set.range ι
        · obtain ⟨i, rfl⟩ := hx
          obtain ⟨j, rfl⟩ := hy
          rw [he_inl, he_inl, caterpillarLeaves_adj_inl_inl, hspine]
        · obtain ⟨i, rfl⟩ := hx
          rw [he_inl, he_inr y hy, caterpillarLeaves_adj_inl_inr]
          dsimp only
          let j := Classical.choose (hall y hy)
          have hj_adj : G.Adj y (ι j) := Classical.choose_spec (hall y hy)
          refine ⟨fun hij ↦ ?_, fun hadj ↦ ?_⟩
          · subst hij; exact hj_adj.symm
          · exact huniq_adj hy hadj.symm hj_adj
        · obtain ⟨j, rfl⟩ := hy
          rw [he_inr x hx, he_inl, caterpillarLeaves_adj_inr_inl]
          dsimp only
          let i := Classical.choose (hall x hx)
          have hi_adj : G.Adj x (ι i) := Classical.choose_spec (hall x hx)
          refine ⟨fun hij ↦ ?_, fun hadj ↦ ?_⟩
          · subst hij; exact hi_adj
          · exact huniq_adj hx hi_adj hadj
        · simp only [he_inr x hx, he_inr y hy, caterpillarLeaves_adj_inr_inr, false_iff]
          let i := Classical.choose (hall x hx)
          let j := Classical.choose (hall y hy)
          have hi_adj : G.Adj x (ι i) := Classical.choose_spec (hall x hx)
          have hj_adj : G.Adj y (ι j) := Classical.choose_spec (hall y hy)
          intro hadj_xy
          have hbr := isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hadj_xy
          apply isBridge_iff.mp hbr
          let sp := (hpath_tree.uniquePath i j).map f_sp.toRelHom
          have hsp_not_e : ∀ ed ∈ sp.edges, ed ∉ ({s(x, y)} : Set (Sym2 W)) := by
            intro ed hed hmem
            rw [Set.mem_singleton_iff] at hmem
            subst hmem
            have hx_sp : x ∈ sp.support := Walk.fst_mem_support_of_mem_edges _ hed
            rw [Walk.support_map, List.mem_map] at hx_sp
            rcases hx_sp with ⟨k, _, rfl⟩
            exact hx ⟨k, rfl⟩
          have hxi_ne : s(x, ι i) ≠ s(x, y) := by
            rw [ne_eq, Sym2.eq_iff]
            rintro (⟨_, rfl⟩ | ⟨_, h2⟩)
            · exact hy ⟨i, rfl⟩
            · exact hx ⟨i, h2⟩
          have hjy_ne : s(ι j, y) ≠ s(x, y) := by
            rw [ne_eq, Sym2.eq_iff]
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hx ⟨j, h1⟩
            · exact hy ⟨j, h1⟩
          have h1 : (G.deleteEdges {s(x, y)}).Adj x (ι i) :=
            deleteEdges_adj.mpr ⟨hi_adj, hxi_ne⟩
          have h2 : (G.deleteEdges {s(x, y)}).Adj (ι j) y :=
            deleteEdges_adj.mpr ⟨hj_adj.symm, hjy_ne⟩
          exact (h1.reachable.trans (walkOfEdgesNotMem sp hsp_not_e).reachable).trans h2.reachable }
  have hcardW : Fintype.card W = (d + 1) + ∑ i : Fin (d + 1), a i := by
    simpa using Fintype.card_congr e
  rw [Iso.laplacianRatio_eq eG]
  by_cases hsum0 : ∑ i : Fin (d + 1), a i = 0
  · have ha_zero : a = fun _ ↦ 0 := by
      ext i
      exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
    have hcard_d : Fintype.card W = d + 1 := by omega
    have e_broom : caterpillarLeaves d a ≃g broomGraph (Fintype.card W) d :=
      ((caterpillarLeavesCongr fun i ↦ congrFun ha_zero i).trans
        (caterpillarLeavesZeroIsoPathGraph d)).trans
        ((broomGraph_succ_iso_pathGraph d).symm.trans
          (by
            refine
              { toFun := fun
                  | .inl i => .inl i
                  | .inr l => .inr (l.cast (by omega))
                invFun := fun
                  | .inl i => .inl i
                  | .inr l => .inr (l.cast (by omega))
                left_inv := fun z ↦ by rcases z with _ | _ <;> rfl
                right_inv := fun z ↦ by rcases z with _ | _ <;> rfl
                map_rel_iff' := by rintro (_ | _) (_ | _) <;> simp }))
    rw [Iso.laplacianRatio_eq e_broom]
    exact ⟨le_rfl, fun _ ↦ ⟨eG.trans e_broom⟩⟩
  · have hsum_pos : 1 ≤ ∑ i : Fin (d + 1), a i := by omega
    have hdn : d + 2 ≤ Fintype.card W := by omega
    have hsub_eq : Fintype.card W - d - 1 = ∑ i : Fin (d + 1), a i := by omega
    obtain ⟨s, hs0, hsd, hle_s, hlt_s⟩ :=
      caterpillarLeaves_singleLeaf_le (supportFinset a).card a le_rfl ha0 had hsum_pos
    rw [← hsub_eq] at hle_s hlt_s
    obtain ⟨hle_b, hiff_b⟩ := broomGraph_le_caterpillarLeaves_singleLeaf hd hdn hs0 hsd
    refine ⟨hle_b.trans hle_s, fun heq ↦ ?_⟩
    have ha_eq : a = singleLeaf d (Fintype.card W - d - 1) s := by
      by_contra hne
      have hlt := hlt_s hne
      linarith
    let e_cat : caterpillarLeaves d a ≃g
        caterpillarLeaves d (singleLeaf d (Fintype.card W - d - 1) s) :=
      caterpillarLeavesCongr fun i ↦ congrFun ha_eq i
    have heq_b : laplacianRatio (caterpillarLeaves d (singleLeaf d (Fintype.card W - d - 1) s)) =
        laplacianRatio (broomGraph (Fintype.card W) d) := by
      rw [Iso.laplacianRatio_eq e_cat.symm, heq]
    obtain ⟨eb⟩ := hiff_b.mp heq_b
    exact ⟨eG.trans (e_cat.trans eb)⟩

/-- Fixed-diameter minimization (`Section 3`): for every finite tree `G` of diameter `d ≥ 2`,
`π(B(n, d)) ≤ π(G)`, with equality if and only if `G ≃g B(n, d)`. -/
public theorem laplacianRatio_ge_broomGraph_of_diam_eq {W : Type u} [Fintype W]
    {G : SimpleGraph W} (hG : G.IsTree) {d : ℕ} (hd : 2 ≤ d) (hdiam : G.diam = d) :
    laplacianRatio (broomGraph (Fintype.card W) d) ≤ laplacianRatio G ∧
      (laplacianRatio G = laplacianRatio (broomGraph (Fintype.card W) d) →
        Nonempty (G ≃g broomGraph (Fintype.card W) d)) := by
  classical
  let farCount : ∀ {U : Type u} [Fintype U], SimpleGraph U → (Fin (d + 1) ↪ U) → ℕ :=
    fun {U} _ H ι ↦
      (Finset.univ.filter fun w : U ↦ w ∉ Set.range ι ∧ ∀ i : Fin (d + 1), ¬ H.Adj w (ι i)).card
  suffices hind : ∀ (m : ℕ) {U : Type u} [Fintype U] {H : SimpleGraph U}
      (hH : H.IsTree) (hdiamH : H.diam = d) (ι : Fin (d + 1) ↪ U)
      (hspine : ∀ i j : Fin (d + 1), H.Adj (ι i) (ι j) ↔ (pathGraph (d + 1)).Adj i j)
      (hend : ∀ w : U, w ∉ Set.range ι → ¬ H.Adj w (ι 0) ∧ ¬ H.Adj w (ι ⟨d, by omega⟩)),
      farCount H ι ≤ m →
      laplacianRatio (broomGraph (Fintype.card U) d) ≤ laplacianRatio H ∧
        (laplacianRatio H = laplacianRatio (broomGraph (Fintype.card U) d) →
          Nonempty (H ≃g broomGraph (Fintype.card U) d)) by
    obtain ⟨ι, hspine, hend, _⟩ := exists_spine_of_isTree_diam hG hdiam
    exact hind (farCount G ι) hG hdiam ι hspine hend le_rfl
  intro m
  induction m with
  | zero =>
    intro U _ H hH _ ι hspine hend hfar
    have hall : ∀ w : U, w ∉ Set.range ι → ∃ i : Fin (d + 1), H.Adj w (ι i) := by
      intro w hw
      by_contra hnot
      push Not at hnot
      have hmem : w ∈ Finset.univ.filter
          (fun x : U ↦ x ∉ Set.range ι ∧ ∀ i : Fin (d + 1), ¬ H.Adj x (ι i)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hnot⟩
      have hpos : 0 < farCount H ι := Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    exact caterpillar_iso_of_all_adj_spine hH hd ι hspine hend hall
  | succ m ih =>
    intro U _ H hH hdiamH ι hspine hend hfar
    let F := Finset.univ.filter
      (fun x : U ↦ x ∉ Set.range ι ∧ ∀ i : Fin (d + 1), ¬ H.Adj x (ι i))
    by_cases hF : F = ∅
    · have hall : ∀ w : U, w ∉ Set.range ι → ∃ i : Fin (d + 1), H.Adj w (ι i) := by
        intro w hw
        by_contra hnot
        push Not at hnot
        have hmem : w ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hnot⟩
        rw [hF] at hmem
        exact Finset.notMem_empty w hmem
      exact caterpillar_iso_of_all_adj_spine hH hd ι hspine hend hall
    · obtain ⟨w₀, hw₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hF
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hw₀_mem
      obtain ⟨hw₀, hw₀_nadj⟩ := hw₀_mem
      obtain ⟨V₁, V₂, i_C, r_C, hi_in, hr_in, hi0, hid, hV₂_eq, hS_V₁, hw₀_V₂, hw₀_ne_rC,
        hT₁, hT₂, ⟨eH⟩⟩ := exists_branch_decomp hH hd ι hspine hend hw₀ hw₀_nadj
      have hr_V₂ : r_C ∈ V₂ := hr_in
      have hcard_V₂ : 2 ≤ Fintype.card V₂ := by
        have hsub : ({⟨w₀, hw₀_V₂⟩, ⟨r_C, hr_V₂⟩} : Finset V₂) ⊆ Finset.univ := Finset.subset_univ _
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (fun h ↦ hw₀_ne_rC (congrArg Subtype.val h)), Finset.card_univ] at hc
        exact hc
      have hdeg_iC : 1 ≤ (H.induce V₁).degree ⟨ι i_C, hS_V₁ i_C⟩ := by
        refine (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr ?_
        refine ⟨⟨ι ⟨i_C.1 - 1, by omega⟩, hS_V₁ _⟩, ?_⟩
        change H.Adj (ι i_C) (ι ⟨i_C.1 - 1, by omega⟩)
        rw [hspine, pathGraph_adj]
        change (i_C.1 + 1 = i_C.1 - 1) ∨ (i_C.1 - 1 + 1 = i_C.1)
        omega
      let H' := attachLeaves (H.induce V₁) ⟨ι i_C, hS_V₁ i_C⟩ (Fintype.card V₂)
      have hH'_tree : H'.IsTree := isTree_attachLeaves hT₁ _ _
      have hlt_ratio : laplacianRatio H' < laplacianRatio H := by
        rw [Iso.laplacianRatio_eq eH]
        exact laplacianRatio_graftTree_gt_attachLeaves hT₁ hT₂ hcard_V₂
          ⟨ι i_C, hS_V₁ i_C⟩ ⟨r_C, hr_V₂⟩ (Or.inl hdeg_iC)
      let ι' : Fin (d + 1) ↪ V₁ ⊕ Fin (Fintype.card V₂) :=
        ⟨fun i ↦ .inl ⟨ι i, hS_V₁ i⟩, fun i j h ↦ ι.injective (Subtype.ext_iff.mp (Sum.inl.inj h))⟩
      have hspine' : ∀ i j : Fin (d + 1), H'.Adj (ι' i) (ι' j) ↔ (pathGraph (d + 1)).Adj i j :=
        fun i j ↦ hspine i j
      have hend' : ∀ w : V₁ ⊕ Fin (Fintype.card V₂),
          w ∉ Set.range ι' → ¬ H'.Adj w (ι' 0) ∧ ¬ H'.Adj w (ι' ⟨d, by omega⟩) := by
        rintro (a | l) hw
        · have ha_not : a.1 ∉ Set.range ι := by
            rintro ⟨i, hi⟩
            exact hw ⟨i, congrArg Sum.inl (Subtype.ext hi)⟩
          exact hend a.1 ha_not
        · simp only [H', ι']
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have h0 := ι.injective (congrArg Subtype.val h)
            have := congrArg Fin.val h0
            simp at this; omega
          · have hd_eq := ι.injective (congrArg Subtype.val h)
            have := congrArg Fin.val hd_eq
            simp at this; omega
      have hdiam_V₁ : (H.induce V₁).diam = d := by
        have : Nonempty V₁ := hT₁.nonempty
        have : Nonempty U := hH.nonempty
        have hed₁ : (H.induce V₁).ediam ≠ ⊤ :=
          SimpleGraph.connected_iff_ediam_ne_top.mp hT₁.connected
        have hedH : H.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hH.connected
        have hpath_tree : (pathGraph (d + 1)).IsTree := isTree_pathGraph.mpr (by omega)
        let f_sp₁ : pathGraph (d + 1) ↪g H.induce V₁ :=
          ⟨⟨fun i ↦ ⟨ι i, hS_V₁ i⟩, fun i j h ↦ ι.injective (Subtype.ext_iff.mp h)⟩,
            fun {_ _} ↦ hspine _ _⟩
        have hlow₁ : d ≤ (H.induce V₁).diam := by
          let p0 := (hpath_tree.uniquePath 0 ⟨d, by omega⟩).map f_sp₁.toRelHom
          have hp0 : p0.IsPath := (hpath_tree.uniquePath_isPath 0 ⟨d, by omega⟩).map f_sp₁.injective
          have hd_le := SimpleGraph.dist_le_diam hed₁
            (u := (RelEmbedding.toRelHom f_sp₁) 0)
            (v := (RelEmbedding.toRelHom f_sp₁) ⟨d, by omega⟩)
          rw [← hT₁.uniquePath_length_eq_dist, ← hT₁.uniquePath_eq_of_isPath hp0,
            Walk.length_map, hpath_tree.uniquePath_length_eq_dist,
            SimpleGraph.dist_pathGraph] at hd_le
          simp only [Fin.val_zero, CharP.cast_eq_zero, zero_sub, Int.natAbs_neg,
            Int.natAbs_natCast] at hd_le
          exact hd_le
        have hup₁ : (H.induce V₁).diam ≤ d := by
          rw [SimpleGraph.diam]
          refine ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_le_of_edist_le fun a b ↦ ?_)
          rw [← (hT₁.connected a b).coe_dist_eq_edist, Nat.cast_le]
          let q := hT₁.uniquePath a b
          have hq : q.IsPath := hT₁.uniquePath_isPath a b
          let f_in : H.induce V₁ →g H := (Embedding.induce V₁).toRelHom
          have hqH : (q.map f_in).IsPath := hq.map Subtype.val_injective
          have heq_p := hH.uniquePath_eq_of_isPath hqH
          have hdist_eq : (H.induce V₁).dist a b = H.dist a.1 b.1 := by
            rw [← hT₁.uniquePath_length_eq_dist, ← Walk.length_map f_in, heq_p,
              hH.uniquePath_length_eq_dist]
            rfl
          rw [hdist_eq, ← hdiamH]
          exact SimpleGraph.dist_le_diam hedH
        exact le_antisymm hup₁ hlow₁
      let ι₁_emb : Fin (d + 1) ↪ V₁ :=
        ⟨fun i ↦ ⟨ι i, hS_V₁ i⟩, fun i j h ↦ ι.injective (Subtype.ext_iff.mp h)⟩
      have hdiam' : H'.diam = d :=
        diam_attachLeaves_spine_eq hT₁ hd hdiam_V₁ ι₁_emb (fun i j ↦ hspine i j) hi0 hid
      have hfar' : farCount H' ι' ≤ m := by
        let F' := Finset.univ.filter fun x : V₁ ⊕ Fin (Fintype.card V₂) ↦
          x ∉ Set.range ι' ∧ ∀ i : Fin (d + 1), ¬ H'.Adj x (ι' i)
        have hsub_map : F'.image (fun x ↦ match x with | .inl a => a.1 | .inr _ => w₀) ⊆
            F.erase w₀ := by
          intro y hy
          rw [Finset.mem_image] at hy
          rcases hy with ⟨x, hxF', rfl⟩
          simp only [F', Finset.mem_filter, Finset.mem_univ, true_and] at hxF'
          rcases x with a | l
          · have ha_not : a.1 ∉ Set.range ι := by
              rintro ⟨i, hi⟩
              exact hxF'.1 ⟨i, congrArg Sum.inl (Subtype.ext hi)⟩
            have ha_nadj : ∀ i : Fin (d + 1), ¬ H.Adj a.1 (ι i) := fun i ↦ hxF'.2 i
            have ha_ne_w₀ : a.1 ≠ w₀ := fun h ↦ by
              have hw₁ : w₀ ∈ V₁ := h ▸ a.2
              rw [hV₂_eq] at hw₀_V₂
              exact hw₀_V₂ hw₁
            exact Finset.mem_erase.mpr
              ⟨ha_ne_w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, ha_not, ha_nadj⟩⟩
          · exfalso
            exact hxF'.2 i_C rfl
        have hinj : Set.InjOn (fun x : V₁ ⊕ Fin (Fintype.card V₂) ↦
            match x with | .inl a => a.1 | .inr _ => w₀) F' := by
          intro x₁ hx₁ x₂ hx₂ heq
          have hx₁' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
          have hx₂' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
          rcases x₁ with a₁ | l₁
          · rcases x₂ with a₂ | l₂
            · exact congrArg Sum.inl (Subtype.ext heq)
            · exfalso; exact hx₂'.2 i_C rfl
          · exfalso; exact hx₁'.2 i_C rfl
        have hc1 : F'.card ≤ (F.erase w₀).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub_map
        have hw₀_F : w₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀, hw₀_nadj⟩
        rw [Finset.card_erase_of_mem hw₀_F] at hc1
        have hF_le : F.card ≤ m + 1 := hfar
        have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨w₀, hw₀_F⟩
        have hfar_eq : farCount H' ι' = F'.card := by
          dsimp only [farCount, F']
          congr 1
          ext x
          simp
        rw [hfar_eq]
        omega
      obtain ⟨hle_ind, _⟩ := ih hH'_tree hdiam' ι' hspine' hend' hfar'
      have hcard_eq : Fintype.card (V₁ ⊕ Fin (Fintype.card V₂)) = Fintype.card U := by
        have hc := Fintype.card_congr eH.toEquiv
        simp only [Fintype.card_sum, Fintype.card_fin] at hc ⊢
        exact hc.symm
      rw [hcard_eq] at hle_ind
      have hlt_total : laplacianRatio (broomGraph (Fintype.card U) d) < laplacianRatio H :=
        lt_of_le_of_lt hle_ind hlt_ratio
      exact ⟨hlt_total.le, fun heq ↦ absurd heq hlt_total.ne'⟩

end SpineAndBranchReduction

/-! ### Main Theorem (`Theorem 1.1`) -/

section MainTheorem

/-- **Theorem 1.1 (Lower bound)**: for every finite tree `T` on `n` vertices with diameter `≥ k`
(`2 ≤ k`),
`π(T) ≥ ((k + 1) * (n - k + 1) + (k - 2) * (n - k) - 1) / (2 ^ (k - 2) * (n - k + 1))`. -/
public theorem laplacianRatio_ge_thm1LowerBound {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k) (hdiam : k ≤ T.diam) :
    thm1LowerBound (Fintype.card W) k ≤ laplacianRatio T := by
  set d := T.diam
  have hd : 2 ≤ d := le_trans hk hdiam
  obtain ⟨_, _, _, hdn⟩ := exists_spine_of_isTree_diam hT rfl
  obtain ⟨hle_d, _⟩ := laplacianRatio_ge_broomGraph_of_diam_eq hT hd rfl
  obtain ⟨hle_k, _⟩ := laplacianRatio_broomGraph_le_of_le hk hdiam hdn
  rw [laplacianRatio_broomGraph hk (by omega)] at hle_k
  exact hle_k.trans hle_d

/-- **Theorem 1.1 (Equality characterization)**: for a finite tree `T` on `n` vertices with
diameter `≥ k` (`2 ≤ k`), equality
`π(T) = ((k + 1) * (n - k + 1) + (k - 2) * (n - k) - 1) / (2 ^ (k - 2) * (n - k + 1))`
holds if and only if `T` is isomorphic to the broom graph `B(n, k)`. -/
public theorem laplacianRatio_eq_thm1LowerBound_iff {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k) (hdiam : k ≤ T.diam) :
    laplacianRatio T = thm1LowerBound (Fintype.card W) k ↔
      Nonempty (T ≃g broomGraph (Fintype.card W) k) := by
  set d := T.diam
  have hd : 2 ≤ d := le_trans hk hdiam
  obtain ⟨_, _, _, hdn⟩ := exists_spine_of_isTree_diam hT rfl
  obtain ⟨hle_d, hiff_d⟩ := laplacianRatio_ge_broomGraph_of_diam_eq hT hd rfl
  obtain ⟨hle_k, hlt_k⟩ := laplacianRatio_broomGraph_le_of_le hk hdiam hdn
  rw [← laplacianRatio_broomGraph hk (by omega)]
  constructor
  · intro heq
    have hdk : d = k := by
      by_contra hne
      have hlt := hlt_k (Nat.lt_of_le_of_ne hdiam (Ne.symm hne))
      linarith
    have heq_d : laplacianRatio T = laplacianRatio (broomGraph (Fintype.card W) d) := by
      rw [heq, hdk]
    obtain ⟨e⟩ := hiff_d heq_d
    exact ⟨hdk ▸ e⟩
  · rintro ⟨e⟩
    exact Iso.laplacianRatio_eq e

end MainTheorem

end Papers.arxiv_2402_15669
