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

public import Papers.arxiv_2402_15669.LeafMerging

/-!
# General Tree Grafting Compression (Lemma 2.8 (iii))

Formalizes Lemma 2.8 (iii) of T. Wu, X. Dong, H.-J. Lai, and X. Zeng, *Solution to an open
problem on Laplacian ratio* (`arXiv:2402.15669v1`, CC BY 4.0):

* `laplacianRatio_graftTree_ge_attachLeaves`: for any two disjoint trees `H` and `T_r` with
  `u ∈ V(H)` and `v ∈ V(T_r)`, replacing the grafted tree `T_r` at `u` by `r = |V(T_r)|`
  pendant leaves attached to `u` does not increase the Laplacian ratio:
  `π(attachLeaves H u |V(T_r)|) ≤ π(graftTree H T_r u v)`.
* `laplacianRatio_graftTree_gt_attachLeaves`: strict inequality holds whenever `2 ≤ |V(T_r)|`
  and either `T_r` is not a star centered at `v` or `1 ≤ H.degree u`.

## Proof architecture

We induct on `|V(T_r)| * (|V(T_r)| + 1) + nonAdjCount T_r v`, where `nonAdjCount T_r v` counts
vertices `z ≠ v` not adjacent to `v`:
1. If `|V(T_r)| = 1`, `graftTreeIsoAttachLeavesOne` gives equality.
2. If `|V(T_r)| ≥ 2` and `nonAdjCount T_r v = 0`, `T_r` is a star centered at `v` and Lemma 2.8
   (ii) (`laplacianRatio_graftTree_star_ge_attachLeaves`,
   `laplacianRatio_graftTree_star_gt_attachLeaves`) applies directly.
3. If `nonAdjCount T_r v ≥ 1`, a shortest path from `v` to a non-neighbor `y` begins with an
   edge `v x` followed by `x w` (`w ≠ v`). Deleting `v x` splits `T_r` into subtrees `T_A`
   (containing `v`) and `T_B` (containing `x`, `w`, so `2 ≤ |V(T_B)| < |V(T_r)|`). Applying the
   induction hypothesis first to `(graftTree H T_A u v_A, T_B, .inr v_A, x_B)` (where
   `degree (.inr v_A) ≥ 1`, giving strict inequality `<`) and then to
   `(H, attachLeaves T_A v_A |V(T_B)|, u, .inl v_A)` (which preserves `|V(T_r)|` and strictly
   decreases `nonAdjCount`) yields strict inequality `<`.
-/

@[expose] public section

namespace Papers.arxiv_2402_15669

open SimpleGraph Finset Equiv

section Helpers

/-- Number of vertices `z ≠ v` in `G` that are not adjacent to `v`. -/
private def nonAdjCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter fun z : V ↦ z ≠ v ∧ ¬ G.Adj v z).card

private lemma nonAdjCount_le_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    nonAdjCount G v ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Every edge of a walk in `G.deleteEdges S` avoids `S`. -/
private lemma walkDeleteEdges_edges_notMem {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)} :
    ∀ {a b : V} (q : (G.deleteEdges S).Walk a b),
      ∀ e ∈ (q.map (Hom.ofLE (SimpleGraph.deleteEdges_le S))).edges, e ∉ S
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons h q, e, he => by
    rw [deleteEdges_adj] at h
    simp only [Walk.map_cons, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact h.2
    · exact walkDeleteEdges_edges_notMem q e he'

/-- Lift a walk avoiding edges in `S` to `G.deleteEdges S`. -/
private def walkOfEdgesNotMem {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)} :
    ∀ {a b : V} (p : G.Walk a b), (∀ e ∈ p.edges, e ∉ S) → (G.deleteEdges S).Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons h p, hp =>
    .cons (by rw [deleteEdges_adj]; exact ⟨h, hp _ List.mem_cons_self⟩)
      (walkOfEdgesNotMem p fun e he ↦ hp e (List.mem_cons_of_mem _ he))

/-- Lift a walk whose support is contained in `U` to `G.induce U`. -/
private def walkInduce {V : Type*} {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ U) (hb : b ∈ U),
      (∀ z ∈ p.support, z ∈ U) → (G.induce U).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, ha, hb, _ =>
    have h : (⟨_, ha⟩ : U) = ⟨_, hb⟩ := Subtype.ext rfl
    h ▸ .nil
  | _, _, .cons (v := y) h p, ha, hb, hp =>
    have hy : y ∈ U := hp y (by simp)
    .cons (show (G.induce U).Adj ⟨_, ha⟩ ⟨y, hy⟩ from h)
      (walkInduce p hy hb fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

/-- Associativity isomorphism between `attachLeaves (graftTree H T_A u v_A) (.inr v_A) m` and
`graftTree H (attachLeaves T_A v_A m) u (.inl v_A)`. -/
private def attachLeavesGraftTreeIso {V₁ VA : Type*} (H : SimpleGraph V₁)
    (T_A : SimpleGraph VA) (u : V₁) (v_A : VA) (m : ℕ) :
    attachLeaves (graftTree H T_A u v_A) (.inr v_A) m ≃g
      graftTree H (attachLeaves T_A v_A m) u (.inl v_A) where
  toEquiv := Equiv.sumAssoc V₁ VA (Fin m)
  map_rel_iff' := by
    rintro ((a₁ | b₁) | k₁) ((a₂ | b₂) | k₂) <;> simp

/-- If `nonAdjCount T₂ v = 0` on a tree `T₂`, then `T₂` is isomorphic to `starGraph (.inl ())`
with `v` mapped to `.inl ()`. -/
private noncomputable def isoStarOfNonAdjCountZero {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    {T₂ : SimpleGraph V₂} [DecidableRel T₂.Adj] (hT₂ : T₂.IsTree) (v : V₂)
    (hzero : nonAdjCount T₂ v = 0) :
    {e : T₂ ≃g starGraph (Sum.inl () : Unit ⊕ Fin (Fintype.card {z : V₂ // z ≠ v})) //
      e v = .inl ()} := by
  have hadj_v : ∀ z : V₂, z ≠ v → T₂.Adj v z := by
    intro z hzv
    by_contra hn
    have hmem : z ∈ Finset.univ.filter (fun w : V₂ ↦ w ≠ v ∧ ¬ T₂.Adj v w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzv, hn⟩
    have hpos : 0 < nonAdjCount T₂ v := Finset.card_pos.mpr ⟨z, hmem⟩
    omega
  have hno_edge : ∀ z₁ z₂ : V₂, z₁ ≠ v → z₂ ≠ v → ¬ T₂.Adj z₁ z₂ := by
    intro z₁ z₂ hz₁ hz₂ hadj
    have hne : z₁ ≠ z₂ := T₂.ne_of_adj hadj
    let c : T₂.Walk v v :=
      Walk.cons (hadj_v z₁ hz₁) (Walk.cons hadj (Walk.cons (hadj_v z₂ hz₂).symm Walk.nil))
    have hcyc : c.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨?_, ?_, ?_⟩
      · simp [Walk.isTrail_def, c, hz₁, hz₂, hne, hz₁.symm, hz₂.symm]
      · simp [c]
      · simp [c, hz₁, hz₂, hne]
    exact hT₂.isAcyclic c hcyc
  let m := Fintype.card {z : V₂ // z ≠ v}
  let eSub : {z : V₂ // z ≠ v} ≃ Fin m := Fintype.equivFin _
  let e : V₂ ≃ Unit ⊕ Fin m :=
    { toFun := fun z ↦ if hz : z = v then .inl () else .inr (eSub ⟨z, hz⟩)
      invFun := fun y ↦ match y with
        | .inl () => v
        | .inr i => (eSub.symm i).1
      left_inv := fun z ↦ by
        by_cases hz : z = v
        · simp [hz]
        · simp [hz]
      right_inv := fun y ↦ by
        rcases y with ⟨⟩ | i
        · simp
        · have hne : (eSub.symm i).1 ≠ v := (eSub.symm i).2
          simp [hne] }
  have hev : e v = .inl () := by simp [e]
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, hev⟩
  intro a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb; simp [e]
  · subst ha
    simp only [Equiv.coe_fn_mk, e, ↓reduceDIte, hb, starGraph_adj, ne_eq, reduceCtorEq,
      not_false_eq_true, or_false, and_self]
    exact iff_of_true trivial (hadj_v b hb)
  · subst hb
    simp only [Equiv.coe_fn_mk, e, ha, ↓reduceDIte, starGraph_adj, ne_eq, reduceCtorEq,
      not_false_eq_true, or_true, and_self]
    exact iff_of_true trivial (hadj_v a ha).symm
  · simp only [Equiv.coe_fn_mk, e, ha, hb, ↓reduceDIte, starGraph_adj, ne_eq, Sum.inr.injEq,
      reduceCtorEq, or_self, and_false]
    exact iff_of_false not_false (hno_edge a b ha hb)

/-- Component of `v` after deleting edge `s(v, x)` from `T₂`. -/
private def splitVA {V₂ : Type*} (T₂ : SimpleGraph V₂) (v x : V₂) : Set V₂ :=
  {z : V₂ | (T₂.deleteEdges {s(v, x)}).Reachable v z}

/-- Complement of `splitVA T₂ v x`. -/
private def splitVB {V₂ : Type*} (T₂ : SimpleGraph V₂) (v x : V₂) : Set V₂ :=
  {z : V₂ | ¬ (T₂.deleteEdges {s(v, x)}).Reachable v z}

private lemma mem_splitVA_self {V₂ : Type*} (T₂ : SimpleGraph V₂) (v x : V₂) :
    v ∈ splitVA T₂ v x :=
  Reachable.refl v

private lemma notMem_splitVA_of_isTree {V₂ : Type*} {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree)
    {v x : V₂} (hvx : T₂.Adj v x) :
    x ∉ splitVA T₂ v x := by
  classical
  intro hreach
  obtain ⟨q⟩ := hreach
  let r : T₂.Walk x v :=
    (q.bypass.map (Hom.ofLE (SimpleGraph.deleteEdges_le {s(v, x)}))).reverse
  have hr_path : r.IsPath := (q.bypass_isPath.map Function.injective_id).reverse
  have hedge : s(v, x) ∉ r.edges := by
    intro hmem
    have hmem' : s(v, x) ∈
        (q.bypass.map (Hom.ofLE (SimpleGraph.deleteEdges_le {s(v, x)}))).edges := by
      simpa [r] using hmem
    exact walkDeleteEdges_edges_notMem q.bypass s(v, x) hmem' rfl
  let c : T₂.Walk v v := Walk.cons hvx r
  have hcyc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp [c], ?_⟩
    · rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
      exact ⟨hedge, hr_path.isTrail.edges_nodup⟩
    · simpa [c] using hr_path.support_nodup
  exact hT₂.isAcyclic c hcyc

private lemma mem_splitVB_of_adj {V₂ : Type*} {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree)
    {v x w : V₂} (hvx : T₂.Adj v x) (hxw : T₂.Adj x w) (hwv : w ≠ v) :
    w ∈ splitVB T₂ v x := by
  have hxw' : (T₂.deleteEdges {s(v, x)}).Adj x w := by
    rw [deleteEdges_adj]
    refine ⟨hxw, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
    · exact T₂.ne_of_adj hvx rfl
    · exact hwv rfl
  exact fun hwA ↦ notMem_splitVA_of_isTree hT₂ hvx (hwA.trans hxw'.symm.reachable)

private lemma reachable_splitVB {V₂ : Type*} {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree)
    {v x z : V₂} (hvx : T₂.Adj v x) (hzB : z ∈ splitVB T₂ v x) :
    (T₂.deleteEdges {s(v, x)}).Reachable x z := by
  classical
  let p := (hT₂.connected v z).some.bypass
  have hp : p.IsPath := Walk.bypass_isPath _
  have hx_mem : x ∈ p.support := by
    by_contra hx_not_p
    have hnot_e : ∀ e ∈ p.edges, e ∉ ({s(v, x)} : Set (Sym2 V₂)) := by
      intro e he hmem
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      exact hx_not_p (Walk.snd_mem_support_of_mem_edges p he)
    exact hzB ⟨walkOfEdgesNotMem p hnot_e⟩
  let q := p.dropUntil x hx_mem
  have hnot_v_q : v ∉ q.support := by
    have hvx_ne : v ≠ x := T₂.ne_of_adj hvx
    set htake := p.takeUntil x hx_mem
    have hnodup : p.support.Nodup := hp.support_nodup
    rw [← Walk.take_spec p hx_mem, Walk.support_append] at hnodup
    have hv_take : v ∈ htake.support := Walk.start_mem_support htake
    have hdisj : v ∈ q.support.tail → False := List.disjoint_of_nodup_append hnodup hv_take
    cases hq : q with
    | nil =>
      intro hvq
      simp only [Walk.support_nil, List.mem_singleton] at hvq
      exact hvx_ne hvq
    | cons h1 r =>
      intro hvq
      rw [hq] at hdisj
      simp only [Walk.support_cons, List.mem_cons, hvx_ne, false_or] at hvq
      exact hdisj hvq
  have hnot_e_q : ∀ e ∈ q.edges, e ∉ ({s(v, x)} : Set (Sym2 V₂)) := by
    intro e he hmem
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    exact hnot_v_q (Walk.fst_mem_support_of_mem_edges q he)
  exact ⟨walkOfEdgesNotMem q hnot_e_q⟩

private lemma split_cross_edge {V₂ : Type*} {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree)
    {v x a b : V₂} (hvx : T₂.Adj v x) (haA : a ∈ splitVA T₂ v x) (hbB : b ∈ splitVB T₂ v x)
    (hadj : T₂.Adj a b) :
    a = v ∧ b = x := by
  by_cases he : s(a, b) = s(v, x)
  · rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd haA (notMem_splitVA_of_isTree hT₂ hvx)
  · have hadj' : (T₂.deleteEdges {s(v, x)}).Adj a b := by
      rw [deleteEdges_adj]
      exact ⟨hadj, he⟩
    exact absurd (haA.trans hadj'.reachable) hbB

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

private lemma isTree_induce_splitVA {V₂ : Type*} {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree)
    (v x : V₂) :
    (T₂.induce (splitVA T₂ v x)).IsTree := by
  classical
  refine ⟨?_, isAcyclic_induce hT₂.isAcyclic _⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, mem_splitVA_self T₂ v x⟩, ?_⟩
  rintro ⟨a, haA⟩
  let q := Classical.choice haA
  refine ⟨walkInduce (q.map (Hom.ofLE (SimpleGraph.deleteEdges_le {s(v, x)})))
    (mem_splitVA_self T₂ v x) haA fun z hz ↦ ?_⟩
  have hz' : z ∈ q.support := by simpa using hz
  exact ⟨q.takeUntil z hz'⟩

private lemma isTree_induce_splitVB {V₂ : Type*} {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree)
    {v x : V₂} (hvx : T₂.Adj v x) :
    (T₂.induce (splitVB T₂ v x)).IsTree := by
  classical
  have hxB : x ∈ splitVB T₂ v x := notMem_splitVA_of_isTree hT₂ hvx
  refine ⟨?_, isAcyclic_induce hT₂.isAcyclic _⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x, hxB⟩, ?_⟩
  rintro ⟨b, hbB⟩
  obtain ⟨q⟩ := reachable_splitVB hT₂ hvx hbB
  refine ⟨walkInduce (q.map (Hom.ofLE (SimpleGraph.deleteEdges_le {s(v, x)})))
    hxB hbB fun z hz hzv ↦ ?_⟩
  have hz' : z ∈ q.support := by simpa using hz
  exact hxB (hzv.trans (q.takeUntil z hz').reachable.symm)

/-- Grafting isomorphism decomposing `graftTree H T₂ u v` across edge `v x`. -/
private noncomputable def graftTreeSplitIso {V₁ V₂ : Type*} (H : SimpleGraph V₁)
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) {v x : V₂} (hvx : T₂.Adj v x) (u : V₁) :
    graftTree H T₂ u v ≃g
      graftTree (graftTree H (T₂.induce (splitVA T₂ v x)) u ⟨v, mem_splitVA_self T₂ v x⟩)
        (T₂.induce (splitVB T₂ v x)) (.inr ⟨v, mem_splitVA_self T₂ v x⟩)
        ⟨x, notMem_splitVA_of_isTree hT₂ hvx⟩ := by
  classical
  let VA := splitVA T₂ v x
  let VB := splitVB T₂ v x
  have hvA : v ∈ VA := mem_splitVA_self T₂ v x
  have hxB : x ∈ VB := notMem_splitVA_of_isTree hT₂ hvx
  let e : (V₁ ⊕ V₂) ≃ (V₁ ⊕ VA) ⊕ VB :=
    { toFun := fun s ↦ match s with
        | .inl a => .inl (.inl a)
        | .inr z => if hz : z ∈ VA then .inl (.inr ⟨z, hz⟩) else .inr ⟨z, hz⟩
      invFun := fun s ↦ match s with
        | .inl (.inl a) => .inl a
        | .inl (.inr z) => .inr z.1
        | .inr z => .inr z.1
      left_inv := fun s ↦ by
        rcases s with a | z
        · rfl
        · by_cases hz : z ∈ VA <;> simp [hz]
      right_inv := fun s ↦ by
        rcases s with (a | ⟨z, hz⟩) | ⟨z, hz⟩
        · rfl
        · simp [hz]
        · have hz' : z ∉ VA := hz
          simp [hz'] }
  refine { toEquiv := e, map_rel_iff' := ?_ }
  rintro (a₁ | z₁) (a₂ | z₂)
  · simp [e]
  · by_cases hz₂ : z₂ ∈ VA
    · simp [e, hz₂]
    · simp only [Equiv.coe_fn_mk, e, hz₂, ↓reduceDIte, graftTree_adj_inl_inr]
      refine ⟨fun h ↦ absurd h.1 Sum.inl_ne_inr, fun h ↦ absurd h.2 (fun h2 ↦ hz₂ (h2 ▸ hvA))⟩
  · by_cases hz₁ : z₁ ∈ VA
    · simp [e, hz₁]
    · simp only [Equiv.coe_fn_mk, e, hz₁, ↓reduceDIte, graftTree_adj_inr_inl]
      refine ⟨fun h ↦ absurd h.2 Sum.inl_ne_inr, fun h ↦ absurd h.1 (fun h1 ↦ hz₁ (h1 ▸ hvA))⟩
  · by_cases hz₁ : z₁ ∈ VA <;> by_cases hz₂ : z₂ ∈ VA
    · simp [e, hz₁, hz₂]
    · simp only [Equiv.coe_fn_mk, e, hz₁, hz₂, ↓reduceDIte, graftTree_adj_inr_inr,
        graftTree_adj_inl_inr, Sum.inr.injEq, Subtype.mk.injEq]
      refine ⟨by rintro ⟨rfl, h2⟩; cases h2; exact hvx, fun hadj ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := split_cross_edge hT₂ hvx hz₁ hz₂ hadj
      exact ⟨rfl, rfl⟩
    · simp only [Equiv.coe_fn_mk, e, hz₁, hz₂, ↓reduceDIte, graftTree_adj_inr_inr,
        graftTree_adj_inr_inl, Sum.inr.injEq, Subtype.mk.injEq]
      refine ⟨by rintro ⟨h1, rfl⟩; cases h1; exact hvx.symm, fun hadj ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := split_cross_edge hT₂ hvx hz₂ hz₁ (hadj : T₂.Adj z₁ z₂).symm
      exact ⟨rfl, rfl⟩
    · simp [e, hz₁, hz₂]

private lemma nonAdjCount_attachLeaves_splitVA_lt {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    {T₂ : SimpleGraph V₂} [DecidableRel T₂.Adj] (hT₂ : T₂.IsTree) {v x w : V₂}
    (hvx : T₂.Adj v x) (hxw : T₂.Adj x w) (hwv : w ≠ v)
    [DecidablePred (· ∈ splitVA T₂ v x)] [Fintype (splitVB T₂ v x)]
    [DecidableRel (attachLeaves (T₂.induce (splitVA T₂ v x))
      ⟨v, mem_splitVA_self T₂ v x⟩ (Fintype.card (splitVB T₂ v x))).Adj] :
    nonAdjCount (attachLeaves (T₂.induce (splitVA T₂ v x))
      ⟨v, mem_splitVA_self T₂ v x⟩ (Fintype.card (splitVB T₂ v x)))
      (.inl ⟨v, mem_splitVA_self T₂ v x⟩) < nonAdjCount T₂ v := by
  let VA := splitVA T₂ v x
  let VB := splitVB T₂ v x
  let vA : VA := ⟨v, mem_splitVA_self T₂ v x⟩
  have hwB : w ∈ VB := mem_splitVB_of_adj hT₂ hvx hxw hwv
  have hwx : w ≠ x := (T₂.ne_of_adj hxw).symm
  let S₁ := Finset.univ.filter fun z : VA ⊕ Fin (Fintype.card VB) ↦
    z ≠ .inl vA ∧ ¬ (attachLeaves (T₂.induce VA) vA (Fintype.card VB)).Adj (.inl vA) z
  let S₂ := Finset.univ.filter fun z : V₂ ↦ z ≠ v ∧ ¬ T₂.Adj v z
  let f : VA ⊕ Fin (Fintype.card VB) → V₂
    | .inl a => a.1
    | .inr _ => v
  have hmap : S₁.image f ⊂ S₂ := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨w, ?_, ?_⟩
      · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hwv, fun hvw ↦ ?_⟩
        have hadj' : (T₂.deleteEdges {s(v, x)}).Adj v w := by
          rw [deleteEdges_adj]
          refine ⟨hvw, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
          · exact hwx rfl
          · exact hwv rfl
        exact hwB hadj'.reachable
      · simp only [Finset.mem_image, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
          not_exists, not_and]
        rintro (a | k) _ hf
        · exact hwB (hf ▸ a.2)
        · exact hwv hf.symm
    · intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases y with a | k
      · simp only [f, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ hy.1 (congrArg Sum.inl (Subtype.ext h)), fun hadj ↦ hy.2 ?_⟩
        simpa using hadj
      · exfalso
        exact hy.2 (by simp)
  have hinj : Set.InjOn f S₁ := by
    rintro (a₁ | k₁) h₁ (a₂ | k₂) h₂ hf
    · exact congrArg Sum.inl (Subtype.ext hf)
    · simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₂
      exact absurd (by simp) h₂.2
    · simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁
      exact absurd (by simp) h₁.2
    · simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁
      exact absurd (by simp) h₁.2
  calc nonAdjCount (attachLeaves (T₂.induce VA) vA (Fintype.card VB)) (.inl vA)
      = S₁.card := rfl
    _ = (S₁.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ < S₂.card := Finset.card_lt_card hmap
    _ = nonAdjCount T₂ v := rfl

/-- Unified strong-induction step for Lemma 2.8 (iii) at a fixed universe `u`. -/
private theorem laplacianRatio_graftTree_ind.{u} :
    ∀ (N : ℕ) {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
      {H : SimpleGraph V₁} {T₂ : SimpleGraph V₂} [DecidableRel H.Adj] [DecidableRel T₂.Adj],
      H.IsTree → T₂.IsTree → ∀ (x₀ : V₁) (v : V₂),
      Fintype.card V₂ * (Fintype.card V₂ + 1) + nonAdjCount T₂ v ≤ N →
      laplacianRatio (attachLeaves H x₀ (Fintype.card V₂)) ≤ laplacianRatio (graftTree H T₂ x₀ v) ∧
        (2 ≤ Fintype.card V₂ → (1 ≤ H.degree x₀ ∨ 1 ≤ nonAdjCount T₂ v) →
          laplacianRatio (attachLeaves H x₀ (Fintype.card V₂)) <
            laplacianRatio (graftTree H T₂ x₀ v)) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V₁ V₂ _ _ _ H T₂ _ _ hH hT₂ x₀ v hmeas
    have hcard_pos : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨v⟩
    by_cases hcard1 : Fintype.card V₂ = 1
    · refine ⟨?_, fun h2 _ ↦ by omega⟩
      have : Subsingleton V₂ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have he := graftTreeIsoAttachLeavesOne H T₂ x₀ v
      rw [hcard1, Iso.laplacianRatio_eq he]
    · have hcard2 : 2 ≤ Fintype.card V₂ := by omega
      by_cases hzero : nonAdjCount T₂ v = 0
      · obtain ⟨e, hev⟩ := isoStarOfNonAdjCountZero hT₂ v hzero
        let m := Fintype.card {z : V₂ // z ≠ v}
        have hcard_eq : Fintype.card V₂ = m + 1 := by
          have hc := Fintype.card_subtype_compl (fun z : V₂ ↦ z = v)
          have h1 : Fintype.card {z : V₂ // z = v} = 1 := Fintype.card_unique
          change m = Fintype.card V₂ - Fintype.card {z : V₂ // z = v} at hc
          omega
        have hm : 1 ≤ m := by omega
        let eg : graftTree H T₂ x₀ v ≃g
            graftTree H (starGraph (Sum.inl () : Unit ⊕ Fin m)) x₀ (.inl ()) :=
          { toEquiv := Equiv.sumCongr (Equiv.refl V₁) e.toEquiv
            map_rel_iff' := by
              rintro (a₁ | b₁) (a₂ | b₂)
              · simp
              · simp [← hev, e.injective.eq_iff]
              · simp [← hev, e.injective.eq_iff]
              · simp only [Equiv.sumCongr_apply, Equiv.coe_refl, graftTree_adj_inr_inr]
                exact e.map_rel_iff' }
        rw [hcard_eq, Iso.laplacianRatio_eq eg]
        refine ⟨laplacianRatio_graftTree_star_ge_attachLeaves hH x₀ m, fun _ hcond ↦ ?_⟩
        rcases hcond with hdegu | hbad
        · exact laplacianRatio_graftTree_star_gt_attachLeaves hH (by convert hdegu) hm
        · omega
      · have hbad_pos : 1 ≤ nonAdjCount T₂ v := by omega
        obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hbad_pos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy_mem
        obtain ⟨hyv, hnadj⟩ := hy_mem
        let p := (hT₂.connected v y).some.bypass
        have hp : p.IsPath := Walk.bypass_isPath _
        have hex_edge : ∃ x w, T₂.Adj v x ∧ T₂.Adj x w ∧ w ≠ v := by
          cases hp_eq : p with
          | nil => exact absurd rfl hyv
          | cons hvx p₁ =>
            rename_i x
            cases hp₁_eq : p₁ with
            | nil =>
              subst hp₁_eq
              exact absurd hvx hnadj
            | cons hxw p₂ =>
              rename_i w
              rw [hp_eq, hp₁_eq] at hp
              have hwv : w ≠ v := by
                intro h
                subst h
                have hnodup := hp.support_nodup
                simp at hnodup
              exact ⟨x, w, hvx, hxw, hwv⟩
        obtain ⟨x, w, hvx, hxw, hwv⟩ := hex_edge
        let VA := splitVA T₂ v x
        let VB := splitVB T₂ v x
        let vA : VA := ⟨v, mem_splitVA_self T₂ v x⟩
        let xB : VB := ⟨x, notMem_splitVA_of_isTree hT₂ hvx⟩
        have hTreeA : (T₂.induce VA).IsTree := isTree_induce_splitVA hT₂ v x
        have hTreeB : (T₂.induce VB).IsTree := isTree_induce_splitVB hT₂ hvx
        have hcompl := Fintype.card_subtype_compl
          (fun z : V₂ ↦ (T₂.deleteEdges {s(v, x)}).Reachable v z)
        have hle := Fintype.card_subtype_le
          (fun z : V₂ ↦ (T₂.deleteEdges {s(v, x)}).Reachable v z)
        have hcard_sum : Fintype.card VA + Fintype.card VB = Fintype.card V₂ := by
          have h1 : Fintype.card VA =
              Fintype.card {z : V₂ // (T₂.deleteEdges {s(v, x)}).Reachable v z} := by
            congr 1; exact Subsingleton.elim _ _
          have h2 : Fintype.card VB =
              Fintype.card {z : V₂ // ¬ (T₂.deleteEdges {s(v, x)}).Reachable v z} := by
            congr 1; exact Subsingleton.elim _ _
          rw [h1, h2]
          omega
        have hwB : w ∈ VB := mem_splitVB_of_adj hT₂ hvx hxw hwv
        have hwx : w ≠ x := (T₂.ne_of_adj hxw).symm
        have htwo_B : 2 ≤ Fintype.card VB := by
          have hne : xB ≠ ⟨w, hwB⟩ := fun h ↦ hwx (congrArg Subtype.val h).symm
          exact Fintype.one_lt_card_iff.mpr ⟨xB, ⟨w, hwB⟩, hne⟩
        have hcard_A_pos : 1 ≤ Fintype.card VA := Fintype.card_pos_iff.mpr ⟨vA⟩
        have hcard_B_lt : Fintype.card VB < Fintype.card V₂ := by omega
        let H₁ := graftTree H (T₂.induce VA) x₀ vA
        have hH₁ : H₁.IsTree := isTree_graftTree hH hTreeA x₀ vA
        have hdeg_H₁ : 1 ≤ H₁.degree (.inr vA) := by
          have hd0 : H₁.degree (.inr vA) = (T₂.induce VA).degree vA + 1 := by
            convert degree_graftTree_inr_self H (T₂.induce VA) x₀ vA
          omega
        have hmeas_B :
            Fintype.card VB * (Fintype.card VB + 1) + nonAdjCount (T₂.induce VB) xB < N := by
          have h1 := nonAdjCount_le_card (T₂.induce VB) xB
          have h2 : Fintype.card VB * (Fintype.card VB + 1) + Fintype.card VB <
              Fintype.card V₂ * (Fintype.card V₂ + 1) + nonAdjCount T₂ v := by
            nlinarith
          omega
        have hstep_B :=
          (ih _ hmeas_B hH₁ hTreeB (.inr vA : V₁ ⊕ VA) xB (le_refl _)).2
            htwo_B (Or.inl (by convert hdeg_H₁))
        let T₂' := attachLeaves (T₂.induce VA) vA (Fintype.card VB)
        have hT₂' : T₂'.IsTree := isTree_attachLeaves hTreeA vA (Fintype.card VB)
        have hcard_T₂' : Fintype.card (VA ⊕ Fin (Fintype.card VB)) = Fintype.card V₂ := by
          rw [Fintype.card_sum, Fintype.card_fin, hcard_sum]
        have hbad_lt : nonAdjCount T₂' (.inl vA) < nonAdjCount T₂ v :=
          nonAdjCount_attachLeaves_splitVA_lt hT₂ hvx hxw hwv
        let M_A := Fintype.card (VA ⊕ Fin (Fintype.card VB)) *
          (Fintype.card (VA ⊕ Fin (Fintype.card VB)) + 1) + nonAdjCount T₂' (.inl vA)
        have hmeas_A : M_A < N := by
          dsimp only [M_A]
          rw [hcard_T₂']
          omega
        have hle_MA : Fintype.card (VA ⊕ Fin (Fintype.card VB)) *
            (Fintype.card (VA ⊕ Fin (Fintype.card VB)) + 1) + nonAdjCount T₂' (.inl vA) ≤ M_A :=
          le_rfl
        have hstep_A :=
          (ih M_A hmeas_A hH hT₂' x₀ (.inl vA) (by convert hle_MA)).1
        rw [hcard_T₂'] at hstep_A
        have hiso_top := graftTreeSplitIso H hT₂ hvx x₀
        have hiso_mid := attachLeavesGraftTreeIso H (T₂.induce VA) x₀ vA (Fintype.card VB)
        have hstrict :
            laplacianRatio (attachLeaves H x₀ (Fintype.card V₂)) <
              laplacianRatio (graftTree H T₂ x₀ v) := by
          calc laplacianRatio (attachLeaves H x₀ (Fintype.card V₂))
              ≤ laplacianRatio (graftTree H T₂' x₀ (.inl vA)) := hstep_A
            _ = laplacianRatio (attachLeaves H₁ (.inr vA) (Fintype.card VB)) :=
                (Iso.laplacianRatio_eq hiso_mid).symm
            _ < laplacianRatio (graftTree H₁ (T₂.induce VB) (.inr vA) xB) := hstep_B
            _ = laplacianRatio (graftTree H T₂ x₀ v) := (Iso.laplacianRatio_eq hiso_top).symm
        exact ⟨le_of_lt hstrict, fun _ _ ↦ hstrict⟩

/-- Universe-lifting isomorphism `G ≃g G.comap ULift.down`. -/
private def uliftGraphIso {V : Type*} (G : SimpleGraph V) :
    G.comap ULift.down ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

private lemma isTree_ulift {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) :
    (G.comap ULift.down).IsTree :=
  (uliftGraphIso G).isTree_iff.mpr hG

private def attachLeavesUliftIso {V : Type*} (G : SimpleGraph V) (u : V) (m : ℕ) :
    attachLeaves (G.comap ULift.down) (ULift.up u) m ≃g attachLeaves G u m where
  toEquiv := Equiv.sumCongr Equiv.ulift (Equiv.refl (Fin m))
  map_rel_iff' := by
    rintro (a₁ | k₁) (a₂ | k₂) <;> simp [ULift.ext_iff]

private def graftTreeUliftIso {V₁ V₂ : Type*} (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) :
    graftTree (H.comap ULift.down) (T₂.comap ULift.down) (ULift.up u) (ULift.up v) ≃g
      graftTree H T₂ u v where
  toEquiv := Equiv.sumCongr Equiv.ulift Equiv.ulift
  map_rel_iff' := by
    rintro (a₁ | b₁) (a₂ | b₂) <;> simp [ULift.ext_iff]

end Helpers

/-! ### Lemma 2.8 (iii): General Tree Grafting Compression -/

section TreeGraftingInequality

universe u₁ u₂

variable {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]

/-- Lemma 2.8 (iii) (`line 310`): for any two disjoint trees `H` and `T_r` with `u ∈ V(H)` and
`v ∈ V(T_r)`, replacing `T_r` by `r = |V(T_r)|` pendant leaves attached to `u` does not increase
the Laplacian ratio:
`π(attachLeaves H u |V(T_r)|) ≤ π(graftTree H T_r u v)`. -/
theorem laplacianRatio_graftTree_ge_attachLeaves {H : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hH : H.IsTree) (hT₂ : T₂.IsTree) (u : V₁) (v : V₂) :
    laplacianRatio (attachLeaves H u (Fintype.card V₂)) ≤ laplacianRatio (graftTree H T₂ u v) := by
  classical
  let H' : SimpleGraph (ULift.{u₂} V₁) := H.comap ULift.down
  let T₂' : SimpleGraph (ULift.{u₁} V₂) := T₂.comap ULift.down
  have h0 := (laplacianRatio_graftTree_ind.{max u₁ u₂} _ (H := H') (T₂ := T₂')
    (isTree_ulift hH) (isTree_ulift hT₂) (ULift.up u) (ULift.up v) (le_refl _)).1
  have hcard : Fintype.card (ULift.{u₁} V₂) = Fintype.card V₂ := Fintype.card_ulift V₂
  rw [hcard, Iso.laplacianRatio_eq (attachLeavesUliftIso H u (Fintype.card V₂)),
    Iso.laplacianRatio_eq (graftTreeUliftIso H T₂ u v)] at h0
  exact h0

/-- Strict form of Lemma 2.8 (iii): if `2 ≤ |V(T_r)|` and either `1 ≤ H.degree u` or `T_r` has
at least one vertex `z ≠ v` not adjacent to `v` (i.e., `T_r` is not a star centered at `v`), then
`π(attachLeaves H u |V(T_r)|) < π(graftTree H T_r u v)` strictly. -/
theorem laplacianRatio_graftTree_gt_attachLeaves {H : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    [DecidableRel H.Adj] (hH : H.IsTree) (hT₂ : T₂.IsTree) (hcard : 2 ≤ Fintype.card V₂)
    (u : V₁) (v : V₂) (hcond : 1 ≤ H.degree u ∨ ∃ z : V₂, z ≠ v ∧ ¬ T₂.Adj v z) :
    laplacianRatio (attachLeaves H u (Fintype.card V₂)) < laplacianRatio (graftTree H T₂ u v) := by
  classical
  let H' : SimpleGraph (ULift.{u₂} V₁) := H.comap ULift.down
  let T₂' : SimpleGraph (ULift.{u₁} V₂) := T₂.comap ULift.down
  have hcard' : Fintype.card (ULift.{u₁} V₂) = Fintype.card V₂ := Fintype.card_ulift V₂
  have hcond' : 1 ≤ H'.degree (ULift.up u) ∨ 1 ≤ nonAdjCount T₂' (ULift.up v) := by
    rcases hcond with hdegu | ⟨z, hzv, hnadj⟩
    · left
      have hd : H'.degree (ULift.up u) = H.degree u :=
        ((uliftGraphIso H).degree_eq (ULift.up u)).symm
      omega
    · right
      refine Finset.card_pos.mpr ⟨ULift.up z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · intro h; exact hzv (congrArg ULift.down h)
      · exact hnadj
  have h0 := (laplacianRatio_graftTree_ind.{max u₁ u₂} _ (H := H') (T₂ := T₂')
    (isTree_ulift hH) (isTree_ulift hT₂) (ULift.up u) (ULift.up v)
    (le_refl _)).2 (hcard'.symm ▸ hcard) hcond'
  rw [hcard', Iso.laplacianRatio_eq (attachLeavesUliftIso H u (Fintype.card V₂)),
    Iso.laplacianRatio_eq (graftTreeUliftIso H T₂ u v)] at h0
  exact h0

end TreeGraftingInequality

end Papers.arxiv_2402_15669
