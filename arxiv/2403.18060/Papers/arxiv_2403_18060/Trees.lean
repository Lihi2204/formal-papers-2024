module

/- Source paper attribution (adapted work):
   Adapted from: Elliot Krop, Aryan Mittal, and Michael C. Wigal,
   "The Cordiality Game and the Game Cordiality Number", arXiv:2403.18060 (v2),
   https://arxiv.org/abs/2403.18060v2 (DOI: 10.1007/s00373-024-02798-1).
   Copyright (c) 2024 Elliot Krop, Aryan Mittal, and Michael C. Wigal; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2403_18060.TreeCases
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Game Cordiality Upper Bound for Trees and Path-Extremality Conjecture

Formalization of Section 3 of Elliot Krop, Aryan Mittal, and Michael C. Wigal, *The Cordiality Game
and the Game Cordiality Number* (`arXiv:2403.18060v2`, pp. 5–10), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_18060.exists_iso_pathGraph_of_degree_le_two`: every finite tree of
  maximum degree at most `2` is isomorphic to `SimpleGraph.pathGraph (Fintype.card V)`.
- `Papers.arxiv_2403_18060.two_mul_gameCordialityNumber_le_of_isTree`,
  `Papers.arxiv_2403_18060.gameCordialityNumber_le_half_of_isTree`: Theorem 3.1
  proving $2 c_g(T) \le n$ and $c_g(T) \le n / 2$ for every finite tree $T$ on $n$ vertices.
- `Papers.arxiv_2403_18060.TreeGameCordialityLePathConjecture`,
  `Papers.arxiv_2403_18060.treeGameCordialityLePathConjecture_iff_forall`: Conjecture 3.2
  asserting $c_g(T) \le c_g(P_n)$ for every tree $T$ of order $n$.

## Source correspondence

- Theorem 3.1 (`\label{tree}`, Section 3, pp. 5–10): `exists_iso_pathGraph_of_degree_le_two`,
  `two_mul_gameCordialityNumber_le_of_isTree`, `gameCordialityNumber_le_half_of_isTree`.
- Conjecture 3.2 (Section 3, p. 10): `TreeGameCordialityLePathConjecture`,
  `treeGameCordialityLePathConjecture_iff_forall`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2403_18060

/-! ### 1. Path Graph Characterization of Bounded-Degree Trees -/

section PathTreeIso

private lemma isTree_pathGraph_add_one (n : ℕ) : (pathGraph (n + 1)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_pathGraph_add_one n, ?_⟩
  rw [Nat.card_coe_set_eq, ncard_edgeSet_pathGraph, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp

private def pathGraphRevIso (m : ℕ) : pathGraph m ≃g pathGraph m where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
    omega

private lemma pathGraph_walk_between {L : ℕ} (i j : Fin (L + 1)) (hij : i ≠ j) :
    ∃ p : (pathGraph (L + 1)).Walk i j, ∀ k : Fin (L + 1), k ∈ p.support →
      (i.1 ≤ k.1 ∧ k.1 ≤ j.1) ∨ (j.1 ≤ k.1 ∧ k.1 ≤ i.1) := by
  suffices ∀ d : ℕ, ∀ i j : Fin (L + 1), i ≠ j → Int.natAbs ((i.1 : ℤ) - j.1) = d →
      ∃ p : (pathGraph (L + 1)).Walk i j, ∀ k : Fin (L + 1), k ∈ p.support →
        (i.1 ≤ k.1 ∧ k.1 ≤ j.1) ∨ (j.1 ≤ k.1 ∧ k.1 ≤ i.1) from
    this _ i j hij rfl
  intro d
  induction d with
  | zero =>
    intro i j hij _
    exact (hij (Fin.ext (by omega))).elim
  | succ d ih =>
    intro i j hij hd
    by_cases hlt : i.1 < j.1
    · let i' : Fin (L + 1) := ⟨i.1 + 1, by omega⟩
      have hi' : i'.1 = i.1 + 1 := rfl
      have hadj : (pathGraph (L + 1)).Adj i i' := pathGraph_adj.mpr (Or.inl hi'.symm)
      by_cases heq' : i' = j
      · rw [← heq']
        refine ⟨Walk.cons hadj Walk.nil, fun k hk ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hk
        rcases hk with rfl | rfl <;> exact Or.inl (by omega)
      · obtain ⟨p', hp'⟩ := ih i' j heq' (by omega)
        refine ⟨Walk.cons hadj p', fun k hk ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hk
        rcases hk with rfl | hk'
        · exact Or.inl (by omega)
        · rcases hp' k hk' with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
    · let i' : Fin (L + 1) := ⟨i.1 - 1, by omega⟩
      have hi' : i'.1 = i.1 - 1 := rfl
      have hadj : (pathGraph (L + 1)).Adj i i' := pathGraph_adj.mpr (Or.inr (by omega))
      by_cases heq' : i' = j
      · rw [← heq']
        refine ⟨Walk.cons hadj Walk.nil, fun k hk ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hk
        rcases hk with rfl | rfl <;> exact Or.inr (by omega)
      · obtain ⟨p', hp'⟩ := ih i' j heq' (by omega)
        refine ⟨Walk.cons hadj p', fun k hk ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hk
        rcases hk with rfl | hk'
        · exact Or.inr (by omega)
        · rcases hp' k hk' with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)

private lemma walk_getVert_dist_le {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    {u v : W} (p : H.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    H.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba; simp
    · have h1 := ih (by omega) (by omega)
      have h2 : H.dist (p.getVert b) (p.getVert (b + 1)) = 1 :=
        dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
      have htri : H.dist (p.getVert a) (p.getVert (b + 1)) ≤
          H.dist (p.getVert a) (p.getVert b) + H.dist (p.getVert b) (p.getVert (b + 1)) :=
        hH.dist_triangle
      omega

private lemma walk_getVert_dist_eq {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    {u v : W} (p : H.Walk u v) (hlen : p.length = H.dist u v) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.length) :
    H.dist (p.getVert a) (p.getVert b) = b - a := by
  have h1 : H.dist u (p.getVert a) ≤ a := by
    simpa using walk_getVert_dist_le hH p (Nat.zero_le a) (hab.trans hb)
  have h2 := walk_getVert_dist_le hH p hab hb
  have h3 : H.dist (p.getVert b) v ≤ p.length - b := by
    simpa [Walk.getVert_length] using walk_getVert_dist_le hH p hb le_rfl
  have htri₁ : H.dist u v ≤ H.dist u (p.getVert b) + H.dist (p.getVert b) v := hH.dist_triangle
  have htri₂ : H.dist u (p.getVert b) ≤ H.dist u (p.getVert a) +
      H.dist (p.getVert a) (p.getVert b) := hH.dist_triangle
  omega

/-- Every finite tree of maximum degree at most `2` is isomorphic to `pathGraph (Fintype.card W)`.
-/
theorem exists_iso_pathGraph_of_degree_le_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : H.IsTree) (hdeg : ∀ x : W, (H.neighborSet x).ncard ≤ 2) :
    Nonempty (H ≃g pathGraph (Fintype.card W)) := by
  classical
  have huniv : (Finset.univ : Finset W).Nonempty :=
    Finset.univ_nonempty_iff.mpr hH.connected.nonempty
  obtain ⟨⟨a, b⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ ×ˢ Finset.univ)
    (fun p : W × W ↦ H.dist p.1 p.2) (huniv.product huniv)
  let L : ℕ := H.dist a b
  have hL_max : ∀ u v : W, H.dist u v ≤ L := fun u v ↦
    hmax (u, v) (Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ v⟩)
  let p : H.Walk a b := hH.uniquePath a b
  have hlen : p.length = L := hH.uniquePath_length_eq_dist a b
  have hdist_gv : ∀ i j : Fin (L + 1), i.1 ≤ j.1 →
      H.dist (p.getVert i.1) (p.getVert j.1) = j.1 - i.1 := fun i j hij ↦
    walk_getVert_dist_eq hH.connected p hlen hij (by omega)
  have hinj : Function.Injective (fun i : Fin (L + 1) ↦ p.getVert i.1) := by
    intro i j hij
    dsimp only at hij
    rcases le_total i.1 j.1 with hle | hle
    · have hd := hdist_gv i j hle; rw [hij, SimpleGraph.dist_self] at hd; exact Fin.ext (by omega)
    · have hd := hdist_gv j i hle; rw [hij, SimpleGraph.dist_self] at hd; exact Fin.ext (by omega)
  let f : pathGraph (L + 1) ↪g H :=
    { toEmbedding := ⟨fun i ↦ p.getVert i.1, hinj⟩
      map_rel_iff' := by
        intro i j
        dsimp only [Function.Embedding.coeFn_mk]
        rw [← dist_eq_one_iff_adj, pathGraph_adj]
        rcases le_total i.1 j.1 with hle | hle
        · rw [hdist_gv i j hle]; omega
        · rw [SimpleGraph.dist_comm, hdist_gv j i hle]; omega }
  have hf0 : f ⟨0, Nat.succ_pos L⟩ = a := p.getVert_zero
  have hfL : f ⟨L, Nat.lt_succ_self L⟩ = b := by
    change p.getVert L = b
    rw [← hlen, Walk.getVert_length]
  have hcard_range : (Set.range f).ncard = L + 1 := by
    rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle_card : L + 1 ≤ Fintype.card W := by
    rw [← hcard_range, ← Nat.card_eq_fintype_card, ← Set.ncard_univ W]
    exact Set.ncard_le_ncard (Set.subset_univ (Set.range f)) (Set.toFinite (Set.univ : Set W))
  have hcard_eq : L + 1 = Fintype.card W := by
    by_contra hne
    have hne_univ : Set.range f ≠ Set.univ := by
      intro hEq
      have := congrArg Set.ncard hEq
      rw [hcard_range, Set.ncard_univ, Nat.card_eq_fintype_card] at this
      omega
    let eR : pathGraph (L + 1) ≃g H.induce (Set.range f) :=
      { toEquiv := Equiv.ofInjective f f.injective
        map_rel_iff' := by intro i j; exact f.map_rel_iff }
    have hTreeR : (H.induce (Set.range f)).IsTree := (eR.isTree_iff).mp (isTree_pathGraph_add_one L)
    obtain ⟨z, hz, hTreeIns⟩ := hH.exists_insert_isTree_of_ne_univ hTreeR hne_univ
    obtain ⟨w⟩ := hTreeIns.connected ⟨z, Set.mem_insert z _⟩
      ⟨a, hf0 ▸ Set.mem_insert_of_mem z ⟨⟨0, Nat.succ_pos L⟩, rfl⟩⟩
    have hne_za : (⟨z, Set.mem_insert z _⟩ : ↥(insert z (Set.range f))) ≠
        ⟨a, hf0 ▸ Set.mem_insert_of_mem z ⟨⟨0, Nat.succ_pos L⟩, rfl⟩⟩ := fun hEq ↦
      hz ⟨⟨0, Nat.succ_pos L⟩, hf0.trans (congrArg Subtype.val hEq).symm⟩
    cases w with
    | nil => exact (hne_za rfl).elim
    | @cons _ y _ hadj _ =>
      have hy_ne : y.1 ≠ z := fun hEq : y.1 = z ↦ hadj.ne (Subtype.ext hEq.symm)
      rcases Set.mem_insert_iff.mp y.2 with hyz | ⟨i, hfi⟩
      · exact (hy_ne hyz).elim
      · have hzi : H.Adj z (f i) := by simpa [hfi] using hadj
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, Nat.succ_pos L⟩ := Fin.ext hi0
          rw [hi_eq, hf0] at hzi
          by_cases hL0 : L = 0
          · have hd1 : H.dist z a = 1 := dist_eq_one_iff_adj.mpr hzi
            have := hL_max z a
            omega
          · let jL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
            have hij : (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) ≠ jL := fun hEq ↦ by
              have := congrArg Fin.val hEq; simp only [jL] at this; omega
            obtain ⟨pw, _⟩ := pathGraph_walk_between ⟨0, Nat.succ_pos L⟩ jL hij
            let q : H.Walk a b := (pw.map f.toHom).copy hf0 hfL
            have hnot_edge : s(z, a) ∉ q.edges := by
              intro hmem
              have hz_supp : z ∈ q.support := Walk.fst_mem_support_of_mem_edges q hmem
              rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz_supp
              obtain ⟨k, -, hfk⟩ := hz_supp
              exact hz ⟨k, hfk⟩
            have hb_side : b ∈ H.bridgeReachSet a z := by
              rw [mem_bridgeReachSet, reachable_deleteEdges_iff_exists_walk]
              refine ⟨q, ?_⟩
              rwa [Sym2.eq_swap]
            have hdist := (hH.isBridge_of_adj hzi).dist_eq_add_one_add_of_adj hzi
              (H.self_mem_bridgeReachSet z a) hb_side
            have := hL_max z b
            dsimp [L] at this
            omega
        · by_cases hiL : i.1 = L
          · have hi_eq : i = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hiL
            rw [hi_eq, hfL] at hzi
            let j0 : Fin (L + 1) := ⟨0, Nat.succ_pos L⟩
            have hij : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ≠ j0 := fun hEq ↦ by
              have := congrArg Fin.val hEq; simp only [j0] at this; omega
            obtain ⟨pw, _⟩ := pathGraph_walk_between ⟨L, Nat.lt_succ_self L⟩ j0 hij
            let q : H.Walk b a := (pw.map f.toHom).copy hfL hf0
            have hnot_edge : s(z, b) ∉ q.edges := by
              intro hmem
              have hz_supp : z ∈ q.support := Walk.fst_mem_support_of_mem_edges q hmem
              rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz_supp
              obtain ⟨k, -, hfk⟩ := hz_supp
              exact hz ⟨k, hfk⟩
            have ha_side : a ∈ H.bridgeReachSet b z := by
              rw [mem_bridgeReachSet, reachable_deleteEdges_iff_exists_walk]
              refine ⟨q, ?_⟩
              rwa [Sym2.eq_swap]
            have hdist := (hH.isBridge_of_adj hzi).dist_eq_add_one_add_of_adj hzi
              (H.self_mem_bridgeReachSet z b) ha_side
            have := hL_max z a
            rw [H.dist_comm (u := b) (v := a)] at hdist
            dsimp [L] at this
            omega
          · let i₁ : Fin (L + 1) := ⟨i.1 - 1, by omega⟩
            let i₂ : Fin (L + 1) := ⟨i.1 + 1, by omega⟩
            have h1 : H.Adj (f i) (f i₁) :=
              f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inr (by simp only [i₁]; omega)))
            have h2 : H.Adj (f i) (f i₂) :=
              f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
            have h12 : f i₁ ≠ f i₂ := fun hEq ↦ by
              have := congrArg Fin.val (f.injective hEq); simp only [i₁, i₂] at this; omega
            have h1z : f i₁ ≠ z := fun hEq ↦ hz ⟨i₁, hEq⟩
            have h2z : f i₂ ≠ z := fun hEq ↦ hz ⟨i₂, hEq⟩
            have hsub : ({f i₁, f i₂, z} : Finset W) ⊆ H.neighborFinset (f i) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [mem_neighborFinset]
              rcases hx with rfl | rfl | rfl
              · exact h1
              · exact h2
              · exact hzi.symm
            have hcard3 : ({f i₁, f i₂, z} : Finset W).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [h12, h1z]),
                Finset.card_insert_of_notMem (by simp [h2z]), Finset.card_singleton]
            have hle3 : 3 ≤ (H.neighborSet (f i)).ncard := by
              rw [← coe_neighborFinset, Set.ncard_coe_finset, ← hcard3]
              exact Finset.card_le_card hsub
            have := hdeg (f i)
            omega
  have hbij : Function.Bijective (⇑f) :=
    (Fintype.bijective_iff_injective_and_card (⇑f)).mpr ⟨f.injective, by simp [hcard_eq]⟩
  let e₀ : pathGraph (L + 1) ≃g H :=
    { toEquiv := Equiv.ofBijective (⇑f) hbij
      map_rel_iff' := f.map_rel_iff }
  have e : pathGraph (Fintype.card W) ≃g H := hcard_eq ▸ e₀
  exact ⟨e.symm⟩

private lemma exists_iso_pathGraph_rooted {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : H.IsTree) (hdeg : ∀ x : W, (H.neighborSet x).ncard ≤ 2)
    (r : W) (hr : (H.neighborSet r).ncard ≤ 1) {m : ℕ} (hcard : Fintype.card W = m + 1) :
    ∃ e : H ≃g pathGraph (m + 1), e r = 0 := by
  classical
  obtain ⟨e₀⟩ := exists_iso_pathGraph_of_degree_le_two hH hdeg
  have he₀ : H ≃g pathGraph (m + 1) := hcard ▸ e₀
  by_cases h0 : (he₀ r).1 = 0
  · exact ⟨he₀, Fin.ext h0⟩
  · by_cases hm : (he₀ r).1 = m
    · refine ⟨he₀.trans (pathGraphRevIso (m + 1)), Fin.ext ?_⟩
      simp only [RelIso.trans_apply, pathGraphRevIso, RelIso.coe_fn_mk, Fin.revPerm_apply,
        Fin.val_rev, Fin.val_zero]
      omega
    · let j₁ : Fin (m + 1) := ⟨(he₀ r).1 - 1, by omega⟩
      let j₂ : Fin (m + 1) := ⟨(he₀ r).1 + 1, by omega⟩
      have h1 : H.Adj r (he₀.symm j₁) := by
        rw [← he₀.map_rel_iff, he₀.apply_symm_apply]
        exact pathGraph_adj.mpr (Or.inr (by simp only [j₁]; omega))
      have h2 : H.Adj r (he₀.symm j₂) := by
        rw [← he₀.map_rel_iff, he₀.apply_symm_apply]
        exact pathGraph_adj.mpr (Or.inl rfl)
      have h12 : he₀.symm j₁ ≠ he₀.symm j₂ := fun hEq ↦ by
        have := congrArg Fin.val (he₀.symm.injective hEq); simp only [j₁, j₂] at this; omega
      have hsub : ({he₀.symm j₁, he₀.symm j₂} : Finset W) ⊆ H.neighborFinset r := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact h1
        · exact h2
      have hle2 : 2 ≤ (H.neighborSet r).ncard := by
        rw [← coe_neighborFinset, Set.ncard_coe_finset]
        calc
          2 = ({he₀.symm j₁, he₀.symm j₂} : Finset W).card := (Finset.card_pair h12).symm
          _ ≤ (H.neighborFinset r).card := Finset.card_le_card hsub
      omega

end PathTreeIso

/-! ### 2. Bridge-Branch Attachment and Subtree Preservation -/

section BridgeBranchProps

variable {V : Type*} {T : SimpleGraph V}

private noncomputable def bridgeBranchFinset [Finite V] (T : SimpleGraph V) (y u : V) :
    Finset V :=
  @Set.toFinset V (T.bridgeReachSet y u)
    (@Subtype.fintype V _ (Classical.decPred _) (Fintype.ofFinite V))

private lemma mem_bridgeBranchFinset [Finite V] {y u w : V} :
    w ∈ bridgeBranchFinset T y u ↔ w ∈ T.bridgeReachSet y u :=
  @Set.mem_toFinset V (T.bridgeReachSet y u)
    (@Subtype.fintype V _ (Classical.decPred _) (Fintype.ofFinite V)) w

private lemma isBranchAt_bridgeBranchFinset [Finite V] (hT : T.IsTree) {u y : V} (huy : T.Adj u y) :
    IsBranchAt T u (bridgeBranchFinset T y u) := by
  have hbr : T.IsBridge s(u, y) := hT.isBridge_of_adj huy
  refine ⟨?_, ⟨y, mem_bridgeBranchFinset.mpr (T.self_mem_bridgeReachSet y u)⟩, ?_⟩
  · rw [mem_bridgeBranchFinset]
    exact hbr.notMem_bridgeReachSet_swap
  · intro a ha b hab hb
    rw [mem_bridgeBranchFinset] at ha hb
    by_contra hbu
    have hb_in : b ∈ ({u}ᶜ : Set V) := hbu
    rw [← hT.biUnion_bridgeReachSet_neighborSet u] at hb_in
    simp only [Set.mem_iUnion, mem_neighborSet] at hb_in
    obtain ⟨z, huz, hbz⟩ := hb_in
    have hzy : z ≠ y := fun hEq ↦ hb (hEq ▸ hbz)
    have hdist_ab : T.dist a b = T.dist a y + 2 + T.dist z b :=
      hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor huy huz hzy.symm ha hbz
    have hdist1 : T.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
    omega

private lemma disjoint_bridgeBranchFinset [Finite V] (hT : T.IsTree) {u y₁ y₂ : V}
    (h₁ : T.Adj u y₁) (h₂ : T.Adj u y₂) (hne : y₁ ≠ y₂) :
    Disjoint (bridgeBranchFinset T y₁ u) (bridgeBranchFinset T y₂ u) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_bridgeBranchFinset] at hw₁ hw₂
  have hd := hT.pairwise_disjoint_bridgeReachSet_neighborSet u
    (i := ⟨y₁, h₁⟩) (j := ⟨y₂, h₂⟩) (fun h ↦ hne (congrArg Subtype.val h))
  exact Set.disjoint_left.mp hd hw₁ hw₂

private lemma no_adj_between_bridgeBranchFinset [Finite V] (hT : T.IsTree) {u y₁ y₂ : V}
    (h₁ : T.Adj u y₁) (h₂ : T.Adj u y₂) (hne : y₁ ≠ y₂)
    {a b : V} (ha : a ∈ bridgeBranchFinset T y₁ u) (hb : b ∈ bridgeBranchFinset T y₂ u) :
    ¬ T.Adj a b := by
  intro hab
  rw [mem_bridgeBranchFinset] at ha hb
  have hd := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor h₁ h₂ hne ha hb
  have hd1 := dist_eq_one_iff_adj.mpr hab
  omega

private lemma sdiff_bridgeBranchFinset_eq [Fintype V] [DecidableEq V]
    (hT : T.IsTree) {u y : V} (huy : T.Adj u y) :
    ((Finset.univ \ bridgeBranchFinset T y u : Finset V) : Set V) =
      insert u (⋃ z ∈ T.neighborSet u \ {y}, T.bridgeReachSet z u) := by
  have hbr : T.IsBridge s(u, y) := hT.isBridge_of_adj huy
  ext w
  simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
    Finset.mem_coe, mem_bridgeBranchFinset, Set.mem_insert_iff, Set.mem_iUnion,
    mem_neighborSet, Set.mem_singleton_iff]
  constructor
  · intro hw
    by_cases hwu : w = u
    · exact Or.inl hwu
    · have hwc : w ∈ ({u}ᶜ : Set V) := hwu
      rw [← hT.biUnion_bridgeReachSet_neighborSet u] at hwc
      simp only [Set.mem_iUnion, mem_neighborSet] at hwc
      obtain ⟨z, huz, hwz⟩ := hwc
      exact Or.inr ⟨z, ⟨huz, fun hEq ↦ hw (hEq ▸ hwz)⟩, hwz⟩
  · rintro (rfl | ⟨z, ⟨huz, hzy⟩, hwz⟩)
    · exact hbr.notMem_bridgeReachSet_swap
    · have hd := hT.pairwise_disjoint_bridgeReachSet_neighborSet u
        (i := ⟨z, huz⟩) (j := ⟨y, huy⟩) (fun h ↦ hzy (congrArg Subtype.val h))
      exact Set.disjoint_left.mp hd hwz

private lemma isTree_induce_sdiff_bridgeBranchFinset [Fintype V] [DecidableEq V]
    (hT : T.IsTree) {u y : V} (huy : T.Adj u y) :
    (T.induce ((Finset.univ \ bridgeBranchFinset T y u : Finset V) : Set V)).IsTree := by
  rw [sdiff_bridgeBranchFinset_eq hT huy]
  exact hT.isTree_induce_union_bridgeReachSet u (T.neighborSet u \ {y}) Set.sdiff_subset

private lemma isBranchAt_union_two_bridgeBranchFinsets [Finite V] [DecidableEq V]
    (hT : T.IsTree) {u y₁ y₂ : V} (h₁ : T.Adj u y₁) (h₂ : T.Adj u y₂) :
    IsBranchAt T u (bridgeBranchFinset T y₁ u ∪ bridgeBranchFinset T y₂ u) := by
  obtain ⟨hu₁, hne₁, ha₁⟩ := isBranchAt_bridgeBranchFinset hT h₁
  obtain ⟨hu₂, _, ha₂⟩ := isBranchAt_bridgeBranchFinset hT h₂
  refine ⟨by simp [hu₁, hu₂], hne₁.mono Finset.subset_union_left, ?_⟩
  intro a ha w haw hw
  simp only [Finset.mem_union] at ha hw
  push Not at hw
  rcases ha with ha | ha
  · exact ha₁ a ha w haw hw.1
  · exact ha₂ a ha w haw hw.2

private lemma isTree_induce_sdiff_union_two_bridgeBranchFinsets [Fintype V] [DecidableEq V]
    (hT : T.IsTree) {u y₁ y₂ : V} (h₁ : T.Adj u y₁) (h₂ : T.Adj u y₂) :
    (T.induce ((Finset.univ \ (bridgeBranchFinset T y₁ u ∪ bridgeBranchFinset T y₂ u) :
      Finset V) : Set V)).IsTree := by
  have hbr₁ : T.IsBridge s(u, y₁) := hT.isBridge_of_adj h₁
  have hbr₂ : T.IsBridge s(u, y₂) := hT.isBridge_of_adj h₂
  have hEq : ((Finset.univ \ (bridgeBranchFinset T y₁ u ∪ bridgeBranchFinset T y₂ u) :
      Finset V) : Set V) =
      insert u (⋃ z ∈ T.neighborSet u \ {y₁, y₂}, T.bridgeReachSet z u) := by
    ext w
    simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
      Finset.mem_coe, Finset.mem_union, not_or, mem_bridgeBranchFinset, Set.mem_insert_iff,
      Set.mem_iUnion, mem_neighborSet, Set.mem_singleton_iff]
    constructor
    · intro ⟨hw₁, hw₂⟩
      by_cases hwu : w = u
      · exact Or.inl hwu
      · have hwc : w ∈ ({u}ᶜ : Set V) := hwu
        rw [← hT.biUnion_bridgeReachSet_neighborSet u] at hwc
        simp only [Set.mem_iUnion, mem_neighborSet] at hwc
        obtain ⟨z, huz, hwz⟩ := hwc
        exact Or.inr ⟨z, ⟨huz, fun hEq ↦ hw₁ (hEq ▸ hwz), fun hEq ↦ hw₂ (hEq ▸ hwz)⟩, hwz⟩
    · rintro (rfl | ⟨z, ⟨huz, hzy⟩, hwz⟩)
      · exact ⟨hbr₁.notMem_bridgeReachSet_swap, hbr₂.notMem_bridgeReachSet_swap⟩
      · push Not at hzy
        have hd₁ := hT.pairwise_disjoint_bridgeReachSet_neighborSet u
          (i := ⟨z, huz⟩) (j := ⟨y₁, h₁⟩) (fun h ↦ hzy.1 (congrArg Subtype.val h))
        have hd₂ := hT.pairwise_disjoint_bridgeReachSet_neighborSet u
          (i := ⟨z, huz⟩) (j := ⟨y₂, h₂⟩) (fun h ↦ hzy.2 (congrArg Subtype.val h))
        exact ⟨Set.disjoint_left.mp hd₁ hwz, Set.disjoint_left.mp hd₂ hwz⟩
  rw [hEq]
  exact hT.isTree_induce_union_bridgeReachSet u (T.neighborSet u \ {y₁, y₂}) Set.sdiff_subset

private lemma exists_iso_pathGraph_bridgeBranch [Finite V] [DecidableEq V]
    (hT : T.IsTree) {u y : V} (huy : T.Adj u y)
    (hdeg : ∀ w ∈ T.bridgeReachSet y u, (T.neighborSet w).ncard ≤ 2) :
    ∃ e : T.induce ((insert u (bridgeBranchFinset T y u) : Finset V) : Set V) ≃g
      pathGraph (#(bridgeBranchFinset T y u) + 1),
      e ⟨u, Finset.mem_insert_self u _⟩ = 0 := by
  classical
  let B := bridgeBranchFinset T y u
  let U : Set V := ((insert u B : Finset V) : Set V)
  have hU_eq : U = insert u (⋃ z ∈ ({y} : Set V), T.bridgeReachSet z u) := by
    ext w
    simp [U, B, mem_bridgeBranchFinset]
  have hTreeU : (T.induce U).IsTree := by
    rw [hU_eq]
    exact hT.isTree_induce_union_bridgeReachSet u {y} (Set.singleton_subset_iff.mpr huy)
  have huB : u ∉ B := (isBranchAt_bridgeBranchFinset hT huy).1
  have hcardU : Fintype.card ↥U = #B + 1 := by
    simp [U, Finset.card_insert_of_notMem huB]
  let r : ↥U := ⟨u, Finset.mem_insert_self u B⟩
  have hr_deg : ((T.induce U).neighborSet r).ncard ≤ 1 := by
    have hyU : y ∈ U := Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (mem_bridgeBranchFinset.mpr (T.self_mem_bridgeReachSet y u)))
    have hsub : (T.induce U).neighborSet r ⊆ {⟨y, hyU⟩} := by
      rintro ⟨w, hwU⟩ hwu
      rw [mem_neighborSet, induce_adj] at hwu
      rw [Set.mem_singleton_iff]
      apply Subtype.ext
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hwU) with rfl | hwB
      · exact (hwu.ne rfl).elim
      · rw [mem_bridgeBranchFinset] at hwB
        by_contra hwy
        have hd := hT.pairwise_disjoint_bridgeReachSet_neighborSet u
          (i := ⟨w, hwu⟩) (j := ⟨y, huy⟩) (fun h ↦ hwy (congrArg Subtype.val h : w = y))
        exact Set.disjoint_left.mp hd (T.self_mem_bridgeReachSet w u) hwB
    calc
      ((T.induce U).neighborSet r).ncard ≤ ({(⟨y, hyU⟩ : ↥U)} : Set ↥U).ncard :=
        Set.ncard_le_ncard hsub
      _ = 1 := Set.ncard_singleton _
  have hdegU : ∀ x : ↥U, ((T.induce U).neighborSet x).ncard ≤ 2 := by
    intro x
    by_cases hxr : x = r
    · subst hxr; omega
    · have hxB : x.1 ∈ T.bridgeReachSet y u := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with hxu | hxB
        · exact (hxr (Subtype.ext hxu)).elim
        · exact mem_bridgeBranchFinset.mp hxB
      have hle : ((T.induce U).neighborSet x).ncard ≤ (T.neighborSet x.1).ncard :=
        Set.ncard_le_ncard_of_injOn (f := fun z : ↥U ↦ z.1) (fun _ hz ↦ hz)
          (fun _ _ _ _ h ↦ Subtype.ext h)
      exact hle.trans (hdeg x.1 hxB)
  exact exists_iso_pathGraph_rooted hTreeU hdegU r hr_deg hcardU

private lemma isTree_induce_sdiff_of_isBranchAt_isTree [Fintype V] [DecidableEq V]
    (hT : T.IsTree) {v : V} {S : Finset V}
    (hBr : IsBranchAt T v S) (hSubTree : (T.induce ((insert v S : Finset V) : Set V)).IsTree) :
    (T.induce ((Finset.univ \ S : Finset V) : Set V)).IsTree := by
  classical
  obtain ⟨hvS, _, hAttach⟩ := hBr
  rw [isTree_iff_connected_and_card]
  have hconn : (T.induce ((Finset.univ \ S : Finset V) : Set V)).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    have hzS : z ∉ S := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hz)).2
    let q : T.Walk z v := hT.uniquePath z v
    have hq_path : q.IsPath := hT.uniquePath_isPath z v
    have hq_avoid : ∀ x ∈ q.support, x ∈ Finset.univ \ S := by
      suffices hwalk : ∀ {a b : V} (p : T.Walk a b), p.IsPath → a ∉ S → b = v →
          ∀ x ∈ p.support, x ∉ S by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hwalk q hq_path hzS rfl x hx⟩
      intro a b p
      induction p with
      | nil =>
        intro _ ha _ x hx
        rw [Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ ha
      | @cons a c b hac r ihr =>
        intro hp ha hb x hx
        rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ha
        · have hcS : c ∉ S := by
            intro hcS
            have hav : a = v := hAttach c hcS a hac.symm ha
            have hab_eq : a = b := hav.trans hb.symm
            exact (List.nodup_cons.mp hp.support_nodup).1 (hab_eq ▸ Walk.end_mem_support r)
          exact ihr hp.of_cons hcS hb x hx'
    exact ⟨(q.induce ((Finset.univ \ S : Finset V) : Set V)
      fun x hx ↦ Finset.mem_coe.mpr (hq_avoid x hx)).reverse⟩
  refine ⟨hconn, ?_⟩
  let E₁ : Finset (Sym2 V) :=
    T.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ insert v S
  let E₂ : Finset (Sym2 V) :=
    T.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Finset.univ \ S
  have hDisjE : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ a b =>
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    have hadj : T.Adj a b := mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1
    have ha1 := h1 a (Sym2.mem_mk_left a b)
    have hb1 := h1 b (Sym2.mem_mk_right a b)
    have ha2 := (Finset.mem_sdiff.mp (h2 a (Sym2.mem_mk_left a b))).2
    have hb2 := (Finset.mem_sdiff.mp (h2 b (Sym2.mem_mk_right a b))).2
    have hav : a = v := (Finset.mem_insert.mp ha1).resolve_right ha2
    have hbv : b = v := (Finset.mem_insert.mp hb1).resolve_right hb2
    exact hadj.ne (hav.trans hbv.symm)
  have hUnionE : E₁ ∪ E₂ = T.edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim And.left And.left, fun he ↦ ?_⟩
    have hadj : T.Adj a b := mem_edgeFinset.mp he
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · exact Or.inl ⟨he, Finset.mem_insert_of_mem haS, Finset.mem_insert_of_mem hbS⟩
      · have hbv := hAttach a haS b hadj hbS
        exact Or.inl ⟨he, Finset.mem_insert_of_mem haS, hbv ▸ Finset.mem_insert_self v S⟩
    · by_cases hbS : b ∈ S
      · have hav := hAttach b hbS a hadj.symm haS
        exact Or.inl ⟨he, hav ▸ Finset.mem_insert_self v S, Finset.mem_insert_of_mem hbS⟩
      · exact Or.inr ⟨he, haS, hbS⟩
  have hCardE₁ : #E₁ = #S := by
    have h1 := hSubTree.ncard_edgeSet_add_one
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem hvS] at h1
    have hE1_eq : (E₁ : Set (Sym2 V)) =
        Sym2.map Subtype.val '' (T.induce ((insert v S : Finset V) : Set V)).edgeSet := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [E₁, Finset.coe_filter, Set.mem_ofPred_eq, mem_edgeFinset, mem_edgeSet,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, Set.mem_image]
      constructor
      · rintro ⟨hadj, ha, hb⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hadj, rfl⟩
      · rintro ⟨e', he', hmap⟩
        induction e' using Sym2.ind with | _ x y =>
        change s(x.1, y.1) = s(a, b) at hmap
        rw [Sym2.eq_iff] at hmap
        rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he', x.2, y.2⟩
        · exact ⟨he'.symm, y.2, x.2⟩
    have hinj_map : Function.Injective
        (Sym2.map (Subtype.val : ↥((insert v S : Finset V) : Set V) → V)) :=
      Sym2.map.injective Subtype.val_injective
    rw [← Set.ncard_coe_finset, hE1_eq, Set.ncard_image_of_injective _ hinj_map]
    omega
  have hCardE₂ : #E₂ = (T.induce ((Finset.univ \ S : Finset V) : Set V)).edgeSet.ncard := by
    have hE2_eq : (E₂ : Set (Sym2 V)) =
        Sym2.map Subtype.val '' (T.induce ((Finset.univ \ S : Finset V) : Set V)).edgeSet := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [E₂, Finset.coe_filter, Set.mem_ofPred_eq, mem_edgeFinset, mem_edgeSet,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, Set.mem_image]
      constructor
      · rintro ⟨hadj, ha, hb⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hadj, rfl⟩
      · rintro ⟨e', he', hmap⟩
        induction e' using Sym2.ind with | _ x y =>
        change s(x.1, y.1) = s(a, b) at hmap
        rw [Sym2.eq_iff] at hmap
        rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he', x.2, y.2⟩
        · exact ⟨he'.symm, y.2, x.2⟩
    have hinj_map : Function.Injective
        (Sym2.map (Subtype.val : ↥((Finset.univ \ S : Finset V) : Set V) → V)) :=
      Sym2.map.injective Subtype.val_injective
    rw [← Set.ncard_coe_finset, hE2_eq, Set.ncard_image_of_injective _ hinj_map]
  have hT_edges := hT.ncard_edgeSet_add_one
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← hUnionE,
    Finset.card_union_of_disjoint hDisjE, hCardE₁, hCardE₂, Nat.card_eq_fintype_card] at hT_edges
  have hcard_sdiff : Nat.card ↥((Finset.univ \ S : Finset V) : Set V) = Fintype.card V - #S := by
    simp
  rw [Nat.card_coe_set_eq, hcard_sdiff]
  omega

end BridgeBranchProps

/-! ### 3. Gluing Rooted Path Branches into Cases 1–7 -/

section BranchGluing

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}

omit [Fintype V] in
private theorem twoBranchGlueIso {u : V} {B₁ B₂ : Finset V} {k₁ k₂ m : ℕ}
    (hu₁ : u ∉ B₁) (hu₂ : u ∉ B₂) (hDisj : Disjoint B₁ B₂)
    (hNoEdge : ∀ a ∈ B₁, ∀ b ∈ B₂, ¬ T.Adj a b)
    (e₁ : T.induce ((insert u B₁ : Finset V) : Set V) ≃g pathGraph (k₁ + 1))
    (he₁0 : e₁ ⟨u, Finset.mem_insert_self u B₁⟩ = 0)
    (e₂ : T.induce ((insert u B₂ : Finset V) : Set V) ≃g pathGraph (k₂ + 1))
    (he₂0 : e₂ ⟨u, Finset.mem_insert_self u B₂⟩ = 0)
    {H : SimpleGraph (Fin (m + 1))}
    (ι₁ : Fin (k₁ + 1) ↪ Fin (m + 1)) (ι₂ : Fin (k₂ + 1) ↪ Fin (m + 1))
    (hι₁0 : ι₁ 0 = 0) (hι₂0 : ι₂ 0 = 0)
    (hιDisj : ∀ i j, i ≠ 0 → j ≠ 0 → ι₁ i ≠ ι₂ j)
    (hιCov : ∀ z : Fin (m + 1), z = 0 ∨ (∃ i, i ≠ 0 ∧ ι₁ i = z) ∨ (∃ j, j ≠ 0 ∧ ι₂ j = z))
    (hιAdj₁ : ∀ i j, H.Adj (ι₁ i) (ι₁ j) ↔ (pathGraph (k₁ + 1)).Adj i j)
    (hιAdj₂ : ∀ i j, H.Adj (ι₂ i) (ι₂ j) ↔ (pathGraph (k₂ + 1)).Adj i j)
    (hιNoEdge : ∀ i j, i ≠ 0 → j ≠ 0 → ¬ H.Adj (ι₁ i) (ι₂ j)) :
    ∃ e : T.induce ((insert u (B₁ ∪ B₂) : Finset V) : Set V) ≃g H,
      e ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩ = 0 := by
  let U : Set V := ((insert u (B₁ ∪ B₂) : Finset V) : Set V)
  let U₁ : Set V := ((insert u B₁ : Finset V) : Set V)
  let U₂ : Set V := ((insert u B₂ : Finset V) : Set V)
  have h1_ne : ∀ w (hw : w ∈ U₁), w ≠ u → e₁ ⟨w, hw⟩ ≠ 0 := fun w hw hwu h0 ↦
    hwu (congrArg Subtype.val (e₁.injective (h0.trans he₁0.symm)))
  have h2_ne : ∀ w (hw : w ∈ U₂), w ≠ u → e₂ ⟨w, hw⟩ ≠ 0 := fun w hw hwu h0 ↦
    hwu (congrArg Subtype.val (e₂.injective (h0.trans he₂0.symm)))
  have h1_mem : ∀ i : Fin (k₁ + 1), (e₁.symm i).1 ∈ U := by
    intro i
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp (e₁.symm i).2) with h | h
    · rw [h]; exact Finset.mem_coe.mpr (Finset.mem_insert_self u _)
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have h2_mem : ∀ j : Fin (k₂ + 1), (e₂.symm j).1 ∈ U := by
    intro j
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp (e₂.symm j).2) with h | h
    · rw [h]; exact Finset.mem_coe.mpr (Finset.mem_insert_self u _)
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  let toF : ↥U → Fin (m + 1) := fun x ↦
    if hx1 : x.1 ∈ U₁ then ι₁ (e₁ ⟨x.1, hx1⟩)
    else ι₂ (e₂ ⟨x.1, by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with h | h
      · exact (hx1 (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self u B₁))).elim
      · rcases Finset.mem_union.mp h with h1 | h2
        · exact (hx1 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h1))).elim
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem h2)⟩)
  have htoF_u : toF ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩ = 0 := by
    have huU₁ : u ∈ U₁ := Finset.mem_coe.mpr (Finset.mem_insert_self u B₁)
    simp [toF, huU₁, he₁0, hι₁0]
  have htoF_1 : ∀ (w : V) (hw : w ∈ U₁) (hwU : w ∈ U), toF ⟨w, hwU⟩ = ι₁ (e₁ ⟨w, hw⟩) := by
    intro w hw hwU; simp [toF, hw]
  have htoF_2 : ∀ (w : V) (hw : w ∈ B₂) (hwU : w ∈ U),
      toF ⟨w, hwU⟩ = ι₂ (e₂ ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)⟩) := by
    intro w hw hwU
    have hnot1 : w ∉ U₁ := by
      simp only [U₁, Finset.mem_coe, Finset.mem_insert, not_or]
      exact ⟨fun h ↦ hu₂ (h ▸ hw), Finset.disjoint_right.mp hDisj hw⟩
    simp [toF, hnot1]
  have hinj : Function.Injective toF := by
    intro x y hxy
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with hxu | hx12
    · have hx : x = ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩ := Subtype.ext hxu
      rw [hx, htoF_u] at hxy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with hyu | hy12
      · exact hx.trans (Subtype.ext hyu.symm)
      · rcases Finset.mem_union.mp hy12 with hy1 | hy2
        · have hyU₁ : y.1 ∈ U₁ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy1)
          rw [htoF_1 y.1 hyU₁ y.2, ← hι₁0] at hxy
          exact ((h1_ne y.1 hyU₁ (fun h ↦ hu₁ (h ▸ hy1))) (ι₁.injective hxy.symm)).elim
        · rw [htoF_2 y.1 hy2 y.2, ← hι₂0] at hxy
          have hyU₂ : y.1 ∈ U₂ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy2)
          exact ((h2_ne y.1 hyU₂ (fun h ↦ hu₂ (h ▸ hy2))) (ι₂.injective hxy.symm)).elim
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · have hxU₁ : x.1 ∈ U₁ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx1)
        rw [htoF_1 x.1 hxU₁ x.2] at hxy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with hyu | hy12
        · have hy : y = ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩ := Subtype.ext hyu
          rw [hy, htoF_u, ← hι₁0] at hxy
          exact ((h1_ne x.1 hxU₁ (fun h ↦ hu₁ (h ▸ hx1))) (ι₁.injective hxy)).elim
        · rcases Finset.mem_union.mp hy12 with hy1 | hy2
          · have hyU₁ : y.1 ∈ U₁ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy1)
            rw [htoF_1 y.1 hyU₁ y.2] at hxy
            exact Subtype.ext
              (congrArg (Subtype.val : ↥U₁ → V) (e₁.injective (ι₁.injective hxy)))
          · rw [htoF_2 y.1 hy2 y.2] at hxy
            have hyU₂ : y.1 ∈ U₂ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy2)
            exact (hιDisj _ _ (h1_ne x.1 hxU₁ (fun h ↦ hu₁ (h ▸ hx1)))
              (h2_ne y.1 hyU₂ (fun h ↦ hu₂ (h ▸ hy2))) hxy).elim
      · rw [htoF_2 x.1 hx2 x.2] at hxy
        have hxU₂ : x.1 ∈ U₂ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx2)
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with hyu | hy12
        · have hy : y = ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩ := Subtype.ext hyu
          rw [hy, htoF_u, ← hι₂0] at hxy
          exact ((h2_ne x.1 hxU₂ (fun h ↦ hu₂ (h ▸ hx2))) (ι₂.injective hxy)).elim
        · rcases Finset.mem_union.mp hy12 with hy1 | hy2
          · have hyU₁ : y.1 ∈ U₁ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy1)
            rw [htoF_1 y.1 hyU₁ y.2] at hxy
            exact (hιDisj _ _ (h1_ne y.1 hyU₁ (fun h ↦ hu₁ (h ▸ hy1)))
              (h2_ne x.1 hxU₂ (fun h ↦ hu₂ (h ▸ hx2))) hxy.symm).elim
          · rw [htoF_2 y.1 hy2 y.2] at hxy
            have hyU₂ : y.1 ∈ U₂ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy2)
            exact Subtype.ext
              (congrArg (Subtype.val : ↥U₂ → V) (e₂.injective (ι₂.injective hxy)))
  have hsurj : Function.Surjective toF := by
    intro z
    rcases hιCov z with rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact ⟨⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩, htoF_u⟩
    · refine ⟨⟨(e₁.symm i).1, h1_mem i⟩, ?_⟩
      rw [htoF_1 (e₁.symm i).1 (e₁.symm i).2]; simp
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp (e₂.symm j).2) with h | h
      · refine ⟨⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩, ?_⟩
        have hj0 : j = 0 := by
          have hsub : e₂.symm j = ⟨u, Finset.mem_insert_self u B₂⟩ := Subtype.ext h
          rw [← e₂.apply_symm_apply j, hsub, he₂0]
        rw [htoF_u, hj0, hι₂0]
      · refine ⟨⟨(e₂.symm j).1, h2_mem j⟩, ?_⟩
        rw [htoF_2 (e₂.symm j).1 h]; simp
  have hbij : Function.Bijective toF := ⟨hinj, hsurj⟩
  refine ⟨{ toEquiv := Equiv.ofBijective toF hbij, map_rel_iff' := ?_ }, htoF_u⟩
  intro x y
  simp only [Equiv.ofBijective_apply]
  have h1_case : ∀ (a b : ↥U) (ha : a.1 ∈ U₁) (hb : b.1 ∈ U₁),
      H.Adj (toF a) (toF b) ↔ (T.induce U).Adj a b := by
    intro a b ha hb
    rw [htoF_1 a.1 ha a.2, htoF_1 b.1 hb b.2, hιAdj₁, e₁.map_rel_iff]; rfl
  have h2_case : ∀ (a b : ↥U) (ha : a.1 ∈ B₂) (hb : b.1 ∈ B₂),
      H.Adj (toF a) (toF b) ↔ (T.induce U).Adj a b := by
    intro a b ha hb
    rw [htoF_2 a.1 ha a.2, htoF_2 b.1 hb b.2, hιAdj₂, e₂.map_rel_iff]; rfl
  have hu2_case : ∀ (b : ↥U) (hb : b.1 ∈ B₂),
      H.Adj (toF ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩) (toF b) ↔
        (T.induce U).Adj ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩ b := by
    intro b hb
    rw [htoF_u, htoF_2 b.1 hb b.2, ← hι₂0, hιAdj₂, ← he₂0, e₂.map_rel_iff]; rfl
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with hxu | hx12
  · have hx : x = ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩ := Subtype.ext hxu
    rw [hx]
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with hyu | hy12
    · have hy : y = ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩ := Subtype.ext hyu
      rw [hy]; simp
    · rcases Finset.mem_union.mp hy12 with hy1 | hy2
      · exact h1_case _ y (Finset.mem_coe.mpr (Finset.mem_insert_self u B₁))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy1))
      · exact hu2_case y hy2
  · rcases Finset.mem_union.mp hx12 with hx1 | hx2
    · have hxU₁ : x.1 ∈ U₁ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx1)
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with hyu | hy12
      · have hy : y = ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩ := Subtype.ext hyu
        rw [hy]; exact h1_case x _ hxU₁ (Finset.mem_coe.mpr (Finset.mem_insert_self u B₁))
      · rcases Finset.mem_union.mp hy12 with hy1 | hy2
        · exact h1_case x y hxU₁ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy1))
        · rw [htoF_1 x.1 hxU₁ x.2, htoF_2 y.1 hy2 y.2]
          have hyU₂ : y.1 ∈ U₂ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy2)
          refine ⟨fun hH ↦ (hιNoEdge _ _ (h1_ne x.1 hxU₁ (fun h ↦ hu₁ (h ▸ hx1)))
            (h2_ne y.1 hyU₂ (fun h ↦ hu₂ (h ▸ hy2))) hH).elim,
            fun hT ↦ (hNoEdge x.1 hx1 y.1 hy2 hT).elim⟩
    · have hxU₂ : x.1 ∈ U₂ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx2)
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp y.2) with hyu | hy12
      · have hy : y = ⟨u, Finset.mem_insert_self u (B₁ ∪ B₂)⟩ := Subtype.ext hyu
        rw [hy, adj_comm, (T.induce U).adj_comm]; exact hu2_case x hx2
      · rcases Finset.mem_union.mp hy12 with hy1 | hy2
        · have hyU₁ : y.1 ∈ U₁ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy1)
          rw [htoF_2 x.1 hx2 x.2, htoF_1 y.1 hyU₁ y.2, adj_comm]
          refine ⟨fun hH ↦ (hιNoEdge _ _ (h1_ne y.1 hyU₁ (fun h ↦ hu₁ (h ▸ hy1)))
            (h2_ne x.1 hxU₂ (fun h ↦ hu₂ (h ▸ hx2))) hH).elim,
            fun hT ↦ (hNoEdge y.1 hy1 x.1 hx2 hT.symm).elim⟩
        · exact h2_case x y hx2 hy2

omit [Fintype V] in
private theorem prependLeafIso {y₃ u : V} {S₀ : Finset V} {m : ℕ}
    (hy₃S₀ : y₃ ∉ S₀) (huS₀ : u ∈ S₀) (huy₃ : T.Adj u y₃)
    (hNoOther : ∀ w ∈ S₀, w ≠ u → ¬ T.Adj y₃ w)
    {H : SimpleGraph (Fin (m + 2))}
    (e₀ : T.induce (S₀ : Set V) ≃g H.comap Fin.succ)
    (he₀u : e₀ ⟨u, huS₀⟩ = 0)
    (h01 : H.Adj 0 1) (h0NoOther : ∀ j : Fin (m + 1), j ≠ 0 → ¬ H.Adj 0 j.succ) :
    ∃ e : T.induce ((insert y₃ S₀ : Finset V) : Set V) ≃g H,
      e ⟨y₃, Finset.mem_insert_self y₃ S₀⟩ = 0 := by
  let U : Set V := ((insert y₃ S₀ : Finset V) : Set V)
  let toF : ↥U → Fin (m + 2) := fun x ↦
    if hx : x.1 = y₃ then 0
    else (e₀ ⟨x.1, (Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hx⟩).succ
  have htoF_y₃ : toF ⟨y₃, Finset.mem_insert_self y₃ S₀⟩ = 0 := by simp [toF]
  have htoF_S₀ : ∀ (w : V) (hw : w ∈ S₀) (hwU : w ∈ U),
      toF ⟨w, hwU⟩ = (e₀ ⟨w, hw⟩).succ := by
    intro w hw hwU
    have hwy : w ≠ y₃ := fun h ↦ hy₃S₀ (h ▸ hw)
    simp [toF, hwy]
  have hinj : Function.Injective toF := by
    intro x y hxy
    by_cases hxy₃ : x.1 = y₃
    · by_cases hyy₃ : y.1 = y₃
      · exact Subtype.ext (hxy₃.trans hyy₃.symm)
      · have hyS₀ : y.1 ∈ S₀ := (Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_left hyy₃
        have hx : x = ⟨y₃, Finset.mem_insert_self y₃ S₀⟩ := Subtype.ext hxy₃
        rw [hx, htoF_y₃, htoF_S₀ y.1 hyS₀ y.2] at hxy
        exact (Fin.succ_ne_zero _ hxy.symm).elim
    · by_cases hyy₃ : y.1 = y₃
      · have hxS₀ : x.1 ∈ S₀ := (Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxy₃
        have hy : y = ⟨y₃, Finset.mem_insert_self y₃ S₀⟩ := Subtype.ext hyy₃
        rw [hy, htoF_y₃, htoF_S₀ x.1 hxS₀ x.2] at hxy
        exact (Fin.succ_ne_zero _ hxy).elim
      · have hxS₀ : x.1 ∈ S₀ := (Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxy₃
        have hyS₀ : y.1 ∈ S₀ := (Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_left hyy₃
        rw [htoF_S₀ x.1 hxS₀ x.2, htoF_S₀ y.1 hyS₀ y.2] at hxy
        exact Subtype.ext
          (congrArg (Subtype.val : ↥S₀ → V) (e₀.injective (Fin.succ_injective _ hxy)))
  have hsurj : Function.Surjective toF := by
    intro z
    cases z using Fin.cases with
    | zero => exact ⟨⟨y₃, Finset.mem_insert_self y₃ S₀⟩, htoF_y₃⟩
    | succ j =>
      refine ⟨⟨(e₀.symm j).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (e₀.symm j).2)⟩, ?_⟩
      rw [htoF_S₀ (e₀.symm j).1 (e₀.symm j).2]; simp
  have hbij : Function.Bijective toF := ⟨hinj, hsurj⟩
  refine ⟨{ toEquiv := Equiv.ofBijective toF hbij, map_rel_iff' := ?_ }, htoF_y₃⟩
  intro x y
  simp only [Equiv.ofBijective_apply]
  by_cases hxy₃ : x.1 = y₃
  · have hx : x = ⟨y₃, Finset.mem_insert_self y₃ S₀⟩ := Subtype.ext hxy₃
    rw [hx, htoF_y₃]
    by_cases hyy₃ : y.1 = y₃
    · have hy : y = ⟨y₃, Finset.mem_insert_self y₃ S₀⟩ := Subtype.ext hyy₃
      rw [hy, htoF_y₃]; simp
    · have hyS₀ : y.1 ∈ S₀ := (Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_left hyy₃
      rw [htoF_S₀ y.1 hyS₀ y.2]
      by_cases hyu : y.1 = u
      · have hy : (⟨y.1, hyS₀⟩ : ↥S₀) = ⟨u, huS₀⟩ := Subtype.ext hyu
        rw [hy, he₀u]
        change H.Adj 0 (Fin.succ 0) ↔ T.Adj y₃ y.1
        rw [hyu]
        exact ⟨fun _ ↦ huy₃.symm, fun _ ↦ h01⟩
      · have hne0 : e₀ ⟨y.1, hyS₀⟩ ≠ 0 := fun h0 ↦
          hyu (congrArg Subtype.val (e₀.injective (h0.trans he₀u.symm)))
        exact ⟨fun hH ↦ (h0NoOther _ hne0 hH).elim, fun hT ↦ (hNoOther y.1 hyS₀ hyu hT).elim⟩
  · have hxS₀ : x.1 ∈ S₀ := (Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxy₃
    rw [htoF_S₀ x.1 hxS₀ x.2]
    by_cases hyy₃ : y.1 = y₃
    · have hy : y = ⟨y₃, Finset.mem_insert_self y₃ S₀⟩ := Subtype.ext hyy₃
      rw [hy, htoF_y₃, adj_comm, (T.induce U).adj_comm]
      by_cases hxu : x.1 = u
      · have hx : (⟨x.1, hxS₀⟩ : ↥S₀) = ⟨u, huS₀⟩ := Subtype.ext hxu
        rw [hx, he₀u]
        change H.Adj 0 (Fin.succ 0) ↔ T.Adj y₃ x.1
        rw [hxu]
        exact ⟨fun _ ↦ huy₃.symm, fun _ ↦ h01⟩
      · have hne0 : e₀ ⟨x.1, hxS₀⟩ ≠ 0 := fun h0 ↦
          hxu (congrArg Subtype.val (e₀.injective (h0.trans he₀u.symm)))
        exact ⟨fun hH ↦ (h0NoOther _ hne0 hH).elim, fun hT ↦ (hNoOther x.1 hxS₀ hxu hT).elim⟩
    · have hyS₀ : y.1 ∈ S₀ := (Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_left hyy₃
      rw [htoF_S₀ y.1 hyS₀ y.2]
      exact e₀.map_rel_iff

private theorem exists_even_branch_step_of_isTree (hT : T.IsTree)
    (hdeg3 : ∃ v : V, 3 ≤ (T.neighborSet v).ncard) :
    ∃ (S : Finset V), 2 ≤ #S ∧ Even #S ∧
      (T.induce ((Finset.univ \ S : Finset V) : Set V)).IsTree ∧
      gameCordialityNumber T ≤
        gameCordialityNumber (T.induce ((Finset.univ \ S : Finset V) : Set V)) + #S / 2 := by
  classical
  let H₃ : Finset V := Finset.univ.filter fun v : V ↦ 3 ≤ (T.neighborSet v).ncard
  have hH₃_ne : H₃.Nonempty := by
    obtain ⟨v, hv⟩ := hdeg3
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  obtain ⟨r, hrH₃⟩ := hH₃_ne
  obtain ⟨u, huH₃, hu_max⟩ := Finset.exists_max_image H₃ (T.dist r) ⟨r, hrH₃⟩
  have hu_deg : 3 ≤ (T.neighborFinset u).card := by
    have h := (Finset.mem_filter.mp huH₃).2
    rwa [← coe_neighborFinset, Set.ncard_coe_finset] at h
  let badNeighbors : Finset V := (T.neighborFinset u).filter fun y ↦
    ∃ z ∈ H₃, z ∈ bridgeBranchFinset T y u
  have hbad_le_one : #badNeighbors ≤ 1 := by
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    obtain ⟨hy₁N, z₁, hz₁H₃, hz₁B⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨hy₂N, z₂, hz₂H₃, hz₂B⟩ := Finset.mem_filter.mp hy₂
    have huy₁ : T.Adj u y₁ := (mem_neighborFinset T u y₁).mp hy₁N
    have huy₂ : T.Adj u y₂ := (mem_neighborFinset T u y₂).mp hy₂N
    rw [mem_bridgeBranchFinset] at hz₁B hz₂B
    by_cases hru : r = u
    · subst hru
      have hbr₁ : T.IsBridge s(r, y₁) := hT.isBridge_of_adj huy₁
      have hd := hbr₁.dist_eq_add_one_add_of_adj huy₁ (T.self_mem_bridgeReachSet r y₁) hz₁B
      have hle := hu_max z₁ hz₁H₃
      rw [SimpleGraph.dist_self] at hle
      omega
    · have hrc : r ∈ ({u}ᶜ : Set V) := hru
      rw [← hT.biUnion_bridgeReachSet_neighborSet u] at hrc
      simp only [Set.mem_iUnion, mem_neighborSet] at hrc
      obtain ⟨y₀, huy₀, hry₀⟩ := hrc
      have hbr₀ : T.IsBridge s(y₀, u) := hT.isBridge_of_adj huy₀.symm
      have hd_ru : T.dist r u = T.dist r y₀ + 1 := by
        have := hbr₀.dist_eq_add_one_add_of_adj huy₀.symm hry₀ (T.self_mem_bridgeReachSet u y₀)
        simpa using this
      by_cases hy₀₁ : y₀ = y₁
      · subst hy₀₁
        have hd_rz₂ :=
          hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor huy₀ huy₂ hne hry₀ hz₂B
        have hle := hu_max z₂ hz₂H₃
        omega
      · have hd_rz₁ :=
          hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor huy₀ huy₁ hy₀₁ hry₀ hz₁B
        have hle := hu_max z₁ hz₁H₃
        omega
  let goodNeighbors : Finset V := (T.neighborFinset u) \ badNeighbors
  have hgood_ge_two : 2 ≤ #goodNeighbors := by
    have hsub : badNeighbors ⊆ T.neighborFinset u := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  have hgood_deg2 : ∀ y ∈ goodNeighbors, ∀ w ∈ T.bridgeReachSet y u,
      (T.neighborSet w).ncard ≤ 2 := by
    intro y hy w hw
    by_contra hgt
    have hwH₃ : w ∈ H₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
    have hyN : y ∈ T.neighborFinset u := (Finset.mem_sdiff.mp hy).1
    have hyBad : y ∈ badNeighbors :=
      Finset.mem_filter.mpr ⟨hyN, w, hwH₃, mem_bridgeBranchFinset.mpr hw⟩
    exact (Finset.mem_sdiff.mp hy).2 hyBad
  by_cases hBig : ∃ y ∈ goodNeighbors, 4 ≤ #(bridgeBranchFinset T y u)
  · obtain ⟨y, hyG, hB4⟩ := hBig
    have huy : T.Adj u y := (mem_neighborFinset T u y).mp (Finset.mem_sdiff.mp hyG).1
    let B := bridgeBranchFinset T y u
    let k := #B
    have hk_ge : 4 ≤ k := hB4
    obtain ⟨e, he0⟩ := exists_iso_pathGraph_bridgeBranch hT huy (hgood_deg2 y hyG)
    let idx0 : Fin (k + 1) := ⟨k - 4, by omega⟩
    let idx1 : Fin (k + 1) := ⟨k - 3, by omega⟩
    let idx2 : Fin (k + 1) := ⟨k - 2, by omega⟩
    let idx3 : Fin (k + 1) := ⟨k - 1, by omega⟩
    let idx4 : Fin (k + 1) := ⟨k, by omega⟩
    let v : V := (e.symm idx0).1
    let w1 : V := (e.symm idx1).1
    let w2 : V := (e.symm idx2).1
    let w3 : V := (e.symm idx3).1
    let w4 : V := (e.symm idx4).1
    let S : Finset V := {w1, w2, w3, w4}
    have hidx_inj : ∀ i j : Fin (k + 1), i ≠ j → (e.symm i).1 ≠ (e.symm j).1 := fun i j hij hEq ↦
      hij (e.symm.injective (Subtype.ext hEq))
    have h12 : w1 ≠ w2 := hidx_inj idx1 idx2
      (by intro h; have := congrArg Fin.val h; simp only [idx1, idx2] at this; omega)
    have h13 : w1 ≠ w3 := hidx_inj idx1 idx3
      (by intro h; have := congrArg Fin.val h; simp only [idx1, idx3] at this; omega)
    have h14 : w1 ≠ w4 := hidx_inj idx1 idx4
      (by intro h; have := congrArg Fin.val h; simp only [idx1, idx4] at this; omega)
    have h23 : w2 ≠ w3 := hidx_inj idx2 idx3
      (by intro h; have := congrArg Fin.val h; simp only [idx2, idx3] at this; omega)
    have h24 : w2 ≠ w4 := hidx_inj idx2 idx4
      (by intro h; have := congrArg Fin.val h; simp only [idx2, idx4] at this; omega)
    have h34 : w3 ≠ w4 := hidx_inj idx3 idx4
      (by intro h; have := congrArg Fin.val h; simp only [idx3, idx4] at this; omega)
    have hCardS : #S = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
    have h01 : v ≠ w1 := hidx_inj idx0 idx1
      (by intro h; have := congrArg Fin.val h; simp only [idx0, idx1] at this; omega)
    have h02 : v ≠ w2 := hidx_inj idx0 idx2
      (by intro h; have := congrArg Fin.val h; simp only [idx0, idx2] at this; omega)
    have h03 : v ≠ w3 := hidx_inj idx0 idx3
      (by intro h; have := congrArg Fin.val h; simp only [idx0, idx3] at this; omega)
    have h04 : v ≠ w4 := hidx_inj idx0 idx4
      (by intro h; have := congrArg Fin.val h; simp only [idx0, idx4] at this; omega)
    have hvS : v ∉ S := by simp [S, h01, h02, h03, h04]
    have hS_sub_B : S ⊆ B := by
      intro x hx
      have hx_in : x ∈ insert u B := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Finset.mem_coe.mp (e.symm idx1).2
        · exact Finset.mem_coe.mp (e.symm idx2).2
        · exact Finset.mem_coe.mp (e.symm idx3).2
        · exact Finset.mem_coe.mp (e.symm idx4).2
      refine (Finset.mem_insert.mp hx_in).resolve_left fun hxu ↦ ?_
      have hu_idx : ∀ idx : Fin (k + 1), (e.symm idx).1 = u → idx = 0 := by
        intro idx hEq
        have hsub : e.symm idx = ⟨u, Finset.mem_insert_self u B⟩ := Subtype.ext hEq
        rw [← e.apply_symm_apply idx, hsub, he0]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have h0 := congrArg Fin.val (hu_idx idx1 hxu); change k - 3 = 0 at h0; omega
      · have h0 := congrArg Fin.val (hu_idx idx2 hxu); change k - 2 = 0 at h0; omega
      · have h0 := congrArg Fin.val (hu_idx idx3 hxu); change k - 1 = 0 at h0; omega
      · have h0 := congrArg Fin.val (hu_idx idx4 hxu); change k = 0 at h0; omega
    have hBrS : IsBranchAt T v S := by
      refine ⟨hvS, ⟨w1, by simp [S]⟩, ?_⟩
      intro a ha z haz hzS
      have haB : a ∈ B := hS_sub_B ha
      have hz_in : z ∈ insert u B := by
        by_cases hzB : z ∈ B
        · exact Finset.mem_insert_of_mem hzB
        · exact (isBranchAt_bridgeBranchFinset hT huy).2.2 a haB z haz hzB ▸
            Finset.mem_insert_self u B
      let ia : Fin (k + 1) := e ⟨a, Finset.mem_coe.mpr (Finset.mem_insert_of_mem haB)⟩
      let iz : Fin (k + 1) := e ⟨z, Finset.mem_coe.mpr hz_in⟩
      have hadj_p : (pathGraph (k + 1)).Adj ia iz := e.map_rel_iff.mpr haz
      have hia_ge : k - 3 ≤ ia.1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;>
          simp only [ia, w1, w2, w3, w4, e.apply_symm_apply, idx1, idx2, idx3, idx4] <;> omega
      have hiz_ne : iz ≠ idx1 ∧ iz ≠ idx2 ∧ iz ≠ idx3 ∧ iz ≠ idx4 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hEq <;> apply hzS <;>
          have hsub := congrArg (fun j : Fin (k + 1) ↦ (e.symm j).1) hEq <;>
          simp only [iz, e.symm_apply_apply] at hsub <;> simp [S, w1, w2, w3, w4, hsub]
      have hiz_eq : iz = idx0 := by
        rcases pathGraph_adj.mp hadj_p with h | h
        · have : iz.1 ≤ k := Nat.le_of_lt_succ iz.2
          have : iz.1 = k - 3 ∨ iz.1 = k - 2 ∨ iz.1 = k - 1 ∨ iz.1 = k := by omega
          rcases this with h1 | h2 | h3 | h4
          · exact (hiz_ne.1 (Fin.ext h1)).elim
          · exact (hiz_ne.2.1 (Fin.ext h2)).elim
          · exact (hiz_ne.2.2.1 (Fin.ext h3)).elim
          · exact (hiz_ne.2.2.2 (Fin.ext h4)).elim
        · have : iz.1 = k - 4 ∨ iz.1 = k - 3 ∨ iz.1 = k - 2 ∨ iz.1 = k - 1 := by omega
          rcases this with h0 | h1 | h2 | h3
          · exact Fin.ext h0
          · exact (hiz_ne.1 (Fin.ext h1)).elim
          · exact (hiz_ne.2.1 (Fin.ext h2)).elim
          · exact (hiz_ne.2.2.1 (Fin.ext h3)).elim
      simpa [iz, v] using congrArg (fun j : Fin (k + 1) ↦ (e.symm j).1) hiz_eq
    let ι : Fin 5 → Fin (k + 1) := ![idx0, idx1, idx2, idx3, idx4]
    let toF : ↥((insert v S : Finset V) : Set V) → Fin 5 := fun x ↦
      if x.1 = v then 0 else if x.1 = w1 then 1
      else if x.1 = w2 then 2 else if x.1 = w3 then 3 else 4
    let invF : Fin 5 → ↥((insert v S : Finset V) : Set V) := fun i ↦
      ⟨(e.symm (ι i)).1, by fin_cases i <;> simp [ι, S, v, w1, w2, w3, w4]⟩
    have htoF_ι : ∀ i : Fin 5, toF (invF i) = i := by
      intro i
      fin_cases i <;> simp [toF, invF, ι, v, w1, w2, w3, w4,
        h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm,
        h23.symm, h24.symm, h34.symm]
    have hLeft : Function.LeftInverse invF toF := by
      intro x
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with h | h
      · have hx : x = invF 0 := Subtype.ext h; rw [hx, htoF_ι 0]
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h
        · have hx : x = invF 1 := Subtype.ext h; rw [hx, htoF_ι 1]
        · have hx : x = invF 2 := Subtype.ext h; rw [hx, htoF_ι 2]
        · have hx : x = invF 3 := Subtype.ext h; rw [hx, htoF_ι 3]
        · have hx : x = invF 4 := Subtype.ext h; rw [hx, htoF_ι 4]
    let eCase1 : T.induce ((insert v S : Finset V) : Set V) ≃g branchCase1Graph :=
      { toFun := toF, invFun := invF, left_inv := hLeft, right_inv := htoF_ι
        map_rel_iff' := by
          intro a b
          obtain ⟨i, rfl⟩ := Function.LeftInverse.surjective hLeft a
          obtain ⟨j, rfl⟩ := Function.LeftInverse.surjective hLeft b
          dsimp only [Equiv.coe_fn_mk]
          rw [htoF_ι i, htoF_ι j, branchCase1Graph_def, pathGraph_adj]
          change (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ↔
            (T.induce ((insert u B : Finset V) : Set V)).Adj (e.symm (ι i)) (e.symm (ι j))
          rw [e.symm.map_rel_iff, pathGraph_adj]
          fin_cases i <;> fin_cases j <;>
            simp [ι, idx0, idx1, idx2, idx3, idx4] <;> omega }
    have heCase1_0 : eCase1 ⟨v, Finset.mem_insert_self v S⟩ = 0 := by simp [eCase1, toF]
    have hSubTree : (T.induce ((insert v S : Finset V) : Set V)).IsTree :=
      (eCase1.isTree_iff).mpr (isTree_pathGraph_add_one 4)
    exact ⟨S, by omega, ⟨2, by omega⟩,
      isTree_induce_sdiff_of_isBranchAt_isTree hT hBrS hSubTree,
      by simpa [hCardS] using
        (gameCordialityNumber_le_of_branch_case1 hBrS hCardS eCase1 heCase1_0)⟩
  · push Not at hBig
    have hSmall : ∀ y ∈ goodNeighbors, 1 ≤ #(bridgeBranchFinset T y u) ∧
        #(bridgeBranchFinset T y u) ≤ 3 := by
      intro y hyG
      have huy : T.Adj u y := (mem_neighborFinset T u y).mp (Finset.mem_sdiff.mp hyG).1
      have hne : (bridgeBranchFinset T y u).Nonempty :=
        (isBranchAt_bridgeBranchFinset hT huy).2.1
      have hlt4 := hBig y hyG
      exact ⟨Finset.card_pos.mpr hne, Nat.le_of_lt_succ hlt4⟩
    let G₁ := goodNeighbors.filter fun y ↦ #(bridgeBranchFinset T y u) = 1
    let G₂ := goodNeighbors.filter fun y ↦ #(bridgeBranchFinset T y u) = 2
    let G₃ := goodNeighbors.filter fun y ↦ #(bridgeBranchFinset T y u) = 3
    have hPart : goodNeighbors = G₁ ∪ G₂ ∪ G₃ := by
      ext y
      simp only [G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hy
        obtain ⟨h1, h3⟩ := hSmall y hy
        rcases Nat.lt_trichotomy #(bridgeBranchFinset T y u) 2 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hy, by omega⟩)
        · exact Or.inl (Or.inr ⟨hy, heq⟩)
        · exact Or.inr ⟨hy, by omega⟩
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
    have hSumCard : #goodNeighbors ≤ #G₁ + #G₂ + #G₃ := by
      rw [hPart]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hTwoBranch : ∀ {y₁ y₂ : V} (hy₁ : y₁ ∈ goodNeighbors) (hy₂ : y₂ ∈ goodNeighbors)
        (hne : y₁ ≠ y₂) {k₁ k₂ m : ℕ}
        (hk₁ : #(bridgeBranchFinset T y₁ u) = k₁) (hk₂ : #(bridgeBranchFinset T y₂ u) = k₂)
        {H : SimpleGraph (Fin (m + 1))}
        (ι₁ : Fin (k₁ + 1) ↪ Fin (m + 1)) (ι₂ : Fin (k₂ + 1) ↪ Fin (m + 1))
        (hι₁0 : ι₁ 0 = 0) (hι₂0 : ι₂ 0 = 0)
        (hιDisj : ∀ i j, i ≠ 0 → j ≠ 0 → ι₁ i ≠ ι₂ j)
        (hιCov : ∀ z : Fin (m + 1), z = 0 ∨ (∃ i, i ≠ 0 ∧ ι₁ i = z) ∨ (∃ j, j ≠ 0 ∧ ι₂ j = z))
        (hιAdj₁ : ∀ i j, H.Adj (ι₁ i) (ι₁ j) ↔ (pathGraph (k₁ + 1)).Adj i j)
        (hιAdj₂ : ∀ i j, H.Adj (ι₂ i) (ι₂ j) ↔ (pathGraph (k₂ + 1)).Adj i j)
        (hιNoEdge : ∀ i j, i ≠ 0 → j ≠ 0 → ¬ H.Adj (ι₁ i) (ι₂ j)),
        ∃ e : T.induce ((insert u (bridgeBranchFinset T y₁ u ∪
          bridgeBranchFinset T y₂ u) : Finset V) : Set V) ≃g H,
          e ⟨u, Finset.mem_insert_self u _⟩ = 0 := by
      intro y₁ y₂ hy₁ hy₂ hne k₁ k₂ m hk₁ hk₂ H ι₁ ι₂ hι₁0 hι₂0 hιDisj hιCov
        hιAdj₁ hιAdj₂ hιNoEdge
      have huy₁ : T.Adj u y₁ := (mem_neighborFinset T u y₁).mp (Finset.mem_sdiff.mp hy₁).1
      have huy₂ : T.Adj u y₂ := (mem_neighborFinset T u y₂).mp (Finset.mem_sdiff.mp hy₂).1
      obtain ⟨e₁, he₁0⟩ := exists_iso_pathGraph_bridgeBranch hT huy₁ (hgood_deg2 y₁ hy₁)
      obtain ⟨e₂, he₂0⟩ := exists_iso_pathGraph_bridgeBranch hT huy₂ (hgood_deg2 y₂ hy₂)
      subst hk₁; subst hk₂
      exact twoBranchGlueIso (isBranchAt_bridgeBranchFinset hT huy₁).1
        (isBranchAt_bridgeBranchFinset hT huy₂).1
        (disjoint_bridgeBranchFinset hT huy₁ huy₂ hne)
        (fun a ha b hb ↦ no_adj_between_bridgeBranchFinset hT huy₁ huy₂ hne ha hb)
        e₁ he₁0 e₂ he₂0 ι₁ ι₂ hι₁0 hι₂0 hιDisj hιCov hιAdj₁ hιAdj₂ hιNoEdge
    -- Subcase B1: `2 ≤ #G₁` -> Case 2 (`1 + 1 = 2`).
    by_cases hG₁_two : 2 ≤ #G₁
    · obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp hG₁_two
      obtain ⟨hy₁G, hk₁⟩ := Finset.mem_filter.mp hy₁
      obtain ⟨hy₂G, hk₂⟩ := Finset.mem_filter.mp hy₂
      have huy₁ : T.Adj u y₁ := (mem_neighborFinset T u y₁).mp (Finset.mem_sdiff.mp hy₁G).1
      have huy₂ : T.Adj u y₂ := (mem_neighborFinset T u y₂).mp (Finset.mem_sdiff.mp hy₂G).1
      let S := bridgeBranchFinset T y₁ u ∪ bridgeBranchFinset T y₂ u
      have hCardS : #S = 2 := by
        rw [Finset.card_union_of_disjoint (disjoint_bridgeBranchFinset hT huy₁ huy₂ hne), hk₁, hk₂]
      obtain ⟨e, he0⟩ := hTwoBranch hy₁G hy₂G hne hk₁ hk₂ (H := branchCase2Graph)
        ⟨![0, 1], by decide⟩ ⟨![0, 2], by decide⟩
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨S, by omega, ⟨1, by omega⟩,
        isTree_induce_sdiff_union_two_bridgeBranchFinsets hT huy₁ huy₂,
        by simpa [hCardS] using (gameCordialityNumber_le_of_branch_case2
          (isBranchAt_union_two_bridgeBranchFinsets hT huy₁ huy₂) hCardS e he0)⟩
    -- Subcase B2: `2 ≤ #G₂` -> Case 3 (`2 + 2 = 4`).
    · by_cases hG₂_two : 2 ≤ #G₂
      · obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp hG₂_two
        obtain ⟨hy₁G, hk₁⟩ := Finset.mem_filter.mp hy₁
        obtain ⟨hy₂G, hk₂⟩ := Finset.mem_filter.mp hy₂
        have huy₁ : T.Adj u y₁ := (mem_neighborFinset T u y₁).mp (Finset.mem_sdiff.mp hy₁G).1
        have huy₂ : T.Adj u y₂ := (mem_neighborFinset T u y₂).mp (Finset.mem_sdiff.mp hy₂G).1
        let S := bridgeBranchFinset T y₁ u ∪ bridgeBranchFinset T y₂ u
        have hCardS : #S = 4 := by
          rw [Finset.card_union_of_disjoint (disjoint_bridgeBranchFinset hT huy₁ huy₂ hne),
            hk₁, hk₂]
        obtain ⟨e, he0⟩ := hTwoBranch hy₁G hy₂G hne hk₁ hk₂ (H := branchCase3Graph)
          ⟨![0, 2, 1], by decide⟩ ⟨![0, 3, 4], by decide⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨S, by omega, ⟨2, by omega⟩,
          isTree_induce_sdiff_union_two_bridgeBranchFinsets hT huy₁ huy₂,
          by simpa [hCardS] using (gameCordialityNumber_le_of_branch_case3
            (isBranchAt_union_two_bridgeBranchFinsets hT huy₁ huy₂) hCardS e he0)⟩
      -- Subcase B3: `2 ≤ #G₃` -> Case 6 (`3 + 3 = 6`).
      · by_cases hG₃_two : 2 ≤ #G₃
        · obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp hG₃_two
          obtain ⟨hy₁G, hk₁⟩ := Finset.mem_filter.mp hy₁
          obtain ⟨hy₂G, hk₂⟩ := Finset.mem_filter.mp hy₂
          have huy₁ : T.Adj u y₁ := (mem_neighborFinset T u y₁).mp (Finset.mem_sdiff.mp hy₁G).1
          have huy₂ : T.Adj u y₂ := (mem_neighborFinset T u y₂).mp (Finset.mem_sdiff.mp hy₂G).1
          let S := bridgeBranchFinset T y₁ u ∪ bridgeBranchFinset T y₂ u
          have hCardS : #S = 6 := by
            rw [Finset.card_union_of_disjoint (disjoint_bridgeBranchFinset hT huy₁ huy₂ hne),
              hk₁, hk₂]
          obtain ⟨e, he0⟩ := hTwoBranch hy₁G hy₂G hne hk₁ hk₂ (H := branchCase6Graph)
            ⟨![0, 1, 2, 3], by decide⟩ ⟨![0, 4, 5, 6], by decide⟩
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          exact ⟨S, by omega, ⟨3, by omega⟩,
            isTree_induce_sdiff_union_two_bridgeBranchFinsets hT huy₁ huy₂,
            by simpa [hCardS] using (gameCordialityNumber_le_of_branch_case6
              (isBranchAt_union_two_bridgeBranchFinsets hT huy₁ huy₂) hCardS e he0)⟩
        -- Subcase B4: `1 ≤ #G₁ ∧ 1 ≤ #G₃` -> Case 5 (`1 + 3 = 4`).
        · by_cases hG₁₃ : 1 ≤ #G₁ ∧ 1 ≤ #G₃
          · obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp hG₁₃.1
            obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp hG₁₃.2
            obtain ⟨hy₁G, hk₁⟩ := Finset.mem_filter.mp hy₁
            obtain ⟨hy₂G, hk₂⟩ := Finset.mem_filter.mp hy₂
            have hne : y₁ ≠ y₂ := fun hEq ↦ by subst hEq; omega
            have huy₁ : T.Adj u y₁ := (mem_neighborFinset T u y₁).mp (Finset.mem_sdiff.mp hy₁G).1
            have huy₂ : T.Adj u y₂ := (mem_neighborFinset T u y₂).mp (Finset.mem_sdiff.mp hy₂G).1
            let S := bridgeBranchFinset T y₁ u ∪ bridgeBranchFinset T y₂ u
            have hCardS : #S = 4 := by
              rw [Finset.card_union_of_disjoint (disjoint_bridgeBranchFinset hT huy₁ huy₂ hne),
                hk₁, hk₂]
            obtain ⟨e, he0⟩ := hTwoBranch hy₁G hy₂G hne hk₁ hk₂ (H := branchCase5Graph)
              ⟨![0, 1], by decide⟩ ⟨![0, 2, 3, 4], by decide⟩
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact ⟨S, by omega, ⟨2, by omega⟩,
              isTree_induce_sdiff_union_two_bridgeBranchFinsets hT huy₁ huy₂,
              by simpa [hCardS] using (gameCordialityNumber_le_of_branch_case5
                (isBranchAt_union_two_bridgeBranchFinsets hT huy₁ huy₂) hCardS e he0)⟩
          -- Subcase B5: `#G₂ = 1`, `#G₁ + #G₃ = 1`, `deg(u) = 3` -> Case 4 or Case 7.
          · have hG₂_eq : #G₂ = 1 := by omega
            have hGood_eq : #goodNeighbors = 2 := by omega
            have hSubBad : badNeighbors ⊆ T.neighborFinset u := Finset.filter_subset _ _
            have hBad_eq : #badNeighbors = 1 := by
              have := Finset.card_sdiff_of_subset hSubBad
              dsimp [goodNeighbors] at hGood_eq
              omega
            obtain ⟨y₃, hy₃B⟩ := Finset.card_pos.mp (by omega : 0 < #badNeighbors)
            have hy₃N : y₃ ∈ T.neighborFinset u := hSubBad hy₃B
            have huy₃ : T.Adj u y₃ := (mem_neighborFinset T u y₃).mp hy₃N
            let B₃ := bridgeBranchFinset T y₃ u
            let S : Finset V := Finset.univ \ B₃
            have hS_eq : (S : Set V) = T.bridgeReachSet u y₃ := by
              rw [sdiff_bridgeBranchFinset_eq hT huy₃,
                hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff huy₃]
            have hBrS : IsBranchAt T y₃ S := by
              have hbr := isBranchAt_bridgeBranchFinset hT huy₃.symm
              have hS_eq_fin : S = bridgeBranchFinset T u y₃ := by
                ext w; rw [← Finset.mem_coe, hS_eq, mem_bridgeBranchFinset]
              rwa [hS_eq_fin]
            have hComplS : ((Finset.univ \ S : Finset V) : Set V) = T.bridgeReachSet y₃ u := by
              ext w; simp [S, B₃, mem_bridgeBranchFinset]
            have hTreeCompl : (T.induce ((Finset.univ \ S : Finset V) : Set V)).IsTree := by
              rw [hComplS]; exact hT.isTree_induce_bridgeReachSet y₃ u
            have hNoOther_y₃ : ∀ w ∈ S, w ≠ u → ¬ T.Adj y₃ w := by
              intro w hwS hwu hy₃w
              have hw_not_B₃ : w ∉ B₃ := (Finset.mem_sdiff.mp hwS).2
              have hw_in_B₃ : w ∈ B₃ := by
                dsimp only [B₃]
                rw [mem_bridgeBranchFinset]
                have hw_in : w ∈ ({u}ᶜ : Set V) := hwu
                rw [← hT.biUnion_bridgeReachSet_neighborSet u] at hw_in
                simp only [Set.mem_iUnion, mem_neighborSet] at hw_in
                obtain ⟨z, huz, hwz⟩ := hw_in
                have hzy₃ : z = y₃ := by
                  by_contra hne
                  have hd := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor
                    huy₃ huz (Ne.symm hne) (T.self_mem_bridgeReachSet y₃ u) hwz
                  have hd1 := dist_eq_one_iff_adj.mpr hy₃w
                  omega
                exact hzy₃ ▸ hwz
              exact hw_not_B₃ hw_in_B₃
            obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (by omega : 0 < #G₂)
            obtain ⟨hy₂G, hk₂⟩ := Finset.mem_filter.mp hy₂
            have hy₂N : y₂ ∈ T.neighborFinset u := (Finset.mem_sdiff.mp hy₂G).1
            have hy₂_ne_y₃ : y₂ ≠ y₃ := fun hEq ↦ (Finset.mem_sdiff.mp hy₂G).2 (hEq ▸ hy₃B)
            by_cases hG₁_one : #G₁ = 1
            · obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < #G₁)
              obtain ⟨hy₁G, hk₁⟩ := Finset.mem_filter.mp hy₁
              have hy₁N : y₁ ∈ T.neighborFinset u := (Finset.mem_sdiff.mp hy₁G).1
              have hy₁_ne_y₂ : y₁ ≠ y₂ := fun hEq ↦ by subst hEq; omega
              have hy₁_ne_y₃ : y₁ ≠ y₃ := fun hEq ↦ (Finset.mem_sdiff.mp hy₁G).2 (hEq ▸ hy₃B)
              have hN_eq : T.neighborFinset u = {y₁, y₂, y₃} := by
                refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                · intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption
                · have hdeg3_eq : #(T.neighborFinset u) = 3 := by
                    have := Finset.card_sdiff_of_subset hSubBad
                    dsimp [goodNeighbors] at hGood_eq
                    omega
                  rw [hdeg3_eq, Finset.card_insert_of_notMem (by simp [hy₁_ne_y₂, hy₁_ne_y₃]),
                    Finset.card_insert_of_notMem (by simp [hy₂_ne_y₃]), Finset.card_singleton]
              let S₀ := insert u (bridgeBranchFinset T y₁ u ∪ bridgeBranchFinset T y₂ u)
              have hS_decomp : S = S₀ := by
                ext w
                rw [← Finset.mem_coe, hS_eq,
                  hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff huy₃]
                simp only [S₀, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_sdiff,
                  mem_neighborSet, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_union,
                  mem_bridgeBranchFinset]
                constructor
                · rintro (rfl | ⟨z, ⟨huz, hzy₃⟩, hwz⟩)
                  · exact Or.inl rfl
                  · have hzN : z ∈ T.neighborFinset u := (mem_neighborFinset T u z).mpr huz
                    rw [hN_eq] at hzN
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
                    rcases hzN with rfl | rfl | rfl
                    · exact Or.inr (Or.inl hwz)
                    · exact Or.inr (Or.inr hwz)
                    · exact (hzy₃ rfl).elim
                · rintro (rfl | hw1 | hw2)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨y₁, ⟨(mem_neighborFinset T u y₁).mp hy₁N, hy₁_ne_y₃⟩, hw1⟩
                  · exact Or.inr ⟨y₂, ⟨(mem_neighborFinset T u y₂).mp hy₂N, hy₂_ne_y₃⟩, hw2⟩
              have huy₁ : T.Adj u y₁ := (mem_neighborFinset T u y₁).mp hy₁N
              have huy₂ : T.Adj u y₂ := (mem_neighborFinset T u y₂).mp hy₂N
              have hCardS : #S = 4 := by
                rw [hS_decomp, Finset.card_insert_of_notMem
                  (isBranchAt_union_two_bridgeBranchFinsets hT huy₁ huy₂).1,
                  Finset.card_union_of_disjoint
                    (disjoint_bridgeBranchFinset hT huy₁ huy₂ hy₁_ne_y₂),
                  hk₁, hk₂]
              obtain ⟨e₀, he₀u⟩ := hTwoBranch hy₁G hy₂G hy₁_ne_y₂ hk₁ hk₂
                (H := branchCase4Graph.comap Fin.succ)
                ⟨![0, 3], by decide⟩ ⟨![0, 1, 2], by decide⟩
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              have hy₃S₀ : y₃ ∉ S₀ := hS_decomp ▸ hBrS.1
              have hNoOther₀ : ∀ w ∈ S₀, w ≠ u → ¬ T.Adj y₃ w := hS_decomp ▸ hNoOther_y₃
              obtain ⟨e4, he4_0⟩ := prependLeafIso hy₃S₀ (Finset.mem_insert_self u _)
                huy₃ hNoOther₀ e₀ he₀u (by decide) (by decide)
              obtain ⟨e4', he4'_0⟩ :
                  ∃ e : T.induce ((insert y₃ S : Finset V) : Set V) ≃g branchCase4Graph,
                    e ⟨y₃, Finset.mem_insert_self y₃ S⟩ = 0 := by
                rw [hS_decomp]; exact ⟨e4, he4_0⟩
              exact ⟨S, by omega, ⟨2, by omega⟩, hTreeCompl,
                by simpa [hCardS] using (gameCordialityNumber_le_of_branch_case4
                  hBrS hCardS e4' he4'_0)⟩
            · obtain ⟨y₃', hy₃'⟩ := Finset.card_pos.mp (show 0 < #G₃ by omega)
              obtain ⟨hy₃'G, hk₃'⟩ := Finset.mem_filter.mp hy₃'
              have hy₃'N : y₃' ∈ T.neighborFinset u := (Finset.mem_sdiff.mp hy₃'G).1
              have hy₂_ne_y₃' : y₂ ≠ y₃' := fun hEq ↦ by subst hEq; omega
              have hy₃'_ne_y₃ : y₃' ≠ y₃ := fun hEq ↦ (Finset.mem_sdiff.mp hy₃'G).2 (hEq ▸ hy₃B)
              have hN_eq : T.neighborFinset u = {y₂, y₃', y₃} := by
                refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                · intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption
                · have hdeg3_eq : #(T.neighborFinset u) = 3 := by
                    have := Finset.card_sdiff_of_subset hSubBad
                    dsimp [goodNeighbors] at hGood_eq
                    omega
                  rw [hdeg3_eq, Finset.card_insert_of_notMem (by simp [hy₂_ne_y₃', hy₂_ne_y₃]),
                    Finset.card_insert_of_notMem (by simp [hy₃'_ne_y₃]), Finset.card_singleton]
              let S₀ := insert u (bridgeBranchFinset T y₂ u ∪ bridgeBranchFinset T y₃' u)
              have hS_decomp : S = S₀ := by
                ext w
                rw [← Finset.mem_coe, hS_eq,
                  hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff huy₃]
                simp only [S₀, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_sdiff,
                  mem_neighborSet, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_union,
                  mem_bridgeBranchFinset]
                constructor
                · rintro (rfl | ⟨z, ⟨huz, hzy₃⟩, hwz⟩)
                  · exact Or.inl rfl
                  · have hzN : z ∈ T.neighborFinset u := (mem_neighborFinset T u z).mpr huz
                    rw [hN_eq] at hzN
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
                    rcases hzN with rfl | rfl | rfl
                    · exact Or.inr (Or.inl hwz)
                    · exact Or.inr (Or.inr hwz)
                    · exact (hzy₃ rfl).elim
                · rintro (rfl | hw2 | hw3)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨y₂, ⟨(mem_neighborFinset T u y₂).mp hy₂N, hy₂_ne_y₃⟩, hw2⟩
                  · exact Or.inr ⟨y₃', ⟨(mem_neighborFinset T u y₃').mp hy₃'N, hy₃'_ne_y₃⟩, hw3⟩
              have huy₂ : T.Adj u y₂ := (mem_neighborFinset T u y₂).mp hy₂N
              have huy₃' : T.Adj u y₃' := (mem_neighborFinset T u y₃').mp hy₃'N
              have hCardS : #S = 6 := by
                rw [hS_decomp, Finset.card_insert_of_notMem
                  (isBranchAt_union_two_bridgeBranchFinsets hT huy₂ huy₃').1,
                  Finset.card_union_of_disjoint
                    (disjoint_bridgeBranchFinset hT huy₂ huy₃' hy₂_ne_y₃'),
                  hk₂, hk₃']
              obtain ⟨e₀, he₀u⟩ := hTwoBranch hy₂G hy₃'G hy₂_ne_y₃' hk₂ hk₃'
                (H := branchCase7Graph.comap Fin.succ)
                ⟨![0, 1, 2], by decide⟩ ⟨![0, 3, 4, 5], by decide⟩
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              have hy₃S₀ : y₃ ∉ S₀ := hS_decomp ▸ hBrS.1
              have hNoOther₀ : ∀ w ∈ S₀, w ≠ u → ¬ T.Adj y₃ w := hS_decomp ▸ hNoOther_y₃
              obtain ⟨e7, he7_0⟩ := prependLeafIso hy₃S₀ (Finset.mem_insert_self u _)
                huy₃ hNoOther₀ e₀ he₀u (by decide) (by decide)
              obtain ⟨e7', he7'_0⟩ :
                  ∃ e : T.induce ((insert y₃ S : Finset V) : Set V) ≃g branchCase7Graph,
                    e ⟨y₃, Finset.mem_insert_self y₃ S⟩ = 0 := by
                rw [hS_decomp]; exact ⟨e7, he7_0⟩
              exact ⟨S, by omega, ⟨3, by omega⟩, hTreeCompl,
                by simpa [hCardS] using (gameCordialityNumber_le_of_branch_case7
                  hBrS hCardS e7' he7'_0)⟩

end BranchGluing

/-! ### 4. Main Tree Bound (Theorem 3.1) and Path-Extremality Conjecture (Conjecture 3.2) -/

section TreeTheorem

/-- **Theorem 3.1** (`\label{tree}`, Section 3, pp. 5–10 of `arXiv:2403.18060v2`), integer form:
for any finite tree `T` on `n` vertices, `2 * c_g(T) ≤ n`. -/
theorem two_mul_gameCordialityNumber_le_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    2 * gameCordialityNumber T ≤ Fintype.card V := by
  suffices ∀ (n : ℕ) {W : Type _} [Fintype W] (G : SimpleGraph W),
      Fintype.card W = n → G.IsTree → 2 * gameCordialityNumber G ≤ n from
    this (Fintype.card V) T rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ G hCard hG
    classical
    by_cases hDeg : ∀ v : W, (G.neighborSet v).ncard ≤ 2
    · obtain ⟨e⟩ := exists_iso_pathGraph_of_degree_le_two hG hDeg
      rw [iso_gameCordialityNumber_eq e, hCard]
      exact two_mul_gameCordialityNumber_pathGraph_le n
    · push Not at hDeg
      obtain ⟨S, hS2, ⟨m, hm⟩, hTreeRest, hBound⟩ := exists_even_branch_step_of_isTree hG hDeg
      have hS_le : #S ≤ Fintype.card W := Finset.card_le_univ S
      have hCardRest : Fintype.card ((Finset.univ \ S : Finset W) : Set W) = n - #S := by
        simp [hCard]
      have ihRest := ih (n - #S) (by omega)
        (G.induce ((Finset.univ \ S : Finset W) : Set W)) hCardRest hTreeRest
      omega

/-- **Theorem 3.1** (`\label{tree}`, Section 3, p. 5 of `arXiv:2403.18060v2`): for any finite tree
`T` on `n` vertices, `c_g(T) ≤ n / 2`. -/
theorem gameCordialityNumber_le_half_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (gameCordialityNumber T : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  have hR : ((2 * gameCordialityNumber T : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast two_mul_gameCordialityNumber_le_of_isTree hT
  push_cast at hR; exact (le_div_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact hR)

/-- **Conjecture 3.2** (Section 3, p. 10 of `arXiv:2403.18060v2`): for any finite tree `T` of order
`n`, `c_g(T) ≤ c_g(P_n)`. -/
def TreeGameCordialityLePathConjecture : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
    gameCordialityNumber T ≤ gameCordialityNumber (pathGraph n)

/-- Definitional expansion of `Papers.arxiv_2403_18060.TreeGameCordialityLePathConjecture`. -/
theorem treeGameCordialityLePathConjecture_def :
    TreeGameCordialityLePathConjecture =
      ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
        gameCordialityNumber T ≤ gameCordialityNumber (pathGraph n) := rfl

@[simp, grind =]
theorem treeGameCordialityLePathConjecture_iff :
    TreeGameCordialityLePathConjecture ↔
      ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
        gameCordialityNumber T ≤ gameCordialityNumber (pathGraph n) := Iff.rfl

/-- Universe-polymorphic equivalence between
`Papers.arxiv_2403_18060.TreeGameCordialityLePathConjecture` on `Fin n` and
`gameCordialityNumber T ≤ gameCordialityNumber (pathGraph (Fintype.card V))` for all finite trees
`T` over `V : Type u`. -/
theorem treeGameCordialityLePathConjecture_iff_forall.{u} :
    TreeGameCordialityLePathConjecture ↔
      ∀ {V : Type u} [Fintype V] (T : SimpleGraph V), T.IsTree →
        gameCordialityNumber T ≤ gameCordialityNumber (pathGraph (Fintype.card V)) := by
  refine ⟨fun h V _ T hT ↦ ?_, fun h n T hT ↦ ?_⟩
  · let iso : T.comap (Fintype.equivFin V).symm ≃g T :=
      { toEquiv := (Fintype.equivFin V).symm, map_rel_iff' := Iff.rfl }
    rw [← iso_gameCordialityNumber_eq iso]
    exact h _ _ (iso.isTree_iff.mpr hT)
  · let iso : T.comap (ULift.down : ULift.{u} (Fin n) → Fin n) ≃g T :=
      { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
    rw [← iso_gameCordialityNumber_eq iso]
    have h1 := h (T.comap ULift.down) (iso.isTree_iff.mpr hT)
    rwa [Fintype.card_ulift, Fintype.card_fin] at h1

end TreeTheorem

end Papers.arxiv_2403_18060
