module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Turán
   problems for a matching and long cycles", arXiv:2412.18853 (v1),
   https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18853.KopylovWoodallCommon

import Papers.arxiv_2412_18853.KopylovWoodallCaseT
import Papers.arxiv_2412_18853.KopylovWoodallCaseEmpty
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Equality Characterization in the Kopylov–Woodall Theorem

Proves the `a = 2` subcase (`kopylov_woodall_eq_subcase_two`) and combines it with the `a = t` and
empty-core subcases (`kopylov_woodall_eq_subcase_t`, `kopylov_woodall_eq_subcase_empty`) to obtain
the full equality characterization (`kopylov_woodall_eq_or`) of Theorem 1.1 (Kopylov–Woodall) from
`arXiv:2412.18853v1`: for `5 ≤ k ≤ |V|`, every `2`-connected `C_{≥ k}`-free graph attaining
`max (extremalCliqueCount |V| k 2 2) (extremalCliqueCount |V| k ((k - 1) / 2) 2)` edges is
isomorphic either to `extremalSplitGraph |V| k 2` or to `extremalSplitGraph |V| k ((k - 1) / 2)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

section CaseTwo

private lemma caseTwo_indep_outside {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk6 : 6 ≤ k)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree k)
    {H : Finset V} (hclq : G.IsClique (H : Set V)) (hH_card : H.card = k - 2)
    {u v : V} (hu : u ∉ H) (hv : v ∉ H) : ¬ G.Adj u v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro huv
  let GH := G.induce (Hᶜ : Set V)
  let C : Finset V := Finset.univ.filter fun x ↦ ∃ hx : x ∉ H, GH.Reachable ⟨u, hu⟩ ⟨x, hx⟩
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, Reachable.refl _⟩
  have hvC : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, Adj.reachable huv⟩
  have hC2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨u, huC, v, hvC, huv.ne⟩
  have hCH_disj : Disjoint C H := Finset.disjoint_left.mpr fun _ hxC hxH ↦
    (Finset.mem_filter.mp hxC).2.1 hxH
  have hexit : ∀ {x y : V} (p : G.Walk x y), x ∈ C → y ∈ H →
      ∃ c ∈ C, ∃ h ∈ H, G.Adj c h ∧ c ∈ p.support ∧ h ∈ p.support := by
    intro x y p; induction p with
    | nil => intro hxC hyH; exact absurd hyH (Finset.disjoint_left.mp hCH_disj hxC)
    | @cons a b _ hab q ih =>
      intro haC hyH
      by_cases hbH : b ∈ H
      · exact ⟨a, haC, b, hbH, hab, Walk.start_mem_support _,
          List.mem_cons_of_mem _ (Walk.start_mem_support _)⟩
      · obtain ⟨ha', hr⟩ := (Finset.mem_filter.mp haC).2
        have hbC : b ∈ C := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hbH, hr.trans (Adj.reachable (show GH.Adj ⟨a, ha'⟩ ⟨b,
            hbH⟩ from hab))⟩
        obtain ⟨c, hcC, h, hhH, hch, hcq, hhq⟩ := ih hbC hyH
        exact ⟨c, hcC, h, hhH, hch, List.mem_cons_of_mem _ hcq, List.mem_cons_of_mem _ hhq⟩
  let H_C : Finset V := H.filter fun h ↦ ∃ c ∈ C, G.Adj c h
  let C_H : Finset V := C.filter fun c ↦ ∃ h ∈ H, G.Adj c h
  have hHC2 : 2 ≤ H_C.card := by
    by_contra hlt
    obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter H H_C
      have hle : (H ∩ H_C).card ≤ H_C.card := Finset.card_le_card Finset.inter_subset_right
      omega : 0 < (H \ H_C).card)
    rw [Finset.mem_sdiff] at hh₀
    have h_enc : (H_C : Set V).encard < 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by omega : H_C.card < 2)
    obtain ⟨p₀⟩ := (isVertexConnected_iff.mp h2).2 h_enc
      ⟨u, fun hu' ↦ hu (Finset.mem_filter.mp hu').1⟩ ⟨h₀, hh₀.2⟩
    obtain ⟨c, hcC, h, hhH, hch, _, hhp⟩ :=
      hexit (p₀.map (Embedding.induce (H_C : Set V)ᶜ).toHom) huC hh₀.1
    rw [Walk.support_map, List.mem_map] at hhp
    obtain ⟨z, _, hzh⟩ := hhp
    have hzh' : (z : V) = h := hzh
    exact z.2 (hzh' ▸ Finset.mem_filter.mpr ⟨hhH, c, hcC, hch⟩)
  have hCH2 : 2 ≤ C_H.card := by
    by_contra hlt
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by
      have hle : (C ∩ C_H).card ≤ C_H.card := Finset.card_le_card Finset.inter_subset_right
      have := Finset.card_sdiff_add_card_inter C C_H
      omega : 0 < (C \ C_H).card)
    rw [Finset.mem_sdiff] at hc₀
    obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have h_enc : (C_H : Set V).encard < 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by omega : C_H.card < 2)
    obtain ⟨p₀⟩ := (isVertexConnected_iff.mp h2).2 h_enc ⟨c₀, hc₀.2⟩
      ⟨h₀, fun hh' ↦ Finset.disjoint_left.mp hCH_disj (Finset.mem_filter.mp hh').1 hh₀⟩
    obtain ⟨c, hcC, h, hhH, hch, hcp, _⟩ :=
      hexit (p₀.map (Embedding.induce (C_H : Set V)ᶜ).toHom) hc₀.1 hh₀
    rw [Walk.support_map, List.mem_map] at hcp
    obtain ⟨z, _, hzc⟩ := hcp
    have hzc' : (z : V) = c := hzc
    exact z.2 (hzc' ▸ Finset.mem_filter.mpr ⟨hcC, h, hhH, hch⟩)
  obtain ⟨h₁, hh₁, h₂, hh₂, hh12⟩ := Finset.one_lt_card.mp hHC2
  obtain ⟨x₁, hx₁C, hx₁h₁⟩ := (Finset.mem_filter.mp hh₁).2
  obtain ⟨x₂, hx₂C, hx₂h₂⟩ := (Finset.mem_filter.mp hh₂).2
  have h₁H : h₁ ∈ H := (Finset.mem_filter.mp hh₁).1
  have h₂H : h₂ ∈ H := (Finset.mem_filter.mp hh₂).1
  obtain ⟨c₁, hc₁C, c₂, hc₂C, hc12, h₁', hh₁'H, h₁'adj, h₂', hh₂'H, h₂'adj, hh12'⟩ :
      ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ ∃ h₁' ∈ H, G.Adj c₁ h₁' ∧
        ∃ h₂' ∈ H, G.Adj c₂ h₂' ∧ h₁' ≠ h₂' := by
    by_cases hx12 : x₁ = x₂
    · subst hx12
      obtain ⟨y, hy⟩ := Finset.exists_mem_ne hCH2 x₁
      obtain ⟨hyC, h', hh'H, hyh'⟩ := Finset.mem_filter.mp hy.1
      by_cases hh1' : h' = h₁
      · subst hh1'; exact ⟨y, hyC, x₁, hx₁C, hy.2, h', hh'H, hyh', h₂, h₂H, hx₂h₂, hh12⟩
      · exact ⟨x₁, hx₁C, y, hyC, hy.2.symm, h₁, h₁H, hx₁h₁, h', hh'H, hyh', Ne.symm hh1'⟩
    · exact ⟨x₁, hx₁C, x₂, hx₂C, hx12, h₁, h₁H, hx₁h₁, h₂, h₂H, hx₂h₂, hh12⟩
  obtain ⟨pc, hpc⟩ := (((Finset.mem_filter.mp hc₁C).2.2).symm.trans
    (Finset.mem_filter.mp hc₂C).2.2).exists_isPath
  let PC : G.Walk c₁ c₂ := pc.map (Embedding.induce (Hᶜ : Set V)).toHom
  have hPC : PC.IsPath := hpc.map Subtype.val_injective
  have hPC_len : 1 ≤ PC.length := by
    cases PC with | nil => exact absurd rfl hc12 | cons _ _ => simp
  have hPC_supp_eq : PC.support = pc.support.map (Embedding.induce (Hᶜ : Set V)).toHom :=
    Walk.support_map _ pc
  have hPC_supp : ∀ z ∈ PC.support, z ∉ H := fun z hz ↦ by
    rw [hPC_supp_eq, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz; exact w.2
  let P : G.Walk h₁' h₂' := Walk.cons h₁'adj.symm (PC.append (Walk.cons h₂'adj .nil))
  have hP : P.IsPath := by
    rw [Walk.isPath_def]; dsimp only [P]
    rw [Walk.support_cons, List.nodup_cons, Walk.support_append, Walk.support_cons,
      Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨fun h ↦ hPC_supp h₁' h hh₁'H, hh12'⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨hPC.support_nodup, by simp, fun z hzPC w hw hzw ↦ ?_⟩
    simp only [List.mem_singleton] at hw; subst hzw hw; exact hPC_supp z hzPC hh₂'H
  obtain ⟨Q, hQ, hQlen, hQsupp⟩ := exists_clique_path hclq hh₁'H hh₂'H hh12'
  have hdisj : ∀ z, z ∈ Q.support → z ∈ P.support → z = h₁' ∨ z = h₂' := fun z hzQ hzP ↦ by
    have hzH : z ∈ H := (hQsupp z).mp hzQ
    dsimp only [P] at hzP
    rw [Walk.support_cons, List.mem_cons, Walk.support_append, Walk.support_cons,
      Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hzP
    rcases hzP with rfl | hzPC | rfl
    · exact Or.inl rfl
    · exact absurd hzH (hPC_supp z hzPC)
    · exact Or.inr rfl
  have hPlen : P.length = PC.length + 2 := by simp [P]
  exact isLongCycle_of_clique_path hcyc hclq hh₁'H hh₂'H hh12' hP (fun z hzP hzH ↦ by
    dsimp only [P] at hzP
    rw [Walk.support_cons, List.mem_cons, Walk.support_append, Walk.support_cons,
      Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hzP
    rcases hzP with rfl | hzPC | rfl
    · exact Or.inl rfl
    · exact absurd hzH (hPC_supp z hzPC)
    · exact Or.inr rfl) (by omega) (by omega)

private lemma caseTwo_edge_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V}
    (hclq : G.IsClique (H : Set V)) (hindep : ∀ u ∉ H, ∀ v ∉ H, ¬ G.Adj u v) :
    G.edgeFinset.card = H.card.choose 2 + ∑ v ∈ Finset.univ \ H, G.degree v := by
  classical
  let B := Finset.univ \ H
  let EH := G.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ (H : Set V)
  let EO := B.biUnion fun v ↦ (G.neighborFinset v).image fun u ↦ s(v, u)
  have hEH : EH.card = H.card.choose 2 := by
    rw [← card_edgeFinset_induce_of_isClique hclq, card_edgeFinset_induce_eq_card_filter]
  have hEO_pw : (B : Set V).PairwiseDisjoint fun v ↦ (G.neighborFinset v).image fun u ↦ s(v,
    u) := by
    intro v₁ hv₁ v₂ hv₂ hv12
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he₁ he₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨u₂, _, heq2⟩ := Finset.mem_image.mp he₂
    rw [mem_neighborFinset] at hu₁
    rcases Sym2.eq_iff.mp heq2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hv12 h1.symm
    · exact hindep v₁ (Finset.mem_sdiff.mp hv₁).2 v₂ (Finset.mem_sdiff.mp hv₂).2 (h1 ▸ hu₁)
  have hEO : EO.card = ∑ v ∈ B, G.degree v := by
    rw [Finset.card_biUnion hEO_pw]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun u₁ u₂ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl), card_neighborFinset_eq_degree]
  have hdisj_HO : Disjoint EH EO := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    obtain ⟨v, hvB, hev⟩ := Finset.mem_biUnion.mp he2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hev
    exact (Finset.mem_sdiff.mp hvB).2 ((Finset.mem_filter.mp he1).2 v (Sym2.mem_mk_left v u))
  have hunion : G.edgeFinset = EH ∪ EO := by
    ext e; refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
    · induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeFinset] at he
      by_cases hx : x ∈ H
      · by_cases hy : y ∈ H
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨mem_edgeFinset.mpr he, fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hx) (· ▸ hy)⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, hy⟩, Finset.mem_image.mpr ⟨x,
              (mem_neighborFinset G y x).mpr he.symm,
            Sym2.eq_swap⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, hx⟩, Finset.mem_image.mpr ⟨y, (mem_neighborFinset G x y).mpr he,
            rfl⟩⟩)
    · rcases Finset.mem_union.mp h with he1 | he2
      · exact (Finset.mem_filter.mp he1).1
      · obtain ⟨v, _, hev⟩ := Finset.mem_biUnion.mp he2
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hev
        exact mem_edgeFinset.mpr ((mem_neighborFinset G v u).mp hu)
  rw [hunion, Finset.card_union_of_disjoint hdisj_HO, hEH, hEO]

private lemma caseTwo_neighbor_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk6 : 6 ≤ k)
    (hcyc : G.IsLongCycleFree k) {H : Finset V} (hclq : G.IsClique (H : Set V))
    (hH_card : H.card = k - 2) (hN_sub : ∀ v ∉ H, G.neighborFinset v ⊆ H)
    (hdeg_eq : ∀ v ∉ H, G.degree v = 2) {v₀ v : V} (hv₀H : v₀ ∉ H) (hv : v ∉ H) :
    G.neighborFinset v = G.neighborFinset v₀ := by
  classical
  let A := G.neighborFinset v₀
  have hA_sub : A ⊆ H := hN_sub v₀ hv₀H
  have hA_card : A.card = 2 := by rw [card_neighborFinset_eq_degree, hdeg_eq v₀ hv₀H]
  have hv_card : (G.neighborFinset v).card = 2 := by
    rw [card_neighborFinset_eq_degree, hdeg_eq v hv]
  by_contra hne
  have hvv₀ : v ≠ v₀ := fun h ↦ hne (h ▸ rfl)
  by_cases hinter : (A ∩ G.neighborFinset v).Nonempty
  · obtain ⟨z, hz⟩ := hinter; rw [Finset.mem_inter] at hz
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hz.1, hA_card])
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hz.2, hv_card])
    have hxA : x ∈ A := Finset.mem_of_mem_erase (hx ▸ Finset.mem_singleton_self x)
    have hxz : x ≠ z := Finset.ne_of_mem_erase (hx ▸ Finset.mem_singleton_self x)
    have hyV : y ∈ G.neighborFinset v := Finset.mem_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
    have hyz : y ≠ z := Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
    have hxy : x ≠ y := fun h ↦ hne (by
      change G.neighborFinset v = A
      rw [← Finset.insert_erase hz.1, hx, ← Finset.insert_erase hz.2, hy, h])
    let P : G.Walk x y := Walk.cons ((mem_neighborFinset G v₀ x).mp hxA).symm
      (Walk.cons ((mem_neighborFinset G v₀ z).mp hz.1)
        (Walk.cons ((mem_neighborFinset G v z).mp hz.2).symm
          (Walk.cons ((mem_neighborFinset G v y).mp hyV) .nil)))
    have hP : P.IsPath := by
      rw [Walk.isPath_def]
      have hxH := hA_sub hxA; have hzH := hA_sub hz.1; have hyH := hN_sub v hv hyV
      simp only [P, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨fun h ↦ by subst h; exact hv₀H hxH, hxz, fun h ↦ by subst h; exact hv hxH, hxy⟩,
        ⟨fun h ↦ by subst h; exact hv₀H hzH, hvv₀.symm, fun h ↦ by subst h; exact hv₀H hyH⟩,
        ⟨fun h ↦ by subst h; exact hv hzH, hyz.symm⟩, fun h ↦ by subst h; exact hv hyH⟩
    have hPlen : P.length = 4 := rfl
    refine isLongCycle_of_clique_path hcyc (hclq.subset (Finset.erase_subset z H))
      (Finset.mem_erase.mpr ⟨hxz, hA_sub hxA⟩) (Finset.mem_erase.mpr ⟨hyz, hN_sub v hv hyV⟩)
      hxy hP (fun w hwP hwHz ↦ ?_) ?_ (by omega)
    · have hwHz' := Finset.mem_erase.mp hwHz
      simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hwP
      rcases hwP with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hwHz'.2 hv₀H
      · exact absurd rfl hwHz'.1
      · exact absurd hwHz'.2 hv
      · exact Or.inr rfl
    · rw [Finset.card_erase_of_mem (hA_sub hz.1), hH_card, hPlen]; omega
  · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hinter
    obtain ⟨x₁, x₂, hx12, hAx⟩ := Finset.card_eq_two.mp hA_card
    obtain ⟨y₁, y₂, hy12, hvy⟩ := Finset.card_eq_two.mp hv_card
    have hx₁A : x₁ ∈ A := hAx ▸ Finset.mem_insert_self x₁ {x₂}
    have hx₂A : x₂ ∈ A := hAx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
    have hy₁V : y₁ ∈ G.neighborFinset v := hvy ▸ Finset.mem_insert_self y₁ {y₂}
    have hy₂V : y₂ ∈ G.neighborFinset v :=
      hvy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
    have hx1y1 : x₁ ≠ y₁ := fun h ↦ Finset.disjoint_left.mp hinter hx₁A (h ▸ hy₁V)
    have hx2y1 : x₂ ≠ y₁ := fun h ↦ Finset.disjoint_left.mp hinter hx₂A (h ▸ hy₁V)
    have hx1y2 : x₁ ≠ y₂ := fun h ↦ Finset.disjoint_left.mp hinter hx₁A (h ▸ hy₂V)
    have hx2y2 : x₂ ≠ y₂ := fun h ↦ Finset.disjoint_left.mp hinter hx₂A (h ▸ hy₂V)
    let P : G.Walk x₂ y₂ := Walk.cons ((mem_neighborFinset G v₀ x₂).mp hx₂A).symm
      (Walk.cons ((mem_neighborFinset G v₀ x₁).mp hx₁A)
        (Walk.cons (hclq (hA_sub hx₁A) (hN_sub v hv hy₁V) hx1y1)
          (Walk.cons ((mem_neighborFinset G v y₁).mp hy₁V).symm
            (Walk.cons ((mem_neighborFinset G v y₂).mp hy₂V) .nil))))
    have hP : P.IsPath := by
      rw [Walk.isPath_def]
      have hx₁H := hA_sub hx₁A; have hx₂H := hA_sub hx₂A
      have hy₁H := hN_sub v hv hy₁V; have hy₂H := hN_sub v hv hy₂V
      simp only [P, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨fun h ↦ by subst h; exact hv₀H hx₂H, hx12.symm, hx2y1,
          fun h ↦ by subst h; exact hv hx₂H, hx2y2⟩,
        ⟨fun h ↦ by subst h; exact hv₀H hx₁H, fun h ↦ by subst h; exact hv₀H hy₁H, hvv₀.symm,
          fun h ↦ by subst h; exact hv₀H hy₂H⟩,
        ⟨hx1y1, fun h ↦ by subst h; exact hv hx₁H, hx1y2⟩,
        ⟨fun h ↦ by subst h; exact hv hy₁H, hy12⟩, fun h ↦ by subst h; exact hv hy₂H⟩
    have hPlen : P.length = 5 := rfl
    refine isLongCycle_of_clique_path hcyc
      (hclq.subset ((Finset.erase_subset y₁ _).trans (Finset.erase_subset x₁ H)))
      (Finset.mem_erase.mpr ⟨hx2y1, Finset.mem_erase.mpr ⟨hx12.symm, hA_sub hx₂A⟩⟩)
      (Finset.mem_erase.mpr ⟨hy12.symm, Finset.mem_erase.mpr ⟨hx1y2.symm, hN_sub v hv hy₂V⟩⟩)
      hx2y2 hP (fun w hwP hwH2 ↦ ?_) ?_ (by omega)
    · have hwH2' := Finset.mem_erase.mp hwH2; have hwH1 := Finset.mem_erase.mp hwH2'.2
      simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hwP
      rcases hwP with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hwH1.2 hv₀H
      · exact absurd rfl hwH1.1
      · exact absurd rfl hwH2'.1
      · exact absurd hwH1.2 hv
      · exact Or.inr rfl
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx1y1.symm, hN_sub v hv hy₁V⟩),
        Finset.card_erase_of_mem (hA_sub hx₁A), hH_card, hPlen]; omega

/-- Subcase `a = 2` of the equality characterization in the Kopylov–Woodall theorem: if `G` is
`2`-connected, `C_{≥ k}`-free (`5 ≤ k ≤ |V|`), `G.alphaCore 2` is a clique of size `k - 2`, and
`G` has `extremalCliqueCount |V| k 2 2` edges, then `G` is isomorphic to
`extremalSplitGraph |V| k 2`. -/
theorem kopylov_woodall_eq_subcase_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (hn : k ≤ Fintype.card V)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree k)
    (hclq : G.IsClique (G.alphaCore 2 : Set V)) (hH_card : (G.alphaCore 2).card = k - 2)
    (heq : G.edgeFinset.card = extremalCliqueCount (Fintype.card V) k 2 2) :
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k 2) := by
  classical
  set n := Fintype.card V
  set H := G.alphaCore 2
  have hH_card' : H.card = k - 2 := hH_card
  have hH4 : 4 ≤ H.card := by
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have hlt := forall_lt_degree_alphaCore G 2 u₀ hu₀
    have hsub : G.neighborFinset u₀ ∩ H ⊆ H.erase u₀ := fun z hz ↦ by
      rw [Finset.mem_inter, mem_neighborFinset] at hz; exact Finset.mem_erase.mpr ⟨hz.1.ne', hz.2⟩
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hu₀)
    dsimp only [H] at hle ⊢; omega
  have hk6 : 6 ≤ k := by omega
  have hdeg_out : ∀ v ∉ H, 2 ≤ G.degree v := fun v hv ↦ by
    have hle := card_edgeFinset_induce_le_of_alphaCore_subset G ({v}ᶜ : Set V)
      (fun x hx hxv ↦ hv (Set.mem_singleton_iff.mp hxv ▸ hx))
    have her := card_edgeFinset_induce_compl G v
    rw [extremalCliqueCount_eq_of_le (by omega) hn] at heq
    have hs : (2 - 1 : ℕ) = 1 := rfl
    simp only [hs, Nat.choose_one_right] at heq
    have hcard_c : Fintype.card ({v}ᶜ : Set V) = n - 1 := card_compl_singleton v
    rw [hcard_c, hH_card] at hle; omega
  have hindep : ∀ u ∉ H, ∀ v ∉ H, ¬ G.Adj u v := fun u hu v hv ↦
    caseTwo_indep_outside hk6 h2 hcyc hclq hH_card hu hv
  let B := Finset.univ \ H
  have hB_card : B.card = n - (k - 2) := by
    dsimp only [B]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, hH_card']
  have hEdge_split := caseTwo_edge_split hclq hindep
  have hsum_eq : ∑ v ∈ B, G.degree v = ∑ _ ∈ B, 2 := by
    have hch : H.card.choose 2 = (k - 2).choose 2 := congrArg (fun m ↦ m.choose 2) hH_card'
    rw [hEdge_split, hch] at heq
    rw [extremalCliqueCount_eq_of_le (by omega) hn] at heq
    have hs : (2 - 1 : ℕ) = 1 := rfl
    simp only [hs, Nat.choose_one_right] at heq
    rw [Finset.sum_const, smul_eq_mul, hB_card]; dsimp only [B]; omega
  have hdeg_eq : ∀ v ∉ H, G.degree v = 2 := fun v hv ↦ by
    have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
    have hle : ∀ x ∈ B, 2 ≤ G.degree x := fun x hx ↦ hdeg_out x (Finset.mem_sdiff.mp hx).2
    by_contra hne
    have := Finset.sum_lt_sum hle ⟨v, hvB, lt_of_le_of_ne (hle v hvB) (Ne.symm hne)⟩
    omega
  have hN_sub : ∀ v ∉ H, G.neighborFinset v ⊆ H := fun v hv u hu ↦ by
    by_contra huH; exact hindep v hv u huH ((mem_neighborFinset G v u).mp hu)
  obtain ⟨v₀, hv₀B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hv₀H : v₀ ∉ H := (Finset.mem_sdiff.mp hv₀B).2
  let A := G.neighborFinset v₀
  have hA_sub : A ⊆ H := hN_sub v₀ hv₀H
  have hA_card : A.card = 2 := by rw [card_neighborFinset_eq_degree, hdeg_eq v₀ hv₀H]
  have hN_eq : ∀ v ∉ H, G.neighborFinset v = A := fun v hv ↦
    caseTwo_neighbor_eq hk6 hcyc hclq hH_card hN_sub hdeg_eq hv₀H hv
  let C := H \ A
  have hdisjAC : Disjoint A C :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
  have hC_card : C.card = k - 2 * 2 := by
    dsimp only [C]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub, hH_card',
      hA_card]; omega
  refine exists_iso_extremalSplitGraph_of_edge_eq (by omega) hn hdisjAC hA_card hC_card ?_ heq
  intro u w huw
  by_cases huH : u ∈ H
  · by_cases hwH : w ∈ H
    · by_cases huA : u ∈ A
      · exact Or.inl huA
      · by_cases hwA : w ∈ A
        · exact Or.inr (Or.inl hwA)
        · exact Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨huH, huA⟩, Finset.mem_sdiff.mpr ⟨hwH, hwA⟩⟩)
    · exact Or.inl (by rw [← hN_eq w hwH, mem_neighborFinset]; exact huw.symm)
  · exact Or.inr (Or.inl (by rw [← hN_eq u huH, mem_neighborFinset]; exact huw))

end CaseTwo

/-- Full equality characterization in Theorem 1.1 (Kopylov–Woodall): for `5 ≤ k ≤ |V|`, every
`2`-connected `C_{≥ k}`-free graph attaining `max (f_2(|V|, k, 2)) (f_2(|V|, k, ⌊(k - 1)/2⌋))`
edges is isomorphic either to `extremalSplitGraph |V| k 2` or to
`extremalSplitGraph |V| k ⌊(k - 1)/2⌋`. -/
theorem kopylov_woodall_eq_or {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 5 ≤ k) (hn : k ≤ Fintype.card V)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree k)
    (heq : G.edgeFinset.card =
      max (extremalCliqueCount (Fintype.card V) k 2 2)
          (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) 2)) :
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k 2) ∨
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) k ((k - 1) / 2)) := by
  classical
  set n := Fintype.card V
  set t := (k - 1) / 2
  have ht2 : 2 ≤ t := by dsimp only [t]; omega
  obtain ⟨G', hdec', hGG', hcyc', hmax'⟩ := SimpleGraph.exists_maximal_isLongCycleFree G hcyc
  have : DecidableRel G'.Adj := hdec'
  have h2' : G'.IsVertexConnected 2 := h2.mono hGG'
  have hG'_card : G'.edgeFinset.card ≤ G.edgeFinset.card := by
    rw [card_edgeFinset_eq_card_cliqueFinset_two, heq]
    exact SimpleGraph.card_cliqueFinset_le_max_extremalCliqueCount_of_isVertexConnected_two
      hk hn le_rfl h2' hcyc'
  have hEqFin : G.edgeFinset = G'.edgeFinset := Finset.eq_of_subset_of_card_le
    (fun s hs ↦ by
      induction s using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset] at hs ⊢
      exact hGG' hs)
    hG'_card
  have hEq : G = G' := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have hmem : s(u, v) ∈ G.edgeFinset ↔ s(u, v) ∈ G'.edgeFinset := by rw [hEqFin]
      simpa [mem_edgeFinset] using hmem
  have hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      ∃ p : G.Walk u v, p.IsPath ∧ k - 1 ≤ p.length := by
    rw [hEq]
    exact hmax'
  by_cases hne : (G.alphaCore t).Nonempty
  · have hcl : G.IsClique (G.alphaCore t : Set V) :=
      isClique_alphaCore_of_maximal hk h2 hcyc hmax
    have hbounds : t + 2 ≤ (G.alphaCore t).card ∧ (G.alphaCore t).card ≤ k - 2 :=
      card_alphaCore_le_sub_two_of_maximal hk hn h2 hcyc hmax hne
    have hsub_core : G.alphaCore (k - (G.alphaCore t).card) = G.alphaCore t :=
      alphaCore_sub_eq_of_maximal hk hn h2 hcyc hmax hne
    set a := k - (G.alphaCore t).card
    have hsub_core' : G.alphaCore a = G.alphaCore t := hsub_core
    have ha_bounds : 2 ≤ a ∧ a ≤ t := by dsimp only [a]; omega
    have hle_a : G.edgeFinset.card ≤ extremalCliqueCount n k a 2 := by
      have hpeel := card_cliqueFinset_le_of_alphaCore G (α := a) (r := 2) (by omega)
      have hcl_le := card_cliqueFinsetOn_le G (G.alphaCore a) 2
      rw [← card_edgeFinset_eq_card_cliqueFinset_two] at hpeel
      have hs : (2 - 1 : ℕ) = 1 := rfl
      simp only [hs, Nat.choose_one_right, hsub_core'] at hpeel hcl_le
      rw [extremalCliqueCount_def, show k - a = (G.alphaCore t).card by dsimp only [a]; omega]
      simp only [hs, Nat.choose_one_right]
      dsimp only [n] at *
      omega
    have ha_or : a = 2 ∨ a = t := by
      refine eq_two_or_half_of_extremalCliqueCount_ge hk hn ha_bounds.1 ?_ (heq ▸ hle_a)
      dsimp only [t] at *; exact ha_bounds.2
    rcases ha_or with ha2 | hat
    · have hcore2 : G.alphaCore 2 = G.alphaCore t := by rw [← ha2]; exact hsub_core'
      have hcl2 : G.IsClique (G.alphaCore 2 : Set V) := hcore2 ▸ hcl
      have hcard2 : (G.alphaCore 2).card = k - 2 := by
        rw [hcore2]; dsimp only [a] at ha2; omega
      have heq2 : G.edgeFinset.card = extremalCliqueCount n k 2 2 := by
        have h1 : G.edgeFinset.card ≤ extremalCliqueCount n k 2 2 := ha2 ▸ hle_a
        have h2e : extremalCliqueCount n k 2 2 ≤ G.edgeFinset.card := heq ▸ le_max_left _ _
        omega
      exact Or.inl (kopylov_woodall_eq_subcase_two hk hn h2 hcyc hcl2 hcard2 heq2)
    · by_cases ht_eq2 : t = 2
      · have ha2' : a = 2 := hat.trans ht_eq2
        have hcore2 : G.alphaCore 2 = G.alphaCore t := by rw [← ht_eq2]
        have hcl2 : G.IsClique (G.alphaCore 2 : Set V) := hcore2 ▸ hcl
        have hcard2 : (G.alphaCore 2).card = k - 2 := by
          rw [hcore2]; dsimp only [a] at ha2'; omega
        have heq2 : G.edgeFinset.card = extremalCliqueCount n k 2 2 := by
          have h1 : G.edgeFinset.card ≤ extremalCliqueCount n k 2 2 := ha2' ▸ hle_a
          have h2e : extremalCliqueCount n k 2 2 ≤ G.edgeFinset.card := heq ▸ le_max_left _ _
          omega
        exact Or.inl (kopylov_woodall_eq_subcase_two hk hn h2 hcyc hcl2 hcard2 heq2)
      · have ht3 : 3 ≤ t := by omega
        have hk_eq : k = 2 * t + 2 := by dsimp only [a, t] at *; omega
        have hHcard : (G.alphaCore t).card = t + 2 := by dsimp only [a] at hat; omega
        have heq_t : G.edgeFinset.card = extremalCliqueCount n (2 * t + 2) t 2 := by
          have h1 : G.edgeFinset.card ≤ extremalCliqueCount n k t 2 := hat ▸ hle_a
          have h2e : extremalCliqueCount n k t 2 ≤ G.edgeFinset.card := heq ▸ le_max_right _ _
          rw [← hk_eq]; omega
        have hmax_t : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
            ∃ p : G.Walk u v, p.IsPath ∧ 2 * t + 1 ≤ p.length := fun u v huv hadj ↦ by
          obtain ⟨p, hp, hlen⟩ := hmax huv hadj
          exact ⟨p, hp, by omega⟩
        have hiso := kopylov_woodall_eq_subcase_t ht3 (n - (2 * t + 2)) (by omega) h2
          (hk_eq ▸ hcyc) hcl hHcard heq_t hmax_t
        rw [← hk_eq] at hiso
        exact Or.inr hiso
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hle_empty : G.edgeFinset.card ≤ t.choose 2 + (n - t) * t := by
      have hpeel := card_cliqueFinset_le_of_alphaCore_eq_empty G (α := t) (r := 2) (by omega)
        hne (by dsimp only [t]; omega)
      rw [← card_edgeFinset_eq_card_cliqueFinset_two] at hpeel
      have hs : (2 - 1 : ℕ) = 1 := rfl
      simp only [hs, Nat.choose_one_right] at hpeel
      exact hpeel
    have hk_odd : k = 2 * t + 1 := by
      by_contra hnot
      have hk_even : k = 2 * t + 2 := by dsimp only [t] at *; omega
      have hge_t : extremalCliqueCount n k t 2 ≤ G.edgeFinset.card := heq ▸ le_max_right _ _
      rw [hk_even, extremalCliqueCount_two, show 2 * t + 2 - t = t + 2 by omega] at hge_t
      have hch1 : (t + 1).choose 2 = t.choose 1 + t.choose 2 := Nat.choose_succ_succ t 1
      have hch2 : (t + 2).choose 2 = (t + 1).choose 1 + (t + 1).choose 2 :=
        Nat.choose_succ_succ (t + 1) 1
      rw [Nat.choose_one_right] at hch1 hch2
      have hnt : (n - (t + 2)) * t + 2 * t = (n - t) * t := by
        rw [← Nat.add_mul, show n - (t + 2) + 2 = n - t by omega]
      omega
    have hecc_odd : extremalCliqueCount n (2 * t + 1) t 2 = t.choose 2 + (n - t) * t := by
      rw [extremalCliqueCount_two, show 2 * t + 1 - t = t + 1 by omega]
      have hch1 : (t + 1).choose 2 = t.choose 1 + t.choose 2 := Nat.choose_succ_succ t 1
      rw [Nat.choose_one_right] at hch1
      have hnt : (n - (t + 1)) * t + t = (n - t) * t := by
        calc (n - (t + 1)) * t + t = (n - (t + 1)) * t + 1 * t := by rw [one_mul]
          _ = (n - (t + 1) + 1) * t := by rw [← Nat.add_mul]
          _ = (n - t) * t := by rw [show n - (t + 1) + 1 = n - t by omega]
      omega
    have heq_odd : G.edgeFinset.card = extremalCliqueCount n (2 * t + 1) t 2 := by
      have hge_t : extremalCliqueCount n k t 2 ≤ G.edgeFinset.card := heq ▸ le_max_right _ _
      rw [hk_odd] at hge_t
      omega
    have hmax_odd : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
        ∃ p : G.Walk u v, p.IsPath ∧ 2 * t ≤ p.length := fun u v huv hadj ↦ by
      obtain ⟨p, hp, hlen⟩ := hmax huv hadj
      exact ⟨p, hp, by omega⟩
    have hiso := kopylov_woodall_eq_subcase_empty ht2 (n - (2 * t + 1)) (by omega) h2
      (hk_odd ▸ hcyc) hne heq_odd hmax_odd
    rw [← hk_odd] at hiso
    exact Or.inr hiso

end Papers.arxiv_2412_18853
