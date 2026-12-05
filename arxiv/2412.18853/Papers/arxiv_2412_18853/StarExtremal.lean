module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Tur\'an
   problems for a matching and long cycles", arXiv:2412.18853, https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2412_18853.Defs
public import Papers.arxiv_2412_18853.TutteBerge
public import Papers.arxiv_2412_18853.StarBlockDecomp
public import Papers.arxiv_2412_18853.IndependentLeaves

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Star-Extremal Reduction (Lemma 2.7)

Formalizes Lemma 2.7 (`exists_starGraph_isExtremalGraph`) from Section 2 of Xiamiao Zhao and
Mei Lu, *Generalized Turán problems for a matching and long cycles* (`arXiv:2412.18853`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-! ### Section 5: Lemma 2.7 (`lem: G=St(G)`) -/

private lemma two_mul_ncard_edgeSet_of_isMatching {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.coe.edgeSet.ncard = Nat.card M.verts := by
  have hsupp : M.coe.support = Set.univ := by
    ext ⟨v, hv⟩; simp only [Set.mem_univ, iff_true, SimpleGraph.mem_support]
    obtain ⟨w, hvw, _⟩ := hM hv; exact ⟨⟨w, M.edge_vert hvw.symm⟩, hvw⟩
  have hdeg : ∀ v : M.verts, (M.coe.neighborSet v).ncard ≤ 1 := fun ⟨v, hv⟩ ↦ by
    obtain ⟨w, hvw, huniq⟩ := hM hv
    exact le_trans (Set.ncard_le_ncard (t := {⟨w, M.edge_vert hvw.symm⟩})
      fun ⟨z, _⟩ hzv ↦ Subtype.ext (huniq z hzv)) (by simp)
  rw [SimpleGraph.ncard_edgeSet_eq_matchingNumber_of_forall_degree_le_one_of_support_univ
    hsupp hdeg,
    SimpleGraph.two_mul_matchingNumber_eq_card_of_forall_degree_le_one_of_support_univ
    hsupp hdeg]

private lemma matchingNumber_delete_vertex_add_one_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) (s₁ : V) :
    G.matchingNumber ≤ (G.induce ({s₁}ᶜ : Set V)).matchingNumber + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h2 : G.maxMatchedOn Finset.univ ≤
      (G.induce ({s₁}ᶜ : Set V)).maxMatchedOn Finset.univ + 2 by
    have h1 := two_mul_matchingNumber_eq_maxMatchedOn G
    have h3 := two_mul_matchingNumber_eq_maxMatchedOn (G.induce ({s₁}ᶜ : Set V)); omega
  obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  rw [← hmax]; have hm_def := (SimpleGraph.isMatchOn_def G Finset.univ m).mp hm
  let m' : ({s₁}ᶜ : Set V) → Option ({s₁}ᶜ : Set V) := fun x ↦
    if h : ∃ y, m x.1 = some y ∧ y ≠ s₁ then some ⟨h.choose, h.choose_spec.2⟩ else none
  have hm' : (G.induce ({s₁}ᶜ : Set V)).IsMatchOn Finset.univ m' := by
    rw [SimpleGraph.isMatchOn_def]; refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · simp only [m'] at hxy; split_ifs at hxy with hx
      injection hxy with h; subst h
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hm_def.1 x.1 hx.choose hx.choose_spec.1).2.2⟩
    · simp only [m'] at hxy ⊢; split_ifs at hxy with hx
      injection hxy with h; subst h
      have hback := hm_def.2 x.1 hx.choose hx.choose_spec.1
      have h2 : ∃ z, m hx.choose = some z ∧ z ≠ s₁ := ⟨x.1, hback, x.2⟩
      simp only [h2, dite_true]
      exact congrArg some (Subtype.ext (Option.some.inj (h2.choose_spec.1.symm.trans hback)))
  have hle' := SimpleGraph.matchedOn_le_maxMatchedOn hm'
  rw [SimpleGraph.matchedOn_def] at hle' ⊢
  let bad : Finset V := match m s₁ with | none => {s₁} | some w => {s₁, w}
  have hbad_le : bad.card ≤ 2 := by
    dsimp only [bad]; cases m s₁ with | none => simp | some _ => exact Finset.card_le_two
  have hcard_le : ((Finset.univ.filter fun v : V ↦ (m v).isSome) \ bad).card ≤
      (Finset.univ.filter fun x : ({s₁}ᶜ : Set V) ↦ (m' x).isSome).card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    refine Finset.card_le_card fun v hv ↦ ?_
    obtain ⟨hv_m, hv_bad⟩ := Finset.mem_sdiff.mp hv
    have hv_ne : v ≠ s₁ := fun h ↦ hv_bad (by dsimp only [bad]; cases m s₁ <;> simp [h])
    obtain ⟨w, hmw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv_m).2
    have hw_ne : w ≠ s₁ := fun h ↦ by
      subst h; exact hv_bad (by dsimp only [bad]; rw [hm_def.2 v w hmw]; simp)
    refine Finset.mem_map.mpr ⟨⟨v, hv_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hex : ∃ y, m v = some y ∧ y ≠ s₁ := ⟨w, hmw, hw_ne⟩
    simp only [m', hex, dite_true, Option.isSome_some]
  have hdiff_le : (Finset.univ.filter fun v : V ↦ (m v).isSome).card ≤
      ((Finset.univ.filter fun v : V ↦ (m v).isSome) \ bad).card + bad.card :=
    le_trans (Finset.card_le_card fun v hv ↦ by by_cases h : v ∈ bad <;> simp [hv, h])
      (Finset.card_union_le _ _)
  omega

/-- **Lemma 2.7 (`lem: G=St(G)`)**: for `5 ≤ a`, `2 ≤ r ≤ (a - 1) / 2 + 1`, and
`(a + 1) / 2 ≤ s`, every sufficiently large `{C_{≥ a}, M_{s+1}}`-extremal graph `G` admits an
extremal star graph `S = St(G, B₁, s₁)` with `StarBlockData S s₁` whose first block `B₁` contains
the main `a₀`-clique `S₀` and its large leaf set `Y`, is `2`-vertex-connected, satisfies
`a₀ ≤ ν(B₁)`, has `s₁` covered by every maximum matching of `B₁`, and obeys the exact star
matching-number decomposition. -/
theorem exists_starGraph_isExtremalGraph {a r s : ℕ}
    (ha : 5 ≤ a) (hr2 : 2 ≤ r) (hr : r ≤ (a - 1) / 2 + 1) (hs : (a + 1) / 2 ≤ s) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → IsExtremalGraph G r a s →
      ∃ (S₀ Y : Finset V) (B₁ : Set V) (s₁ : V) (_ : s₁ ∈ S₀)
        (S : SimpleGraph V) (_ : DecidableRel S.Adj) (d : StarBlockData S s₁),
        G.IsBlock B₁ ∧
        (S₀ : Set V) ⊆ B₁ ∧ (Y : Set V) ⊆ B₁ ∧
        S₀.card = (a - 1) / 2 ∧
        G.IsClique (S₀ : Set V) ∧
        (∀ y ∈ Y, G.neighborFinset y = S₀) ∧
        2 * s + a + 4 ≤ Y.card ∧
        (d.blocks ⟨0, d.h_pos⟩ : Set V) = B₁ ∧
        S.induce B₁ = G.induce B₁ ∧
        d.h = Nat.card G.BlockVertex ∧
        IsExtremalGraph S r a s ∧
        (S.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).IsVertexConnected 2 ∧
        (a - 1) / 2 ≤ (S.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).matchingNumber ∧
        ((S.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).induce
          ({⟨s₁, d.s₁_mem ⟨0, d.h_pos⟩⟩}ᶜ :
            Set (d.blocks ⟨0, d.h_pos⟩ : Set V))).matchingNumber + 1 =
          (S.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).matchingNumber ∧
        S.matchingNumber =
          (S.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).matchingNumber +
            ∑ i : {i : Fin d.h // i.1 ≠ 0},
              (S.induce ((d.blocks i.1).erase s₁ : Set V)).matchingNumber := by
  obtain ⟨N₁, hN₁⟩ := exists_main_clique_and_leaves_ge ha hr2 hr hs (2 * s + a + 4)
  obtain ⟨N₂, hN₂⟩ := connected_of_isExtremalGraph ha hr2 hr hs
  refine ⟨max (max N₁ N₂) 2, fun {V} _ _ G _ hn hExt ↦ ?_⟩
  classical
  set a₀ := (a - 1) / 2
  have hGcmf := (isExtremalGraph_iff.mp hExt).1
  have hGcyc : G.IsLongCycleFree a := (isCycleMatchingFree_iff.mp hGcmf).1
  have hGmatch : G.matchingNumber ≤ s := (isCycleMatchingFree_iff.mp hGcmf).2
  have hconn : G.Connected :=
    hN₂ G (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hn) hExt
  obtain ⟨X, hX⟩ := (tutte_berge_le_iff G).mp hGmatch
  obtain ⟨S₀, Y, hS₀X, hYI, hS₀card, hYcard, hS₀clq, hYNbr⟩ :=
    hN₁ G X (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hn) hExt hX
  have hdisj : Disjoint S₀ Y := (disjoint_ISet G X).mono hS₀X hYI
  -- Step 1: S₀ ∪ Y is 2-vertex-connected in G, hence lies in a block B₁ of G
  let U : Set V := (S₀ ∪ Y : Finset V)
  have hU_2conn : (G.induce U).IsVertexConnected 2 := by
    rw [SimpleGraph.isVertexConnected_iff]
    refine ⟨?_, fun sSet hsSet ↦ ?_⟩
    · have hcardU : 3 ≤ (S₀ ∪ Y).card := by rw [Finset.card_union_of_disjoint hdisj]; omega
      have hUeq : Fintype.card U = (S₀ ∪ Y).card := Fintype.card_coe (S₀ ∪ Y)
      rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, hUeq]; exact_mod_cast hcardU
    · obtain ⟨u₀, hu₀, u₁, hu₁, hu₀₁⟩ := Finset.one_lt_card.mp (show 1 < S₀.card by omega)
      have hex_hub : ∃ u : S₀, (⟨u.1, Finset.mem_union_left Y u.2⟩ : U) ∉ sSet := by
        by_cases h0 : (⟨u₀, Finset.mem_union_left Y hu₀⟩ : U) ∈ sSet
        · by_cases h1 : (⟨u₁, Finset.mem_union_left Y hu₁⟩ : U) ∈ sSet
          · exfalso
            have h2 : (2 : ℕ∞) ≤ sSet.encard :=
              calc (2 : ℕ∞) = ({⟨u₀, Finset.mem_union_left Y hu₀⟩,
                    ⟨u₁, Finset.mem_union_left Y hu₁⟩} : Set U).encard := by
                      rw [Set.encard_pair (fun h ↦ hu₀₁ (congrArg Subtype.val h))]
                _ ≤ sSet.encard := Set.encard_le_encard fun x hx ↦ by
                    rcases hx with rfl | rfl <;> assumption
            exact not_le_of_gt hsSet h2
          · exact ⟨⟨u₁, hu₁⟩, h1⟩
        · exact ⟨⟨u₀, hu₀⟩, h0⟩
      obtain ⟨⟨hub, hhubS⟩, hhub_not⟩ := hex_hub
      let hubU : U := ⟨hub, Finset.mem_union_left Y hhubS⟩
      have hreach : ∀ x : (sSetᶜ : Set U),
          ((G.induce U).induce sSetᶜ).Reachable ⟨hubU, hhub_not⟩ x := fun x ↦ by
        by_cases hx : x.1.1 = hub
        · exact (Subtype.ext (Subtype.ext hx) : x = ⟨hubU, hhub_not⟩) ▸ SimpleGraph.Reachable.rfl
        · refine SimpleGraph.Adj.reachable ?_
          rcases Finset.mem_union.mp (Finset.mem_coe.mp x.1.2) with hxS | hxY
          · exact hS₀clq hhubS hxS (Ne.symm hx)
          · exact ((SimpleGraph.mem_neighborFinset G x.1.1 hub).mp
              (by rw [hYNbr x.1.1 hxY]; exact hhubS)).symm
      intro x y; exact (hreach x).symm.trans (hreach y)
  have hU_props := SimpleGraph.isVertexConnected_two_iff.mp hU_2conn
  obtain ⟨B₁, hB₁, hUB₁⟩ := SimpleGraph.exists_isBlock_superset hU_props.2.1 hU_props.2.2
  have hS₀B₁ : (S₀ : Set V) ⊆ B₁ :=
    fun v hv ↦ hUB₁ (Finset.mem_coe.mpr (Finset.mem_union_left Y hv))
  have hYB₁ : (Y : Set V) ⊆ B₁ :=
    fun v hv ↦ hUB₁ (Finset.mem_coe.mpr (Finset.mem_union_right S₀ hv))
  obtain ⟨s₁, hs₁S₀⟩ := Finset.card_pos.mp (show 0 < S₀.card by omega)
  -- Step 2: Construct star graph S = St(G, B₁, s₁)
  obtain ⟨S, instS, d, hd0, hSindB₁, hdh, _, hLem21, hScyc_of, hSclq_eq⟩ :=
    exists_starGraph_of_connected G (le_trans (le_max_right _ _) hn) hconn B₁ hB₁ s₁ (hS₀B₁ hs₁S₀)
  have hSNbrY : ∀ y ∈ Y, ∀ z : V, S.Adj y z ↔ z ∈ S₀ := fun y hy z ↦ by
    have hyB₁ : y ∈ B₁ := hYB₁ hy
    have hy_ne_s₁ : y ≠ s₁ := fun h ↦ Finset.disjoint_left.mp hdisj hs₁S₀ (h ▸ hy)
    have hSB₁_adj : ∀ u v : V, (hu : u ∈ B₁) → (hv : v ∈ B₁) → (S.Adj u v ↔ G.Adj u v) :=
      fun u v hu hv ↦
        iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hSindB₁) ⟨u, hu⟩) ⟨v, hv⟩)
    refine ⟨fun hSyz ↦ ?_, fun hzS₀ ↦ (hSB₁_adj y z hyB₁ (hS₀B₁ hzS₀)).mpr
      ((SimpleGraph.mem_neighborFinset G y z).mp (by rw [hYNbr y hy]; exact hzS₀))⟩
    obtain ⟨i, hyi, hzi⟩ := d.adj_iff y z hSyz
    have hi0 : i = ⟨0, d.h_pos⟩ :=
      d.eq_of_mem_of_ne hyi (Finset.mem_coe.mp (hd0.symm ▸ hyB₁)) hy_ne_s₁
    subst hi0
    have hGyz := (hSB₁_adj y z hyB₁ (hd0 ▸ Finset.mem_coe.mpr hzi)).mp hSyz
    rw [← hYNbr y hy]; exact (SimpleGraph.mem_neighborFinset G y z).mpr hGyz
  -- Step 3: S.matchingNumber ≤ G.matchingNumber
  have hS_match_le : S.matchingNumber ≤ G.matchingNumber := by
    obtain ⟨M, hM, _, hMcard⟩ := SimpleGraph.cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (SimpleGraph.cliqueUnion_two_isContained_matchingNumber S)
    rw [← hMcard]
    by_cases hcond : s₁ ∉ M.verts ∨ ∃ v ∈ B₁, M.Adj s₁ v
    · exact hLem21 M hM hcond
    · push Not at hcond; obtain ⟨hs₁M, hnoB₁⟩ := hcond; obtain ⟨u, hMu, hMu_uniq⟩ := hM hs₁M
      let YM : Finset V := Y.filter fun y ↦ y ∈ M.verts
      have hYM_le : YM.card ≤ a₀ := by
        rw [← hS₀card]
        refine Finset.card_le_card_of_injOn
          (fun y ↦ if hy : y ∈ M.verts then (hM hy).choose else s₁) ?_ ?_
        · intro y hy; have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
          simp only [hy'.2, dite_true, Finset.mem_coe]
          exact (hSNbrY y hy'.1 _).mp (M.adj_sub (hM hy'.2).choose_spec.1)
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)
          have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)
          simp only [h1.2, h2.2, dite_true] at heq
          have hz1 : M.Adj (hM h1.2).choose y₁ := (hM h1.2).choose_spec.1.symm
          have hz2 : M.Adj (hM h1.2).choose y₂ := (heq ▸ (hM h2.2).choose_spec.1).symm
          exact (hM (M.edge_vert hz1)).unique hz1 hz2
      have hex_x : ∃ x ∈ Y, x ∉ M.verts := by
        by_contra hall; push Not at hall
        have := Finset.card_le_card (show Y ⊆ YM from fun y hy ↦
          Finset.mem_filter.mpr ⟨hy, hall y hy⟩); omega
      obtain ⟨x, hxY, hx_notM⟩ := hex_x
      have hs₁x_S : S.Adj s₁ x := ((hSNbrY x hxY s₁).mpr hs₁S₀).symm
      let M' : S.Subgraph :=
        { verts := insert x (M.verts \ {u})
          Adj := fun a b ↦
            (a = s₁ ∧ b = x) ∨ (a = x ∧ b = s₁) ∨ (a ≠ s₁ ∧ b ≠ s₁ ∧ a ≠ u ∧ b ≠ u ∧ M.Adj a b)
          adj_sub := fun h ↦ by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, _, hMab⟩
            · exact hs₁x_S
            · exact hs₁x_S.symm
            · exact M.adj_sub hMab
          edge_vert := fun {a b} h ↦ by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hau, _, hMab⟩
            · exact Set.mem_insert_of_mem _ ⟨hs₁M, (M.adj_sub hMu).ne⟩
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ ⟨M.edge_vert hMab, hau⟩
          symm := ⟨fun a b h ↦ by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4, hMab⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr ⟨h2, h1, h4, h3, hMab.symm⟩)⟩ }
      have hM' : M'.IsMatching := fun a ha ↦ by
        rcases Set.mem_insert_iff.mp ha with rfl | ⟨haM, hau⟩
        · refine ⟨s₁, Or.inr (Or.inl ⟨rfl, rfl⟩), fun b hb ↦ ?_⟩
          rcases hb with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, hMab⟩
          · exact (hs₁x_S.ne h1.symm).elim
          · rfl
          · exact (hx_notM (M.edge_vert hMab)).elim
        · by_cases has₁ : a = s₁
          · subst has₁; refine ⟨x, Or.inl ⟨rfl, rfl⟩, fun b hb ↦ ?_⟩
            rcases hb with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _, _, _, _⟩
            · rfl
            · exact (hs₁x_S.ne h1).elim
            · exact (h1 rfl).elim
          · obtain ⟨b, hMab, hMb_uniq⟩ := hM haM
            have hbs₁ : b ≠ s₁ := fun h ↦ hau (hMu_uniq a (h ▸ hMab.symm))
            have hbu : b ≠ u := fun h ↦
              has₁ ((hM (M.edge_vert hMu.symm)).unique (h ▸ hMab.symm) hMu.symm)
            refine ⟨b, Or.inr (Or.inr ⟨has₁, hbs₁, hau, hbu, hMab⟩), fun c hc ↦ ?_⟩
            rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, hMac⟩
            · exact (has₁ h1).elim
            · exact (hx_notM (h1 ▸ haM)).elim
            · exact hMb_uniq c hMac
      have hM'_card : M'.coe.edgeSet.ncard = M.coe.edgeSet.ncard := by
        have hM1 := two_mul_ncard_edgeSet_of_isMatching hM
        have hM2 := two_mul_ncard_edgeSet_of_isMatching hM'
        have hverts_eq : Nat.card M'.verts = Nat.card M.verts := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            ← Set.toFinset_card M'.verts, ← Set.toFinset_card M.verts]
          have hfin : M'.verts.toFinset = insert x (M.verts.toFinset.erase u) := by
            ext v
            simp only [Set.mem_toFinset, Finset.mem_insert, Finset.mem_erase, M',
              Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
            tauto
          rw [hfin, Finset.card_insert_of_notMem (by simp [hx_notM]),
            Finset.card_erase_of_mem (Set.mem_toFinset.mpr (M.edge_vert hMu.symm))]
          have hpos : 1 ≤ M.verts.toFinset.card :=
            Finset.card_pos.mpr ⟨u, Set.mem_toFinset.mpr (M.edge_vert hMu.symm)⟩
          omega
        omega
      rw [← hM'_card]; exact hLem21 M' hM' (Or.inr ⟨x, hYB₁ hxY, Or.inl ⟨rfl, rfl⟩⟩)
  -- Step 4: S is extremal, B₁ is 2-connected, ν(B₁) ≥ a₀, and s₁ is covered by every max matching
  have hS_ext : IsExtremalGraph S r a s := by
    rw [isExtremalGraph_iff, isCycleMatchingFree_iff]
    exact ⟨⟨hScyc_of a hGcyc, le_trans hS_match_le hGmatch⟩,
      (hSclq_eq r hr2).trans (isExtremalGraph_iff.mp hExt).2⟩
  set B₀ : Finset V := d.blocks ⟨0, d.h_pos⟩
  have hB₀_2conn : (S.induce (B₀ : Set V)).IsVertexConnected 2 := by
    refine d.isVertexConnected_two_of_three_le ?_
    have hsub : S₀ ∪ Y ⊆ B₀ := fun v hv ↦
      Finset.mem_coe.mp (hd0.symm ▸ hUB₁ (Finset.mem_coe.mpr hv))
    calc 3 ≤ (S₀ ∪ Y).card := by rw [Finset.card_union_of_disjoint hdisj]; omega
      _ ≤ B₀.card := Finset.card_le_card hsub
  have ha₀_le_B₀ : a₀ ≤ (S.induce (B₀ : Set V)).matchingNumber := by
    obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq (show a₀ ≤ Y.card by omega)
    let eS : Fin a₀ ≃ S₀ := (Fintype.equivFinOfCardEq (by simp [hS₀card, a₀])).symm
    let eY : Fin a₀ ≃ Y' := (Fintype.equivFinOfCardEq (by simp [hY'card])).symm
    let fB : Fin a₀ → (B₀ : Set V) :=
      fun i ↦ ⟨(eS i).1, Finset.mem_coe.mp (hd0.symm ▸ hS₀B₁ (eS i).2)⟩
    let gB : Fin a₀ → (B₀ : Set V) := fun i ↦
      ⟨(eY i).1, Finset.mem_coe.mp (hd0.symm ▸ hYB₁ (hY'sub (eY i).2))⟩
    rw [SimpleGraph.le_matchingNumber_iff, SimpleGraph.cliqueUnion_two_isContained_iff]
    refine ⟨fB, gB,
      fun _ _ h ↦ eS.injective (Subtype.ext (congrArg (fun x : (B₀ : Set V) ↦ x.1) h)),
      fun _ _ h ↦ eY.injective (Subtype.ext (congrArg (fun x : (B₀ : Set V) ↦ x.1) h)),
      fun i j h ↦ Finset.disjoint_left.mp hdisj (eS i).2
        ((congrArg Subtype.val h) ▸ hY'sub (eY j).2),
      fun i ↦ ((hSNbrY (eY i).1 (hY'sub (eY i).2) (eS i).1).mpr (eS i).2).symm⟩
  let s₁B₀ : (B₀ : Set V) := ⟨s₁, d.s₁_mem ⟨0, d.h_pos⟩⟩
  have hcov : ((S.induce (B₀ : Set V)).induce ({s₁B₀}ᶜ : Set (B₀ : Set V))).matchingNumber + 1 =
      (S.induce (B₀ : Set V)).matchingNumber := by
    apply le_antisymm _ (matchingNumber_delete_vertex_add_one_ge (S.induce (B₀ : Set V)) s₁B₀)
    set H0 := S.induce (B₀ : Set V)
    set H0' := H0.induce ({s₁B₀}ᶜ : Set (B₀ : Set V))
    set k := H0'.matchingNumber
    obtain ⟨f, g, hf, hg, hfg, hadj⟩ := SimpleGraph.cliqueUnion_two_isContained_iff.mp
      (SimpleGraph.le_matchingNumber_iff.mp (le_refl k))
    let hitY : Finset V := Y.filter fun y ↦ (∃ i, (f i).1.1 = y) ∨ (∃ i, (g i).1.1 = y)
    have hhit_le : hitY.card ≤ a₀ := by
      rw [← hS₀card]
      let partner : V → V := fun y ↦
        if h1 : ∃ i, (f i).1.1 = y then (g h1.choose).1.1
        else if h2 : ∃ i, (g i).1.1 = y then (f h2.choose).1.1
        else s₁
      refine Finset.card_le_card_of_injOn partner ?_ ?_
      · intro y hy; have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        dsimp only [partner]; split_ifs with h1 h2
        · have hs : S.Adj (f h1.choose).1.1 (g h1.choose).1.1 := hadj h1.choose
          rw [h1.choose_spec] at hs; exact (hSNbrY y hy'.1 _).mp hs
        · have hs : S.Adj (g h2.choose).1.1 (f h2.choose).1.1 := (hadj h2.choose).symm
          rw [h2.choose_spec] at hs; exact (hSNbrY y hy'.1 _).mp hs
        · exact (hy'.2.elim h1 h2).elim
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).2
        dsimp only [partner] at heq
        by_cases a1 : ∃ i, (f i).1.1 = y₁ <;> by_cases b1 : ∃ i, (f i).1.1 = y₂
        · simp only [a1, b1, dite_true] at heq
          exact a1.choose_spec.symm.trans ((hg (Subtype.ext (Subtype.ext heq))) ▸ b1.choose_spec)
        · have b2 : ∃ i, (g i).1.1 = y₂ := h2.resolve_left b1
          simp only [a1, b1, b2, dite_true, dite_false] at heq
          exact (hfg b2.choose a1.choose (Subtype.ext (Subtype.ext heq.symm))).elim
        · have a2 : ∃ i, (g i).1.1 = y₁ := h1.resolve_left a1
          simp only [a1, a2, b1, dite_true, dite_false] at heq
          exact (hfg a2.choose b1.choose (Subtype.ext (Subtype.ext heq))).elim
        · have a2 : ∃ i, (g i).1.1 = y₁ := h1.resolve_left a1
          have b2 : ∃ i, (g i).1.1 = y₂ := h2.resolve_left b1
          simp only [a1, a2, b1, b2, dite_true, dite_false] at heq
          exact a2.choose_spec.symm.trans ((hf (Subtype.ext (Subtype.ext heq))) ▸ b2.choose_spec)
    have hex_y0 : ∃ y₀ ∈ Y, (∀ i, (f i).1.1 ≠ y₀) ∧ (∀ i, (g i).1.1 ≠ y₀) := by
      by_contra hall; push Not at hall
      have hsub : Y ⊆ hitY := fun y hy ↦ Finset.mem_filter.mpr ⟨hy, by
        by_cases h1 : ∃ i, (f i).1.1 = y
        · exact Or.inl h1
        · push Not at h1; exact Or.inr (hall y hy h1)⟩
      have := Finset.card_le_card hsub; omega
    obtain ⟨y₀, hy₀Y, hy₀f, hy₀g⟩ := hex_y0
    let y₀B₀ : (B₀ : Set V) := ⟨y₀, Finset.mem_coe.mp (hd0.symm ▸ hYB₁ hy₀Y)⟩
    let f' : Fin (k + 1) → (B₀ : Set V) := fun i ↦ if hi : i.1 < k then (f ⟨i.1, hi⟩).1 else s₁B₀
    let g' : Fin (k + 1) → (B₀ : Set V) := fun i ↦ if hi : i.1 < k then (g ⟨i.1, hi⟩).1 else y₀B₀
    rw [SimpleGraph.le_matchingNumber_iff, SimpleGraph.cliqueUnion_two_isContained_iff]
    refine ⟨f', g', ?_, ?_, ?_, ?_⟩
    · intro i j heq; dsimp only [f'] at heq; split_ifs at heq with hi hj hj
      · have hv : (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ := hf (Subtype.ext heq)
        exact Fin.ext (congrArg (fun x : Fin k ↦ x.1) hv)
      · exact ((f ⟨i.1, hi⟩).2 heq).elim
      · exact ((f ⟨j.1, hj⟩).2 heq.symm).elim
      · exact Fin.ext (by omega)
    · intro i j heq; dsimp only [g'] at heq; split_ifs at heq with hi hj hj
      · have hv : (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ := hg (Subtype.ext heq)
        exact Fin.ext (congrArg (fun x : Fin k ↦ x.1) hv)
      · exact (hy₀g ⟨i.1, hi⟩ (congrArg Subtype.val heq)).elim
      · exact (hy₀g ⟨j.1, hj⟩ (congrArg Subtype.val heq.symm)).elim
      · exact Fin.ext (by omega)
    · intro i j heq; dsimp only [f', g'] at heq; split_ifs at heq with hi hj hj
      · exact hfg ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Subtype.ext heq)
      · exact hy₀f ⟨i.1, hi⟩ (congrArg Subtype.val heq)
      · exact (g ⟨j.1, hj⟩).2 heq.symm
      · have hval : s₁ = y₀ := congrArg Subtype.val heq
        exact Finset.disjoint_left.mp hdisj hs₁S₀ (hval ▸ hy₀Y)
    · intro i; dsimp only [f', g']; split_ifs with hi
      · exact hadj ⟨i.1, hi⟩
      · exact ((hSNbrY y₀ hy₀Y s₁).mpr hs₁S₀).symm
  exact ⟨S₀, Y, B₁, s₁, hs₁S₀, S, instS, d, hB₁, hS₀B₁, hYB₁, hS₀card, hS₀clq, hYNbr, hYcard,
    hd0, hSindB₁, hdh, hS_ext, hB₀_2conn, ha₀_le_B₀, hcov, d.matchingNumber_eq_of_covered hcov⟩

end Papers.arxiv_2412_18853
