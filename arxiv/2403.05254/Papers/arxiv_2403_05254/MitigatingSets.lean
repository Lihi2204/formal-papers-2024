module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Reza Hosseini Dolatabadi,
   Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei, "On the Δ-edge stability number of
   graphs", arXiv:2403.05254 (v1), https://arxiv.org/abs/2403.05254, DOI:
   https://doi.org/10.1016/j.ejc.2025.104167. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2403_05254.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Tactic.FinCases

/-!
# Path-Component Mitigating Subgraphs and Independence Bound

This module formalizes the first part of Section 2 (`\label{thm:components}`) of Akbari,
Hosseini Dolatabadi, Jamaali, Klavžar, and Movarraei (`arXiv:2403.05254v1`) on canonical
`Mathlib` and `PaperLib` `SimpleGraph` carriers under standard Lean axioms:

- **Path-component mitigating subgraphs (`\label{thm:components}` (i))**:
  - `exists_min_isMitigatingSet_components_pathGraph`,
    `exists_isMitigatingSet_components_pathGraph`: every finite simple graph `G ≠ ⊥` admits a
    minimum mitigating set whose edge-induced subgraph has every connected component isomorphic to
    `pathGraph 2` or `pathGraph 3`.
- **Independence-number upper bound and sharpness (`\label{thm:components}` (ii))**:
  - `edgeStability_le_card_sub_indepNum`:
    `edgeStability G ≤ Fintype.card V - G.indepNum`.
  - `edgeStability_eq_card_sub_indepNum_of_isBipartiteWith`,
    `edgeStability_eq_card_sub_indepNum_of_isBipartite`: sharpness of the independence-number
    bound for regular bipartite graphs admitting a perfect matching.
  - Concrete witnesses: `edgeStability_eq_card_sub_indepNum_top_fin_two` (`K₂`) and
    `edgeStability_eq_card_sub_indepNum_cycleGraph_four` (`C₄`).

## Source correspondence

- `\label{thm:components}` (i) (`main.tex`, lines 123–142):
  `exists_isMitigatingSet_components_pathGraph`,
  `exists_min_isMitigatingSet_components_pathGraph`.
- `\label{thm:components}` (ii) (`main.tex`, lines 128, 144–148):
  `edgeStability_le_card_sub_indepNum`,
  `edgeStability_eq_card_sub_indepNum_of_isBipartiteWith`,
  `edgeStability_eq_card_sub_indepNum_of_isBipartite`,
  `edgeStability_eq_card_sub_indepNum_top_fin_two`,
  `edgeStability_eq_card_sub_indepNum_cycleGraph_four`.
-/

public section

namespace Papers.arxiv_2403_05254

open Finset SimpleGraph

/-! ### 1. Hall Matching Lemma for Independent Subsets of the Core -/

section HallCore

variable {V : Type*}

private lemma maxDegree_pos_of_ne_bot' [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) : 0 < G.maxDegree :=
  Nat.pos_of_ne_zero (maxDegree_eq_zero_iff.not.mpr hG)

private lemma hall_matching_of_subset_core_indep [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) {A : Finset V} (hA_core : A ⊆ core G)
    (hA_indep : G.IsIndepSet (A : Set V)) :
    ∃ M : Finset (Sym2 V),
      G.IsMatchingSet (M : Set (Sym2 V)) ∧
      M.card = A.card ∧
      (∀ e ∈ M, ∃ a ∈ A, ∃ b ∉ A, e = s(a, b)) ∧
      ∀ a ∈ A, ∃! e ∈ M, a ∈ e := by
  classical
  have hmax_pos : 0 < G.maxDegree := maxDegree_pos_of_ne_bot' hG
  let B : SimpleGraph V := G.between (A : Set V) (A : Set V)ᶜ
  have hBip : B.IsBipartiteWith (A : Set V) (A : Set V)ᶜ :=
    between_isBipartiteWith disjoint_compl_right
  have hB_nbhd : ∀ a ∈ A, B.neighborSet a = G.neighborSet a := by
    intro a ha
    ext b
    simp only [mem_neighborSet, B, between_adj, Set.mem_compl_iff, Finset.mem_coe]
    refine ⟨And.left, fun hadj ↦ ⟨hadj, Or.inl ⟨ha, fun hb ↦ ?_⟩⟩⟩
    exact hA_indep ha hb (G.ne_of_adj hadj) hadj
  have hhall : ∀ s ⊆ (A : Set V), s.ncard ≤ (⋃ x ∈ s, B.neighborSet x).ncard := by
    intro s hsA
    let S : Finset V := s.toFinset
    let Tset : Set V := ⋃ x ∈ s, B.neighborSet x
    let T : Finset V := Tset.toFinset
    have hS_sub : S ⊆ A := fun x hx ↦ hsA (Set.mem_toFinset.mp hx)
    have hleft : ∑ x ∈ S, (T.filter fun y ↦ G.Adj x y).card = S.card * G.maxDegree := by
      have hterm : ∀ x ∈ S, (T.filter fun y ↦ G.Adj x y).card = G.maxDegree := fun x hxS ↦ by
        have hxA : x ∈ A := hS_sub hxS
        have hsub : T.filter (fun y ↦ G.Adj x y) = G.neighborFinset x := by
          ext y
          simp only [Finset.mem_filter, mem_neighborFinset, T, Set.mem_toFinset, Tset,
            Set.mem_iUnion, mem_neighborSet]
          refine ⟨And.right, fun hadj ↦ ⟨⟨x, Set.mem_toFinset.mp hxS, ?_⟩, hadj⟩⟩
          change y ∈ B.neighborSet x
          rw [hB_nbhd x hxA]
          exact hadj
        rw [hsub, G.card_neighborFinset_eq_degree, mem_core.mp (hA_core hxA)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hright : ∑ y ∈ T, (S.filter fun x ↦ G.Adj x y).card ≤ T.card * G.maxDegree := by
      calc
        ∑ y ∈ T, (S.filter fun x ↦ G.Adj x y).card
            ≤ ∑ y ∈ T, G.degree y := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun x hx ↦
            (mem_neighborFinset G y x).mpr (Finset.mem_filter.mp hx).2.symm
        _ ≤ ∑ _y ∈ T, G.maxDegree := Finset.sum_le_sum fun y _ ↦ G.degree_le_maxDegree y
        _ = T.card * G.maxDegree := by simp
    have hswap : ∑ x ∈ S, (T.filter fun y ↦ G.Adj x y).card =
        ∑ y ∈ T, (S.filter fun x ↦ G.Adj x y).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hle : S.card ≤ T.card :=
      Nat.le_of_mul_le_mul_right (hleft ▸ hswap ▸ hright) hmax_pos
    simpa [S, T, Set.ncard_eq_toFinset_card'] using hle
  obtain ⟨Msub, hMverts, hMmatch⟩ := exists_isMatching_of_forall_ncard_le hBip hhall
  let M : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e ∈ Msub.edgeSet
  have hM_set : G.IsMatchingSet (M : Set (Sym2 V)) := by
    have hsub_match : (M : Set (Sym2 V)) ⊆ Msub.edgeSet := fun e he ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, M] at he
      exact he.2
    have hBM : B.IsMatchingSet Msub.edgeSet := hMmatch.isMatchingSet_edgeSet
    have hBM' : B.IsMatchingSet (M : Set (Sym2 V)) := hBM.mono hsub_match
    exact hBM'.of_le between_le
  have hM_ends : ∀ e ∈ M, ∃ a ∈ A, ∃ b ∉ A, e = s(a, b) := by
    intro e he
    have heMsub : e ∈ Msub.edgeSet := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with | _ u v =>
    have huvB : B.Adj u v := Msub.edgeSet_subset heMsub
    rcases huvB.2 with ⟨huA, hvA⟩ | ⟨huA, hvA⟩
    · exact ⟨u, huA, v, hvA, rfl⟩
    · exact ⟨v, hvA, u, huA, Sym2.eq_swap⟩
  have hM_uniq : ∀ a ∈ A, ∃! e ∈ M, a ∈ e := by
    intro a haA
    obtain ⟨b, habMsub, hab_uniq⟩ := hMmatch (hMverts haA)
    have habB : B.Adj a b := Msub.adj_sub habMsub
    have habG : G.Adj a b := habB.1
    refine ⟨s(a, b), ⟨Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr habG, habMsub⟩,
      Sym2.mem_mk_left a b⟩, fun e ⟨heM, hae⟩ ↦ ?_⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hae
    have hawMsub : Msub.Adj a w := (Finset.mem_filter.mp heM).2
    rw [hab_uniq w hawMsub]
  have hpick : ∀ (e : Sym2 V) (he : e ∈ M),
      (hM_ends e he).choose ∈ A ∧ (hM_ends e he).choose ∈ e := by
    intro e he
    obtain ⟨ha, b, _, hbeq⟩ := (hM_ends e he).choose_spec
    refine ⟨ha, ?_⟩
    have hmem : (hM_ends e he).choose ∈ s((hM_ends e he).choose, b) := Sym2.mem_mk_left _ b
    rwa [← hbeq] at hmem
  have hM_card : M.card = A.card := by
    refine Finset.card_bij (fun e he ↦ (hM_ends e he).choose)
      (fun e he ↦ (hpick e he).1) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) fun a haA ↦ ?_
    · exact hM_set.eq_of_mem (Finset.mem_coe.mpr he₁) (Finset.mem_coe.mpr he₂)
        (hpick e₁ he₁).2 (heq ▸ (hpick e₂ he₂).2)
    · obtain ⟨e, ⟨heM, hae⟩, _⟩ := hM_uniq a haA
      refine ⟨e, heM, ?_⟩
      obtain ⟨b', hb'A, he_eq⟩ := (hM_ends e heM).choose_spec.2
      rw [he_eq] at hae
      exact (Sym2.mem_iff.mp hae).elim Eq.symm fun hb' ↦ (hb'A (hb' ▸ haA)).elim
  exact ⟨M, hM_set, hM_card, hM_ends, hM_uniq⟩

end HallCore

/-! ### 2. Path-Component Mitigating Subgraphs and Independence Bound -/

section ComponentsAndIndep

variable {V : Type*}

private lemma isIndepSet_core_sdiff_edgeMatchingVerts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M₀ : Finset (Sym2 ↥(core G : Set V))}
    (hM₀ : (G.induce (core G : Set V)).IsMatchingSet (M₀ : Set (Sym2 ↥(core G : Set V))))
    (hM₀_max : M₀.card = (G.induce (core G : Set V)).maxMatchingSize) :
    G.IsIndepSet ((core G \ edgeMatchingVerts (M₀.image (Sym2.map Subtype.val)) : Finset V) :
      Set V) := by
  classical
  let H := G.induce (core G : Set V)
  intro u hu v hv _ huv
  rw [Finset.mem_coe, Finset.mem_sdiff, mem_edgeMatchingVerts_iff] at hu hv
  let u' : ↥(core G : Set V) := ⟨u, hu.1⟩
  let v' : ↥(core G : Set V) := ⟨v, hv.1⟩
  have he_not : s(u', v') ∉ M₀ := fun hmem ↦
    hu.2 ⟨s(u, v), Finset.mem_image.mpr ⟨s(u', v'), hmem, rfl⟩, Sym2.mem_mk_left u v⟩
  have hins : H.IsMatchingSet ((insert s(u', v') M₀ : Finset _) : Set _) := by
    rw [Finset.coe_insert, isMatchingSet_iff]
    refine ⟨Set.insert_subset (show H.Adj u' v' from huv) hM₀.1, fun e₁ he₁ e₂ he₂ hne12 ↦ ?_⟩
    have disj_pair : ∀ x ∈ M₀,
        Disjoint (s(u', v') : Set ↥(core G : Set V)) (x : Set ↥(core G : Set V)) := fun x hx ↦
      Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        rcases Sym2.mem_iff.mp hz₁ with rfl | rfl
        · exact hu.2 ⟨x.map Subtype.val, Finset.mem_image_of_mem _ hx,
            Sym2.mem_map.mpr ⟨u', hz₂, rfl⟩⟩
        · exact hv.2 ⟨x.map Subtype.val, Finset.mem_image_of_mem _ hx,
            Sym2.mem_map.mpr ⟨v', hz₂, rfl⟩⟩
    rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
    · exact (hne12 rfl).elim
    · exact disj_pair e₂ he₂
    · exact (disj_pair e₁ he₁).symm
    · exact hM₀.2 he₁ he₂ hne12
  have hcard_le : (insert s(u', v') M₀).card ≤ H.maxMatchingSize := hins.card_le_maxMatchingSize
  change (insert s(u', v') M₀).card ≤ (G.induce (core G : Set V)).maxMatchingSize at hcard_le
  rw [Finset.card_insert_of_notMem he_not, hM₀_max] at hcard_le
  omega

private lemma no_two_match_edges_meet_core_edge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₀ : Finset (Sym2 ↥(core G : Set V))}
    (hM₀ : (G.induce (core G : Set V)).IsMatchingSet (M₀ : Set (Sym2 ↥(core G : Set V))))
    (hM₀_max : M₀.card = (G.induce (core G : Set V)).maxMatchingSize)
    {M' : Finset (Sym2 V)}
    (hM' : G.IsMatchingSet (M' : Set (Sym2 V)))
    (hM'_ends : ∀ e ∈ M',
      ∃ a ∈ core G \ edgeMatchingVerts (M₀.image (Sym2.map Subtype.val)), ∃ b, e = s(a, b))
    {u v : ↥(core G : Set V)} (huv : s(u, v) ∈ M₀)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M') (he₂ : e₂ ∈ M') (hu₁ : u.1 ∈ e₁) (hv₂ : v.1 ∈ e₂) :
    False := by
  classical
  let H := G.induce (core G : Set V)
  obtain ⟨a₁, ha₁A, b₁, rfl⟩ := hM'_ends e₁ he₁
  obtain ⟨a₂, ha₂A, b₂, rfl⟩ := hM'_ends e₂ he₂
  have hau_ne : u.1 ≠ a₁ := fun h ↦ (Finset.mem_sdiff.mp ha₁A).2
    (mem_edgeMatchingVerts_iff.mpr
      ⟨s(u.1, v.1), Finset.mem_image_of_mem _ huv, h ▸ Sym2.mem_mk_left _ _⟩)
  have hbv_ne : v.1 ≠ a₂ := fun h ↦ (Finset.mem_sdiff.mp ha₂A).2
    (mem_edgeMatchingVerts_iff.mpr
      ⟨s(u.1, v.1), Finset.mem_image_of_mem _ huv, h ▸ Sym2.mem_mk_right _ _⟩)
  have hb₁_eq : b₁ = u.1 := (Sym2.mem_iff.mp hu₁).elim (fun h ↦ (hau_ne h).elim) Eq.symm
  have hb₂_eq : b₂ = v.1 := (Sym2.mem_iff.mp hv₂).elim (fun h ↦ (hbv_ne h).elim) Eq.symm
  subst hb₁_eq hb₂_eq
  have hne_a : a₁ ≠ a₂ := fun h ↦ by
    have heq := hM'.eq_of_mem he₁ he₂ (Sym2.mem_mk_left a₁ u.1) (h ▸ Sym2.mem_mk_left a₂ v.1)
    have huv_eq : u.1 = v.1 := by
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact (hau_ne (h2.trans h.symm)).elim
    exact (H.ne_of_adj (hM₀.1 huv)) (Subtype.ext huv_eq)
  let a₁' : ↥(core G : Set V) := ⟨a₁, (Finset.mem_sdiff.mp ha₁A).1⟩
  let a₂' : ↥(core G : Set V) := ⟨a₂, (Finset.mem_sdiff.mp ha₂A).1⟩
  have ha₁'_not : ∀ e ∈ M₀, a₁' ∉ e := fun e he hmem ↦
    (Finset.mem_sdiff.mp ha₁A).2 (mem_edgeMatchingVerts_iff.mpr
      ⟨e.map Subtype.val, Finset.mem_image_of_mem _ he, Sym2.mem_map.mpr ⟨a₁', hmem, rfl⟩⟩)
  have ha₂'_not : ∀ e ∈ M₀, a₂' ∉ e := fun e he hmem ↦
    (Finset.mem_sdiff.mp ha₂A).2 (mem_edgeMatchingVerts_iff.mpr
      ⟨e.map Subtype.val, Finset.mem_image_of_mem _ he, Sym2.mem_map.mpr ⟨a₂', hmem, rfl⟩⟩)
  let M₁ : Finset (Sym2 ↥(core G : Set V)) :=
    insert s(a₁', u) (insert s(a₂', v) (M₀.erase s(u, v)))
  have mem_erase_not_uv : ∀ e ∈ M₀.erase s(u, v), u ∉ e ∧ v ∉ e := fun e he ↦ by
    obtain ⟨hne_uv, heM₀⟩ := Finset.mem_erase.mp he
    exact ⟨fun hu' ↦ hne_uv (hM₀.eq_of_mem heM₀ huv hu' (Sym2.mem_mk_left _ _)),
           fun hv' ↦ hne_uv (hM₀.eq_of_mem heM₀ huv hv' (Sym2.mem_mk_right _ _))⟩
  have hne_uv' : u ≠ v := H.ne_of_adj (hM₀.1 huv)
  have hne_a12' : a₁' ≠ a₂' := fun h ↦ hne_a (congrArg Subtype.val h)
  have hne_a1v : a₁' ≠ v := fun h ↦ (Finset.mem_sdiff.mp ha₁A).2
    (mem_edgeMatchingVerts_iff.mpr ⟨s(u.1, v.1), Finset.mem_image_of_mem _ huv,
      (congrArg Subtype.val h).symm ▸ Sym2.mem_mk_right _ _⟩)
  have hne_a2u : a₂' ≠ u := fun h ↦ (Finset.mem_sdiff.mp ha₂A).2
    (mem_edgeMatchingVerts_iff.mpr ⟨s(u.1, v.1), Finset.mem_image_of_mem _ huv,
      (congrArg Subtype.val h).symm ▸ Sym2.mem_mk_left _ _⟩)
  have disj12 :
      Disjoint (s(a₁', u) : Set ↥(core G : Set V)) (s(a₂', v) : Set ↥(core G : Set V)) :=
    Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h
      · exact hne_a12' h
      · exact hne_a1v h
      · exact hne_a2u h.symm
      · exact hne_uv' h
  have disj1E : ∀ e ∈ M₀.erase s(u, v),
      Disjoint (s(a₁', u) : Set ↥(core G : Set V)) (e : Set ↥(core G : Set V)) := fun e he ↦
    Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ (Sym2.mem_iff.mp hw₁).elim
      (fun h ↦ ha₁'_not e (Finset.mem_of_mem_erase he) (h ▸ hw₂))
      (fun h ↦ (mem_erase_not_uv e he).1 (h ▸ hw₂))
  have disj2E : ∀ e ∈ M₀.erase s(u, v),
      Disjoint (s(a₂', v) : Set ↥(core G : Set V)) (e : Set ↥(core G : Set V)) := fun e he ↦
    Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ (Sym2.mem_iff.mp hw₁).elim
      (fun h ↦ ha₂'_not e (Finset.mem_of_mem_erase he) (h ▸ hw₂))
      (fun h ↦ (mem_erase_not_uv e he).2 (h ▸ hw₂))
  have hM₁ : H.IsMatchingSet (M₁ : Set (Sym2 ↥(core G : Set V))) := by
    rw [isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun e₁' he₁' e₂' he₂' hne12 ↦ ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | he'
      · exact hM'.1 he₁
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · exact hM'.1 he₂
        · exact hM₀.1 (Finset.mem_of_mem_erase he'')
    · rcases Finset.mem_coe.mp he₁' |> Finset.mem_insert.mp with rfl | he₁' <;>
        rcases Finset.mem_coe.mp he₂' |> Finset.mem_insert.mp with rfl | he₂'
      · exact (hne12 rfl).elim
      · exact (Finset.mem_insert.mp he₂').elim (· ▸ disj12) (fun h ↦ disj1E _ h)
      · exact (Finset.mem_insert.mp he₁').elim (· ▸ disj12.symm) (fun h ↦ (disj1E _ h).symm)
      · rcases Finset.mem_insert.mp he₁' with rfl | he₁'' <;>
          rcases Finset.mem_insert.mp he₂' with rfl | he₂''
        · exact (hne12 rfl).elim
        · exact disj2E _ he₂''
        · exact (disj2E _ he₁'').symm
        · exact hM₀.2 (Finset.mem_of_mem_erase he₁'') (Finset.mem_of_mem_erase he₂'') hne12
  have hnotin1 : s(a₁', u) ∉ insert s(a₂', v) (M₀.erase s(u, v)) := by
    intro h
    rcases Finset.mem_insert.mp h with heq | h'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_a (congrArg Subtype.val h1)
      · exact (Finset.mem_sdiff.mp ha₁A).2 (mem_edgeMatchingVerts_iff.mpr
          ⟨s(u.1, v.1), Finset.mem_image_of_mem _ huv,
            (congrArg Subtype.val h1) ▸ Sym2.mem_mk_right _ _⟩)
    · exact ha₁'_not _ (Finset.mem_of_mem_erase h') (Sym2.mem_mk_left _ _)
  have hnotin2 : s(a₂', v) ∉ M₀.erase s(u, v) := fun h ↦
    ha₂'_not _ (Finset.mem_of_mem_erase h) (Sym2.mem_mk_left _ _)
  have hM₁_card : M₁.card = M₀.card + 1 := by
    rw [Finset.card_insert_of_notMem hnotin1, Finset.card_insert_of_notMem hnotin2,
      Finset.card_erase_of_mem huv]
    have hpos : 0 < M₀.card := Finset.card_pos.mpr ⟨_, huv⟩
    omega
  have hle : M₁.card ≤ H.maxMatchingSize := hM₁.card_le_maxMatchingSize
  change M₁.card ≤ (G.induce (core G : Set V)).maxMatchingSize at hle
  rw [hM₁_card, hM₀_max] at hle
  omega

private lemma connectedComponent_supp_eq_of_closed {W : Type*} {H : SimpleGraph W}
    (K : H.ConnectedComponent) (T : Set W) (hT_sub : T ⊆ K.supp)
    (hne : T.Nonempty) (hclosed : ∀ x ∈ T, ∀ y, H.Adj x y → y ∈ T) :
    K.supp = T := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) hT_sub
  obtain ⟨x₀, hx₀T⟩ := hne
  obtain ⟨w⟩ := ConnectedComponent.exact (((K.mem_supp_iff x₀).mp (hT_sub hx₀T)).trans
    ((K.mem_supp_iff z).mp hz).symm)
  have hwalk : ∀ {p q : W} (wp : H.Walk p q), p ∈ T → q ∈ T := by
    intro p q wp
    induction wp with
    | nil => exact id
    | @cons _ b _ hab _ ih => intro hpT; exact ih (hclosed _ hpT _ hab)
  exact hwalk w hx₀T

private lemma component_iso_pathGraph_two {V : Type*} {H : SimpleGraph V}
    (K : H.ConnectedComponent) {x y : V} (hxy : H.Adj x y)
    (hsupp : K.supp = {x, y}) :
    Nonempty (K.toSimpleGraph ≃g pathGraph 2) := by
  classical
  have hne : x ≠ y := H.ne_of_adj hxy
  have hxK : x ∈ K.supp := by rw [hsupp]; exact Set.mem_insert x _
  have hyK : y ∈ K.supp := by rw [hsupp]; exact Set.mem_insert_of_mem x rfl
  let toF : Fin 2 → K.supp
    | 0 => ⟨x, hxK⟩
    | 1 => ⟨y, hyK⟩
  let invF : K.supp → Fin 2 := fun z ↦ if z.1 = x then 0 else 1
  let f : pathGraph 2 ≃g K.toSimpleGraph :=
    { toFun := toF
      invFun := invF
      left_inv := fun i ↦ by
        fin_cases i
        · simp [toF, invF]
        · simp [toF, invF, hne.symm]
      right_inv := fun z ↦ by
        have hz : z.1 = x ∨ z.1 = y := by
          have hz' : z.1 ∈ K.supp := z.2
          rwa [hsupp] at hz'
        rcases hz with hzx | hzy
        · ext; simp [invF, toF, hzx]
        · ext; simp [invF, toF, hzy, hne.symm]
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [toF]
        · exact iff_of_false (fun h ↦ K.toSimpleGraph.irrefl h) (by decide)
        · exact iff_of_true hxy (by decide)
        · exact iff_of_true hxy.symm (by decide)
        · exact iff_of_false (fun h ↦ K.toSimpleGraph.irrefl h) (by decide) }
  exact ⟨f.symm⟩

private lemma component_iso_pathGraph_three {V : Type*} {H : SimpleGraph V}
    (K : H.ConnectedComponent) {a u v : V} (hau : H.Adj a u) (huv : H.Adj u v)
    (hne_av : a ≠ v) (hnot : ¬ H.Adj a v) (hsupp : K.supp = {a, u, v}) :
    Nonempty (K.toSimpleGraph ≃g pathGraph 3) := by
  classical
  have hne_au : a ≠ u := H.ne_of_adj hau
  have hne_uv : u ≠ v := H.ne_of_adj huv
  have haK : a ∈ K.supp := by rw [hsupp]; simp
  have huK : u ∈ K.supp := by rw [hsupp]; simp
  have hvK : v ∈ K.supp := by rw [hsupp]; simp
  let toF : Fin 3 → K.supp
    | 0 => ⟨a, haK⟩
    | 1 => ⟨u, huK⟩
    | 2 => ⟨v, hvK⟩
  let invF : K.supp → Fin 3 := fun z ↦
    if z.1 = a then 0 else if z.1 = u then 1 else 2
  have hadj_rev : ¬ H.Adj v a := fun h ↦ hnot h.symm
  let f : pathGraph 3 ≃g K.toSimpleGraph :=
    { toFun := toF
      invFun := invF
      left_inv := fun i ↦ by
        fin_cases i
        · simp [toF, invF]
        · simp [toF, invF, hne_au.symm]
        · simp [toF, invF, hne_av.symm, hne_uv.symm]
      right_inv := fun z ↦ by
        have hz : z.1 = a ∨ z.1 = u ∨ z.1 = v := by
          have hz' : z.1 ∈ K.supp := z.2
          rwa [hsupp] at hz'
        rcases hz with hza | hzu | hzv
        · ext; simp [invF, toF, hza]
        · ext; simp [invF, toF, hzu, hne_au.symm]
        · ext; simp [invF, toF, hzv, hne_av.symm, hne_uv.symm]
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [toF]
        · exact iff_of_false (fun h ↦ K.toSimpleGraph.irrefl h) (by decide)
        · exact iff_of_true hau (by decide)
        · exact iff_of_false hnot (by decide)
        · exact iff_of_true hau.symm (by decide)
        · exact iff_of_false (fun h ↦ K.toSimpleGraph.irrefl h) (by decide)
        · exact iff_of_true huv (by decide)
        · exact iff_of_false hadj_rev (by decide)
        · exact iff_of_true huv.symm (by decide)
        · exact iff_of_false (fun h ↦ K.toSimpleGraph.irrefl h) (by decide) }
  exact ⟨f.symm⟩

private lemma edgeInducedGraph_supp_mem {G : SimpleGraph V}
    {S : Finset (Sym2 V)} {u v : V} (hs : s(u, v) ∈ S) (hadj : G.Adj u v) :
    u ∈ (SimpleGraph.fromEdgeSet ((S : Set (Sym2 V)) ∩ G.edgeSet)).support :=
  mem_support_fromEdgeSet_inter_iff.mpr ⟨v, hadj, hs⟩

private lemma core_matching_lift [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M₀ : Finset (Sym2 ↥(core G : Set V))}
    (hM₀ : (G.induce (core G : Set V)).IsMatchingSet (M₀ : Set (Sym2 ↥(core G : Set V)))) :
    G.IsMatchingSet ((M₀.image (Sym2.map Subtype.val) : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rw [isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    induction e₀ using Sym2.ind with | _ u v => exact hM₀.1 he₀
  · obtain ⟨e₀₁, he₀₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
    obtain ⟨e₀₂, he₀₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
    have hne₀ : e₀₁ ≠ e₀₂ := fun h ↦ hne (congrArg (Sym2.map Subtype.val) h)
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := Sym2.mem_map.mp hw₁
    obtain ⟨x₂, hx₂, hx₁₂⟩ := Sym2.mem_map.mp hw₂
    exact Set.disjoint_left.mp (hM₀.2 he₀₁ he₀₂ hne₀) hx₁ (Subtype.ext hx₁₂.symm ▸ hx₂)

private lemma edgeInducedGraph_components_fromA [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₀ : Finset (Sym2 ↥(core G : Set V))}
    (hM₀ : (G.induce (core G : Set V)).IsMatchingSet (M₀ : Set (Sym2 ↥(core G : Set V))))
    (hM₀_max : M₀.card = (G.induce (core G : Set V)).maxMatchingSize)
    {M' : Finset (Sym2 V)} (hM' : G.IsMatchingSet (M' : Set (Sym2 V)))
    (hM'_ends : ∀ e ∈ M',
      ∃ a ∈ core G \ edgeMatchingVerts (M₀.image (Sym2.map Subtype.val)), ∃ b, e = s(a, b))
    (hM'_uniq : ∀ a ∈ core G \ edgeMatchingVerts (M₀.image (Sym2.map Subtype.val)),
      ∃! e ∈ M', a ∈ e)
    (K : (edgeInducedGraph G ((M₀.image (Sym2.map Subtype.val) ∪ M' : Finset (Sym2 V)) :
      Set (Sym2 V))).ConnectedComponent)
    {a b : V} (haA : a ∈ core G \ edgeMatchingVerts (M₀.image (Sym2.map Subtype.val)))
    (habM' : s(a, b) ∈ M')
    (haSupp : a ∈ (SimpleGraph.fromEdgeSet
      (((M₀.image (Sym2.map Subtype.val) ∪ M' : Finset (Sym2 V)) : Set (Sym2 V)) ∩
        G.edgeSet)).support)
    (haK : ⟨a, haSupp⟩ ∈ K.supp) :
    Nonempty (K.toSimpleGraph ≃g pathGraph 2) ∨
      Nonempty (K.toSimpleGraph ≃g pathGraph 3) := by
  classical
  let M : Finset (Sym2 V) := M₀.image (Sym2.map Subtype.val)
  let S : Finset (Sym2 V) := M ∪ M'
  let H := edgeInducedGraph G (S : Set (Sym2 V))
  have hM_set : G.IsMatchingSet (M : Set (Sym2 V)) := core_matching_lift hM₀
  have habS : s(a, b) ∈ S := Finset.mem_union_right M habM'
  have habG : G.Adj a b := hM'.1 habM'
  have hbSupp : b ∈ (SimpleGraph.fromEdgeSet ((S : Set (Sym2 V)) ∩ G.edgeSet)).support :=
    edgeInducedGraph_supp_mem (Sym2.eq_swap ▸ habS) habG.symm
  have habH : H.Adj ⟨a, haSupp⟩ ⟨b, hbSupp⟩ := edgeInducedGraph_adj.mpr ⟨habG, habS⟩
  have hbK : ⟨b, hbSupp⟩ ∈ K.supp := (K.mem_supp_congr_adj habH).mp haK
  have ha_only_b : ∀ y, H.Adj ⟨a, haSupp⟩ y → y = ⟨b, hbSupp⟩ := fun y hay ↦ by
    obtain ⟨_, hyS⟩ := edgeInducedGraph_adj.mp hay
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hyS) with hyM | hyM'
    · exact False.elim ((Finset.mem_sdiff.mp haA).2
        (mem_edgeMatchingVerts_iff.mpr ⟨s(a, y.1), hyM, Sym2.mem_mk_left _ _⟩))
    · obtain ⟨e₁, _, huniq⟩ := hM'_uniq a haA
      have heq_ab : e₁ = s(a, b) := (huniq s(a, b) ⟨habM', Sym2.mem_mk_left _ _⟩).symm
      have heq_ay : e₁ = s(a, y.1) := (huniq s(a, y.1) ⟨hyM', Sym2.mem_mk_left _ _⟩).symm
      exact Subtype.ext (Sym2.congr_right.mp (heq_ay.symm.trans heq_ab))
  by_cases hbM : b ∈ edgeMatchingVerts M
  · obtain ⟨eM, heMM, hbeM⟩ := mem_edgeMatchingVerts_iff.mp hbM
    obtain ⟨e₀, he₀M₀, he₀_eq⟩ := Finset.mem_image.mp heMM
    induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    have hbuv : b = u₀.1 ∨ b = v₀.1 :=
      Sym2.mem_iff.mp (((Sym2.map_mk Subtype.val u₀ v₀).symm.trans he₀_eq) ▸ hbeM)
    wlog hbu : b = u₀.1 generalizing u₀ v₀
    · exact this v₀ u₀ (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hbuv.symm
        (hbuv.resolve_left hbu)
    subst hbu
    have he₀_eq' : s(u₀.1, v₀.1) = eM := (Sym2.map_mk Subtype.val u₀ v₀).symm.trans he₀_eq
    have heuv : s(u₀.1, v₀.1) ∈ M := he₀_eq' ▸ heMM
    have huvG : G.Adj u₀.1 v₀.1 := hM₀.1 he₀M₀
    have hcSupp : v₀.1 ∈ (SimpleGraph.fromEdgeSet ((S : Set (Sym2 V)) ∩ G.edgeSet)).support :=
      edgeInducedGraph_supp_mem (Sym2.eq_swap ▸ Finset.mem_union_left M' heuv) huvG.symm
    have hbcH : H.Adj ⟨u₀.1, hbSupp⟩ ⟨v₀.1, hcSupp⟩ :=
      edgeInducedGraph_adj.mpr ⟨huvG, Finset.mem_union_left M' heuv⟩
    have hcK : ⟨v₀.1, hcSupp⟩ ∈ K.supp := (K.mem_supp_congr_adj hbcH).mp hbK
    have hb_only : ∀ y, H.Adj ⟨u₀.1, hbSupp⟩ y →
        y = ⟨a, haSupp⟩ ∨ y = ⟨v₀.1, hcSupp⟩ := fun y hby ↦ by
      obtain ⟨_, hyS⟩ := edgeInducedGraph_adj.mp hby
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hyS) with hyM | hyM'
      · right
        have heq := hM_set.eq_of_mem (Finset.mem_coe.mpr hyM) (Finset.mem_coe.mpr heuv)
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        exact Subtype.ext (Sym2.congr_right.mp heq)
      · left
        have heq := hM'.eq_of_mem (Finset.mem_coe.mpr hyM') (Finset.mem_coe.mpr habM')
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        exact Subtype.ext (Sym2.congr_right.mp (heq.trans Sym2.eq_swap))
    have hc_only : ∀ y, H.Adj ⟨v₀.1, hcSupp⟩ y → y = ⟨u₀.1, hbSupp⟩ := fun y hcy ↦ by
      obtain ⟨_, hyS⟩ := edgeInducedGraph_adj.mp hcy
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hyS) with hyM | hyM'
      · have heq := hM_set.eq_of_mem (Finset.mem_coe.mpr hyM) (Finset.mem_coe.mpr heuv)
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        exact Subtype.ext (Sym2.congr_right.mp (heq.trans Sym2.eq_swap))
      · exact False.elim (no_two_match_edges_meet_core_edge hM₀ hM₀_max hM' hM'_ends
          he₀M₀ habM' hyM' (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _))
    have hsupp_eq : K.supp = {⟨a, haSupp⟩, ⟨u₀.1, hbSupp⟩, ⟨v₀.1, hcSupp⟩} := by
      refine connectedComponent_supp_eq_of_closed K _ ?_ ⟨_, Set.mem_insert _ _⟩ ?_
      · rintro z (rfl | rfl | rfl)
        · exact haK
        · exact hbK
        · exact hcK
      · rintro x (rfl | rfl | rfl) y hxy
        · rw [ha_only_b y hxy]; simp
        · rcases hb_only y hxy with rfl | rfl <;> simp
        · rw [hc_only y hxy]; simp
    have hne_ac : (⟨a, haSupp⟩ : (SimpleGraph.fromEdgeSet ((S : Set (Sym2 V)) ∩
        G.edgeSet)).support) ≠ ⟨v₀.1, hcSupp⟩ := fun h ↦
      (Finset.mem_sdiff.mp haA).2 (mem_edgeMatchingVerts_iff.mpr
        ⟨s(u₀.1, v₀.1), heuv, (congrArg Subtype.val h).symm ▸ Sym2.mem_mk_right _ _⟩)
    have hnot_ac : ¬ H.Adj ⟨a, haSupp⟩ ⟨v₀.1, hcSupp⟩ := fun hadj ↦
      H.ne_of_adj hbcH (ha_only_b _ hadj).symm
    exact Or.inr (component_iso_pathGraph_three K habH hbcH hne_ac hnot_ac hsupp_eq)
  · have hb_only : ∀ y, H.Adj ⟨b, hbSupp⟩ y → y = ⟨a, haSupp⟩ := fun y hby ↦ by
      obtain ⟨_, hyS⟩ := edgeInducedGraph_adj.mp hby
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hyS) with hyM | hyM'
      · exact False.elim (hbM (mem_edgeMatchingVerts_iff.mpr
          ⟨s(b, y.1), hyM, Sym2.mem_mk_left _ _⟩))
      · have heq := hM'.eq_of_mem (Finset.mem_coe.mpr hyM') (Finset.mem_coe.mpr habM')
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        exact Subtype.ext (Sym2.congr_right.mp (heq.trans Sym2.eq_swap))
    have hsupp_eq : K.supp = {⟨a, haSupp⟩, ⟨b, hbSupp⟩} := by
      refine connectedComponent_supp_eq_of_closed K _ ?_ ⟨_, Set.mem_insert _ _⟩ ?_
      · rintro z (rfl | rfl)
        · exact haK
        · exact hbK
      · rintro x (rfl | rfl) y hxy
        · rw [ha_only_b y hxy]; simp
        · rw [hb_only y hxy]; simp
    exact Or.inl (component_iso_pathGraph_two K habH hsupp_eq)

/-- Every finite simple graph `G ≠ ⊥` admits a minimum mitigating set `S`
(`S.card = edgeStability G`) whose edge-induced subgraph `edgeInducedGraph G (S : Set (Sym2 V))`
has every connected component isomorphic to `pathGraph 2` or `pathGraph 3`. -/
theorem exists_min_isMitigatingSet_components_pathGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    ∃ S : Finset (Sym2 V),
      IsMitigatingSet G (S : Set (Sym2 V)) ∧ S.card = edgeStability G ∧
      ∀ K : (edgeInducedGraph G (S : Set (Sym2 V))).ConnectedComponent,
        Nonempty (K.toSimpleGraph ≃g pathGraph 2) ∨
          Nonempty (K.toSimpleGraph ≃g pathGraph 3) := by
  classical
  let Gc := G.induce (core G : Set V)
  obtain ⟨M₀, hM₀, hM₀_max⟩ := Gc.exists_isMatchingSet_card_eq_maxMatchingSize
  let M : Finset (Sym2 V) := M₀.image (Sym2.map Subtype.val)
  have hM_set : G.IsMatchingSet (M : Set (Sym2 V)) := core_matching_lift hM₀
  have hM_card : M.card = M₀.card :=
    Finset.card_image_of_injective M₀ fun _ _ h ↦ Sym2.map.injective Subtype.val_injective h
  let A : Finset V := core G \ edgeMatchingVerts M
  have hA_indep : G.IsIndepSet (A : Set V) :=
    isIndepSet_core_sdiff_edgeMatchingVerts hM₀ hM₀_max
  obtain ⟨M', hM'_set, hM'_card, hM'_ends, hM'_uniq⟩ :=
    hall_matching_of_subset_core_indep hG Finset.sdiff_subset hA_indep
  have hM'_ends' : ∀ e ∈ M', ∃ a ∈ A, ∃ b, e = s(a, b) := fun e he ↦
    let ⟨a, ha, b, _, hab⟩ := hM'_ends e he; ⟨a, ha, b, hab⟩
  let S : Finset (Sym2 V) := M ∪ M'
  have hS_sub : (S : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
    (Finset.mem_union.mp (Finset.mem_coe.mp he)).elim (fun h ↦ hM_set.1 h) (fun h ↦ hM'_set.1 h)
  have hS_mit : IsMitigatingSet G (S : Set (Sym2 V)) := by
    rw [isMitigatingSet_iff_exists_incidence hG hS_sub]
    intro v hv
    by_cases hvM : v ∈ edgeMatchingVerts M
    · obtain ⟨e, heM, hve⟩ := mem_edgeMatchingVerts_iff.mp hvM
      exact ⟨e, Finset.mem_coe.mpr (Finset.mem_union_left M' heM), hve⟩
    · obtain ⟨e, ⟨heM', hve⟩, _⟩ := hM'_uniq v (Finset.mem_sdiff.mpr ⟨hv, hvM⟩)
      exact ⟨e, Finset.mem_coe.mpr (Finset.mem_union_right M heM'), hve⟩
  have hVerts_sub : edgeMatchingVerts M ⊆ core G := fun v hv ↦ by
    obtain ⟨e, heM, hve⟩ := mem_edgeMatchingVerts_iff.mp hv
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp heM
    obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hve
    exact x.2
  have hA_card : A.card + 2 * M₀.card = (core G).card := by
    have hsum := Finset.card_sdiff_add_card_eq_card hVerts_sub
    change A.card + (edgeMatchingVerts M).card = (core G).card at hsum
    rwa [hM_set.card_edgeMatchingVerts, hM_card] at hsum
  have hExact := edgeStability_add_maxMatchingSize_core hG
  change edgeStability G + Gc.maxMatchingSize = (core G).card at hExact
  rw [← hM₀_max] at hExact
  have hS_card : S.card = edgeStability G := by
    have hle := edgeStability_le_card_of_isMitigatingSet hS_mit
    have hunion : S.card ≤ M.card + M'.card := Finset.card_union_le M M'
    have hM'_card' : M'.card = A.card := by convert hM'_card
    rw [hM_card, hM'_card'] at hunion
    omega
  refine ⟨S, hS_mit, hS_card, fun K ↦ ?_⟩
  let H := edgeInducedGraph G (S : Set (Sym2 V))
  obtain ⟨x, hxK⟩ := K.nonempty_supp
  obtain ⟨w, hxw, hxS⟩ := mem_support_fromEdgeSet_inter_iff.mp x.2
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hxS) with hxM | hxM'
  · obtain ⟨e₀, he₀M₀, he₀_eq⟩ := Finset.mem_image.mp hxM
    induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    have he₀_eq' : s(u₀.1, v₀.1) = s(x.1, w) :=
      (Sym2.map_mk Subtype.val u₀ v₀).symm.trans he₀_eq
    have heuv : s(u₀.1, v₀.1) ∈ M := he₀_eq' ▸ hxM
    have hx_mem : x.1 ∈ s(u₀.1, v₀.1) := he₀_eq' ▸ Sym2.mem_mk_left _ _
    have huvG : G.Adj u₀.1 v₀.1 := hM₀.1 he₀M₀
    have huSupp := edgeInducedGraph_supp_mem (Finset.mem_union_left M' heuv) huvG
    have hvSupp := edgeInducedGraph_supp_mem (Sym2.eq_swap ▸ Finset.mem_union_left M' heuv)
      huvG.symm
    have huvH : H.Adj ⟨u₀.1, huSupp⟩ ⟨v₀.1, hvSupp⟩ :=
      edgeInducedGraph_adj.mpr ⟨huvG, Finset.mem_union_left M' heuv⟩
    have huK : ⟨u₀.1, huSupp⟩ ∈ K.supp := by
      rcases Sym2.mem_iff.mp hx_mem with hxu | hxv
      · exact (Subtype.ext hxu : x = ⟨u₀.1, huSupp⟩) ▸ hxK
      · exact (K.mem_supp_congr_adj huvH.symm).mp ((Subtype.ext hxv : x = ⟨v₀.1, hvSupp⟩) ▸ hxK)
    have hvK : ⟨v₀.1, hvSupp⟩ ∈ K.supp := (K.mem_supp_congr_adj huvH).mp huK
    by_cases h_hit : (∃ e₁ ∈ M', u₀.1 ∈ e₁) ∨ (∃ e₂ ∈ M', v₀.1 ∈ e₂)
    · have hFromU : ∀ (p q : ↥(core G : Set V)) (hpqM₀ : s(p, q) ∈ M₀)
          (hpqM : s(p.1, q.1) ∈ M) (hpSupp : _) (hpK : ⟨p.1, hpSupp⟩ ∈ K.supp),
          (∃ e₁ ∈ M', p.1 ∈ e₁) → Nonempty (K.toSimpleGraph ≃g pathGraph 2) ∨
            Nonempty (K.toSimpleGraph ≃g pathGraph 3) := by
        intro p q hpqM₀ hpqM hpSupp hpK ⟨e₁, he₁M', hpe₁⟩
        obtain ⟨a, haA, b, _, rfl⟩ := hM'_ends e₁ he₁M'
        have hap_ne : p.1 ≠ a := fun h ↦ (Finset.mem_sdiff.mp haA).2
          (mem_edgeMatchingVerts_iff.mpr ⟨s(p.1, q.1), hpqM, h ▸ Sym2.mem_mk_left _ _⟩)
        have hbp_eq : b = p.1 := (Sym2.mem_iff.mp hpe₁).elim (fun h ↦ (hap_ne h).elim) Eq.symm
        subst hbp_eq
        have haSupp := edgeInducedGraph_supp_mem (Finset.mem_union_right M he₁M') (hM'_set.1 he₁M')
        have hapH : H.Adj ⟨a, haSupp⟩ ⟨p.1, hpSupp⟩ :=
          edgeInducedGraph_adj.mpr ⟨hM'_set.1 he₁M', Finset.mem_union_right M he₁M'⟩
        exact edgeInducedGraph_components_fromA hM₀ hM₀_max hM'_set hM'_ends' hM'_uniq K haA
          he₁M' haSupp ((K.mem_supp_congr_adj hapH.symm).mp hpK)
      rcases h_hit with hu_hit | hv_hit
      · exact hFromU u₀ v₀ he₀M₀ heuv huSupp huK hu_hit
      · exact hFromU v₀ u₀ (Sym2.eq_swap ▸ he₀M₀) (Sym2.eq_swap ▸ heuv) hvSupp hvK hv_hit
    · push Not at h_hit
      have honly : ∀ (p q : V) (hpqM : s(p, q) ∈ M) (hp_not : ∀ e ∈ M', p ∉ e)
          (hpS hvS : _) (y : _), H.Adj ⟨p, hpS⟩ y → y = ⟨q, hvS⟩ :=
        fun p q hpqM hp_not _ _ y hy ↦ by
        obtain ⟨_, hyS⟩ := edgeInducedGraph_adj.mp hy
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hyS) with hyM | hyM'
        · exact Subtype.ext (Sym2.congr_right.mp (hM_set.eq_of_mem (Finset.mem_coe.mpr hyM)
            (Finset.mem_coe.mpr hpqM) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)))
        · exact False.elim (hp_not s(p, y.1) hyM' (Sym2.mem_mk_left _ _))
      have hsupp_eq : K.supp = {⟨u₀.1, huSupp⟩, ⟨v₀.1, hvSupp⟩} := by
        refine connectedComponent_supp_eq_of_closed K _ ?_ ⟨_, Set.mem_insert _ _⟩ ?_
        · rintro z (rfl | rfl)
          · exact huK
          · exact hvK
        · rintro p (rfl | rfl) q hpq
          · rw [honly u₀.1 v₀.1 heuv h_hit.1 huSupp hvSupp q hpq]; simp
          · rw [honly v₀.1 u₀.1 (Sym2.eq_swap ▸ heuv) h_hit.2 hvSupp huSupp q hpq]; simp
      exact Or.inl (component_iso_pathGraph_two K huvH hsupp_eq)
  · obtain ⟨a, haA, b, _, heq_ab⟩ := hM'_ends s(x.1, w) hxM'
    have habM' : s(a, b) ∈ M' := heq_ab ▸ hxM'
    have habG : G.Adj a b := hM'_set.1 habM'
    have haSupp := edgeInducedGraph_supp_mem (Finset.mem_union_right M habM') habG
    have hbSupp := edgeInducedGraph_supp_mem (Sym2.eq_swap ▸ Finset.mem_union_right M habM')
      habG.symm
    have habH : H.Adj ⟨a, haSupp⟩ ⟨b, hbSupp⟩ :=
      edgeInducedGraph_adj.mpr ⟨habG, Finset.mem_union_right M habM'⟩
    have haK : ⟨a, haSupp⟩ ∈ K.supp := by
      rcases Sym2.mem_iff.mp (heq_ab ▸ Sym2.mem_mk_left x.1 w) with hxa | hxb
      · exact (Subtype.ext hxa : x = ⟨a, haSupp⟩) ▸ hxK
      · exact (K.mem_supp_congr_adj habH.symm).mp ((Subtype.ext hxb : x = ⟨b, hbSupp⟩) ▸ hxK)
    exact edgeInducedGraph_components_fromA hM₀ hM₀_max hM'_set hM'_ends' hM'_uniq K haA habM'
      haSupp haK

/-- Every finite simple graph `G ≠ ⊥` admits a mitigating set `S` whose edge-induced subgraph
`edgeInducedGraph G (S : Set (Sym2 V))` has every connected component isomorphic to `pathGraph 2`
or `pathGraph 3`. -/
theorem exists_isMitigatingSet_components_pathGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    ∃ S : Finset (Sym2 V),
      IsMitigatingSet G (S : Set (Sym2 V)) ∧
      ∀ K : (edgeInducedGraph G (S : Set (Sym2 V))).ConnectedComponent,
        Nonempty (K.toSimpleGraph ≃g pathGraph 2) ∨
          Nonempty (K.toSimpleGraph ≃g pathGraph 3) :=
  let ⟨S, hmit, _, hcomp⟩ := exists_min_isMitigatingSet_components_pathGraph hG
  ⟨S, hmit, hcomp⟩

/-- **Independence-number upper bound**: for every finite simple graph `G`,
`edgeStability G ≤ Fintype.card V - G.indepNum`. -/
theorem edgeStability_le_card_sub_indepNum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    edgeStability G ≤ Fintype.card V - G.indepNum := by
  classical
  by_cases hG : G = ⊥
  · subst hG
    have hbot : edgeStability (⊥ : SimpleGraph V) = 0 := by convert (@edgeStability_bot V ‹_›)
    omega
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hI_card : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hI
  let A : Finset V := core G ∩ I
  have hA_core : A ⊆ core G := Finset.inter_subset_left
  have hA_indep : G.IsIndepSet (A : Set V) :=
    hI.isIndepSet.mono (Finset.coe_subset.mpr Finset.inter_subset_right)
  obtain ⟨M, hM_set, hM_card, hM_ends, hM_uniq⟩ :=
    hall_matching_of_subset_core_indep hG hA_core hA_indep
  let B : Finset V := edgeMatchingVerts M \ A
  have hB_notI : ∀ v ∈ B, v ∉ I := by
    intro v hvB hvI
    obtain ⟨hvM, hvnotA⟩ := Finset.mem_sdiff.mp hvB
    obtain ⟨e, heM, hve⟩ := mem_edgeMatchingVerts_iff.mp hvM
    obtain ⟨a, haA, b, hbnotA, rfl⟩ := hM_ends e heM
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact hvnotA haA
    · have haI : a ∈ I := (Finset.mem_inter.mp haA).2
      have hadj : G.Adj a v := hM_set.1 heM
      exact hI.isIndepSet haI hvI (G.ne_of_adj hadj) hadj
  have hdisj_IB : Disjoint I B := Finset.disjoint_right.mpr hB_notI
  have hA_sub_M : A ⊆ edgeMatchingVerts M := fun a haA ↦ by
    obtain ⟨e, ⟨heM, hae⟩, _⟩ := hM_uniq a haA
    exact mem_edgeMatchingVerts_iff.mpr ⟨e, heM, hae⟩
  have hB_card : B.card = M.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hA_sub_M
    change B.card + A.card = (edgeMatchingVerts M).card at h1
    rw [hM_set.card_edgeMatchingVerts, hM_card] at h1
    omega
  have hdom : ∀ v ∉ I, ∃ w, G.Adj v w := by
    intro v hvI
    by_contra hno
    push Not at hno
    have hins : G.IsIndepSet (insert v I : Finset V) := by
      intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxI <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyI
      · exact hne rfl
      · exact hno y hadj
      · exact hno x hadj.symm
      · exact hI.isIndepSet hxI hyI hne hadj
    have hle := hI.maximum (insert v I) hins
    rw [Finset.card_insert_of_notMem hvI] at hle
    omega
  let R : Finset V := Finset.univ \ (I ∪ B)
  have hR_edge : ∀ v ∈ R, ∃ w, G.Adj v w := fun v hvR ↦
    hdom v fun hvI ↦ (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_left B hvI)
  let pickEdge : V → Sym2 V := fun v ↦
    if h : ∃ w, G.Adj v w then s(v, h.choose) else s(v, v)
  let S : Finset (Sym2 V) := M ∪ R.image pickEdge
  have hS_sub : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with heM | heR
    · exact hM_set.1 heM
    · obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.mp heR
      have hex := hR_edge v hvR
      simpa [pickEdge, hex] using hex.choose_spec
  have hS_mit : IsMitigatingSet G (S : Set (Sym2 V)) := by
    rw [isMitigatingSet_iff_exists_incidence hG hS_sub]
    intro v hv
    by_cases hvI : v ∈ I
    · have hvA : v ∈ A := Finset.mem_inter.mpr ⟨hv, hvI⟩
      obtain ⟨e, ⟨heM, hve⟩, _⟩ := hM_uniq v hvA
      exact ⟨e, Finset.mem_coe.mpr (Finset.mem_union_left _ heM), hve⟩
    · by_cases hvB : v ∈ B
      · obtain ⟨e, heM, hve⟩ := mem_edgeMatchingVerts_iff.mp (Finset.mem_sdiff.mp hvB).1
        exact ⟨e, Finset.mem_coe.mpr (Finset.mem_union_left _ heM), hve⟩
      · have hvR : v ∈ R :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h ↦ (Finset.mem_union.mp h).elim hvI hvB⟩
        refine ⟨pickEdge v, Finset.mem_coe.mpr (Finset.mem_union_right M
          (Finset.mem_image_of_mem pickEdge hvR)), ?_⟩
        have hex := hR_edge v hvR
        simp [pickEdge, hex]
  have hR_card : R.card + (I.card + B.card) = Fintype.card V := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I ∪ B))
    change R.card + (I ∪ B).card = (Finset.univ : Finset V).card at hsum
    rw [Finset.card_union_of_disjoint hdisj_IB, Finset.card_univ] at hsum
    exact hsum
  have hS_card : S.card ≤ M.card + R.card :=
    (Finset.card_union_le M (R.image pickEdge)).trans
      (Nat.add_le_add_left Finset.card_image_le M.card)
  have hle := edgeStability_le_card_of_isMitigatingSet hS_mit
  omega

/-- **Sharpness of the independence-number bound** (`IsBipartiteWith` form): every regular
bipartite graph `G ≠ ⊥` with a perfect matching satisfies
`edgeStability G = Fintype.card V - G.indepNum`, `2 * edgeStability G = Fintype.card V`, and
`2 * G.indepNum = Fintype.card V`. -/
theorem edgeStability_eq_card_sub_indepNum_of_isBipartiteWith [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Set V} {d : ℕ} (hG : G ≠ ⊥)
    (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartiteWith A B)
    (hpm : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    edgeStability G = Fintype.card V - G.indepNum ∧
      2 * edgeStability G = Fintype.card V ∧
      2 * G.indepNum = Fintype.card V := by
  classical
  have hpos : 0 < d := by
    obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.mp hG
    rw [← hreg v]
    exact G.degree_pos_iff_nonempty.mpr ⟨w, hvw⟩
  have hcov : A ∪ B = Set.univ := by
    ext v
    refine ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ ?_⟩
    obtain ⟨w, hw⟩ := G.degree_pos_iff_nonempty.mp (by rw [hreg v]; exact hpos)
    exact isBipartiteWith_support_subset hbip ⟨w, hw⟩
  obtain ⟨M, hM⟩ := hpm
  have hMset : G.IsMatchingSet M.edgeSet := hM.1.isMatchingSet_edgeSet
  let Mfin : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e ∈ M.edgeSet
  have hMfin_coe : (Mfin : Set (Sym2 V)) = M.edgeSet := by
    ext e
    simp only [Mfin, Finset.mem_coe, Finset.mem_filter, mem_edgeFinset]
    exact ⟨And.right, fun he ↦ ⟨M.edgeSet_subset he, he⟩⟩
  have hMfin_set : G.IsMatchingSet (Mfin : Set (Sym2 V)) := hMfin_coe ▸ hMset
  have hverts_univ : edgeMatchingVerts Mfin = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true, mem_edgeMatchingVerts_iff]
    obtain ⟨w, hvw, _⟩ := hM.1 (hM.2 v)
    refine ⟨s(v, w), ?_, Sym2.mem_mk_left v w⟩
    exact Finset.mem_coe.mp (hMfin_coe ▸ show s(v, w) ∈ M.edgeSet from hvw)
  have hM_two : 2 * Mfin.card = Fintype.card V := by
    rw [← hMfin_set.card_edgeMatchingVerts, hverts_univ, Finset.card_univ]
  have hnu_ge : Fintype.card V ≤ 2 * G.maxMatchingSize := by
    have := hMfin_set.card_le_maxMatchingSize
    omega
  have hnu_le := G.two_mul_maxMatchingSize_le_card
  have hnu_eq : 2 * G.maxMatchingSize = Fintype.card V := by omega
  have hExact := edgeStability_add_maxMatchingSize_core hG
  have hcore_univ : core G = Finset.univ := core_eq_univ_of_isRegularOfDegree hreg
  let e_core : G.induce (core G : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, by rw [hcore_univ]; exact Finset.mem_coe.mpr (Finset.mem_univ v)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [maxMatchingSize_congr e_core, hcore_univ, Finset.card_univ] at hExact
  have hes_two : 2 * edgeStability G = Fintype.card V := by omega
  have hAfin_indep : G.IsIndepSet (A.toFinset : Set V) := by
    intro u hu v hv _ hadj
    rw [Finset.mem_coe, Set.mem_toFinset] at hu hv
    exact Set.disjoint_left.mp hbip.disjoint hv (hbip.mem_of_mem_adj hu hadj)
  have hBfin_indep : G.IsIndepSet (B.toFinset : Set V) := by
    intro u hu v hv _ hadj
    rw [Finset.mem_coe, Set.mem_toFinset] at hu hv
    exact Set.disjoint_left.mp hbip.disjoint (hbip.mem_of_mem_adj' hu hadj.symm) hv
  have hAB_card : Fintype.card V ≤ A.toFinset.card + B.toFinset.card := by
    have hun : A.toFinset ∪ B.toFinset = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      have : v ∈ A ∪ B := hcov.symm ▸ Set.mem_univ v
      exact this
    rw [← Finset.card_univ, ← hun]
    exact Finset.card_union_le _ _
  have halpha_ge : Fintype.card V ≤ 2 * G.indepNum := by
    have ha := hAfin_indep.card_le_indepNum
    have hb := hBfin_indep.card_le_indepNum
    omega
  have hle := edgeStability_le_card_sub_indepNum G
  have hind_le : G.indepNum ≤ Fintype.card V := by
    obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
    rw [← G.maximumIndepSet_card_eq_indepNum I hI]
    exact Finset.card_le_univ I
  omega

/-- **Sharpness of the independence-number bound** (intrinsic `IsBipartite` form): every regular
bipartite graph `G ≠ ⊥` with a perfect matching attains `edgeStability G = |V| - G.indepNum` and
`2 * edgeStability G = 2 * G.indepNum = |V|`. -/
theorem edgeStability_eq_card_sub_indepNum_of_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hG : G ≠ ⊥)
    (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite)
    (hpm : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    edgeStability G = Fintype.card V - G.indepNum ∧
      2 * edgeStability G = Fintype.card V ∧
      2 * G.indepNum = Fintype.card V :=
  let ⟨_, _, hAB⟩ := hbip.exists_isBipartiteWith
  edgeStability_eq_card_sub_indepNum_of_isBipartiteWith hG hreg hAB hpm

/-- Concrete sharpness witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`):
`edgeStability K₂ = 2 - α(K₂) = 1`. -/
theorem edgeStability_eq_card_sub_indepNum_top_fin_two :
    edgeStability (⊤ : SimpleGraph (Fin 2)) =
      Fintype.card (Fin 2) - (⊤ : SimpleGraph (Fin 2)).indepNum ∧
      edgeStability (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).indepNum = 1 := by
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    simpa using (IsRegularOfDegree.top : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree _)
  have hbip : (⊤ : SimpleGraph (Fin 2)).IsBipartiteWith {0} {1} := by
    refine ⟨Set.disjoint_singleton.mpr (by decide), fun {u v} huv ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · simp at huv
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · simp at huv
  let M : (⊤ : SimpleGraph (Fin 2)).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ u ≠ v
      adj_sub := id
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  have hpm : M.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    fin_cases v
    · exact ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
    · exact ⟨0, by decide, fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
  obtain ⟨h1, h2, h3⟩ := edgeStability_eq_card_sub_indepNum_of_isBipartiteWith hne hreg hbip
    ⟨M, hpm⟩
  simp only [Fintype.card_fin] at h1 h2 h3
  exact ⟨h1, by omega, by omega⟩

/-- Concrete sharpness witness on `C₄` (`cycleGraph 4`):
`edgeStability (C₄) = 4 - α(C₄) = 2`. -/
theorem edgeStability_eq_card_sub_indepNum_cycleGraph_four :
    edgeStability (cycleGraph 4) = Fintype.card (Fin 4) - (cycleGraph 4).indepNum ∧
      edgeStability (cycleGraph 4) = 2 ∧
      (cycleGraph 4).indepNum = 2 := by
  have hne : (cycleGraph 4) ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have hbip : (cycleGraph 4).IsBipartite := IsBipartite.cycleGraph_of_even (by decide)
  let M : (cycleGraph 4).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      adj_sub := by
        intro u v huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩ }
  have hpm : M.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    fin_cases v
    · exact ⟨1, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
    · exact ⟨0, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
    · exact ⟨3, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
    · exact ⟨2, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
  obtain ⟨h1, h2, h3⟩ := edgeStability_eq_card_sub_indepNum_of_isBipartite hne hreg hbip ⟨M, hpm⟩
  simp only [Fintype.card_fin] at h1 h2 h3
  exact ⟨h1, by omega, by omega⟩

end ComponentsAndIndep

end Papers.arxiv_2403_05254
