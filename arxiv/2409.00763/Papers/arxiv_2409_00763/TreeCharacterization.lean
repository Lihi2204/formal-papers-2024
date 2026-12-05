module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lyons, McCabe Olsen,
   "Self-Reachable Chip Configurations on Trees", arXiv:2409.00763 (v1),
   https://arxiv.org/abs/2409.00763v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import Papers.arxiv_2409_00763.ConnectedClosure

import TauCeti.Combinatorics.SimpleGraph.BranchComponents

/-!
# Subtree Characterization of Self-Reachable Configurations on Trees (`arXiv:2409.00763v1`)

This module formalizes the subtree characterization theorem (`srcsubtreeresult`), subtree
restriction corollary (`subtreeconfigsaresrcs`), and leaf chip-transfer equivalence corollary
(`AddChipToLeafOrNeighbor`) of Section 4 from Benjamin Lyons and McCabe Olsen,
*Self-Reachable Chip Configurations on Trees*, `arXiv:2409.00763v1`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_00763.isSelfReachable_iff_forall_induce_isTree`,
  `Papers.arxiv_2409_00763.isSelfReachable_iff_forall_isSubtree`
- `Papers.arxiv_2409_00763.isSelfReachable_coe_of_isSubtree`,
  `Papers.arxiv_2409_00763.isSelfReachable_induce_of_isTree`
- `Papers.arxiv_2409_00763.isSelfReachable_extendLeafConfig_add_zero_iff`,
  `Papers.arxiv_2409_00763.isSelfReachable_extendLeafConfig_one_iff`,
  `Papers.arxiv_2409_00763.leaf_addChip_isSelfReachable_tfae`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.00763v1`), Section 4:
- `\label{srcsubtreeresult}` (`lines 529–531`, proved `lines 776–963`):
  `isSelfReachable_iff_forall_isSubtree`, `isSelfReachable_iff_forall_induce_isTree`.
- `\label{subtreeconfigsaresrcs}` (`lines 976–982`):
  `isSelfReachable_coe_of_isSubtree`, `isSelfReachable_induce_of_isTree`.
- `\label{AddChipToLeafOrNeighbor}` (`lines 985–1002`):
  `leaf_addChip_isSelfReachable_tfae`, `isSelfReachable_extendLeafConfig_add_zero_iff`,
  `isSelfReachable_extendLeafConfig_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00763

open SimpleGraph

/-! ### 1. Structural Subtree Helpers -/

section SubtreeHelpers

private theorem card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    Fintype.card ↥({u}ᶜ : Set V) = Fintype.card V - 1 := by
  have h1 := sum_extendLeafConfig u (fun _ ↦ 1) 0
  simp only [Finset.sum_const, smul_eq_mul, mul_one, add_zero, Finset.card_univ] at h1
  have h2 : ∑ w : V, extendLeafConfig u (fun _ ↦ 1) 0 w = (Finset.univ.erase u).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), extendLeafConfig_self, zero_add,
      Finset.sum_congr rfl fun w hw ↦
        extendLeafConfig_of_ne (Finset.ne_of_mem_erase hw) (fun _ ↦ 1) 0]
    simp
  rw [← h1, h2, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

private theorem isAcyclic_induce {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (s : Set V) :
    (G.induce s).IsAcyclic :=
  hG.comap (Embedding.induce (G := G) s).toHom (Embedding.induce (G := G) s).injective

private theorem isTree_induce_map_val_iff {V : Type*} {G : SimpleGraph V} {U : Set V}
    (S' : Finset ↥U) :
    ((G.induce U).induce (S' : Set ↥U)).IsTree ↔
      (G.induce ((S'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).IsTree := by
  let f : ↥(S' : Set ↥U) → ↥((S'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
    fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congr_arg (fun z ↦ z.1) h)),
      fun y ↦ by
        rcases Finset.mem_map.mp (Finset.mem_coe.mp y.2) with ⟨z, hz, hzy⟩
        exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩⟩
  let iso : (G.induce U).induce (S' : Set ↥U) ≃g
      G.induce ((S'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := @fun _ _ ↦ Iff.rfl }
  exact iso.isTree_iff

private theorem isTree_induce_singleton {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (t : V) :
    (T.induce (({t} : Finset V) : Set V)).IsTree := by
  have hacyc := isAcyclic_induce hT.isAcyclic (({t} : Finset V) : Set V)
  have hconn : (T.induce (({t} : Finset V) : Set V)).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨t, by simp⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    have hwt : w = t := Finset.mem_singleton.mp (Finset.mem_coe.mp hw)
    subst w
    exact Reachable.refl _
  exact ⟨hconn, hacyc⟩

private theorem isTree_induce_insert_leaf {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {u t : V} (hadj : T.Adj u t) {S : Finset V}
    (hST : (T.induce (S : Set V)).IsTree) (htS : t ∈ S) :
    (T.induce ((insert u S : Finset V) : Set V)).IsTree := by
  let S₁ : Set V := ((insert u S : Finset V) : Set V)
  have hacyc := isAcyclic_induce hT.isAcyclic S₁
  have ht₁ : t ∈ S₁ := Finset.mem_coe.mpr (Finset.mem_insert_of_mem htS)
  have hconn : (T.induce S₁).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨t, ht₁⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hwS
    · exact Adj.reachable hadj.symm
    · have hsub : (S : Set V) ⊆ S₁ := fun z hz ↦
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz)
      exact (hST.connected ⟨t, htS⟩ ⟨w, hwS⟩).map (T.induceHomOfLE hsub).toHom
  exact ⟨hconn, hacyc⟩

private theorem subtree_bound_of_add_single_zero {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    (σ : ↥({u}ᶜ : Set V) → ℕ)
    (hsub : ∀ S : Finset V, (T.induce (S : Set V)).IsTree →
      S.card - 1 ≤ ∑ w ∈ S,
        extendLeafConfig u
          (σ + Pi.single ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ 1) 0 w) :
    ∀ S' : Finset ↥({u}ᶜ : Set V),
      ((T.induce ({u}ᶜ : Set V)).induce (S' : Set ↥({u}ᶜ : Set V))).IsTree →
      S'.card - 1 ≤ ∑ x ∈ S', σ x := by
  let v' : ↥({u}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩
  set c := extendLeafConfig u (σ + Pi.single v' 1) 0
  intro S' hS'
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hST : (T.induce (S : Set V)).IsTree := (isTree_induce_map_val_iff S').mp hS'
  have hu_notMem : u ∉ S := by
    simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro ⟨x, -, hxu⟩
    exact (Set.mem_compl_singleton_iff.mp x.2) hxu
  have hsum_S : ∑ w ∈ S, c w = ∑ x ∈ S', σ x + if v' ∈ S' then 1 else 0 := by
    calc
      ∑ w ∈ S, c w = ∑ x ∈ S', c x.1 := Finset.sum_map S' _ c
      _ = ∑ x ∈ S', (σ x + (Pi.single v' 1 : ↥({u}ᶜ : Set V) → ℕ) x) :=
        Finset.sum_congr rfl fun x _ ↦ by simp [c]
      _ = ∑ x ∈ S', σ x + ∑ x ∈ S', (Pi.single v' 1 : ↥({u}ᶜ : Set V) → ℕ) x :=
        Finset.sum_add_distrib
      _ = ∑ x ∈ S', σ x + if v' ∈ S' then 1 else 0 := by rw [Finset.sum_pi_single']
  by_cases hv_mem : v' ∈ S'
  · have hvS : v ∈ S := Finset.mem_map.mpr ⟨v', hv_mem, rfl⟩
    have hbound := hsub (insert u S) (isTree_induce_insert_leaf hT hadj hST hvS)
    have hcu : c u = 0 := extendLeafConfig_self u _ 0
    rw [Finset.card_insert_of_notMem hu_notMem, Finset.sum_insert hu_notMem, hcu, zero_add,
      Finset.card_map, hsum_S] at hbound
    simp only [hv_mem, ↓reduceIte] at hbound
    omega
  · have hbound := hsub S hST
    rw [Finset.card_map, hsum_S] at hbound
    simpa [hv_mem] using hbound

private theorem list_split_first_mem {α : Type*} {x : α} :
    ∀ l : List α, x ∈ l → ∃ p q : List α, l = p ++ x :: q ∧ x ∉ p
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    classical
    by_cases hy : x = y
    · subst hy
      exact ⟨[], ys, rfl, List.not_mem_nil⟩
    · obtain ⟨p, q, rfl, hp⟩ := list_split_first_mem ys ((List.mem_cons.mp h).resolve_left hy)
      exact ⟨y :: p, q, rfl, fun hx ↦ (List.mem_cons.mp hx).elim hy hp⟩

private theorem split_of_count_eq_one {α : Type*} [DecidableEq α] {Φ : List α}
    (hcnt : ∀ x : α, Φ.count x = 1) (a : α) :
    ∃ p q : List α, Φ = p ++ a :: q ∧ a ∉ p ∧ a ∉ q := by
  have ha : a ∈ Φ := List.count_pos_iff.mp (by rw [hcnt a]; exact Nat.one_pos)
  obtain ⟨p, q, hΦ, hap⟩ := list_split_first_mem Φ ha
  refine ⟨p, q, hΦ, hap, fun haq ↦ ?_⟩
  have hc := hcnt a
  rw [hΦ, List.count_append, List.count_cons_self] at hc
  have hpos : 1 ≤ q.count a := List.count_pos_iff.mpr haq
  omega

private theorem list_split_first_finset {α : Type*} {S : Finset α} :
    ∀ l : List α, (∃ x ∈ S, x ∈ l) →
      ∃ (p : List α) (a : α) (q : List α), l = p ++ a :: q ∧ a ∈ S ∧ ∀ y ∈ p, y ∉ S
  | [], ⟨_, _, h⟩ => absurd h List.not_mem_nil
  | y :: ys, hex => by
    classical
    by_cases hy : y ∈ S
    · exact ⟨[], y, ys, rfl, hy, fun _ h ↦ absurd h List.not_mem_nil⟩
    · have hex' : ∃ x ∈ S, x ∈ ys := by
        rcases hex with ⟨x, hxS, hxl⟩
        rcases List.mem_cons.mp hxl with rfl | hxys
        · exact absurd hxS hy
        · exact ⟨x, hxS, hxys⟩
      obtain ⟨p, a, q, rfl, haS, hp⟩ := list_split_first_finset ys hex'
      refine ⟨y :: p, a, q, rfl, haS, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzp
      · exact hy
      · exact hp z hzp

end SubtreeHelpers

/-! ### 2. Subtree Characterization of Self-Reachable Configurations on Trees -/

section SubtreeCharacterization

private theorem isSelfReachable_imp_forall_induce_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {s : V → ℕ}
    (hs : IsSelfReachable T s) :
    ∀ S : Finset V, (T.induce (S : Set V)).IsTree → S.card - 1 ≤ ∑ v ∈ S, s v := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨S₀, hS₀T, hS₀lt⟩ := hnot
  let P : ℕ → Prop := fun m ↦
    ∃ S : Finset V, S.card = m ∧ (T.induce (S : Set V)).IsTree ∧ ∑ v ∈ S, s v < S.card - 1
  have hexP : ∃ m, P m := ⟨S₀.card, S₀, rfl, hS₀T, hS₀lt⟩
  obtain ⟨S, hScard, hST, hSlt⟩ := Nat.find_spec hexP
  have hmin : ∀ S' : Finset V, S'.card < S.card → (T.induce (S' : Set V)).IsTree →
      S'.card - 1 ≤ ∑ v ∈ S', s v := by
    intro S' hlt hS'T
    by_contra hlt'
    exact Nat.find_min hexP (hScard ▸ hlt) ⟨S', rfl, hS'T, Nat.lt_of_not_ge hlt'⟩
  have hS_pos : 0 < S.card := by
    obtain ⟨⟨x, hx⟩⟩ := hST.connected.nonempty
    exact Finset.card_pos.mpr ⟨x, hx⟩
  set T_S := T.induce (S : Set V)
  have hdeg_gt : ∀ u : ↥(S : Set V), s u.1 < T_S.degree u := by
    intro u
    by_contra hge
    have hud : T_S.degree u ≤ s u.1 := Nat.le_of_not_lt hge
    let H_u := T_S.induce ({u}ᶜ : Set ↥(S : Set V))
    have hH_acyc : H_u.IsAcyclic := isAcyclic_induce hST.isAcyclic _
    let compFinset : H_u.ConnectedComponent → Finset V := fun C ↦
      (Finset.univ : Finset C).map
        ⟨fun x : C ↦ x.1.1.1,
          Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)⟩
    have hcomp_sub : ∀ C, compFinset C ⊆ S.erase u.1 := by
      intro C w hw
      rcases Finset.mem_map.mp hw with ⟨x, -, rfl⟩
      have hne : x.1.1 ≠ u := Set.mem_compl_singleton_iff.mp x.1.2
      exact Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), x.1.1.2⟩
    have hcomp_pos : ∀ C, 1 ≤ (compFinset C).card := by
      intro C
      obtain ⟨y, hy⟩ := C.nonempty_supp
      exact Finset.card_pos.mpr ⟨y.1.1, Finset.mem_map.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩⟩
    have hcomp_tree : ∀ C, (T.induce ((compFinset C : Finset V) : Set V)).IsTree := by
      intro C
      have hC_tree : C.toSimpleGraph.IsTree := hH_acyc.isTree_connectedComponent C
      let fC : C → ↥((compFinset C : Finset V) : Set V) := fun x ↦
        ⟨x.1.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩)⟩
      have hfC_bij : Function.Bijective fC :=
        ⟨fun x y h ↦ Subtype.ext (Subtype.ext (Subtype.ext (congr_arg (fun z ↦ z.1) h))),
          fun y ↦ by
            rcases Finset.mem_map.mp (Finset.mem_coe.mp y.2) with ⟨x, -, hx⟩
            exact ⟨x, Subtype.ext hx⟩⟩
      let isoC : C.toSimpleGraph ≃g T.induce ((compFinset C : Finset V) : Set V) :=
        { toEquiv := Equiv.ofBijective fC hfC_bij
          map_rel_iff' := @fun x y ↦ (C.toSimpleGraph_adj x.2 y.2).symm }
      exact isoC.isTree_iff.mp hC_tree
    have hcomp_chips : ∀ C, (compFinset C).card - 1 ≤ ∑ v ∈ compFinset C, s v := fun C ↦
      hmin (compFinset C)
        (lt_of_le_of_lt (Finset.card_le_card (hcomp_sub C)) (Finset.card_erase_lt_of_mem u.2))
        (hcomp_tree C)
    have hdisj :
        ((Finset.univ : Finset H_u.ConnectedComponent) : Set _).PairwiseDisjoint compFinset := by
      intro C₁ _ C₂ _ hne
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      rcases Finset.mem_map.mp hw₁ with ⟨x₁, -, rfl⟩
      rcases Finset.mem_map.mp hw₂ with ⟨x₂, -, hx⟩
      have hx_eq : x₁.1 = x₂.1 := Subtype.ext (Subtype.ext hx.symm)
      exact hne (x₁.2.symm.trans (hx_eq ▸ x₂.2))
    have hbiU : (Finset.univ : Finset H_u.ConnectedComponent).biUnion compFinset = S.erase u.1 := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨C, hwC⟩ ↦ hcomp_sub C hwC, fun hw ↦ ?_⟩
      obtain ⟨hwu, hwS⟩ := Finset.mem_erase.mp hw
      let y : ↥({u}ᶜ : Set ↥(S : Set V)) :=
        ⟨⟨w, hwS⟩, Set.mem_compl_singleton_iff.mpr fun h ↦ hwu (congr_arg Subtype.val h)⟩
      exact ⟨H_u.connectedComponentMk y, Finset.mem_map.mpr ⟨⟨y, rfl⟩, Finset.mem_univ _, rfl⟩⟩
    have hcard_cc : Fintype.card H_u.ConnectedComponent = T_S.degree u := by
      rw [← Fintype.card_congr (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hST u),
        T_S.card_neighborSet_eq_degree]
    have hcard_erase : ∑ C : H_u.ConnectedComponent, (compFinset C).card = S.card - 1 := by
      rw [← Finset.card_biUnion hdisj, hbiU, Finset.card_erase_of_mem u.2]
    have hsum_erase :
        ∑ C : H_u.ConnectedComponent, ∑ v ∈ compFinset C, s v = ∑ v ∈ S.erase u.1, s v := by
      rw [← Finset.sum_biUnion hdisj, hbiU]
    have hsum_sub :
        ∑ C : H_u.ConnectedComponent, ((compFinset C).card - 1) + T_S.degree u = S.card - 1 := by
      have hconst :
          (Finset.univ : Finset H_u.ConnectedComponent).card =
            ∑ _C : H_u.ConnectedComponent, 1 := by simp
      rw [← hcard_cc, ← Finset.card_univ, hconst, ← Finset.sum_add_distrib]
      have h1 : ∑ x : H_u.ConnectedComponent, ((compFinset x).card - 1 + 1) =
          ∑ x : H_u.ConnectedComponent, (compFinset x).card :=
        Finset.sum_congr rfl fun C _ ↦ by have := hcomp_pos C; omega
      exact h1.trans hcard_erase
    have hsum_ge :
        ∑ C : H_u.ConnectedComponent, ((compFinset C).card - 1) ≤ ∑ v ∈ S.erase u.1, s v := by
      rw [← hsum_erase]
      exact Finset.sum_le_sum fun C _ ↦ hcomp_chips C
    have htot := Finset.add_sum_erase S s u.2
    omega
  obtain ⟨Φ, hΦ_leg, hΦ_cnt⟩ := exists_legalFiringSeq_count_eq_one T hT.connected hs
  obtain ⟨v₀, hv₀S⟩ := Finset.card_pos.mp hS_pos
  have hv₀Φ : v₀ ∈ Φ := List.count_pos_iff.mp (by have := hΦ_cnt v₀; omega)
  obtain ⟨p, a, q, hΦ_eq, haS, hpS⟩ := list_split_first_finset Φ ⟨v₀, hv₀S, hv₀Φ⟩
  have hp_cnt_le : ∀ w, p.count w ≤ 1 := fun w ↦ by
    have h := hΦ_cnt w
    rw [hΦ_eq, List.count_append] at h
    omega
  have ha_notin_p : a ∉ p := fun hap ↦ hpS a hap haS
  have hsplit_leg : T.IsLegalFiringSeq s p ∧ T.IsLegalFiringSeq (T.fireSeq p s) (a :: q) := by
    rwa [hΦ_eq, T.isLegalFiringSeq_append] at hΦ_leg
  have ha_leg : T.degree a ≤ T.fireSeq p s a :=
    T.isLegalFiring_iff.mp ((T.isLegalFiringSeq_cons _ _ _).mp hsplit_leg.2).1
  have hfire_int := congr_fun hsplit_leg.1.coe_fireSeq_eq_fireSeqInt a
  rw [T.fireSeqInt_def, Pi.sub_apply, T.lapMatrix_mulVec_apply'] at hfire_int
  have hpa0 : firingVector p a = 0 := by
    rw [firingVector_apply, List.count_eq_zero.mpr ha_notin_p, Nat.cast_zero]
  have hlap_eq :
      ∑ w ∈ T.neighborFinset a, (firingVector p a - firingVector p w) =
        -(∑ w ∈ T.neighborFinset a, (p.count w : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hpa0, firingVector_apply, zero_sub]
  rw [hlap_eq] at hfire_int
  have hfire_nat : T.fireSeq p s a = s a + ∑ w ∈ T.neighborFinset a, p.count w := by
    have hcast : (T.fireSeq p s a : ℤ) = (s a : ℤ) + ∑ w ∈ T.neighborFinset a, (p.count w : ℤ) := by
      omega
    exact_mod_cast hcast
  have hnb_split : ∑ w ∈ T.neighborFinset a, p.count w =
      ∑ w ∈ T.neighborFinset a \ S, p.count w + ∑ w ∈ T.neighborFinset a ∩ S, p.count w := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hinter_zero : ∑ w ∈ T.neighborFinset a ∩ S, p.count w = 0 :=
    Finset.sum_eq_zero fun w hw ↦
      List.count_eq_zero.mpr fun hwp ↦ hpS w hwp (Finset.mem_inter.mp hw).2
  have hdiff_le : ∑ w ∈ T.neighborFinset a \ S, p.count w ≤ (T.neighborFinset a \ S).card := by
    calc
      ∑ w ∈ T.neighborFinset a \ S, p.count w
        ≤ ∑ _w ∈ T.neighborFinset a \ S, 1 := Finset.sum_le_sum fun w _ ↦ hp_cnt_le w
      _ = (T.neighborFinset a \ S).card := by simp
  have hinter_card : (T.neighborFinset a ∩ S).card = T_S.degree ⟨a, haS⟩ := by
    rw [← T_S.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (w : V) (hw : w ∈ T.neighborFinset a ∩ S) ↦
      (⟨w, (Finset.mem_inter.mp hw).2⟩ : ↥(S : Set V)))
      (fun w hw ↦ (T_S.mem_neighborFinset ⟨a, haS⟩ _).mpr
        ((T.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1))
      (fun _ _ _ _ h ↦ congr_arg Subtype.val h) fun y hy ↦
        ⟨y.1, Finset.mem_inter.mpr
          ⟨(T.mem_neighborFinset a y.1).mpr ((T_S.mem_neighborFinset ⟨a, haS⟩ y).mp hy), y.2⟩,
          Subtype.ext rfl⟩
  have hcard_nb := Finset.card_inter_add_card_sdiff (T.neighborFinset a) S
  rw [T.card_neighborFinset_eq_degree, hinter_card] at hcard_nb
  have hsa_lt : s a < T_S.degree ⟨a, haS⟩ := hdeg_gt ⟨a, haS⟩
  omega

private theorem forall_induce_isTree_imp_isSelfReachable_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj],
      T.IsTree → Fintype.card V = n → ∀ (s : V → ℕ),
      (∀ S : Finset V, (T.induce (S : Set V)).IsTree → S.card - 1 ≤ ∑ v ∈ S, s v) →
      IsSelfReachable T s
  | 0, V, _, _, T, _, hT, hcard, _, _ => by
    obtain ⟨v₀⟩ := hT.connected.nonempty
    exact absurd hcard (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨v₀⟩))
  | 1, V, _, _, T, _, hT, hcard, s, _ => by
    have : Nonempty V := hT.connected.nonempty
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact isSelfReachable_of_subsingleton T s
  | k + 2, V, _, _, T, _, hT, hcard, s, hsub => by
    obtain ⟨u, t, hdeg, hadj, hT'⟩ := exists_leaf_adj_and_isTree_induce hT (by omega)
    set T' := T.induce ({u}ᶜ : Set V)
    let t' : ↥({u}ᶜ : Set V) := ⟨t, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩
    let σ : ↥({u}ᶜ : Set V) → ℕ := fun w ↦ s w.1
    have hcardU : Fintype.card ↥({u}ᶜ : Set V) = k + 1 := by
      have hc := card_compl_singleton u
      omega
    have hs_eq : extendLeafConfig u σ (s u) = s := extendLeafConfig_restrict u s
    by_cases hsu : 0 < s u
    · have hσ_sub : ∀ S' : Finset ↥({u}ᶜ : Set V), (T'.induce (S' : Set ↥({u}ᶜ : Set V))).IsTree →
          S'.card - 1 ≤ ∑ w ∈ S', σ w := by
        intro S' hS'
        let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
        simpa [S, σ] using hsub S ((isTree_induce_map_val_iff S').mp hS')
      have hσ_sr : IsSelfReachable T' σ :=
        forall_induce_isTree_imp_isSelfReachable_aux (k + 1) hT' hcardU σ hσ_sub
      simpa [hs_eq] using exists_liftLeafSeq_reachable hdeg hadj hsu hσ_sr
    · have hsu0 : s u = 0 := by omega
      have hst_pos : 1 ≤ s t := by
        have htree_ut : (T.induce (({u, t} : Finset V) : Set V)).IsTree :=
          isTree_induce_insert_leaf hT hadj (isTree_induce_singleton hT t)
            (Finset.mem_singleton_self t)
        have h2 := hsub {u, t} htree_ut
        rw [Finset.card_pair hadj.ne, Finset.sum_pair hadj.ne, hsu0, zero_add] at h2
        exact h2
      let σ' : ↥({u}ᶜ : Set V) → ℕ := fun w ↦ σ w - if w = t' then 1 else 0
      have hσ_add : σ = σ' + Pi.single t' 1 := by
        ext w
        by_cases hwt : w = t'
        · subst hwt
          simp only [Pi.add_apply, σ', ↓reduceIte, Pi.single_eq_same]
          change s t = s t - 1 + 1
          omega
        · simp [σ', hwt]
      have hs_c : extendLeafConfig u (σ' + Pi.single t' 1) 0 = s := by
        rw [← hσ_add, ← hsu0, hs_eq]
      have hσ'_sub := subtree_bound_of_add_single_zero hT hadj σ'
        (fun S hST ↦ by rw [hs_c]; exact hsub S hST)
      have hσ'_sr : IsSelfReachable T' σ' :=
        forall_induce_isTree_imp_isSelfReachable_aux (k + 1) hT' hcardU σ' hσ'_sub
      obtain ⟨Φ, hΦ_leg, hΦ_cnt⟩ := exists_legalFiringSeq_count_eq_one T' hT'.connected hσ'_sr
      obtain ⟨p, q, hΦ_eq, ht_not_p, ht_not_q⟩ := split_of_count_eq_one hΦ_cnt t'
      have hpq_leg :
          T'.IsLegalFiringSeq σ' p ∧ T'.IsLegalFiringSeq (T'.fireSeq p σ') (t' :: q) := by
        rwa [hΦ_eq, T'.isLegalFiringSeq_append] at hΦ_leg
      have hp_leg_σ : T'.IsLegalFiringSeq σ p :=
        isLegalFiringSeq_of_le_on_mem T' hpq_leg.1 fun w _ ↦ by
          rw [hσ_add, Pi.add_apply]
          omega
      have hp_add : T'.fireSeq p σ = T'.fireSeq p σ' + Pi.single t' 1 := by
        ext w
        have h := fireSeq_add T' (fun z ↦ ((Pi.single t' (1 : ℕ) : ↥({u}ᶜ : Set V) → ℕ) z : ℤ))
          (fun z ↦ by simp [hσ_add]) hpq_leg.1 hp_leg_σ w
        rw [Pi.add_apply]
        omega
      obtain ⟨hp_leg_T, hp_eq_T⟩ :=
        legal_and_fireSeq_map_val_of_notMem hdeg hadj ht_not_p σ 0
      have hp_leg_s : T.IsLegalFiringSeq s (p.map Subtype.val) := by
        rwa [← hs_eq, hsu0, hp_leg_T]
      have hp_fire_s : T.fireSeq (p.map Subtype.val) s =
          extendLeafConfig u (T'.fireSeq p σ' + Pi.single t' 1) 0 := by
        rw [← hs_eq, hsu0, hp_eq_T, hp_add]
      have ht_leg_T' : T'.IsLegalFiring (T'.fireSeq p σ') t' :=
        ((T'.isLegalFiringSeq_cons _ _ _).mp hpq_leg.2).1
      let c₁ := extendLeafConfig u (T'.fireSeq p σ' + Pi.single t' 1) 0
      have ht_leg_T : T.IsLegalFiring c₁ t := by
        have hdeg_t := degree_adj_leaf_eq_induce_add_one (G := T) hadj
        change T.degree t = T'.degree t' + 1 at hdeg_t
        rw [T.isLegalFiring_iff, hdeg_t]
        have h1 : T'.degree t' ≤ T'.fireSeq p σ' t' := T'.isLegalFiring_iff.mp ht_leg_T'
        have h2 : c₁ t = T'.fireSeq p σ' t' + 1 := by
          change extendLeafConfig u _ 0 t'.1 = _
          simp
        omega
      have ht_fire_T : T.fire c₁ t = extendLeafConfig u (T'.fire (T'.fireSeq p σ') t') 1 := by
        ext w
        by_cases hwu : w = u
        · subst w
          rw [T.fire_apply_of_adj c₁ hadj.symm, extendLeafConfig_self]
          simp [c₁]
        · by_cases hwt_val : w = t
          · subst w
            have hdeg_t := degree_adj_leaf_eq_induce_add_one (G := T) hadj
            change T.degree t = T'.degree t' + 1 at hdeg_t
            change T.fire c₁ t t = extendLeafConfig u (T'.fire (T'.fireSeq p σ') t') 1 t'.1
            rw [extendLeafConfig_coe, T.fire_apply_self, T'.fire_apply_self, hdeg_t]
            have hc₁t : c₁ t = T'.fireSeq p σ' t' + 1 := by
              change extendLeafConfig u _ 0 t'.1 = _
              simp
            rw [hc₁t]
            omega
          · let wS : ↥({u}ᶜ : Set V) := ⟨w, Set.mem_compl_singleton_iff.mpr hwu⟩
            have hwt : wS ≠ t' := fun h ↦ hwt_val (congr_arg Subtype.val h)
            change T.fire c₁ t wS.1 = extendLeafConfig u (T'.fire (T'.fireSeq p σ') t') 1 wS.1
            rw [extendLeafConfig_coe]
            have hc₁w : c₁ wS.1 = T'.fireSeq p σ' wS := by simp [c₁, Pi.single_eq_of_ne hwt]
            by_cases hadj_tw : T.Adj t wS.1
            · have hadj' : T'.Adj t' wS := hadj_tw
              rw [T.fire_apply_of_adj _ hadj_tw, T'.fire_apply_of_adj _ hadj', hc₁w]
            · have hnadj' : ¬T'.Adj t' wS := hadj_tw
              rw [T.fire_apply_of_ne_not_adj _ hwt_val hadj_tw,
                T'.fire_apply_of_ne_not_adj _ hwt hnadj', hc₁w]
      have hq_leg_T' : T'.IsLegalFiringSeq (T'.fire (T'.fireSeq p σ') t') q :=
        ((T'.isLegalFiringSeq_cons _ _ _).mp hpq_leg.2).2
      obtain ⟨hq_leg_iff, hq_eq_T⟩ :=
        legal_and_fireSeq_map_val_of_notMem hdeg hadj ht_not_q (T'.fire (T'.fireSeq p σ') t') 1
      have hq_end : T'.fireSeq q (T'.fire (T'.fireSeq p σ') t') = σ' := by
        simpa [hΦ_eq] using fireSeq_eq_self_of_count_eq_one T' hΦ_leg hΦ_cnt
      obtain ⟨hu_leg, hu_fire⟩ := fire_leaf_extendLeafConfig hdeg hadj σ' (le_refl 1)
      let Ψ : List V := p.map Subtype.val ++ (t :: q.map Subtype.val ++ [u])
      have hΨ_leg : T.IsLegalFiringSeq s Ψ := by
        rw [T.isLegalFiringSeq_append]
        refine ⟨hp_leg_s, ?_⟩
        rw [hp_fire_s, List.cons_append, T.isLegalFiringSeq_cons]
        refine ⟨ht_leg_T, ?_⟩
        rw [ht_fire_T, T.isLegalFiringSeq_append]
        refine ⟨hq_leg_iff.mpr hq_leg_T', ?_⟩
        rw [hq_eq_T, hq_end]
        exact ⟨hu_leg, trivial⟩
      have hΨ_end : T.fireSeq Ψ s = s := by
        rw [T.fireSeq_append, hp_fire_s, List.cons_append, T.fireSeq_cons, ht_fire_T,
          T.fireSeq_append, hq_eq_T, hq_end, T.fireSeq_cons, T.fireSeq_nil, hu_fire, Nat.sub_self,
          hs_c]
      exact ⟨Ψ, by simp [Ψ], hΨ_leg, hΨ_end⟩

/-- On any finite tree `T`, a chip configuration `s` is self-reachable if and only if for every
finite vertex subset `S` inducing a tree in `T`, `s` places at least `S.card - 1` chips on `S`. -/
theorem isSelfReachable_iff_forall_induce_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (s : V → ℕ) :
    IsSelfReachable T s ↔
      ∀ S : Finset V, (T.induce (S : Set V)).IsTree → S.card - 1 ≤ ∑ v ∈ S, s v :=
  ⟨isSelfReachable_imp_forall_induce_isTree hT,
    forall_induce_isTree_imp_isSelfReachable_aux (Fintype.card V) hT rfl s⟩

/-- On any finite tree `T`, a chip configuration `s` is self-reachable if and only if on every
subtree `H` of `T`, `s` places at least `H.verts.ncard - 1` chips on `H.verts`. -/
theorem isSelfReachable_iff_forall_isSubtree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (s : V → ℕ) :
    IsSelfReachable T s ↔
      ∀ H : T.Subgraph, H.IsSubtree →
        H.verts.ncard - 1 ≤ ∑ v ∈ (Set.toFinite H.verts).toFinset, s v := by
  rw [isSelfReachable_iff_forall_induce_isTree hT]
  constructor
  · intro hind H hH
    let S : Finset V := (Set.toFinite H.verts).toFinset
    have hS_coe : (S : Set V) = H.verts := Set.Finite.coe_toFinset _
    have hacyc : (T.induce (S : Set V)).IsAcyclic := isAcyclic_induce hT.isAcyclic _
    let hom : H.coe →g T.induce (S : Set V) :=
      { toFun := fun x ↦ ⟨x.1, hS_coe.symm ▸ x.2⟩
        map_rel' := fun h ↦ H.adj_sub h }
    have hconn : (T.induce (S : Set V)).Connected := by
      obtain ⟨x₀⟩ := hH.isTree.connected.nonempty
      rw [connected_iff_exists_forall_reachable]
      exact ⟨hom x₀, fun y ↦ (hH.isTree.connected x₀ ⟨y.1, hS_coe ▸ y.2⟩).map hom⟩
    have hncard : H.verts.ncard = S.card := by rw [← hS_coe, Set.ncard_coe_finset]
    rw [hncard]
    exact hind S ⟨hconn, hacyc⟩
  · intro hsub S hST
    let H : T.Subgraph := (⊤ : T.Subgraph).induce (S : Set V)
    have hverts : H.verts = (S : Set V) := Subgraph.induce_verts ⊤ (S : Set V)
    have hH : H.IsSubtree := by
      rw [Subgraph.isSubtree_def]
      change ((⊤ : T.Subgraph).induce (S : Set V)).coe.IsTree
      rwa [← SimpleGraph.induce_eq_coe_induce_top]
    have hfin : (Set.toFinite H.verts).toFinset = S := by ext v; simp [hverts]
    have hncard : H.verts.ncard = S.card := by rw [hverts, Set.ncard_coe_finset]
    simpa [hfin, hncard] using hsub H hH

end SubtreeCharacterization

/-! ### 3. Subtree Restriction and Leaf Chip-Transfer Corollaries -/

section SubtreeAndLeafCorollaries

/-- Restricting a self-reachable configuration on a finite tree `T` to any subtree `H` yields a
self-reachable configuration on `H.coe`. -/
theorem isSelfReachable_coe_of_isSubtree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {s : V → ℕ}
    (hs : IsSelfReachable T s) {H : T.Subgraph} [Fintype H.verts]
    [DecidableRel H.coe.Adj] (hH : H.IsSubtree) :
    IsSelfReachable H.coe (fun v : H.verts ↦ s v.1) := by
  rw [isSelfReachable_iff_forall_induce_isTree hH.isTree]
  intro S' hS'
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hacyc : (T.induce (S : Set V)).IsAcyclic := isAcyclic_induce hT.isAcyclic _
  let hom : H.coe.induce (S' : Set H.verts) →g T.induce (S : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      map_rel' := fun h ↦ H.adj_sub h }
  have hconn : (T.induce (S : Set V)).Connected := by
    obtain ⟨x₀⟩ := hS'.connected.nonempty
    rw [connected_iff_exists_forall_reachable]
    refine ⟨hom x₀, fun y ↦ ?_⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp y.2) with ⟨z, hz, hzy⟩
    have hzy' : z.1 = y.1 := hzy
    have hy_eq : y = hom ⟨z, hz⟩ := Subtype.ext hzy'.symm
    rw [hy_eq]
    exact (hS'.connected x₀ ⟨z, hz⟩).map hom
  simpa [S] using (isSelfReachable_iff_forall_induce_isTree hT s).mp hs S ⟨hconn, hacyc⟩

/-- Restricting a self-reachable configuration on a finite tree `T` to any induced subtree `S`
yields a self-reachable configuration on `T.induce S`. -/
theorem isSelfReachable_induce_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {s : V → ℕ}
    (hs : IsSelfReachable T s) {S : Set V} [Fintype S] [DecidableRel (T.induce S).Adj]
    (hS : (T.induce S).IsTree) :
    IsSelfReachable (T.induce S) (fun v : S ↦ s v.1) := by
  rw [isSelfReachable_iff_forall_induce_isTree hS]
  intro S' hS'
  let S_V : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hST : (T.induce (S_V : Set V)).IsTree := (isTree_induce_map_val_iff S').mp hS'
  simpa [S_V] using (isSelfReachable_iff_forall_induce_isTree hT s).mp hs S_V hST

/-- Adding `1` chip at a leaf `u` of `T` yields a self-reachable configuration on `T` if and only
if the unextended configuration `σ` is self-reachable on `T.induce {u}ᶜ`. -/
theorem isSelfReachable_extendLeafConfig_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) (σ : ↥({u}ᶜ : Set V) → ℕ) :
    IsSelfReachable T (extendLeafConfig u σ 1) ↔
      IsSelfReachable (T.induce ({u}ᶜ : Set V)) σ := by
  have hT' : (T.induce ({u}ᶜ : Set V)).IsTree := isTree_induce_compl_of_degree_eq_one hT hdeg
  exact ⟨fun hc₃ ↦ by simpa using isSelfReachable_induce_of_isTree hT hc₃ hT',
    fun hσ ↦ exists_liftLeafSeq_reachable hdeg hadj (le_refl 1) hσ⟩

/-- Adding `1` chip at the unique neighbor `v` of a leaf `u` and `0` chips at `u` yields a
self-reachable configuration on `T` if and only if `σ` is self-reachable on `T.induce {u}ᶜ`. -/
theorem isSelfReachable_extendLeafConfig_add_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) (σ : ↥({u}ᶜ : Set V) → ℕ) :
    IsSelfReachable T
        (extendLeafConfig u
          (σ + Pi.single ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ 1) 0) ↔
      IsSelfReachable (T.induce ({u}ᶜ : Set V)) σ := by
  have hT' : (T.induce ({u}ᶜ : Set V)).IsTree := isTree_induce_compl_of_degree_eq_one hT hdeg
  constructor
  · intro hc₂
    rw [isSelfReachable_iff_forall_induce_isTree hT']
    exact subtree_bound_of_add_single_zero hT hadj σ
      ((isSelfReachable_iff_forall_induce_isTree hT _).mp hc₂)
  · intro hσ
    have hc₃ := (isSelfReachable_extendLeafConfig_one_iff hT hdeg hadj σ).mpr hσ
    obtain ⟨hleg, hfire⟩ := fire_leaf_extendLeafConfig hdeg hadj σ (le_refl 1)
    simpa [hfire] using isSelfReachable_fire hT.connected hc₃ hleg

/-- Three-way equivalence relating self-reachability on `T.induce {u}ᶜ` to placing an extra chip
either at the neighbor `v` of leaf `u` or at `u` itself. -/
theorem leaf_addChip_isSelfReachable_tfae {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) (σ : ↥({u}ᶜ : Set V) → ℕ) :
    List.TFAE [
      IsSelfReachable (T.induce ({u}ᶜ : Set V)) σ,
      IsSelfReachable T
        (extendLeafConfig u
          (σ + Pi.single ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ 1) 0),
      IsSelfReachable T (extendLeafConfig u σ 1)] := by
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨(isSelfReachable_extendLeafConfig_add_zero_iff hT hdeg hadj σ).symm,
    (isSelfReachable_extendLeafConfig_add_zero_iff hT hdeg hadj σ).trans
      (isSelfReachable_extendLeafConfig_one_iff hT hdeg hadj σ).symm,
    List.tfae_singleton _⟩

end SubtreeAndLeafCorollaries

end Papers.arxiv_2409_00763
